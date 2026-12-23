/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23228.AnnexE

/-!
# TS 23.228 Annex G: NAT traversal between the UE and the IMS domain

The IMS-ALG in the P-CSCF with an IMS Access Gateway, UE managed NAT traversal with ICE and
Outbound, and the procedures at other SDP processing entities.
-/

namespace FiveGLean.TS23228

open FiveGLean.Spec

/-! ## G.1: methods and requirements -/

/-- The NAT traversal methods of an IMS domain. -/
inductive NatMethod where
  | imsAlg | ice | outbound | ueManaged
  deriving DecidableEq, Repr

/-- The UE supports one or more methods, an operator uses one or more, and the choice depends on
the UE's capabilities, the network's and the operator policy. -/
@[req "REQ-23228-G.1-001" "REQ-23228-G.1-002" "REQ-23228-G.1-003"]
def selectMethod (ue network : List NatMethod) (policy : NatMethod → Bool) : Option NatMethod :=
  ue.find? fun m => network.contains m && policy m

theorem selected_supported (u n : List NatMethod) (p : NatMethod → Bool) (m : NatMethod)
    (h : selectMethod u n p = some m) : m ∈ u ∧ m ∈ n ∧ p m = true := by
  refine ⟨List.mem_of_find?_eq_some h, ?_⟩
  have := List.find?_some (p := fun m => n.contains m && p m) h
  simp only [Bool.and_eq_true, List.contains_iff_mem] at this
  exact this

/-- The procedures apply only when needed: not when access or terminal give transparent NAT
traversal or no translation is needed on the media path. -/
@[req "REQ-23228-G.1-005" "REQ-23228-G.1-006"]
def natProceduresNeeded (transparent translationNeeded : Bool) : Bool :=
  !transparent && translationNeeded

theorem transparent_not_invoked (t : Bool) : natProceduresNeeded true t = false := rfl

/-- With the NAT in an operator controlled access gateway, bindings are retained without
keep-alives from the UE, sparing its power saving modes. -/
@[req "REQ-23228-G.1-004"]
def needsKeepAlive (natInAgwByOperator : Bool) : Bool := !natInAgwByOperator

/-- The requirements on a solution: several UEs behind one NAT, inbound and outbound requests,
NATs between UE and IMS CN, uni- and bidirectional media, minimal extra set-up delay. -/
structure NatSolution where
  uesPerNat : Nat
  inbound : Bool
  outbound : Bool
  uniAndBidirectional : Bool
  extraDelayMs : Nat
  deriving DecidableEq, Repr

@[req "REQ-23228-G.1.1-001" "REQ-23228-G.1.1-002" "REQ-23228-G.1.1-003"
  "REQ-23228-G.1.1-004"]
def NatSolution.meets (s : NatSolution) : Bool :=
  decide (1 < s.uesPerNat) && s.inbound && s.outbound && s.uniAndBidirectional

@[req "REQ-23228-G.1.1-005" "REQ-23228-G.1.1-006"]
def NatSolution.better (a b : NatSolution) : Bool :=
  a.meets && decide (a.extraDelayMs ≤ b.extraDelayMs)

/-- With ICE and Outbound, media manipulating functions (access gateway, MRFP) sit on the network
side of the STUN and STUN relay servers. -/
@[req "REQ-23228-G.2.2-001"]
def mediaOrder : List String := ["UE", "STUN server", "STUN relay server", "IMS Access Gateway"]

theorem gateway_behind_relay :
    mediaOrder.idxOf "STUN relay server" < mediaOrder.idxOf "IMS Access Gateway" := by decide

/-! ## G.3 and G.4: IMS-ALG and IMS Access Gateway -/

/-- The gates and policing of the IMS access gateway. -/
structure AccessGateway where
  gateOpen : Bool := false
  /-- Police the remote source address and port. -/
  allowedSource : Option (String × Nat) := none
  maxRate : Option Nat := none
  dscp : Option Nat := none
  localDscp : Nat := 0
  reportInactive : Bool := false
  reserved : List (String × Nat) := []
  deriving DecidableEq, Repr

/-- The IMS-ALG of the P-CSCF recognizes a NAT or address translation, controls the gateway to
get transport addresses and rewrites SDP and SIP headers, for equal or different IP versions. -/
structure AlgContext where
  behindNat : Bool
  translationNeeded : Bool
  accessIpVersion : Nat
  coreIpVersion : Nat
  deriving DecidableEq, Repr

@[req "REQ-23228-G.3.1-001" "REQ-23228-G.3.1-002" "REQ-23228-G.3.1-003"]
def algInvoked (c : AlgContext) : Bool := c.behindNat || c.translationNeeded

@[req "REQ-23228-G.3.1-004" "REQ-23228-G.3.1-005" "REQ-23228-G.3.1-006"]
def rewriteSdp (c : AlgContext) (allocate : Nat → String × Nat) (media : List (String × Nat)) :
    List (String × Nat) :=
  if algInvoked c then media.mapIdx fun i _ => allocate i else media

theorem not_invoked_unchanged (a : Nat → String × Nat) (m : List (String × Nat)) (v w : Nat) :
    rewriteSdp ⟨false, false, v, w⟩ a m = m := rfl

theorem rewrite_keeps_media_count (c : AlgContext) (a : Nat → String × Nat)
    (m : List (String × Nat)) : (rewriteSdp c a m).length = m.length := by
  unfold rewriteSdp
  split
  · exact List.length_mapIdx
  · rfl

/-- The IMS-ALG requests gates to open and close and may configure policing of source address and
port and of bandwidth. -/
@[req "REQ-23228-G.3.1-007" "REQ-23228-G.3.1-008" "REQ-23228-G.3.1-009"]
def configureGateway (g : AccessGateway) (open_ : Bool) (source : Option (String × Nat))
    (rate : Option Nat) : AccessGateway :=
  { g with gateOpen := open_, allowedSource := source, maxRate := rate }

/-- DSCP marking is configured by the IMS-ALG (or copied from ingress), else by local
configuration; inactivity reports may be requested. -/
@[req "REQ-23228-G.3.1-010" "REQ-23228-G.3.1-011" "REQ-23228-G.3.1-012"]
def egressDscp (g : AccessGateway) (copyIngress : Bool) (ingress : Nat) : Nat :=
  g.dscp.getD (if copyIngress then ingress else g.localDscp)

theorem explicit_dscp_wins (g : AccessGateway) (c : Bool) (i d : Nat) (h : g.dscp = some d) :
    egressDscp g c i = d := by
  simp [egressDscp, h]

/-- The gateway forwards a packet only when the gate is open and the policed source and rate
allow it; it supports both IP version cases. -/
@[req "REQ-23228-G.3.2-001" "REQ-23228-G.3.2-002" "REQ-23228-G.3.2-003"
  "REQ-23228-G.3.2-004"]
def forwards (g : AccessGateway) (source : String × Nat) (rate : Nat) : Bool :=
  g.gateOpen && g.allowedSource.all (· == source) && g.maxRate.all (rate ≤ ·)

theorem closed_gate_drops (g : AccessGateway) (s : String × Nat) (r : Nat)
    (h : g.gateOpen = false) : forwards g s r = false := by
  simp [forwards, h]

theorem wrong_source_dropped (g : AccessGateway) (s t : String × Nat) (r : Nat)
    (hg : g.allowedSource = some t) (hs : t ≠ s) : forwards g s r = false := by
  simp [forwards, hg, hs]

/-- The gateway may detect and report inactive flows, and supports remote NAT traversal. -/
@[req "REQ-23228-G.3.2-005" "REQ-23228-G.3.2-006"]
def reportsInactivity (g : AccessGateway) (idle limit : Nat) : Bool :=
  g.reportInactive && decide (limit ≤ idle)

/-- A NAT between UE and P-CSCF is detected from the request, such as a REGISTER, comparing the
address it declares with its source; the ALG may also be used for other reasons, like a private
address range. -/
@[req "REQ-23228-G.4.2-001" "REQ-23228-G.4.2-002"]
def detectNat (declared source : String × Nat) (privateRange : Bool) : Bool :=
  declared != source || privateRange

theorem declared_differs_detects (d s : String × Nat) (p : Bool) (h : d ≠ s) :
    detectNat d s p = true := by
  simp [detectNat, h]

/-- The offer carries the transport addresses of the UE; the gateway keeps its temporary binding
until the session is released. -/
@[req "REQ-23228-G.4.3-001" "REQ-23228-G.4.3-002"]
def reserveBinding (g : AccessGateway) (ueAddress : String × Nat) : AccessGateway :=
  { g with reserved := g.reserved ++ [ueAddress] }

def releaseSessionBindings (_g : AccessGateway) : List (String × Nat) := []

theorem binding_kept (g : AccessGateway) (a : String × Nat) : a ∈ (reserveBinding g a).reserved :=
  List.mem_append_right _ List.mem_cons_self

/-- Modification: a new flow uses the establishment procedure, a released one the termination
procedure for that flow, and a change modifies it or releases and replaces it. -/
inductive FlowChange where
  | added (flow : Nat) | released (flow : Nat) | modified (flow : Nat) (replace : Bool)
  deriving DecidableEq, Repr

@[req "REQ-23228-G.4.5-001" "REQ-23228-G.4.5-002" "REQ-23228-G.4.5-003"]
def modifyFlows (flows : List Nat) : FlowChange → List Nat
  | .added f => flows ++ [f]
  | .released f => flows.filter (· != f)
  | .modified f replace => if replace then flows.filter (· != f) ++ [f] else flows

theorem released_flow_gone (l : List Nat) (f : Nat) : f ∉ modifyFlows l (.released f) := by
  simp [modifyFlows]

/-- Where the gateway sends inbound media: to the signalled address without NAT, else it may learn
it from packets received in the opposite direction, also rewriting the IP header per the
NAT specifications. -/
@[req "REQ-23228-G.4.6-001" "REQ-23228-G.4.6-002" "REQ-23228-G.4.6-003"]
def inboundDestination (natInPath : Bool) (signalled : String × Nat)
    (lastSeen : Option (String × Nat)) : String × Nat :=
  if natInPath then lastSeen.getD signalled else signalled

theorem latched_address_used (s l : String × Nat) : inboundDestination true s (some l) = l := rfl

/-! ## G.5: UE managed NAT traversal -/

/-- Communication is possible with a remote UE lacking these functions. -/
@[req "REQ-23228-G.5.1-001"]
def usableCandidates (remoteSupportsIce : Bool) (ours : List String) (active : String) :
    List String :=
  if remoteSupportsIce then ours else [active]

/-- The issues a complete UE managed solution addresses, for media and for signalling. -/
@[req "REQ-23228-G.5.2.1-001" "REQ-23228-G.5.3.1-001"]
structure UeNatSolution where
  discovery : Bool
  connectivityChecks : Bool
  keepAlive : Bool
  signalling : Bool
  deriving DecidableEq, Repr

/-- A candidate address: relayed by a STUN relay server, derived by STUN, or local. -/
inductive Candidate where
  | relayed (a : String) | stunDerived (a : String) | local_ (a : String)
  deriving DecidableEq, Repr

/-- The order in which the active address is chosen. -/
def Candidate.rank : Candidate → Nat
  | .relayed _ => 0
  | .stunDerived _ => 1
  | .local_ _ => 2

/-- The UE discovers STUN and relay servers, gathers candidates and advertises the active one: the
relayed address first, else the STUN derived one, else the local one. -/
@[req "REQ-23228-G.5.2.2-004" "REQ-23228-G.5.2.2-005" "REQ-23228-G.5.2.2-006"
  "REQ-23228-G.5.2.2-007"]
def activeAddress (cs : List Candidate) : Option Candidate :=
  match cs.find? (·.rank == 0) with
  | some c => some c
  | none =>
    match cs.find? (·.rank == 1) with
    | some c => some c
    | none => cs.find? (·.rank == 2)

theorem relayed_preferred (cs : List Candidate) (a : String) (h : Candidate.relayed a ∈ cs) :
    ∃ c, activeAddress cs = some c ∧ c.rank = 0 := by
  unfold activeAddress
  cases hf : cs.find? (·.rank == 0) with
  | some c =>
    refine ⟨c, rfl, ?_⟩
    simpa using List.find?_some (p := fun c : Candidate => c.rank == 0) hf
  | none =>
    exact absurd (by rfl : ((Candidate.relayed a).rank == 0) = true)
      (List.find?_eq_none.1 hf _ h)

/-- The UE discovers the STUN relay and STUN servers it is configured with or learns from DNS. -/
@[req "REQ-23228-G.5.2.2-002"]
def discoverServers (configured fromDns : List String) : List String :=
  if configured.isEmpty then fromDns else configured

theorem configured_servers_win (c d : List String) (h : c ≠ []) : discoverServers c d = c := by
  simp [discoverServers, h]

/-- The UE's media functions: advertises the RTCP port, sends media from the port it receives on,
keeps bindings alive, gathers and advertises candidates (`a=candidate`) with the active address
in the m/c lines, and checks connectivity, possibly promoting another candidate. -/
structure UeMediaBehaviour where
  sendPort : Nat
  receivePort : Nat
  rtcpPort : Nat
  candidates : List Candidate
  checked : List Candidate := []
  deriving DecidableEq, Repr

@[req "REQ-23228-G.5.2.2-001" "REQ-23228-G.5.2.2-008" "REQ-23228-G.5.2.2-009"
  "REQ-23228-G.5.2.2-010"]
def UeMediaBehaviour.symmetric (u : UeMediaBehaviour) : Bool := u.sendPort == u.receivePort

@[req "REQ-23228-G.5.2.2-011" "REQ-23228-G.5.2.2-012" "REQ-23228-G.5.2.2-013"
  "REQ-23228-G.5.2.2-003"]
def UeMediaBehaviour.promote (u : UeMediaBehaviour) (works : Candidate → Bool) :
    UeMediaBehaviour :=
  { u with checked := u.candidates.filter works }

theorem promoted_candidates_work (u : UeMediaBehaviour) (w : Candidate → Bool) :
    ∀ c ∈ (u.promote w).checked, w c = true ∧ c ∈ u.candidates := by
  intro c hc
  have := List.mem_filter.1 hc
  exact ⟨this.2, this.1⟩

/-- A signalling flow of a UE through a NAT. -/
structure NatFlow where
  source : String × Nat
  lastSeen : Nat
  deriving DecidableEq, Repr

/-- The P-CSCF sends inbound dialog initiating requests on a flow with a binding, all responses to
the address and port of the request, from the port it listens on, and answers the STUN
keep-alives (a limited STUN server). -/
@[req "REQ-23228-G.5.3.2-001" "REQ-23228-G.5.3.2-002" "REQ-23228-G.5.3.2-003"
  "REQ-23228-G.5.3.2-004"]
def replyAddress (flow : NatFlow) (_contact : String × Nat) : String × Nat := flow.source

theorem reply_to_source (f : NatFlow) (a b : String × Nat) : replyAddress f a = replyAddress f b :=
  rfl

/-- With Outbound the S-CSCF indicates support, and the UE learns it from the registration
response. -/
@[req "REQ-23228-G.5.3.3-001" "REQ-23228-G.6.6-001"]
def outboundSupported (responseCapabilities : List String) : Bool :=
  responseCapabilities.contains "outbound"

/-- The UE keeps the signalling binding alive, sends from the port it receives on, and sets up
flows to its P-CSCFs at registration. -/
@[req "REQ-23228-G.5.3.4-001" "REQ-23228-G.5.3.4-002" "REQ-23228-G.5.3.4-003"
  "REQ-23228-G.5.3.4-004"]
def keepAliveDue (f : NatFlow) (interval now : Nat) : Bool := decide (f.lastSeen + interval ≤ now)

theorem keepalive_due (f : NatFlow) (i n : Nat) (h : f.lastSeen + i ≤ n) :
    keepAliveDue f i n = true := by
  simp [keepAliveDue, h]

/-! ## G.6: session procedures and policy control -/

/-- Other elements may take part, steps may run in parallel or in series; a relayed address is
released by the UE for which it was allocated. -/
@[req "REQ-23228-G.6.2-001" "REQ-23228-G.6.2-002" "REQ-23228-G.6.3-001"]
def releaseRelays (allocated : List (String × String)) (ue : String) : List (String × String) :=
  allocated.filter (·.1 != ue)

theorem own_relays_released (l : List (String × String)) (u : String) :
    ∀ x ∈ releaseRelays l u, x.1 ≠ u := by
  intro x hx
  simpa using (List.mem_filter.1 hx).2

/-- Modification uses the same pattern as with the IMS-ALG: added flows use the establishment
steps, released ones the termination procedure, changed ones modify or replace. -/
@[req "REQ-23228-G.6.4-001" "REQ-23228-G.6.4-002" "REQ-23228-G.6.4-003"]
def ueModifyFlows := modifyFlows

/-- When the UE says its active address is relayed, the P-CSCF converts the media flows of the SDP
into flow descriptions that pass the enforcement point; this affects gating on access without a
default flow to reach the relay before the session. -/
@[req "REQ-23228-G.6.5-001" "REQ-23228-G.6.5-002"]
def flowDescription (relayed : Bool) (sdpAddress relayServer : String × Nat) : String × Nat :=
  if relayed then relayServer else sdpAddress

/-- SDP processing entities may or may not understand ICE candidate alternative addresses, and a
B2BUA may or may not pass them on, by its own compatibility procedures. -/
@[req "REQ-23228-G.6.7-001" "REQ-23228-G.6.7-002"]
def forwardCandidates (understands passes : Bool) (cs : List Candidate) : List Candidate :=
  if understands && !passes then [] else cs

theorem unaware_entity_passes (cs : List Candidate) (p : Bool) :
    forwardCandidates false p cs = cs := rfl

end FiveGLean.TS23228
