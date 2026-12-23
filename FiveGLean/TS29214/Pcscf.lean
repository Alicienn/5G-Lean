/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29214.Priority
import FiveGLean.TS29513.SdpMapping

/-!
# TS 29.214 annex A, clauses A.1 and A.2: service information and early media at the P-CSCF

When the P-CSCF sends service information, how it derives the flow descriptions and bandwidth
from SDP (the derivation from SDP media lines is the one of TS 29.513), and the gate control of
early media with the `P-Early-Media` header field.
-/

namespace FiveGLean.TS29214

open FiveGLean.Spec
open FiveGLean.TS29513 (Sdp.Media Sdp.Direction Sdp.SdpSide)

/-! ## When service information is sent (clause A.1) -/

/-- A SIP message carrying SDP. -/
structure SipOffer where
  answer : Bool
  /-- Only circuit-switched bearers: `c=` and `m=` lines set to PSTN. -/
  circuitSwitchedOnly : Bool := false
  mpsPriority : Bool := false
  deriving DecidableEq, Repr

/-- What the P-CSCF does with a message. -/
inductive Sending where
  | must | may | never
  deriving DecidableEq, Repr

/-- An answer must be sent (unless it only concerns a circuit-switched bearer); an offer may
be sent for an early authorization, and must for an MPS session. -/
@[req "REQ-29214-A.1-001" "REQ-29214-A.1-004" "REQ-29214-A.1-005"]
def sending (m : SipOffer) : Sending :=
  if m.circuitSwitchedOnly then .never
  else if m.answer then .must
  else if m.mpsPriority then .must
  else .may

theorem sending_answer (m : SipOffer) (h : m.answer = true) (hc : m.circuitSwitchedOnly = false) :
    sending m = .must := by
  simp [sending, h, hc]

theorem sending_never_cs (m : SipOffer) (h : m.circuitSwitchedOnly = true) : sending m = .never := by
  simp [sending, h]

/-- The service information is derived from the offer and the answer together. -/
@[req "REQ-29214-A.1-002"]
def fromOfferAnswer (offer answer : List Sdp.Media) : List (Sdp.Media × Sdp.Media) :=
  offer.zip answer

theorem fromOfferAnswer_length (o a : List Sdp.Media) (h : o.length = a.length) :
    (fromOfferAnswer o a).length = a.length := by
  simp [fromOfferAnswer, h]

/-- Information from an answer may be marked final; information which is derived from an offer
only (terminating side, preconditions absent or met) is preliminary. -/
@[req "REQ-29214-A.1-003" "REQ-29214-A.1-007"]
def infoStatus (fromAnswer : Bool) : ServiceInfoStatus :=
  if fromAnswer then .finalInformation else .preliminaryInformation

/-- A terminating P-CSCF may send the offer only when it carries no preconditions, or the
local ones are met. -/
@[req "REQ-29214-A.1-006"]
def offerOnlyAllowed (preconditions localMet : Bool) : Bool := !preconditions || localMet

theorem offerOnly_unmet : offerOnlyAllowed true false = false := rfl

/-- A PCEF failure detected by the PCRF is reported in the answer. -/
@[req "REQ-29214-A.1-008"]
theorem pcef_failure_reported (ctx : PcrfContext) (r : AaRequest)
    (hd : ctx.pcefFailureDetection = true) (hf : ctx.pcefFailed = true) :
    authorize ctx r = .error .pcefFailure := by
  simp [authorize, hd, hf]

/-! ## Flow descriptions (clause A.1) -/

/-- The source of a description: the 64-bit prefix of the address in the SDP, else any. -/
@[req "REQ-29214-A.1-011" "REQ-29214-A.1-013"]
def sourceSpec (prefix64 : Option String) : AddressSpec :=
  match prefix64 with
  | some p => .literal p
  | none => .any

theorem sourceSpec_wildcard : sourceSpec none = .any := rfl

/-- The description of one direction: destination from the SDP of the receiving side, source
from the SDP of the sending side. -/
def describe (destination : String) (source : Option String) (protocol : Nat)
    (sourcePort destinationPort : Option Nat) : FilterRule :=
  { permit := true, protocol := some protocol, source := sourceSpec source
    sourcePorts := sourcePort.toList.map .single
    destination := .literal destination
    destinationPorts := destinationPort.toList.map .single }

/-- Uplink: to the address received in the downlink SDP, from the prefix of the uplink one. -/
@[req "REQ-29214-A.1-009" "REQ-29214-A.1-010"]
def uplinkDescription (downlinkSdpAddress : String) (uplinkSdpPrefix : Option String)
    (protocol : Nat) (sp dp : Option Nat) : FilterRule :=
  describe downlinkSdpAddress uplinkSdpPrefix protocol sp dp

/-- Downlink: to the address received in the uplink SDP, from the prefix of the downlink one. -/
@[req "REQ-29214-A.1-012"]
def downlinkDescription (uplinkSdpAddress : String) (downlinkSdpPrefix : Option String)
    (protocol : Nat) (sp dp : Option Nat) : FilterRule :=
  describe uplinkSdpAddress downlinkSdpPrefix protocol sp dp

/-- The derived descriptions satisfy the restrictions of clause 5.3.8. -/
theorem describe_admissible (d : String) (s : Option String) (pr : Nat) (sp dp : Option Nat) :
    (describe d s pr sp dp).admissible = true := by
  cases s <;> cases sp <;> cases dp <;> rfl

/-- A flow of the service information with both addresses and ports, where the AF knows them,
and the optional `ToS-Traffic-Class`. -/
@[req "REQ-29214-4.4.1-058" "REQ-29214-4.4.1-059"]
def describedSubComponent (flowNumber : Nat) (uplink downlink : FilterRule)
    (tos : Option Nat) : SubComponent :=
  { flowNumber, descriptions := [uplink, downlink], tosTrafficClass := tos }

theorem describedSubComponent_wellFormed (n : Nat) (u d : FilterRule) (t : Option Nat) :
    (describedSubComponent n u d t).wellFormed = true := rfl

/-! ## Bandwidth (clause A.1) -/

/-- Maximum bandwidth of one direction from `b=AS` (or `b=TIAS`), by the rules of the SDP
mapping. -/
@[req "REQ-29214-A.1-014" "REQ-29214-A.1-020" "REQ-29214-A.1-021"]
def bandwidthFromSdp (m : Sdp.Media) : Option Nat := FiveGLean.TS29513.Sdp.maxRequested none m

theorem bandwidth_tias_preferred (m : Sdp.Media) (t : Nat) (ht : m.tias = some t)
    (hs : m.transport.isStream = false) (hm : m.rtcpMux = false) :
    bandwidthFromSdp m = some t := by
  simp [bandwidthFromSdp, FiveGLean.TS29513.Sdp.maxRequested, ht, hs, hm]

/-- The IP version of a `a=bw-info` line. -/
inductive IpVersion where
  | ipv4 | ipv6
  deriving DecidableEq, Repr

/-- The line for the version of the UE, else a recomputation from the other one. -/
@[req "REQ-29214-A.1-015" "REQ-29214-A.1-016"]
def bwInfoFor (ue : IpVersion) (recompute : IpVersion → Nat → Nat) (lines : List (IpVersion × Nat)) :
    Option Nat :=
  match lines.find? (fun l => l.1 == ue) with
  | some l => some l.2
  | none => lines.head?.map (fun l => recompute l.1 l.2)

theorem bwInfoFor_own (v : IpVersion) (f : IpVersion → Nat → Nat) (n : Nat)
    (rest : List (IpVersion × Nat)) : bwInfoFor v f ((v, n) :: rest) = some n := by
  simp [bwInfoFor]

theorem bwInfoFor_recomputes (f : IpVersion → Nat → Nat) (n : Nat) :
    bwInfoFor .ipv4 f [(.ipv6, n)] = some (f .ipv6 n) := by
  rfl

/-- The properties of a line: only the known ones are used. -/
@[req "REQ-29214-A.1-017"]
def knownProperties (known : String → Bool) (props : List (String × Nat)) : List (String × Nat) :=
  props.filter (fun p => known p.1)

theorem knownProperties_only (k : String → Bool) (l : List (String × Nat)) (p : String × Nat)
    (h : p ∈ knownProperties k l) : k p.1 = true := (List.mem_filter.1 h).2

/-- A line with an unknown directionality is ignored entirely. -/
@[req "REQ-29214-A.1-018"]
def parsedBwInfo (direction : Option Sdp.Direction) (props : List (String × Nat)) :
    Option (Sdp.Direction × List (String × Nat)) :=
  direction.map (·, props)

theorem parsedBwInfo_unknown (p : List (String × Nat)) : parsedBwInfo none p = none := rfl

/-- The RTCP flows use `b=RR` and `b=RS`, when present. -/
@[req "REQ-29214-A.1-019"]
def rtcpRates (m : Sdp.Media) : Option Nat × Option Nat := (m.rr, m.rs)

/-! ## Further attributes (clause A.1) -/

/-- The SIP message from which the IMS communication service identifier is taken. -/
inductive SipDirection where
  | request | response
  deriving DecidableEq, Repr

@[req "REQ-29214-A.1-023" "REQ-29214-A.1-024"]
def icsiSource (originating : Bool) : SipDirection :=
  if originating then .response else .request

/-- The identifier, when available, goes into `AF-Application-Identifier`. -/
@[req "REQ-29214-A.1-022" "REQ-29214-A.1-025"]
def withIcsi (originating : Bool) (request response : Option String) (r : AaRequest) : AaRequest :=
  { r with afAppId := match icsiSource originating with
      | .response => response
      | .request => request }

theorem withIcsi_missing (o : Bool) (r : AaRequest) : (withIcsi o none none r).afAppId = none := by
  cases o <;> rfl

/-- The P-CSCF may mark components for resource sharing and, with the feature, for priority
sharing (the text refers to a clause 4.4.47 which does not exist; clause 4.4.8 is meant). -/
-- see AMB-2921402
@[req "REQ-29214-A.1-026" "REQ-29214-A.1-027"]
def withComponentSharing (features : FeatureSet) (ul dl : Option Nat) (priority : Bool)
    (c : MediaComponent) : MediaComponent :=
  let c := { c with sharingKeyUl := ul, sharingKeyDl := dl }
  if priority then withPriority features .enabled none none c else c

/-- A service URN which is not an emergency one, bound to an emergency APN, is refused. -/
@[req "REQ-29214-A.1-029"]
def pcscfOn (result : Result) : Bool :=
  result == .error .unauthorizedNonEmergencySession

/-- The AF applies the TS 24.229 procedures on these two refusals. -/
@[req "REQ-29214-A.1-032"]
def appliesImsProcedures (result : Result) : Bool :=
  pcscfOn result || result == .error .serviceNotAuthorized

theorem ims_procedures_for_refusals :
    appliesImsProcedures (.error .unauthorizedNonEmergencySession) = true ∧
      appliesImsProcedures (.error .serviceNotAuthorized) = true ∧
      appliesImsProcedures .success = false := by
  decide

/-- The identity AVPs which the PCRF provides for `EPC-level identities required`. -/
def identityAvps (requested equipmentExtension subscriber equipment : Bool) : List String :=
  if !requested then []
  else
    (if subscriber then ["Subscription-Id"] else []) ++
    (if equipment then
      [if equipmentExtension then "User-Equipment-Info-Extension" else "User-Equipment-Info"]
    else [])

@[req "REQ-29214-A.1-030"]
theorem identities_on_request (e s q : Bool) : identityAvps false e s q = [] := rfl

/-- The PCRF may refuse the service information. -/
@[req "REQ-29214-A.1-031"]
def refusal (ctx : PcrfContext) : Option RxError :=
  if ctx.policyAccepts then none else some .serviceNotAuthorized

/-! ## Gate control of early media (clause A.2.0) -/

/-- The flow status of an SDP direction attribute in the terms of Rx (TS 29.213 clause 6.2,
as modelled by the SDP mapping). -/
def ofSdpStatus : FiveGLean.TS29513.Sdp.FlowStatus → FlowStatus
  | .enabled => .enabled
  | .enabledUplink => .enabledUplink
  | .enabledDownlink => .enabledDownlink
  | .disabled => .disabled
  | .removed => .removed

/-- The status derived from the SDP; multiplexed RTP and RTCP stays enabled. -/
@[req "REQ-29214-A.2.0-008" "REQ-29214-A.2.0-003"]
def derivedStatus (side : Sdp.SdpSide) (m : Sdp.Media) : FlowStatus :=
  ofSdpStatus (FiveGLean.TS29513.Sdp.flowStatus side m)

theorem derivedStatus_rtcpMux (s : Sdp.SdpSide) (m : Sdp.Media) (h : m.rtcpMux = true)
    (hp : m.port ≠ 0) : derivedStatus s m = .enabled := by
  simp [derivedStatus, FiveGLean.TS29513.Sdp.flowStatus_rtcpMux s m h hp, ofSdpStatus]

/-- The gate state of one media of a SIP session being set up. -/
structure EarlyGate where
  /-- The last SDP received, stored when the P-CSCF overrides the derived status. -/
  lastSdp : Sdp.Media
  side : Sdp.SdpSide
  provided : FlowStatus
  confirmed : Bool := false
  deriving Repr

/-- The P-CSCF chooses a status before the final answer: by policy, by `P-Early-Media` or by
downgrading; it keeps the SDP. -/
@[req "REQ-29214-A.2.0-001" "REQ-29214-A.2.0-002" "REQ-29214-A.2.0-004"]
def provisional (side : Sdp.SdpSide) (sdp : Sdp.Media) (choice : Option FlowStatus) : EarlyGate :=
  { lastSdp := sdp, side, provided := choice.getD (derivedStatus side sdp) }

/-- The 2xx answer enables the media by the direction of the last SDP, and tells the PCRF when
that differs from what was provided. -/
@[req "REQ-29214-A.2.0-005" "REQ-29214-A.2.0-006"]
def onFinalResponse (g : EarlyGate) : EarlyGate × Option FlowStatus :=
  let s := derivedStatus g.side g.lastSdp
  ({ g with provided := s, confirmed := true }, if g.provided != s then some s else none)

theorem final_status_derived (g : EarlyGate) :
    (onFinalResponse g).1.provided = derivedStatus g.side g.lastSdp := rfl

theorem final_resends_on_override (g : EarlyGate)
    (h : g.provided ≠ derivedStatus g.side g.lastSdp) :
    (onFinalResponse g).2 = some (derivedStatus g.side g.lastSdp) := by
  simp [onFinalResponse, h]

/-- After the final answer each new SDP answer sets the status. -/
@[req "REQ-29214-A.2.0-007"]
def onLaterAnswer (g : EarlyGate) (sdp : Sdp.Media) : EarlyGate :=
  { g with lastSdp := sdp, provided := derivedStatus g.side sdp }

/-! ## The `P-Early-Media` header field (clause A.2.1) -/

/-- The flow status for the `em-param` `em` and the last SDP direction from the UE (no
attribute means `sendrecv`). `none`: the P-CSCF may disable or use clause A.2.2. -/
def earlyMediaStatus (em : Sdp.Direction) (sdp : Option Sdp.Direction) : Option FlowStatus :=
  match em, sdp.getD .sendrecv with
  | .inactive, _ => some .disabled
  | _, .inactive => some .disabled
  | .sendrecv, .sendrecv => some .enabled
  | .sendrecv, .sendonly => some .enabledUplink
  | .sendrecv, .recvonly => some .enabledDownlink
  | .sendonly, .sendrecv => some .enabledUplink
  | .sendonly, .sendonly => some .enabledUplink
  | .recvonly, .sendrecv => some .enabledDownlink
  | .recvonly, .recvonly => some .enabledDownlink
  | .sendonly, .recvonly => none
  | .recvonly, .sendonly => none

@[req "REQ-29214-A.2.1-001" "REQ-29214-A.2.1-002" "REQ-29214-A.2.1-003"
  "REQ-29214-A.2.1-004"]
theorem ue_enabled :
    earlyMediaStatus .sendrecv (some .sendrecv) = some .enabled ∧
      earlyMediaStatus .sendrecv none = some .enabled := ⟨rfl, rfl⟩

@[req "REQ-29214-A.2.1-005" "REQ-29214-A.2.1-006" "REQ-29214-A.2.1-007"]
theorem ue_uplink :
    earlyMediaStatus .sendrecv (some .sendonly) = some .enabledUplink ∧
      earlyMediaStatus .sendonly (some .sendrecv) = some .enabledUplink ∧
      earlyMediaStatus .sendonly (some .sendonly) = some .enabledUplink ∧
      earlyMediaStatus .sendonly none = some .enabledUplink := ⟨rfl, rfl, rfl, rfl⟩

@[req "REQ-29214-A.2.1-008" "REQ-29214-A.2.1-009" "REQ-29214-A.2.1-010"]
theorem ue_downlink :
    earlyMediaStatus .sendrecv (some .recvonly) = some .enabledDownlink ∧
      earlyMediaStatus .recvonly (some .sendrecv) = some .enabledDownlink ∧
      earlyMediaStatus .recvonly (some .recvonly) = some .enabledDownlink ∧
      earlyMediaStatus .recvonly none = some .enabledDownlink := ⟨rfl, rfl, rfl, rfl⟩

@[req "REQ-29214-A.2.1-011"]
theorem ue_inactive (em : Sdp.Direction) (d : Option Sdp.Direction)
    (h : em = .inactive ∨ d = some .inactive) : earlyMediaStatus em d = some .disabled := by
  rcases h with rfl | rfl
  · rfl
  · cases em <;> rfl

@[req "REQ-29214-A.2.1-012"]
theorem ue_mismatch :
    earlyMediaStatus .sendonly (some .recvonly) = none ∧
      earlyMediaStatus .recvonly (some .sendonly) = none := ⟨rfl, rfl⟩

/-- A status for the other side of the same media: uplink and downlink change places. -/
def FlowStatus.mirror : FlowStatus → FlowStatus
  | .enabledUplink => .enabledDownlink
  | .enabledDownlink => .enabledUplink
  | s => s

theorem FlowStatus.mirror_mirror (s : FlowStatus) : s.mirror.mirror = s := by
  cases s <;> rfl

/-- The rules for the functional entity of the trust domain: those for the UE with the
directions of the flows exchanged. -/
def entityMediaStatus (em : Sdp.Direction) (sdp : Option Sdp.Direction) : Option FlowStatus :=
  (earlyMediaStatus em sdp).map FlowStatus.mirror

@[req "REQ-29214-A.2.1-015" "REQ-29214-A.2.1-016"]
theorem entity_enabled :
    entityMediaStatus .sendrecv (some .sendrecv) = some .enabled ∧
      entityMediaStatus .sendrecv none = some .enabled := ⟨rfl, rfl⟩

@[req "REQ-29214-A.2.1-017" "REQ-29214-A.2.1-018" "REQ-29214-A.2.1-019"]
theorem entity_downlink :
    entityMediaStatus .sendrecv (some .sendonly) = some .enabledDownlink ∧
      entityMediaStatus .sendonly (some .sendrecv) = some .enabledDownlink ∧
      entityMediaStatus .sendonly (some .sendonly) = some .enabledDownlink ∧
      entityMediaStatus .sendonly none = some .enabledDownlink := ⟨rfl, rfl, rfl, rfl⟩

@[req "REQ-29214-A.2.1-020" "REQ-29214-A.2.1-021" "REQ-29214-A.2.1-022"]
theorem entity_uplink :
    entityMediaStatus .sendrecv (some .recvonly) = some .enabledUplink ∧
      entityMediaStatus .recvonly (some .sendrecv) = some .enabledUplink ∧
      entityMediaStatus .recvonly (some .recvonly) = some .enabledUplink ∧
      entityMediaStatus .recvonly none = some .enabledUplink := ⟨rfl, rfl, rfl, rfl⟩

@[req "REQ-29214-A.2.1-023" "REQ-29214-A.2.1-024"]
theorem entity_inactive_or_mismatch (em : Sdp.Direction) (d : Option Sdp.Direction)
    (h : em = .inactive ∨ d = some .inactive) :
    entityMediaStatus em d = some .disabled ∧
      entityMediaStatus .sendonly (some .recvonly) = none := by
  refine ⟨?_, rfl⟩
  simp [entityMediaStatus, ue_inactive em d h, FlowStatus.mirror]

/-- The gate of early media: with the `gated` parameter the P-CSCF may leave the status
derived from the SDP, without it the table of the `em-param` applies. -/
@[req "REQ-29214-A.2.1-013" "REQ-29214-A.2.1-014"]
def emGate (gated gateAnyway : Bool) (em : Sdp.Direction) (sdp : Option Sdp.Direction)
    (derived : FlowStatus) : FlowStatus :=
  if gated && !gateAnyway then derived else (earlyMediaStatus em sdp).getD .disabled

theorem emGate_not_gated (a : Bool) (em : Sdp.Direction) (d : Option Sdp.Direction)
    (s : FlowStatus) : emGate false a em d s = (earlyMediaStatus em d).getD .disabled := rfl

/-- What may be done with a message according to who sent it and whether it has the header. -/
inductive EarlyRule where
  | useEmParam | disable | configured | sdpRules
  deriving DecidableEq, Repr

/-- A message of an unauthorized sender never uses the `em-param`; without the header the gate
is disabled or one of the other procedures applies. -/
@[req "REQ-29214-A.2.1-025" "REQ-29214-A.2.1-026"]
def allowedRules (authorized hasHeader : Bool) : List EarlyRule :=
  if !authorized then [.configured, .sdpRules]
  else if hasHeader then [.useEmParam]
  else [.disable, .configured, .sdpRules]

theorem unauthorized_no_emParam (h : Bool) : EarlyRule.useEmParam ∉ allowedRules false h := by
  simp [allowedRules]

/-! ## Gate control by configuration (clause A.2.2) -/

/-- The downgrades which the configuration may apply. -/
@[req "REQ-29214-A.2.2-001" "REQ-29214-A.2.2-002" "REQ-29214-A.2.2-003"
  "REQ-29214-A.2.2-004"]
def downgradeAllowed (derived chosen : FlowStatus) : Bool :=
  chosen == derived ||
  match derived with
  | .enabled => chosen == .disabled || chosen == .enabledUplink || chosen == .enabledDownlink
  | .enabledUplink | .enabledDownlink => chosen == .disabled
  | _ => false

/-- A downgrade never opens a gate which the SDP would keep closed. -/
theorem downgrade_never_opens (d c : FlowStatus) (h : downgradeAllowed d c = true)
    (dir : Direction) (ho : c.open dir = true) : d.open dir = true := by
  cases d <;> cases c <;> cases dir <;> simp_all [downgradeAllowed, FlowStatus.open]

end FiveGLean.TS29214
