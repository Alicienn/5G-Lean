/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29573.Types
import Mathlib.Data.String.Basic

/-!
# TS 29.573 clause 5.2.2: security capability negotiation on N32-c

The two SEPPs agree on PRINS or TLS for N32-f, or tear an N32-f TLS connection down. The
responding SEPP selects by local policy (a priority list), answers purposes, PLMN identity,
handshake identifier and N32-f endpoint, and drops an existing N32-f context first.
-/

namespace FiveGLean.TS29573

open FiveGLean.TS29571
open FiveGLean.TS29500 (N32Purpose)

/-- `SecNegotiateReqData` (clause 6.1.5.2.2). -/
structure SecNegotiateReqData where
  sender : Fqdn
  n32HandshakeId : Option String := none
  supportedSecCapabilityList : List SecurityCapability
  threeGppSbiTargetApiRootSupported : Option Bool := none
  plmnIdList : List PlmnId := []
  snpnIdList : List PlmnIdNid := []
  targetPlmnId : Option PlmnId := none
  targetSnpnId : Option PlmnIdNid := none
  intendedUsagePurpose : List IntendedN32Purpose := []
  supportedFeatures : List Feature := []
  senderN32fFqdn : Option Fqdn := none
  senderN32fPortList : List Nat := []
  n32KeepaliveTimer : Option Nat := none
  deriving DecidableEq, Repr

/-- `SecNegotiateRspData` (clause 6.1.5.2.3). -/
structure SecNegotiateRspData where
  sender : Fqdn
  selectedSecCapability : SecurityCapability
  n32HandshakeId : Option String := none
  threeGppSbiTargetApiRootSupported : Option Bool := none
  plmnIdList : List PlmnId := []
  snpnIdList : List PlmnIdNid := []
  allowedUsagePurpose : List IntendedN32Purpose := []
  rejectedUsagePurpose : List IntendedN32Purpose := []
  supportedFeatures : List Feature := []
  senderN32fFqdn : Option Fqdn := none
  senderN32fPort : Option Nat := none
  n32KeepaliveTimer : Option Nat := none
  deriving DecidableEq, Repr

/-- Identification of the SEPP and the capability list are what the negotiation stores. -/
@[req "REQ-29573-6.1.5.2.2-001" "REQ-29573-6.1.5.2.2-007" "REQ-29573-6.1.4.2.2-002"]
def SecNegotiateReqData.wellFormed (r : SecNegotiateReqData) : Bool :=
  !r.sender.isEmpty && !r.supportedSecCapabilityList.isEmpty

/-- The handshake identifier of a request is present when the initiator supports it, and is
a 64 bit hexadecimal integer. -/
@[req "REQ-29573-6.1.5.2.2-002" "REQ-29573-6.1.5.2.2-003"]
def SecNegotiateReqData.handshakeIdOk (supportsHandshakeId : Bool)
    (r : SecNegotiateReqData) : Bool :=
  r.n32HandshakeId.isSome == supportsHandshakeId && r.n32HandshakeId.all isId64

/-- With TLS offered for N32-f the `3gpp-Sbi-Target-apiRoot` support flag is present, and its
absence reads as "not supported". -/
@[req "REQ-29573-6.1.5.2.2-009" "REQ-29573-6.1.5.2.2-010"]
def targetApiRootSupport (flag : Option Bool) : Bool := flag.getD false

/-- A target PLMN or SNPN, when stated, is a valid identifier. -/
@[req "REQ-29573-6.1.5.2.2-011" "REQ-29573-6.1.5.2.2-012"]
def SecNegotiateReqData.targetOk (r : SecNegotiateReqData) : Bool :=
  r.targetPlmnId.all PlmnId.valid && r.targetSnpnId.all (fun p => p.valid && p.nid.isSome)

/-- `supportedFeatures` is present as soon as one feature is supported. -/
@[req "REQ-29573-6.1.5.2.2-013" "REQ-29573-6.1.5.2.3-015" "REQ-29573-6.1.7-002" "REQ-29573-6.1.7-003"]
def featuresPresence (mine : List Feature) (sent : List Feature) : Bool :=
  mine.all sent.contains && sent.all mine.contains

/-- The port list has one port per offered capability, in the same order. -/
@[req "REQ-29573-6.1.5.2.2-016" "REQ-29573-6.1.5.2.2-017" "REQ-29573-5.2.2-004"]
def SecNegotiateReqData.portListOk (r : SecNegotiateReqData) : Bool :=
  r.senderN32fPortList.isEmpty ||
    r.senderN32fPortList.length == r.supportedSecCapabilityList.length

/-- The port announced for a given capability: the entry at the same position. -/
@[req "REQ-29573-6.1.5.2.2-016" "REQ-29573-6.1.5.2.2-017"]
def portFor (caps : List SecurityCapability) (ports : List Nat) (c : SecurityCapability) :
    Option Nat :=
  ((caps.zip ports).find? (·.1 == c)).map (·.2)

theorem portFor_head (c : SecurityCapability) (cs : List SecurityCapability) (p : Nat)
    (ps : List Nat) : portFor (c :: cs) (p :: ps) c = some p := by
  simp [portFor]

/-! ## Configuration of the responding SEPP -/

/-- Local policy of a SEPP. -/
structure SeppConfig where
  fqdn : Fqdn
  /-- PLMNs represented by this SEPP, each with all its PLMN identities. -/
  plmns : List (List PlmnId) := []
  snpns : List (List PlmnIdNid) := []
  /-- Capabilities in the order of preference. -/
  priority : List SecurityCapability
  features : List Feature := []
  threeGppSbiTargetApiRootSupported : Bool := false
  purposeAllowed : N32Purpose → Bool
  disasterCondition : Bool := false
  handshakeId : Option UInt64 := none
  n32fFqdn : Option Fqdn := none
  n32fPort : Option Nat := none
  keepaliveTimer : Option Nat := none

/-- Purposes assumed when none are exchanged. -/
@[req "REQ-29573-5.2.2-028"]
def defaultPurposes : List IntendedN32Purpose :=
  [{ usagePurpose := .roaming }, { usagePurpose := .interPlmnMobility }]

/-- The requested purposes, or the default ones. -/
@[req "REQ-29573-5.2.2-028"]
def requestedPurposes (r : SecNegotiateReqData) : List IntendedN32Purpose :=
  if r.intendedUsagePurpose.isEmpty then defaultPurposes else r.intendedUsagePurpose

/-- Purpose accepted by policy; disaster roaming only during a disaster. -/
@[req "REQ-29573-5.2.2-029" "REQ-29573-5.2.2-015"]
def purposeAccepted (cfg : SeppConfig) (p : IntendedN32Purpose) : Bool :=
  cfg.purposeAllowed p.usagePurpose &&
    (!isDisasterPurpose p.usagePurpose || cfg.disasterCondition)

theorem disaster_only_during_disaster (cfg : SeppConfig) (p : IntendedN32Purpose)
    (h : purposeAccepted cfg p = true) (hd : isDisasterPurpose p.usagePurpose = true) :
    cfg.disasterCondition = true := by
  simp [purposeAccepted, hd] at h
  exact h.2

/-- The PLMN this SEPP answers for: the one holding the target PLMN identity, or else the one
named by the FQDN used in the request (here the first configured one). -/
@[req "REQ-29573-5.2.2-027" "REQ-29573-6.1.5.2.3-012"]
def selectPlmn (cfg : SeppConfig) (target : Option PlmnId) : List PlmnId :=
  match target with
  | some t => (cfg.plmns.find? (·.contains t)).getD []
  | none => cfg.plmns.headD []

@[req "REQ-29573-5.2.2-027" "REQ-29573-6.1.5.2.3-013"]
def selectSnpn (cfg : SeppConfig) (target : Option PlmnIdNid) : List PlmnIdNid :=
  match target with
  | some t => (cfg.snpns.find? (·.contains t)).getD []
  | none => cfg.snpns.headD []

theorem selectPlmn_has_target (cfg : SeppConfig) (t : PlmnId) (h : selectPlmn cfg (some t) ≠ []) :
    t ∈ selectPlmn cfg (some t) := by
  simp only [selectPlmn] at h ⊢
  cases hf : cfg.plmns.find? (·.contains t) with
  | none => exact absurd (by rw [hf]; rfl) h
  | some l =>
    have := List.find?_some hf
    simpa using this

/-- The responder selects, by local policy, a capability that both sides support. -/
@[req "REQ-29573-5.2.2-012" "REQ-29573-6.1.4.2.2-003" "REQ-29573-6.1.5.2.3-002"]
def selectCapability (priority offered : List SecurityCapability) : Option SecurityCapability :=
  (priority.filter (· != .none)).find? offered.contains

theorem selectCapability_mutual (p o : List SecurityCapability) (c : SecurityCapability)
    (h : selectCapability p o = some c) : c ∈ p ∧ c ∈ o ∧ c ≠ .none := by
  unfold selectCapability at h
  have h1 := List.mem_of_find?_eq_some h
  have h2 := List.find?_some h
  simp only [List.mem_filter, bne_iff_ne] at h1
  exact ⟨h1.1, by simpa using h2, h1.2⟩

theorem selectCapability_isSome (p o : List SecurityCapability) (c : SecurityCapability)
    (hp : c ∈ p) (ho : c ∈ o) (hn : c ≠ .none) : (selectCapability p o).isSome = true := by
  unfold selectCapability
  rw [List.find?_isSome]
  exact ⟨c, by simp [hp, hn], by simpa using ho⟩

/-! ## The responding SEPP -/

/-- What the responding SEPP does besides answering. -/
inductive NegAction where
  /-- Stop sending over N32-f towards the peer. -/
  | stopN32f
  /-- Delete the current N32-f context. -/
  | deleteContext
  /-- Terminate the N32-f connections with the peer. -/
  | terminateN32f
  /-- Terminate the N32-c TLS connection used for the handshake. -/
  | terminateN32c
  /-- Store the mapping between the N32 connection and the PLMN pair. -/
  | storePlmnPair (localIds peerIds : List PlmnId)
  deriving DecidableEq, Repr

/-- Answer of the responding SEPP: a response, or an error status with its cause. -/
inductive NegOutcome where
  | ok (rsp : SecNegotiateRspData) (actions : List NegAction)
  | error (status : Nat) (cause : String)
  deriving DecidableEq, Repr

/-- The request is the tear down of the N32-f TLS connection. -/
@[req "REQ-29573-5.2.2-009" "REQ-29573-5.2.2-010" "REQ-29573-6.1.5.2.2-008" "REQ-29573-5.2.2-030"]
def isTearDown (r : SecNegotiateReqData) : Bool :=
  r.supportedSecCapabilityList == [.none]

/-- Tear down is allowed only when the responder supports NFTLST. -/
@[req "REQ-29573-5.2.2-003" "REQ-29573-6.1.7-005" "REQ-29573-5.2.2-031" "REQ-29573-6.1.5.2.3-003"]
def respondTearDown (cfg : SeppConfig) (req : SecNegotiateReqData) : NegOutcome :=
  if cfg.features.contains .nftlst then
    .ok { sender := cfg.fqdn, selectedSecCapability := .none, n32HandshakeId := req.n32HandshakeId }
      [.terminateN32f, .terminateN32c]
  else .error 403 "NEGOTIATION_NOT_ALLOWED"

/-- Endpoint attributes of the response, sent only to an initiator that supports SNDN32F. -/
@[req "REQ-29573-5.2.2-036" "REQ-29573-5.2.2-037" "REQ-29573-5.2.2-016" "REQ-29573-5.2.2-017"]
def responseEndpoint (cfg : SeppConfig) (req : SecNegotiateReqData) :
    Option Fqdn × Option Nat :=
  if req.supportedFeatures.contains .sndn32f && cfg.features.contains .sndn32f then
    (cfg.n32fFqdn, cfg.n32fPort)
  else (none, none)

/-- The existing context is dropped before the new request is processed. -/
@[req "REQ-29573-5.2.2-039" "REQ-29573-5.2.2-040" "REQ-29573-5.2.2-041" "REQ-29573-5.2.2-042"]
def dropExisting (hasContext : Bool) : List NegAction :=
  if hasContext then [.stopN32f, .deleteContext, .terminateN32f] else []

/-- The handshake connection ends when the selected capability is not PRINS. -/
@[req "REQ-29573-5.2.2-021"]
def endHandshakeConnection (selected : SecurityCapability) : List NegAction :=
  if selected != .prins then [.terminateN32c] else []

/-- The handshake identifier is returned when received and supported, possibly with a new
value. -/
@[req "REQ-29573-6.1.5.2.3-004" "REQ-29573-6.1.5.2.3-005" "REQ-29573-6.1.5.2.3-006" "REQ-29573-5.2.2-018"]
def responseHandshakeId (cfg : SeppConfig) (req : SecNegotiateReqData) : Option String :=
  if req.n32HandshakeId.isSome then cfg.handshakeId.map encodeId64 else none

theorem responseHandshakeId_valid (cfg : SeppConfig) (req : SecNegotiateReqData) (s : String)
    (h : responseHandshakeId cfg req = some s) : isId64 s = true := by
  unfold responseHandshakeId at h
  split at h
  · obtain ⟨v, _, rfl⟩ := Option.map_eq_some_iff.mp h
    simp [isId64, decodeId64_encodeId64]
  · simp at h

/-- The `3gpp-Sbi-Target-apiRoot` flag answers when TLS is selected and the initiator
indicated support. -/
@[req "REQ-29573-5.2.2-013" "REQ-29573-6.1.5.2.3-010" "REQ-29573-6.1.5.2.3-011"]
def responseTargetApiRoot (cfg : SeppConfig) (req : SecNegotiateReqData)
    (selected : SecurityCapability) : Option Bool :=
  if selected == .tls && targetApiRootSupport req.threeGppSbiTargetApiRootSupported then
    some cfg.threeGppSbiTargetApiRootSupported
  else none

/-- Purposes rejected by policy are reported with a cause. -/
@[req "REQ-29573-5.2.2-015"]
def rejectedPurposes (cfg : SeppConfig) (req : SecNegotiateReqData) : List IntendedN32Purpose :=
  ((requestedPurposes req).filter (fun p => !purposeAccepted cfg p)).map
    (fun p => { p with cause := some "NO_CONTRACT" })

/-- The successful response of the responding SEPP. -/
@[req "REQ-29573-5.2.2-011" "REQ-29573-5.2.2-014" "REQ-29573-5.2.2-020" "REQ-29573-6.1.5.2.3-001"]
def responseFor (cfg : SeppConfig) (req : SecNegotiateReqData) (selected : SecurityCapability) :
    SecNegotiateRspData :=
  { sender := cfg.fqdn
    selectedSecCapability := selected
    n32HandshakeId := responseHandshakeId cfg req
    threeGppSbiTargetApiRootSupported := responseTargetApiRoot cfg req selected
    plmnIdList := selectPlmn cfg req.targetPlmnId
    snpnIdList := selectSnpn cfg req.targetSnpnId
    allowedUsagePurpose :=
      ((requestedPurposes req).filter (purposeAccepted cfg)).map IntendedN32Purpose.allowed
    rejectedUsagePurpose := rejectedPurposes cfg req
    supportedFeatures := negotiateFeatures req.supportedFeatures cfg.features
    senderN32fFqdn := (responseEndpoint cfg req).1
    senderN32fPort := (responseEndpoint cfg req).2
    n32KeepaliveTimer := cfg.keepaliveTimer }

/-- Clause 5.2.2: the whole handling of an incoming capability negotiation request. -/
@[req "REQ-29573-5.2.2-002" "REQ-29573-6.1.4.2.2-005" "REQ-29573-5.2.2-043" "REQ-29573-5.2.2-008"]
def respondNegotiation (cfg : SeppConfig) (tlsEstablished hasContext : Bool)
    (req : SecNegotiateReqData) : NegOutcome :=
  if !tlsEstablished || !req.wellFormed then .error 400 "MANDATORY_IE_INCORRECT"
  else if isTearDown req then respondTearDown cfg req
  else
    match selectCapability cfg.priority req.supportedSecCapabilityList with
    | none => .error 403 "NEGOTIATION_NOT_ALLOWED"
    | some c =>
      if (requestedPurposes req).any (purposeAccepted cfg) then
        .ok (responseFor cfg req c)
          (dropExisting hasContext ++ endHandshakeConnection c ++
            [.storePlmnPair (selectPlmn cfg req.targetPlmnId) req.plmnIdList])
      else .error 403 "REQUESTED_PURPOSE_NOT_ALLOWED"

/-- A successful non tear down answer selects a capability offered and configured. -/
theorem respondNegotiation_selected (cfg : SeppConfig) (t h : Bool) (req : SecNegotiateReqData)
    (rsp : SecNegotiateRspData) (acts : List NegAction)
    (hr : respondNegotiation cfg t h req = .ok rsp acts) (hd : isTearDown req = false) :
    rsp.selectedSecCapability ∈ req.supportedSecCapabilityList ∧
      rsp.selectedSecCapability ∈ cfg.priority := by
  unfold respondNegotiation at hr
  split at hr
  · simp at hr
  · simp only [hd, Bool.false_eq_true, ite_false] at hr
    split at hr
    · simp at hr
    · rename_i c hc
      split at hr
      · injection hr with h1 _
        obtain ⟨m1, m2, _⟩ := selectCapability_mutual _ _ _ hc
        subst h1
        exact ⟨m2, m1⟩
      · simp at hr

/-- Without TLS between the two SEPPs no negotiation succeeds. -/
theorem respondNegotiation_requires_tls (cfg : SeppConfig) (h : Bool)
    (req : SecNegotiateReqData) :
    respondNegotiation cfg false h req = .error 400 "MANDATORY_IE_INCORRECT" := by
  simp [respondNegotiation]

/-- Allowed purposes are requested ones that the policy accepts. -/
theorem responseFor_allowed (cfg : SeppConfig) (req : SecNegotiateReqData)
    (c : SecurityCapability) (p : IntendedN32Purpose)
    (h : p ∈ (responseFor cfg req c).allowedUsagePurpose) :
    ∃ q ∈ requestedPurposes req, purposeAccepted cfg q = true ∧ p = q.allowed := by
  simp only [responseFor, List.mem_map, List.mem_filter] at h
  obtain ⟨q, ⟨hq, ha⟩, rfl⟩ := h
  exact ⟨q, hq, ha, rfl⟩

/-- An initiator without SNDN32F never receives an N32-f endpoint. -/
theorem no_endpoint_without_feature (cfg : SeppConfig) (req : SecNegotiateReqData)
    (c : SecurityCapability) (h : req.supportedFeatures.contains .sndn32f = false) :
    (responseFor cfg req c).senderN32fFqdn = none ∧
      (responseFor cfg req c).senderN32fPort = none := by
  have h' : Feature.sndn32f ∉ req.supportedFeatures := by simpa using h
  simp [responseFor, responseEndpoint, h']

/-! ## Choice of the N32-f endpoint -/

/-- The default HTTPS port. -/
def defaultHttpsPort : Nat := 443

/-- The initiator takes the responder's N32-f endpoint when both support SNDN32F; else its
N32-c FQDN and local configuration. -/
@[req "REQ-29573-5.2.2-033" "REQ-29573-5.2.2-034" "REQ-29573-5.2.2-035" "REQ-29573-6.1.7-010"]
def initiatorEndpoint (mine : List Feature) (rsp : SecNegotiateRspData) (configured : Option Nat) :
    Fqdn × Nat :=
  if mine.contains .sndn32f && rsp.supportedFeatures.contains .sndn32f then
    (rsp.senderN32fFqdn.getD rsp.sender,
      rsp.senderN32fPort.getD (configured.getD defaultHttpsPort))
  else (rsp.sender, configured.getD defaultHttpsPort)

/-- The responder takes the initiator's endpoint, using the port listed for the selected
capability. -/
@[req "REQ-29573-5.2.2-038" "REQ-29573-6.1.5.2.2-014" "REQ-29573-6.1.5.2.2-015" "REQ-29573-6.1.7-009"]
def responderEndpoint (mine : List Feature) (req : SecNegotiateReqData)
    (selected : SecurityCapability) (configured : Option Nat) : Fqdn × Nat :=
  if mine.contains .sndn32f && req.supportedFeatures.contains .sndn32f then
    (req.senderN32fFqdn.getD req.sender,
      (portFor req.supportedSecCapabilityList req.senderN32fPortList selected).getD
        (configured.getD defaultHttpsPort))
  else (req.sender, configured.getD defaultHttpsPort)

/-- A SEPP may announce an N32-f endpoint only if it supports SNDN32F. -/
@[req "REQ-29573-6.1.7-008" "REQ-29573-6.1.5.2.3-016" "REQ-29573-6.1.5.2.3-017"]
def mayAnnounceEndpoint (mine : List Feature) : Bool := mine.contains .sndn32f

theorem no_feature_uses_n32c_fqdn (mine : List Feature) (rsp : SecNegotiateRspData)
    (c : Option Nat) (h : mine.contains .sndn32f = false) :
    initiatorEndpoint mine rsp c = (rsp.sender, c.getD defaultHttpsPort) := by
  simp only [initiatorEndpoint, h, Bool.false_and, Bool.false_eq_true, ite_false]

/-! ## Keepalive timer -/

/-- The inactivity timer offered for the N32-f connection, in seconds. -/
@[req "REQ-29573-6.1.5.2.2-018" "REQ-29573-6.1.5.2.3-018" "REQ-29573-5.2.2-020"]
def keepaliveOk (t : Option Nat) : Bool := t.all (0 < ·)

/-! ## Collision of two negotiations -/

/-- Both SEPPs started a negotiation: the one whose FQDN comes first lexicographically keeps
its own procedure and rejects the incoming request. The same rule resolves the collision of
two parameter exchanges. -/
@[req "REQ-29573-5.2.2-044" "REQ-29573-5.2.2-045" "REQ-29573-5.2.3.2-009" "REQ-29573-5.2.3.2-010"]
def rejectsIncoming (mine peer : Fqdn) : Bool := decide (mine < peer)

/-- With two different FQDNs exactly one of the two SEPPs rejects, so exactly one of the two
procedures goes on. -/
theorem collision_one_winner (a b : Fqdn) (h : a ≠ b) :
    rejectsIncoming a b = !rejectsIncoming b a := by
  unfold rejectsIncoming
  rcases lt_trichotomy a b with hl | hl | hl
  · simp [hl, lt_asymm hl]
  · exact absurd hl h
  · simp [hl, lt_asymm hl]

/-- Error answer of the SEPP that keeps its own procedure. -/
@[req "REQ-29573-6.1.4.2.2-004" "REQ-29573-6.1.4.2.2-006"]
def onIncomingDuringOwn (mine peer : Fqdn) : Option (Nat × String) :=
  if rejectsIncoming mine peer then some (409, "N32C_EXCHANGE_CAPABILITY_ONGOING") else none

/-- A SEPP may accept negotiations from a PLMN without ever initiating one towards it. -/
@[req "REQ-29573-5.2.2-046"]
def initiatesTowards (acceptOnly : List PlmnId) (p : PlmnId) : Bool := !acceptOnly.contains p

/-! ## The initiating SEPP and the N32 connections -/

/-- The request of the initiating SEPP. -/
@[req "REQ-29573-5.2.2-001" "REQ-29573-5.2.2-005" "REQ-29573-5.2.1-001"]
def initiate (cfg : SeppConfig) (target : PlmnId) (offered : List SecurityCapability)
    (purposes : List IntendedN32Purpose) : SecNegotiateReqData :=
  { sender := cfg.fqdn
    n32HandshakeId := cfg.handshakeId.map encodeId64
    supportedSecCapabilityList := offered
    threeGppSbiTargetApiRootSupported :=
      if offered.contains .tls then some cfg.threeGppSbiTargetApiRootSupported else none
    plmnIdList := cfg.plmns.headD []
    targetPlmnId := some target
    intendedUsagePurpose := purposes
    supportedFeatures := cfg.features
    senderN32fFqdn := if cfg.features.contains .sndn32f then cfg.n32fFqdn else none
    n32KeepaliveTimer := cfg.keepaliveTimer }

theorem initiate_handshakeIdOk (cfg : SeppConfig) (t : PlmnId) (o : List SecurityCapability)
    (p : List IntendedN32Purpose) :
    SecNegotiateReqData.handshakeIdOk cfg.handshakeId.isSome (initiate cfg t o p) = true := by
  cases h : cfg.handshakeId <;>
    simp [SecNegotiateReqData.handshakeIdOk, initiate, h, isId64, decodeId64_encodeId64]

/-- The handshake identifier received from the peer is put in the N32-f messages and N32-c
requests sent towards it. -/
@[req "REQ-29573-5.2.2-006" "REQ-29573-5.2.2-019"]
def handshakeIdToSend (receivedFromPeer : Option String) : Option (String × String) :=
  receivedFromPeer.map fun i => ("3gpp-Sbi-N32-Handshake-Id", i)

/-- N32 connections of a SEPP, one per pair of local and remote PLMN. -/
structure ConnectionTable where
  entries : List ((PlmnId × PlmnId) × Nat) := []
  next : Nat := 0
  deriving DecidableEq, Repr

/-- Connection of a PLMN pair, creating one when there is none. -/
@[req "REQ-29573-5.2.2-007" "REQ-29573-5.2.2-025" "REQ-29573-5.2.2-008" "REQ-29573-5.2.2-026"]
def ConnectionTable.connect (t : ConnectionTable) (pair : PlmnId × PlmnId) :
    ConnectionTable × Nat :=
  match t.entries.find? (·.1 == pair) with
  | some e => (t, e.2)
  | none => (⟨(pair, t.next) :: t.entries, t.next + 1⟩, t.next)

/-- Every stored connection number is below the next free one, and no number serves two pairs. -/
def ConnectionTable.Inv (t : ConnectionTable) : Prop :=
  (∀ e ∈ t.entries, e.2 < t.next) ∧
    ∀ a ∈ t.entries, ∀ b ∈ t.entries, a.2 = b.2 → a.1 = b.1

theorem ConnectionTable.inv_empty : ({} : ConnectionTable).Inv := by
  simp [ConnectionTable.Inv]

theorem ConnectionTable.inv_connect (t : ConnectionTable) (pair : PlmnId × PlmnId) (h : t.Inv) :
    (t.connect pair).1.Inv := by
  unfold ConnectionTable.connect
  split
  · exact h
  · obtain ⟨h1, h2⟩ := h
    refine ⟨?_, ?_⟩
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (h1 e he)
    · intro a ha b hb hab
      rcases List.mem_cons.mp ha with rfl | ha <;> rcases List.mem_cons.mp hb with rfl | hb
      · rfl
      · have := h1 b hb
        simp at hab
        omega
      · have := h1 a ha
        simp at hab
        omega
      · exact h2 a ha b hb hab

/-- The connection of a pair is stored after `connect`. -/
theorem ConnectionTable.connect_mem (t : ConnectionTable) (pair : PlmnId × PlmnId) :
    (pair, (t.connect pair).2) ∈ (t.connect pair).1.entries := by
  unfold ConnectionTable.connect
  split
  · rename_i e he
    have h1 := List.mem_of_find?_eq_some he
    have h2 := List.find?_some he
    have h3 : e.1 = pair := by simpa using h2
    simp only [← h3]
    exact h1
  · simp

/-- Different PLMN pairs never share a connection. -/
theorem separate_connections (t : ConnectionTable) (h : t.Inv) (p q : PlmnId × PlmnId)
    (hpq : p ≠ q) : (t.connect p).2 ≠ (((t.connect p).1).connect q).2 := by
  intro hc
  have hi := t.inv_connect p h
  have hi2 := (t.connect p).1.inv_connect q hi
  have hm2 := (t.connect p).1.connect_mem q
  have hm1 : (p, (t.connect p).2) ∈ (((t.connect p).1).connect q).1.entries := by
    have := t.connect_mem p
    unfold ConnectionTable.connect at this ⊢
    split <;> split <;> simp_all
  exact hpq (hi2.2 _ hm1 _ hm2 hc)

/-- With PRINS each SEPP may keep an HTTP/2 connection in which it is the client, for error
reports and context termination. -/
@[req "REQ-29573-5.2.2-022" "REQ-29573-5.2.2-023" "REQ-29573-5.2.2-024" "REQ-29573-5.2.2-032"]
def reverseConnectionAllowed (selected : SecurityCapability) : Bool := selected == .prins

end FiveGLean.TS29573
