/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.RmCm

/-!
# TS 23.502 clause 4.2.3.2: UE triggered Service Request

A computable model of the UE triggered Service Request procedure. The UE decides whether
it may initiate the procedure and builds the Service Request message (`ueMayInitiate`,
`ueSelect`, `ueBuildMsg`). The AMF accepts or rejects it (`amfDecide`), determines the PDU
sessions whose user plane is activated (`activateSet`) and the resulting CM states
(`serviceRequest`). Further helpers model the N2 Request content, the Nsmf requests, the
packaging of N2 SM information and the SMF reaction to the NG-RAN response.

CM states reuse `FiveGLean.TS23501.CmState` with `ueCmStep` and `amfCmStep`.
Properties proved: the UE is CM-CONNECTED after acceptance, the activated PDU sessions are
requested (or allowed, or redundant) and not refused, a rejection keeps an idle UE idle.
Abstractions are listed in `WaiversUeServiceRequest.md`.
-/

namespace FiveGLean.TS23502

open FiveGLean.Spec FiveGLean.TS23501

/-- PDU Session identifier. -/
abbrev PduSessionId := Nat

/-- A PDU session as known to the UE and to the AMF. -/
structure PduSession where
  /-- The PDU Session ID. -/
  id : PduSessionId
  /-- The access the session is associated with. -/
  access : Access
  /-- Whether the session is an always-on PDU session. -/
  alwaysOn : Bool := false
  /-- Whether the network accepted the always-on indication. -/
  acceptedByNetwork : Bool := true
  /-- Whether the session corresponds to a LADN. -/
  ladn : Bool := false
  /-- Whether the UE is inside the LADN area of availability. -/
  insideLadnArea : Bool := true
  /-- Whether the S-NSSAI is valid per the S-NSSAI location availability information. -/
  snssaiValid : Bool := true
  /-- Whether uplink data is pending for the session. -/
  pendingData : Bool := false
  /-- Whether the session has redundant I-UPFs or redundant N3/N9 tunnels (URLLC). -/
  redundant : Bool := false
  deriving DecidableEq, Repr

/-- What triggers the Service Request. -/
inductive Trigger where
  | signalling
  | userData
  | pagingResponse
  /-- Paging or NAS Notification indicating non-3GPP access. -/
  | pagingNon3gpp
  | psDataOffReport
  deriving DecidableEq, Repr

/-- RRC establishment cause (reduced). -/
inductive EstCause where
  | moSignalling
  | moData
  | moExceptionData
  | mtAccess
  deriving DecidableEq, Repr

/-- UE side context for the Service Request. -/
structure UeCtx where
  /-- CM state of the UE. -/
  cm : CmState
  /-- Whether a Service Gap timer is running. -/
  serviceGapRunning : Bool := false
  /-- Whether the UE is a Multi-USIM UE. -/
  multiUsim : Bool := false
  /-- Whether regulatory prioritized services (e.g. emergency) are ongoing. -/
  regulatoryOngoing : Bool := false
  /-- Whether an emergency call back window is still open. -/
  emergencyCallbackWindow : Bool := false
  /-- Whether the UE is in a Non-Allowed Area. -/
  inNonAllowedArea : Bool := false
  /-- The PDU sessions of the UE. -/
  sessions : List PduSession := []
  deriving DecidableEq, Repr

/-- Whether the session is eligible for a Service Request: not a LADN session outside
the LADN area, and valid S-NSSAI. -/
@[req "REQ-23502-4.2.3.2-024" "REQ-23502-4.2.3.2-025"]
def PduSession.eligible (s : PduSession) : Bool :=
  (!s.ladn || s.insideLadnArea) && s.snssaiValid

/-- The UE may initiate the procedure: not from CM-IDLE while the Service Gap timer runs,
and a Release Request indication only for a Multi-USIM UE without regulatory prioritized
services or emergency call back. -/
@[req "REQ-23502-4.2.3.2-001" "REQ-23502-4.2.3.2-004" "REQ-23502-4.2.3.2-005"]
def ueMayInitiate (ue : UeCtx) (release : Bool) : Bool :=
  !(ue.cm == .idle && ue.serviceGapRunning) &&
  (!release || (ue.multiUsim && !ue.regulatoryOngoing && !ue.emergencyCallbackWindow))

/-- The UE answers paging with a Reject Paging Indication only when it is able to and
wants to. -/
@[req "REQ-23502-4.2.3.2-007"]
def ueRejectPagingIndication (able wants : Bool) : Bool := able && wants

/-- The Multi-USIM content of a Service Request. -/
structure MultiUsimServiceRequest where
  rejectPagingIndication : Bool
  releaseRequestIndication : Bool
  pagingRestriction : Option Nat
  deriving DecidableEq, Repr

/-- A Multi-USIM UE in CM-IDLE state that decides not to accept the paging, and is able to send
the message, may send a Service Request with a Reject Paging Indication and optionally Paging
Restriction Information. `none` means that no such message is sent. -/
@[req "REQ-23502-4.2.3.2-016"]
def multiUsimRejectPaging (ue : UeCtx) (able declines sends : Bool) (restr : Option Nat) :
    Option MultiUsimServiceRequest :=
  if ue.multiUsim && ue.cm == .idle && declines && ueRejectPagingIndication able declines && sends
  then some ⟨true, false, restr⟩ else none

/-- The Release Request of a Multi-USIM UE over 3GPP access. In CM-CONNECTED, a UE that intends
to leave that state may include the indication, optionally with Paging Restriction
Information. -/
@[req "REQ-23502-4.2.3.2-014"]
def ueReleaseRequest (ue : UeCtx) (acc : Access) (intendsToLeave includes : Bool)
    (restr : Option Nat) : Option MultiUsimServiceRequest :=
  if ue.multiUsim && acc == .threeGpp && ue.cm == .connected && intendsToLeave && includes
  then some ⟨false, true, restr⟩ else none

/-- In CM-IDLE, a Multi-USIM UE that intends to delete the Paging Restriction Information may
include the Release Request indication, without that information, over 3GPP access. -/
@[req "REQ-23502-4.2.3.2-015"]
def ueDeleteRestrictionRequest (ue : UeCtx) (acc : Access) (intendsToDelete includes : Bool) :
    Option MultiUsimServiceRequest :=
  if ue.multiUsim && acc == .threeGpp && ue.cm == .idle && intendsToDelete && includes
  then some ⟨false, true, none⟩ else none

/-- Whether the Service Request carries the exemption from restriction indication
(e.g. PS Data Off status change report while in a Non-Allowed Area). -/
@[req "REQ-23502-4.2.3.2-022"]
def ueExemptFlag (ue : UeCtx) (t : Trigger) : Bool :=
  t == .psDataOffReport && ue.inNonAllowedArea

/-- The PDU sessions the UE lists in the List Of PDU Sessions To Be Activated. -/
@[req "REQ-23502-4.2.3.2-018" "REQ-23502-4.2.3.2-019" "REQ-23502-4.2.3.2-023"]
def ueSelect (ue : UeCtx) (t : Trigger) (acc : Access) : List PduSession :=
  if t = .psDataOffReport ∧ ue.inNonAllowedArea = true then []
  else ue.sessions.filter fun s =>
    s.access == acc && s.eligible && (s.pendingData || (s.alwaysOn && s.acceptedByNetwork))

/-- The non-3GPP sessions the UE allows to be re-activated over 3GPP access. -/
@[req "REQ-23502-4.2.3.2-020"]
def ueAllowedList (ue : UeCtx) (t : Trigger) : List PduSession :=
  if t = .pagingNon3gpp then
    ue.sessions.filter fun s => s.access == .nonThreeGpp && s.eligible
  else []

/-- Access network parameters of the Service Request. -/
@[req "REQ-23502-4.2.3.2-017"]
structure AnParams where
  /-- 5G-S-TMSI. -/
  tmsi : Nat
  /-- Selected PLMN ID. -/
  plmn : Nat
  /-- Optional NID. -/
  nid : Option Nat := none
  /-- Establishment cause. -/
  cause : EstCause
  /-- Optional NSSAI information. -/
  nssai : List Nat := []
  /-- Tracking area identities reported by the NG-RAN. -/
  tais : List Nat := []
  deriving DecidableEq, Repr

/-- The Service Request message. -/
structure SrMsg where
  /-- Access the Service Request is related to. -/
  access : Access := .threeGpp
  /-- Trigger. -/
  trigger : Trigger
  /-- AN parameters. -/
  an : AnParams
  /-- List Of PDU Sessions To Be Activated. -/
  toActivate : List PduSessionId := []
  /-- List Of Allowed PDU Sessions. -/
  allowed : List PduSessionId := []
  /-- Release Request indication. -/
  releaseRequest : Bool := false
  /-- Reject Paging Indication. -/
  rejectPaging : Bool := false
  /-- Paging Restriction Information. -/
  pagingRestriction : Option Nat := none
  /-- Exempted from restriction (e.g. Non-Allowed Area). -/
  exempt : Bool := false
  /-- Whether the message is integrity protected (and verifies). -/
  integrityProtected : Bool := true
  /-- Whether the NAS message container is present. -/
  nasContainer : Bool := false
  /-- PDU session status reported by the UE, if any. -/
  sessionStatus : Option (List PduSessionId) := none
  /-- The request is for regulatory prioritized services, such as an emergency service. -/
  regulatory : Bool := false
  deriving DecidableEq, Repr

/-- The NAS message container is required for an initial NAS message with non-cleartext IEs. -/
@[req "REQ-23502-4.2.3.2-013"]
def nasContainerRequired (initialNas needsNonCleartext : Bool) : Bool :=
  initialNas && needsNonCleartext

/-- The UE builds the Service Request message. -/
@[req "REQ-23502-4.2.3.2-013" "REQ-23502-4.2.3.2-018"
  "REQ-23502-4.2.3.2-020" "REQ-23502-4.2.3.2-022"]
def ueBuildMsg (ue : UeCtx) (t : Trigger) (acc : Access) (an : AnParams)
    (initialNas needsNonCleartext : Bool) : SrMsg :=
  { access := acc, trigger := t, an := an
    toActivate := (ueSelect ue t acc).map (·.id)
    allowed := (ueAllowedList ue t).map (·.id)
    exempt := ueExemptFlag ue t
    nasContainer := nasContainerRequired initialNas needsNonCleartext }

/-- Cause of a Service Reject. -/
inductive RejectCause where
  | integrityFailure
  | registrationRequired
  | plmnNotAllowedHere
  | steering
  | serviceGap
  | nonAllowedArea
  deriving DecidableEq, Repr

/-- AMF side context. -/
structure AmfCtx where
  /-- AMF CM state of the UE. -/
  cm : CmState
  /-- AMF RM state of the UE. -/
  rm : RmState := .registered
  /-- Whether the AMF performs authentication (it may). -/
  authenticate : Bool := false
  /-- Whether the AMF wants to steer the UE away from 5GC. -/
  steer : Bool := false
  /-- EPC is available to the UE. -/
  epcAvailable : Bool := false
  /-- Preferred and Supported Network Behaviour allows EPC. -/
  behaviourAllowsEpc : Bool := false
  /-- Whether the UE accesses over NR satellite access. -/
  nrSatellite : Bool := false
  /-- Whether the AMF decides to verify the UE location. -/
  verifyLocation : Bool := false
  /-- Whether the PLMN is allowed to operate at the UE location. -/
  plmnAllowedHere : Bool := true
  /-- Remaining value of the Service Gap timer at the AMF. -/
  serviceGapRemaining : Nat := 0
  /-- Whether the UE is in a Non-Allowed Area. -/
  nonAllowedArea : Bool := false
  /-- Stored Paging Restriction Information. -/
  pagingRestriction : Option Nat := none
  /-- Operator policy: accept the Paging Restriction Information. -/
  acceptRestriction : Bool := true
  /-- TAIs forbidden by subscription or operator policy. -/
  forbiddenTais : List Nat := []
  /-- PDU sessions known to the AMF. -/
  sessions : List PduSession := []
  /-- Sessions for which the SMF refuses user plane activation. -/
  refused : List PduSessionId := []
  /-- Whether the RAT is NB-IoT. -/
  nbIot : Bool := false
  /-- Maximum number of user plane resources (0, 1 or 2). -/
  maxUp : Nat := 2
  /-- Number of PDU sessions, other than the requested ones, whose user plane is already
  active. -/
  activeUp : Nat := 0
  /-- The AMF paged or notified the UE and waits for the answer. -/
  awaitingMtResponse : Bool := false
  deriving DecidableEq, Repr

/-- The AMF may steer the UE from 5GC, taking into account the Preferred and Supported
Network Behaviour and the availability of EPC. -/
def steeringPermitted (a : AmfCtx) : Bool := a.steer && a.epcAvailable && a.behaviourAllowsEpc

/-- A request that the Service Gap timer does not stop: the answer to a paging or
notification of the network, regulatory prioritized services or exception reporting. -/
def gapExempt (a : AmfCtx) (m : SrMsg) : Bool :=
  a.awaitingMtResponse || m.regulatory || m.an.cause == .moExceptionData

/-- A request that a Non-Allowed Area does not stop: one marked as exempt, the answer to a
paging or notification of the network, or regulatory prioritized services. -/
def areaExempt (a : AmfCtx) (m : SrMsg) : Bool :=
  m.exempt || a.awaitingMtResponse || m.regulatory

/-- AMF decision on the Service Request: `none` accepts, `some c` rejects with cause `c`.
An unprotected message is rejected; the Service Gap, the Non-Allowed Area (TS 23.501
clause 5.3.4.1.1) and the satellite PLMN check may reject. -/
@[req "REQ-23502-4.2.3.2-008" "REQ-23502-4.2.3.2-028"
  "REQ-23502-4.2.3.2-033"]
def amfDecide (a : AmfCtx) (m : SrMsg) : Option RejectCause :=
  if m.integrityProtected = false then some .integrityFailure
  else if a.rm = .deregistered then some .registrationRequired
  else if a.nrSatellite = true ∧ a.verifyLocation = true ∧ a.plmnAllowedHere = false then
    some .plmnNotAllowedHere
  else if steeringPermitted a = true then some .steering
  else if a.cm = .idle ∧ 0 < a.serviceGapRemaining ∧ gapExempt a m = false then some .serviceGap
  else if a.nonAllowedArea = true ∧ areaExempt a m = false then some .nonAllowedArea
  else none

/-- UE reaction to a Service Reject. -/
inductive UeReaction where
  | selectPlmn
  | register
  | none
  deriving DecidableEq, Repr

/-- UE reaction to the reject cause: PLMN selection when the PLMN is not allowed here,
registration when the cause requests it. -/
@[req "REQ-23502-4.2.3.2-029"]
def ueOnReject : RejectCause → UeReaction
  | .plmnNotAllowedHere => .selectPlmn
  | .registrationRequired => .register
  | _ => .none

/-- The content of a Service Reject message. -/
structure ServiceRejectMsg where
  /-- The rejection cause. -/
  cause : RejectCause
  /-- Whether the message asks the UE to perform a Registration. -/
  registrationRequested : Bool
  deriving DecidableEq, Repr

/-- The Service Reject of the AMF. It may ask the UE to perform a Registration, with the cause
code that says so or with a separate indication (`askRegistration`, the AMF's choice). -/
@[req "REQ-23502-4.2.3.2-010"]
def amfBuildServiceReject (cause : RejectCause) (askRegistration : Bool) : ServiceRejectMsg :=
  { cause := cause
    registrationRequested := askRegistration || decide (cause = .registrationRequired) }

/-- Sessions whose user plane is activated: those listed as to-be-activated or allowed
(or redundant ones when the UE was idle over 3GPP access), not refused by the SMF,
and, for NB-IoT, limited so that the active user planes do not exceed the maximum. -/
@[req "REQ-23502-4.2.3.2-012" "REQ-23502-4.2.3.2-039"]
def activateSet (a : AmfCtx) (m : SrMsg) (ueIdle : Bool) : List PduSession :=
  let cand := a.sessions.filter fun s =>
    (decide (s.id ∈ m.toActivate) || decide (s.id ∈ m.allowed) ||
      (ueIdle && m.access == .threeGpp && s.redundant && s.access == .threeGpp)) &&
    !decide (s.id ∈ a.refused)
  -- in a Non-Allowed Area only regulatory prioritized services get user plane resources
  if a.nonAllowedArea && !m.regulatory then []
  else if a.nbIot then cand.take (a.maxUp - a.activeUp) else cand

/-- For a UE in NB-N1 mode over 3GPP access whose resulting number of sessions with user
plane resources does not exceed its maximum, the non-3GPP sessions for which the AMF
notifies the SMF that re-activation can be performed. -/
@[req "REQ-23502-4.2.3.2-021"]
def notifySmfReactivate (a : AmfCtx) (m : SrMsg) (nbN1 : Bool) (activated : List PduSession) :
    List PduSessionId :=
  if m.access == .threeGpp && nbN1 && decide (a.activeUp + activated.length ≤ a.maxUp) then
    (activated.filter fun s => s.access == .nonThreeGpp).map (·.id)
  else []

/-- Over NB-IoT, the AMF may inform all (H-)SMFs whether the RRC establishment cause is
"MO exception data". -/
@[req "REQ-23502-4.2.3.2-040"]
def informMoException (nbIot informs : Bool) (c : EstCause) (smfs : List Nat) :
    List (Nat × Bool) :=
  if nbIot && informs then smfs.map fun s => (s, c == .moExceptionData) else []

/-- For a Service Request due to user data, the sessions whose user plane activation was
not successful, for which the network may take further actions. -/
def failedActivations (m : SrMsg) (activated : List PduSession) : List PduSessionId :=
  if m.trigger = .userData then
    m.toActivate.filter fun i => !activated.any (·.id == i)
  else []

/-- Sessions the AMF may release because the UE marked them not available. The status of
a Service Request only speaks for the sessions of the access it is sent over. -/
def sessionsToRelease (a : AmfCtx) (m : SrMsg) : List PduSessionId :=
  match m.sessionStatus with
  | none => []
  | some st =>
    ((a.sessions.filter fun s => s.access == m.access).map (·.id)).filter
      fun i => !decide (i ∈ st)

/-- Update of the stored Paging Restriction Information. -/
@[req "REQ-23502-4.2.3.2-035" "REQ-23502-4.2.3.2-036"]
def updateRestriction (a : AmfCtx) (m : SrMsg) : Option Nat :=
  if m.access = .nonThreeGpp then a.pagingRestriction
  else if m.releaseRequest = false ∧ m.rejectPaging = false then none
  else if a.acceptRestriction then m.pagingRestriction
  else none

/-- Forbidden TAIs reported in the Service Accept: some but not all received TAIs are forbidden. -/
@[req "REQ-23502-4.2.3.2-059"]
def forbiddenToReport (a : AmfCtx) (m : SrMsg) : List Nat :=
  let f := m.an.tais.filter fun t => decide (t ∈ a.forbiddenTais)
  if 0 < f.length ∧ f.length < m.an.tais.length then f else []

/-- Result of the procedure. -/
structure SrResult where
  /-- UE CM state afterwards. -/
  ueCm : CmState
  /-- AMF CM state afterwards. -/
  amfCm : CmState
  /-- Reject cause, if rejected. -/
  reject : Option RejectCause
  /-- Mobility Management back-off timer provided. -/
  backoff : Option Nat
  /-- Sessions whose user plane is activated. -/
  activated : List PduSession
  /-- Stored Paging Restriction Information afterwards. -/
  pagingRestriction : Option Nat
  /-- Forbidden TAIs in the Service Accept. -/
  forbidden : List Nat
  deriving DecidableEq, Repr

/-- CM state of the UE after an accepted Service Request: CM-CONNECTED. -/
def acceptCmUe (s : CmState) : CmState :=
  ueCmStep (ueCmStep s .resumeRrc) .anSignallingEstablished

/-- AMF CM state after an accepted Service Request. -/
def acceptCmAmf (s : CmState) : CmState :=
  amfCmStep (amfCmStep s .resumeRrc) .n2Established

/-- The UE triggered Service Request as a step function. A rejection leaves CM states
unchanged and carries the back-off when the Service Gap applies; an acceptance with a
Release Request or Reject Paging Indication releases N1 and activates nothing; any other
acceptance leaves both sides CM-CONNECTED and activates the sessions of `activateSet`. -/
@[req "REQ-23502-4.2.3.2-006"]
def serviceRequest (ue : UeCtx) (a : AmfCtx) (m : SrMsg) : SrResult :=
  match amfDecide a m with
  | some c =>
    { ueCm := ue.cm, amfCm := a.cm, reject := some c
      backoff := if c = .serviceGap then some a.serviceGapRemaining else none
      activated := [], pagingRestriction := a.pagingRestriction, forbidden := [] }
  | none =>
    if m.releaseRequest || m.rejectPaging then
      { ueCm := .idle, amfCm := .idle, reject := none, backoff := none
        activated := [], pagingRestriction := updateRestriction a m
        forbidden := forbiddenToReport a m }
    else
      { ueCm := acceptCmUe ue.cm, amfCm := acceptCmAmf a.cm, reject := none, backoff := none
        activated := activateSet a m (ue.cm == .idle)
        pagingRestriction := updateRestriction a m
        forbidden := forbiddenToReport a m }

/-- NAS signalling may flow over an established signalling connection. -/
@[req "REQ-23502-4.2.3.2-003"]
def canSendNas (s : CmState) : Bool := s != .idle

/-! ### Theorems -/

/-- Acceptance without Release Request or Reject Paging leaves the UE and the AMF CM-CONNECTED. -/
theorem accept_connected (ue : UeCtx) (a : AmfCtx) (m : SrMsg)
    (h : amfDecide a m = none) (h1 : m.releaseRequest = false) (h2 : m.rejectPaging = false) :
    (serviceRequest ue a m).ueCm = .connected ∧ (serviceRequest ue a m).amfCm = .connected := by
  simp only [serviceRequest, h, h1, h2]
  constructor
  · cases ue.cm <;> rfl
  · cases a.cm <;> rfl

/-- NAS messages can be sent after acceptance. -/
theorem accept_canSendNas (ue : UeCtx) (a : AmfCtx) (m : SrMsg)
    (h : amfDecide a m = none) (h1 : m.releaseRequest = false) (h2 : m.rejectPaging = false) :
    canSendNas (serviceRequest ue a m).ueCm = true := by
  rw [(accept_connected ue a m h h1 h2).1]; rfl

/-- A rejection keeps a CM-IDLE UE (and AMF) CM-IDLE and activates nothing. -/
theorem reject_keeps_idle (ue : UeCtx) (a : AmfCtx) (m : SrMsg) (c : RejectCause)
    (h : amfDecide a m = some c) (hu : ue.cm = .idle) (ha : a.cm = .idle) :
    (serviceRequest ue a m).ueCm = .idle ∧ (serviceRequest ue a m).amfCm = .idle ∧
    (serviceRequest ue a m).activated = [] := by
  simp [serviceRequest, h, hu, ha]

/-- A message that is not integrity protected is rejected. -/
@[req "REQ-23502-4.2.3.2-033"]
theorem unprotected_rejected (a : AmfCtx) (m : SrMsg) (h : m.integrityProtected = false) :
    amfDecide a m = some .integrityFailure := by
  simp [amfDecide, h]

/-- The exemption indication prevents rejection for the Non-Allowed Area. -/
theorem exempt_not_area_rejected (a : AmfCtx) (m : SrMsg) (h : m.exempt = true) :
    amfDecide a m ≠ some .nonAllowedArea := by
  intro hc
  simp only [amfDecide] at hc
  repeat' (split at hc)
  all_goals simp_all [areaExempt]

/-- An accepted Reject Paging Indication releases N1 and establishes no user plane. -/
@[req "REQ-23502-4.2.3.2-006"]
theorem rejectPaging_no_up (ue : UeCtx) (a : AmfCtx) (m : SrMsg)
    (h : amfDecide a m = none) (h1 : m.rejectPaging = true) :
    (serviceRequest ue a m).ueCm = .idle ∧ (serviceRequest ue a m).activated = [] := by
  simp [serviceRequest, h, h1]

/-- Activated sessions are known to the AMF, not refused by the SMF, and requested, allowed
or redundant. -/
theorem activateSet_sound (a : AmfCtx) (m : SrMsg) (idle : Bool) (s : PduSession)
    (h : s ∈ activateSet a m idle) :
    s ∈ a.sessions ∧ s.id ∉ a.refused ∧
    (s.id ∈ m.toActivate ∨ s.id ∈ m.allowed ∨ s.redundant = true) := by
  unfold activateSet at h
  have h' : s ∈ a.sessions.filter fun s =>
    (decide (s.id ∈ m.toActivate) || decide (s.id ∈ m.allowed) ||
      (idle && m.access == .threeGpp && s.redundant && s.access == .threeGpp)) &&
    !decide (s.id ∈ a.refused) := by
    split at h
    · cases h
    · split at h
      · exact List.mem_of_mem_take h
      · exact h
  simp only [List.mem_filter, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not] at h'
  obtain ⟨hs, ⟨hc, hr⟩⟩ := h'
  refine ⟨hs, hr, ?_⟩
  rcases hc with (hc | hc) | hc
  · exact Or.inl hc
  · exact Or.inr (Or.inl hc)
  · exact Or.inr (Or.inr (by simp_all))

/-- Without redundant sessions the activated sessions are requested or allowed. -/
theorem activateSet_subset_requested (a : AmfCtx) (m : SrMsg) (idle : Bool) (s : PduSession)
    (hr : ∀ x ∈ a.sessions, x.redundant = false) (h : s ∈ activateSet a m idle) :
    s.id ∈ m.toActivate ∨ s.id ∈ m.allowed := by
  obtain ⟨hs, _, h2⟩ := activateSet_sound a m idle s h
  rcases h2 with h2 | h2 | h2
  · exact Or.inl h2
  · exact Or.inr h2
  · have := hr s hs
    simp_all

/-- NB-IoT: the number of activated sessions never exceeds the maximum. -/
@[req "REQ-23502-4.2.3.2-039"]
theorem activateSet_nbIot_bound (a : AmfCtx) (m : SrMsg) (idle : Bool) (h : a.nbIot = true)
    (ha : a.activeUp ≤ a.maxUp) :
    a.activeUp + (activateSet a m idle).length ≤ a.maxUp := by
  have key : (activateSet a m idle).length ≤ a.maxUp - a.activeUp := by
    simp only [activateSet, h, ite_true]
    split
    · exact Nat.zero_le _
    · exact List.length_take_le _ _
  omega

/-- Every session the UE lists belongs to the access of the Service Request and is eligible. -/
@[req "REQ-23502-4.2.3.2-018" "REQ-23502-4.2.3.2-024" "REQ-23502-4.2.3.2-025"]
theorem ueSelect_sound (ue : UeCtx) (t : Trigger) (acc : Access) (s : PduSession)
    (h : s ∈ ueSelect ue t acc) : s.access = acc ∧ s.eligible = true := by
  unfold ueSelect at h
  split at h
  · simp at h
  · simp only [List.mem_filter, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.2.1.1, h.2.1.2⟩

/-- Accepted always-on sessions of the access are listed, also without pending data. -/
@[req "REQ-23502-4.2.3.2-019"]
theorem ueSelect_alwaysOn (ue : UeCtx) (t : Trigger) (acc : Access) (s : PduSession)
    (hs : s ∈ ue.sessions) (ha : s.access = acc) (he : s.eligible = true)
    (hao : s.alwaysOn = true) (hac : s.acceptedByNetwork = true)
    (hn : ¬ (t = .psDataOffReport ∧ ue.inNonAllowedArea = true)) :
    s ∈ ueSelect ue t acc := by
  unfold ueSelect
  simp only [hn, ↓reduceIte]
  simp [List.mem_filter, hs, ha, he, hao, hac]

/-- PS Data Off report in a Non-Allowed Area: no session is listed (always-on not re-activated). -/
@[req "REQ-23502-4.2.3.2-023"]
theorem ueSelect_psDataOff (ue : UeCtx) (acc : Access) (h : ue.inNonAllowedArea = true) :
    ueSelect ue .psDataOffReport acc = [] := by
  simp [ueSelect, h]

/-- Only non-3GPP sessions are listed as allowed, and only for non-3GPP paging. -/
theorem ueAllowedList_sound (ue : UeCtx) (t : Trigger) (s : PduSession)
    (h : s ∈ ueAllowedList ue t) : t = .pagingNon3gpp ∧ s.access = .nonThreeGpp := by
  unfold ueAllowedList at h
  split at h
  · rename_i ht
    simp only [List.mem_filter, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨ht, h.2.1⟩
  · simp at h

/-- A Service Request from CM-IDLE is not initiated while the Service Gap timer runs. -/
@[req "REQ-23502-4.2.3.2-001"]
theorem noInitiate_during_gap (ue : UeCtx) (r : Bool) (hi : ue.cm = .idle)
    (hg : ue.serviceGapRunning = true) : ueMayInitiate ue r = false := by
  simp [ueMayInitiate, hi, hg]

/-- A Release Request needs a Multi-USIM UE without ongoing regulatory services. -/
@[req "REQ-23502-4.2.3.2-004" "REQ-23502-4.2.3.2-005"]
theorem release_needs_conditions (ue : UeCtx) (h : ueMayInitiate ue true = true) :
    ue.multiUsim = true ∧ ue.regulatoryOngoing = false ∧ ue.emergencyCallbackWindow = false := by
  simp_all [ueMayInitiate]

/-- The AMF deletes the stored Paging Restriction Information for a 3GPP Service Request
without Release Request or Reject Paging Indication. -/
@[req "REQ-23502-4.2.3.2-035"]
theorem restriction_deleted (a : AmfCtx) (m : SrMsg) (h : m.access = .threeGpp)
    (h1 : m.releaseRequest = false) (h2 : m.rejectPaging = false) :
    updateRestriction a m = none := by
  simp [updateRestriction, h, h1, h2]

/-- The back-off equals the remaining Service Gap timer when rejected for the Service Gap. -/
theorem backoff_is_remaining (ue : UeCtx) (a : AmfCtx) (m : SrMsg)
    (h : amfDecide a m = some .serviceGap) :
    (serviceRequest ue a m).backoff = some a.serviceGapRemaining := by
  simp [serviceRequest, h]

/-! ### N2 Request, SMF interaction and packaging -/

/-- Operation type of the Nsmf_PDUSession_UpdateSMContext Request. -/
inductive OpType where
  | upActivate
  deriving DecidableEq, Repr

/-- Nsmf_PDUSession_UpdateSMContext Request for one session. -/
structure UpdateSmReq where
  /-- The PDU Session ID. -/
  id : PduSessionId
  /-- The operation type. -/
  op : OpType
  deriving DecidableEq, Repr

/-- One "UP activate" request per session whose user plane is to be activated. -/
def smfRequests (acts : List PduSession) : List UpdateSmReq :=
  acts.map fun s => ⟨s.id, .upActivate⟩

/-- The N2 SM information may be sent when the SMF-triggered procedure is for a location in
the area of validity; otherwise it is not sent. -/
def n2SmForwardable (smfTriggered : Bool) (area : Option (List Nat)) (loc : Nat) : Bool :=
  !smfTriggered || (match area with
    | some tais => decide (loc ∈ tais)
    | none => false)

/-- Content of the N2 Request to the NG-RAN. -/
structure N2Request where
  /-- N2 SM information, by PDU Session ID. -/
  n2Sm : List PduSessionId
  /-- Recommended cells / TAs / NG-RAN node identifiers from the AN Release. -/
  recommended : Option (List Nat)
  /-- UE Radio Capability information. -/
  radioCap : Option Nat
  /-- Extended Connected Time. -/
  extendedConnectedTime : Option Nat
  deriving DecidableEq, Repr

/-- Inputs for the N2 Request. -/
structure N2Inputs where
  /-- Sessions with N2 SM information from the SMF. -/
  smfInfos : List PduSessionId
  /-- Whether the SMF triggered the procedure. -/
  smfTriggered : Bool := false
  /-- Area of validity for the N2 SM information. -/
  area : Option (List Nat) := none
  /-- Current UE location. -/
  loc : Nat := 0
  /-- Recommended lists provided during the AN Release. -/
  recommended : Option (List Nat) := none
  /-- Whether the NG-RAN supports RACS. -/
  ranRacs : Bool := false
  /-- Whether the AMF has a UE Radio Capability ID. -/
  hasRadioCapId : Bool := false
  /-- UE Radio Capability information. -/
  radioCap : Option Nat := none
  /-- MICO accepted at the last registration. -/
  micoAccepted : Bool := false
  /-- Mobile terminated data or signalling may be pending. -/
  mtPending : Bool := false
  /-- Extended Connected Time value. -/
  extTime : Nat := 0
  deriving DecidableEq, Repr

/-- Build the N2 Request. -/
@[req "REQ-23502-4.2.3.2-031" "REQ-23502-4.2.3.2-051"
  "REQ-23502-4.2.3.2-064" "REQ-23502-4.2.3.2-066"]
def buildN2Request (i : N2Inputs) : N2Request :=
  { n2Sm := if n2SmForwardable i.smfTriggered i.area i.loc then i.smfInfos else []
    recommended := i.recommended
    radioCap := if !i.ranRacs || !i.hasRadioCapId then i.radioCap else none
    extendedConnectedTime := if i.micoAccepted && i.mtPending then some i.extTime else none }

/-- The Nsmf_PDUSession_UpdateSMContext Response the SMF sends to the AMF. -/
structure UpdateSmContextResponseToAmf where
  /-- The N1 SM Container, for the UE. -/
  n1SmContainer : Option Nat
  /-- The N2 SM Information, for the NG-RAN. -/
  n2SmInformation : Option Nat
  deriving DecidableEq, Repr

/-- The SMF sends its response to the AMF, with the N1 SM container and the N2 SM
information it has, when at least one of them applies. -/
@[req "REQ-23502-4.2.3.2-050"]
def smfSmResponse (n1 n2 : Option Nat) : Option UpdateSmContextResponseToAmf :=
  if n1.isSome || n2.isSome then some ⟨n1, n2⟩ else none

/-- The N2 message that goes with the Service Accept message of a MICO mode UE. -/
structure MicoN2Message where
  /-- The Extended Connected Time value given to the RAN. -/
  extendedConnectedTime : Nat
  /-- The message is sent with the MM NAS Service Accept message. -/
  withServiceAccept : Bool
  deriving DecidableEq, Repr

/-- What the AMF does with the N2 connection of a MICO mode UE. -/
structure MicoConnectionHold where
  /-- The AMF still maintains the N2 connection. -/
  maintainsN2Connection : Bool
  /-- The N2 message with the Extended Connected Time, if one is sent. -/
  n2Message : Option MicoN2Message
  deriving DecidableEq, Repr

/-- When MICO mode was accepted and mobile terminated traffic may be pending, the AMF
maintains the N2 connection for at least the Extended Connected Time and provides that value
in the N2 message sent with the Service Accept message. -/
@[req "REQ-23502-4.2.3.2-070"]
def amfMicoN2 (i : N2Inputs) (elapsed : Nat) : MicoConnectionHold :=
  if i.micoAccepted && i.mtPending then
    ⟨decide (elapsed < i.extTime),
      (buildN2Request i).extendedConnectedTime.map fun t => ⟨t, true⟩⟩
  else ⟨false, none⟩

/-- The recommended list, when provided, is included in the N2 Request. -/
theorem n2_includes_recommended (i : N2Inputs) :
    (buildN2Request i).recommended = i.recommended := rfl

/-- An N2 Request carries the N2 SM information the SMF provided when the procedure is not
SMF triggered. -/
theorem n2_has_sm (i : N2Inputs) (h : i.smfTriggered = false) (hn : i.smfInfos ≠ []) :
    (buildN2Request i).n2Sm ≠ [] := by
  simp [buildN2Request, n2SmForwardable, h, hn]

/-- N2 SM information is withheld, for an SMF triggered procedure, when the area of validity
was not provided or the UE is outside it. -/
theorem n2_withheld_outside (i : N2Inputs) (h : i.smfTriggered = true)
    (hn : ∀ tais, i.area = some tais → i.loc ∉ tais) :
    (buildN2Request i).n2Sm = [] := by
  cases ha : i.area with
  | none => simp [buildN2Request, n2SmForwardable, h, ha]
  | some tais => simp [buildN2Request, n2SmForwardable, h, ha, hn tais ha]

/-- With MICO accepted and pending data, the Extended Connected Time is provided. -/
theorem extTime_provided (i : N2Inputs) (h1 : i.micoAccepted = true) (h2 : i.mtPending = true) :
    (buildN2Request i).extendedConnectedTime = some i.extTime := by
  simp [buildN2Request, h1, h2]

/-- The AMF sends the Service Accept only after all SMF responses have arrived. -/
@[req "REQ-23502-4.2.3.2-060"]
def amfMayAccept (outstandingResponses : Nat) : Bool := outstandingResponses == 0

/-- An N2 Request for user plane activation must carry at least one N2 SM information. -/
@[req "REQ-23502-4.2.3.2-061"]
def n2Valid (upActivation : Bool) (r : N2Request) : Bool := !upActivation || !r.n2Sm.isEmpty

/-- Packaging of the N2 SM information. -/
inductive N2Packaging where
  /-- One N2 Request after all SMF responses. -/
  | single
  /-- First information in the N2 Request, others in separate N2 messages. -/
  | separate
  deriving DecidableEq, Repr

/-- The N2 messages carrying the SM information. -/
@[req "REQ-23502-4.2.3.2-062"]
def n2Messages : N2Packaging → List PduSessionId → List (List PduSessionId)
  | _, [] => []
  | .single, l => [l]
  | .separate, i :: r => [i] :: r.map fun x => [x]

/-- The AMF may send (`sends`) a single N2 Request with all the N2 SM information, once the
responses of all SMFs have been received (`outstanding` is the number still awaited). -/
@[req "REQ-23502-4.2.3.2-063"]
def n2SingleRequest (sends : Bool) (outstanding : Nat) (infos : List PduSessionId) :
    Option (List PduSessionId) :=
  if sends && outstanding == 0 then some infos else none

/-- Packaging never loses or reorders N2 SM information. -/
theorem n2Messages_flatten (p : N2Packaging) (l : List PduSessionId) :
    (n2Messages p l).flatten = l := by
  have key : ∀ t : List PduSessionId, (t.map fun x => [x]).flatten = t := by
    intro t
    induction t with
    | nil => rfl
    | cons x r ih => simp [ih]
  cases p <;> cases l <;> simp [n2Messages, key]

/-- N2 SM information the AMF forwards to an SMF. -/
structure ForwardedN2SmInfo where
  /-- The SMF of the PDU Session. -/
  toSmf : Nat
  /-- The PDU Session ID. -/
  session : PduSessionId
  /-- The N2 SM information, as received from the NG-RAN. -/
  n2SmInformation : Nat
  deriving DecidableEq, Repr

/-- Forward each N2 SM information received from the NG-RAN to the SMF of its PDU Session
ID; `assoc` associates PDU Session IDs with SMFs. -/
@[req "REQ-23502-4.2.3.2-075"]
def forwardN2 (assoc : List (PduSessionId × Nat)) (infos : List (PduSessionId × Nat)) :
    List ForwardedN2SmInfo :=
  infos.filterMap fun i => (assoc.lookup i.1).map fun smf => ⟨smf, i.1, i.2⟩

/-- Each forwarded item goes to the SMF associated with its PDU Session ID. -/
theorem forwardN2_sound (assoc : List (PduSessionId × Nat))
    (infos : List (PduSessionId × Nat)) (f : ForwardedN2SmInfo)
    (h : f ∈ forwardN2 assoc infos) : assoc.lookup f.session = some f.toSmf := by
  simp only [forwardN2, List.mem_filterMap, Option.map_eq_some_iff] at h
  obtain ⟨j, _, s, hs, rfl⟩ := h
  exact hs

/-- The UE Time Zone is included when it changed compared to the last reported one. -/
@[req "REQ-23502-4.2.3.2-076"]
def timeZoneIe (last cur : Option Int) : Option Int :=
  if last = cur then none else cur

/-- Extra feature the SMF requests from the NG-RAN for a QoS flow (at most one). -/
inductive RanQosFeature where
  /-- No extra feature. -/
  | none
  /-- ECN marking for L4S at NG-RAN. -/
  | ecnL4sInRan
  /-- Congestion information monitoring. -/
  | congestionMonitoring
  /-- Information for ECN marking for L4S at the UPF. -/
  | ecnL4sAtUpf
  deriving DecidableEq, Repr

/-- The feature the SMF requests for a QoS flow: at most one, the one it chooses (`choice`,
possibly none), and only in its case: ECN marking for L4S in the RAN, congestion information
monitoring, or ECN marking for L4S by the PSA UPF. -/
@[req "REQ-23502-4.2.3.2-053" "REQ-23502-4.2.3.2-054"
  "REQ-23502-4.2.3.2-055" "REQ-23502-4.2.3.2-056"]
def smfRanFeature (choice : RanQosFeature) (l4sInRan monitorCongestion l4sByPsaUpf : Bool) :
    RanQosFeature :=
  match choice with
  | .none => .none
  | .ecnL4sInRan => if l4sInRan then choice else .none
  | .congestionMonitoring => if monitorCongestion then choice else .none
  | .ecnL4sAtUpf => if l4sByPsaUpf then choice else .none

/-- N2 SM information of one QoS flow. -/
@[req "REQ-23502-4.2.3.2-052"]
structure QosFlowN2 where
  /-- QoS Flow Identifier. -/
  qfi : Nat
  /-- Redundant transmission indicator. -/
  redundantTx : Bool := false
  /-- At most one feature, by construction. -/
  feature : RanQosFeature := .none
  deriving DecidableEq, Repr

/-- The features requested for a flow. -/
@[req "REQ-23502-4.2.3.2-053"]
def QosFlowN2.requests (f : QosFlowN2) : List RanQosFeature :=
  match f.feature with
  | .none => []
  | x => [x]

/-- For each QoS flow at most one of the features is requested. -/
@[req "REQ-23502-4.2.3.2-053"]
theorem qosFlow_at_most_one (f : QosFlowN2) : f.requests.length ≤ 1 := by
  unfold QosFlowN2.requests
  cases f.feature <;> simp

/-- N2 SM information of one QoS flow towards the N3IWF or TNGF. -/
structure QosFlowNon3gpp where
  /-- QoS Flow Identifier. -/
  qfi : Nat
  /-- ECN marking for L4S at the N3IWF or TNGF. -/
  ecnL4s : Bool := false
  deriving DecidableEq, Repr

/-- What the SMF sends to the N3IWF or TNGF for one QoS flow: it may request ECN marking for
L4S there (`requests`) when ECN marking for L4S is used in non-3GPP access. -/
@[req "REQ-23502-4.2.3.2-057" "REQ-23502-4.2.3.2-058"]
def smfNon3gppFlow (qfi : Nat) (l4sInNon3gpp requests : Bool) : QosFlowNon3gpp :=
  { qfi := qfi, ecnL4s := l4sInNon3gpp && requests }

/-- Response of the serving NG-RAN, as seen by the SMF. -/
structure RanResponse where
  /-- Sessions rejected because UP security enforcement is not supported. -/
  upSecRejected : List PduSessionId := []
  /-- Rejected QoS flows per session. -/
  rejectedFlows : List (PduSessionId × List Nat) := []
  deriving DecidableEq, Repr

/-- Sessions the SMF releases: rejected for UP security with the policy "Required". -/
@[req "REQ-23502-4.2.3.2-077"]
def smfReleases (required : List PduSessionId) (r : RanResponse) : List PduSessionId :=
  r.upSecRejected.filter fun i => decide (i ∈ required)

/-- Sessions for which the SMF starts a PDU Session Modification to remove flows. -/
def smfModifications (r : RanResponse) : List PduSessionId :=
  (r.rejectedFlows.filter fun p => !p.2.isEmpty).map (·.1)

/-- An instruction of the SMF to the UPF to remove the rules (e.g. Packet Detection Rules)
associated with one QoS Flow. -/
structure UpfRemoveFlowRules where
  /-- The PDU Session. -/
  session : PduSessionId
  /-- The QoS Flow whose rules are removed. -/
  qfi : Nat
  deriving DecidableEq, Repr

/-- The instructions the SMF sends to the UPF for the List of rejected QoS Flows. -/
@[req "REQ-23502-4.2.3.2-080"]
def smfInstructsUpfRuleRemoval (r : RanResponse) : List UpfRemoveFlowRules :=
  r.rejectedFlows.flatMap fun p => p.2.map fun q => ⟨p.1, q⟩

/-- For every rejected flow the SMF instructs the UPF to remove its rules. -/
@[req "REQ-23502-4.2.3.2-080"]
theorem rejected_flow_removed (r : RanResponse) (i : PduSessionId) (q : Nat) (qs : List Nat)
    (hp : (i, qs) ∈ r.rejectedFlows) (hq : q ∈ qs) :
    (⟨i, q⟩ : UpfRemoveFlowRules) ∈ smfInstructsUpfRuleRemoval r := by
  simp only [smfInstructsUpfRuleRemoval, List.mem_flatMap, List.mem_map]
  exact ⟨(i, qs), hp, q, hq, rfl⟩

/-- A session with rejected flows triggers a modification. -/
theorem modification_for_rejected (r : RanResponse) (i : PduSessionId) (q : Nat) (qs : List Nat)
    (h : (i, q :: qs) ∈ r.rejectedFlows) : i ∈ smfModifications r := by
  simp only [smfModifications, List.mem_map, List.mem_filter]
  exact ⟨(i, q :: qs), ⟨h, by simp⟩, rfl⟩

end FiveGLean.TS23502
