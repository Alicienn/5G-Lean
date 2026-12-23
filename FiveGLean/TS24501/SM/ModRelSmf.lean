/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.SM.ModRelRequest

/-!
# TS 24.501 clauses 6.4.2 and 6.4.3: SMF side

The SMF reacts to a PDU SESSION MODIFICATION REQUEST (clauses 6.4.2.2 to 6.4.2.4.1 and 6.4.2.6)
and to a PDU SESSION RELEASE REQUEST (clauses 6.4.3.3, 6.4.3.4 and 6.4.3.6). The step functions
are pure. The decision to reject for reasons that depend on the network (resources, policy)
is an input; the causes that the clauses mandate are computed (`modMandated`, `relMandated`);
when several causes apply the SMF may send any of them (`Policy.pick`).

* `smfMod`: accept (network-requested PDU session modification, clause 6.3.2) or reject with a
  cause and the permission to include a Back-off timer value IE;
* `assignedQfis`: the QFI shared by the QoS rules created by a request;
* `smfAtsss`: the capabilities of an MA PDU session after a modification request (items of
  clause 6.4.2.2);
* `smfRel`: accept (network-requested PDU session release, clause 6.3.3) or reject.
-/

namespace FiveGLean.TS24501.SM.ModRel

open FiveGLean.Core FiveGLean.TS24501.SM FiveGLean.Spec

/-- The choice among several admissible causes, implementation dependent: it returns one of
them, and does return one when there is any. -/
structure Policy where
  pick : List Nat → Option Nat
  pick_mem : ∀ l c, pick l = some c → c ∈ l
  pick_some : ∀ l, l ≠ [] → (pick l).isSome

/-- The policy that sends the first admissible cause. -/
def Policy.first : Policy where
  pick := List.head?
  pick_mem := by
    intro l c h
    cases l with
    | nil => simp at h
    | cons a l => simp at h; simp [h]
  pick_some := by
    intro l h
    cases l with
    | nil => exact absurd rfl h
    | cons a l => rfl

/-- The congestion exemption indications of the AMF (TS 29.502, clause 6.4.2.6, items d) to f)). -/
inductive Exemption where
  | dnnBased
  | snssaiAndDnn
  | snssaiOnly
  deriving DecidableEq, Repr

/-- What the SMF knows when it receives a PDU SESSION MODIFICATION REQUEST. -/
structure SmfModIn where
  /-- State of the PDU session with the received PDU session ID in the SMF. -/
  state : NetState
  /-- The PTI of the request is already in use. -/
  ptiInUse : Bool := false
  emergencySession : Bool := false
  /-- The request is the one of clause 6.4.2.1, item e). -/
  itemE : Bool := false
  /-- The 5GSM cause of the request. -/
  cause : Option Nat := none
  /-- The request is for an LADN and the UE is outside the LADN service area. -/
  outsideLadn : Bool := false
  /-- The request modifies or deletes packet filters created by the network without a request
  from the UE. -/
  filtersOfNetwork : Bool := false
  /-- The EPCO IE indicates the 3GPP PS data off UE status and the SMF detects its change. -/
  psDataOffChange : Bool := false
  /-- A PDU session transferred from EPS, request type "MA PDU request", and the SMF decides to
  reject by operator policy and subscription. -/
  maRequestRejected : Bool := false
  /-- A non-3GPP device identifier of the request is not available for the UE. -/
  deviceUnavailable : Bool := false
  exemption : Option Exemption := none
  /-- The request is for an MA PDU session and the 5GSM capability IE indicates no steering
  functionality and no steering mode. -/
  maUnspecified : Bool := false
  /-- The 5G access network did not forward the DL NAS TRANSPORT carrying the modification
  command (not due to a handover): an appropriate cause chosen by the SMF. -/
  notForwardedCause : Option Nat := none
  /-- Other reasons of the SMF (resources, policy, protocol errors): admissible causes. -/
  otherCauses : List Nat := []
  /-- The Back-off timer applies: UE configured for high priority access. -/
  highPriority : Bool := false
  /-- The request type of the establishment was an emergency one. -/
  emergencyRequestType : Bool := false
  /-- The request contains a Port management information container IE. -/
  portContainer : Bool := false
  deriving Repr

/-- The causes that the clauses mandate for this request: #35, #43, #46, #44, #33, #87, #31 for
an emergency PDU session, the congestion causes for exempted messages, #95. -/
@[req "REQ-24501-6.4.2.4.1-003" "REQ-24501-6.4.2.4.1-004" "REQ-24501-6.4.2.4.1-006"
  "REQ-24501-6.4.2.4.1-007" "REQ-24501-6.4.2.6-001" "REQ-24501-6.4.2.6-002"
  "REQ-24501-6.4.2.6-003" "REQ-24501-6.4.2.6-004" "REQ-24501-6.4.2.6-005"
  "REQ-24501-6.4.2.6-007"]
def modMandated (i : SmfModIn) : List Nat :=
  (if i.state == .pduSessionInactive then [Cause.invalidPsi] else []) ++
  (if i.ptiInUse then [Cause.ptiAlreadyInUse] else []) ++
  (if i.outsideLadn then [Cause.outOfLadnArea] else []) ++
  (if i.filtersOfNetwork then [Cause.semanticPacketFilter] else []) ++
  (if i.maRequestRejected then [Cause.serviceOptionNotSubscribed] else []) ++
  (if i.deviceUnavailable then [Cause.non3gppDeviceNotAvailable] else []) ++
  (if i.emergencySession && !i.itemE &&
      (match i.cause with
       | none => true
       | some c => !(c ∈ Cause.emergencyModAllowed))
   then [Cause.requestRejectedUnspecified] else []) ++
  (if i.psDataOffChange then []
   else match i.exemption with
     | some .dnnBased => [Cause.insufficientResources]
     | some .snssaiAndDnn => [Cause.insufficientResourcesSliceDnn]
     | some .snssaiOnly => [Cause.insufficientResourcesSlice]
     | none => []) ++
  (if i.maUnspecified then [Cause.semanticallyIncorrect] else [])

/-- The causes the SMF shall not use when the request indicates a change of the 3GPP PS data
off UE status that the SMF detects: #26, #67, #69 and #46. -/
def forbiddenForPsDataOff : List Nat :=
  [Cause.insufficientResources, Cause.insufficientResourcesSliceDnn,
   Cause.insufficientResourcesSlice, Cause.outOfLadnArea]

/-- The causes allowed in the reject: for a PS data off indication whose change the SMF detects,
those of `forbiddenForPsDataOff` are removed. -/
@[req "REQ-24501-6.4.2.4.1-005"]
def allowedCauses (i : SmfModIn) (l : List Nat) : List Nat :=
  if i.psDataOffChange then l.filter (fun c => !(c ∈ forbiddenForPsDataOff)) else l

/-- All the causes the SMF may reject with: the mandated ones when there are any, otherwise the
ones of its own choice. For a PDU session in state PDU SESSION INACTIVE the only cause is #43
(the other facts concern a session that does not exist; see AMB 24501-SM-ModRel-3). -/
def modCandidates (i : SmfModIn) : List Nat :=
  if i.state == .pduSessionInactive then [Cause.invalidPsi]
  else
    let own := allowedCauses i (modMandated i)
    if own.isEmpty then allowedCauses i (i.notForwardedCause.toList ++ i.otherCauses) else own

/-- May the SMF include a Back-off timer value IE in the PDU SESSION MODIFICATION REJECT? Not
for #26, #67 and #69 when the request comes from a UE configured for high priority access or the
request type was an emergency one. -/
@[req "REQ-24501-6.4.2.4.1-008" "REQ-24501-6.4.2.4.1-009"]
def backoffMayBeIncluded (cause : Nat) (highPriority emergencyRequestType : Bool) : Bool :=
  !((cause == Cause.insufficientResources || cause == Cause.insufficientResourcesSliceDnn ||
     cause == Cause.insufficientResourcesSlice) && (highPriority || emergencyRequestType))

/-- The outputs of the SMF. -/
inductive SmfOut where
  /-- Accept: perform the network-requested PDU session modification procedure (clause 6.3.2);
  `true` if the request contains a Port management information container IE to handle as
  specified in TS 23.501 and TS 23.502. -/
  | startNetMod (portContainer : Bool)
  | sendModReject (cause : Nat) (backoffMayBeIncluded : Bool)
  | startNetRel
  | sendRelReject (cause : Nat)
  deriving DecidableEq, Repr

/-- The SMF side of the UE-requested PDU session modification procedure (clauses 6.4.2.3,
6.4.2.4.1 and 6.4.2.6): reject with an admissible cause if any, accept otherwise. -/
@[req "REQ-24501-6.4.2.3-001" "REQ-24501-6.4.2.4.1-001" "REQ-24501-6.4.2.4.1-002"
  "REQ-24501-6.4.2.4.1-010"]
def smfMod (pol : Policy) (i : SmfModIn) : SmfOut :=
  match pol.pick (modCandidates i) with
  | some c => .sendModReject c (backoffMayBeIncluded c i.highPriority i.emergencyRequestType)
  | none => .startNetMod i.portContainer

/-- The QFI assigned to all the QoS rules created by a request: the SMF assigns the same QFI to
all the rules with the operation "Create new QoS rule". -/
@[req "REQ-24501-6.4.2.2-011"]
def assignedQfis (qfi : Nat) (rules : List QosRuleReq) : List Nat :=
  (rules.filter fun r => r.op == .create).map fun _ => qfi

/-! ## ATSSS capabilities of an MA PDU session (clause 6.4.2.2, items 061 to 070) -/

/-- The ATSSS-LL support: not supported, only the active-standby steering mode, or any steering
mode allowed for ATSSS-LL. -/
inductive LlMode where
  | none | activeStandby | any
  deriving DecidableEq, Repr

/-- The steering functionalities other than ATSSS-LL. -/
structure Steering where
  mptcp : Bool := false
  mpquicUdp : Bool := false
  mpquicIp : Bool := false
  mpquicE : Bool := false
  deriving DecidableEq, Repr

def Steering.any (s : Steering) : Bool := s.mptcp || s.mpquicUdp || s.mpquicIp || s.mpquicE

/-- Every functionality of `a` is in `b`. -/
def Steering.subset (a b : Steering) : Bool :=
  (!a.mptcp || b.mptcp) && (!a.mpquicUdp || b.mpquicUdp) && (!a.mpquicIp || b.mpquicIp) &&
    (!a.mpquicE || b.mpquicE)

def Steering.noE (s : Steering) : Steering := { s with mpquicE := false }

/-- The capability of the ATSSS-LL functionality of the PDU session in one direction. -/
inductive LlCap where
  | none
  | activeStandby
  /-- Active-standby, load balancing or priority based steering mode. -/
  | restricted
  | any
  deriving DecidableEq, Repr

/-- What the PDU session being modified is capable of in one direction. -/
structure Cap where
  steering : Steering
  ll : LlCap
  deriving DecidableEq, Repr

/-- The support the UE indicates in the 5GSM capability IE. -/
structure UeAtsss where
  ll : LlMode
  steering : Steering
  deriving DecidableEq, Repr

/-- The DNN configuration. -/
structure DnnAtsss where
  ll : LlMode
  steering : Steering
  /-- The configuration allows RTT measurement without using the PMF protocol. -/
  rttWithoutPmf : Bool := false
  deriving DecidableEq, Repr

/-- The capabilities the SMF ensures for the PDU session (downlink, uplink): `none` if no item
of the clause applies. The items overlap for a UE that indicates the ATSSS-LL functionality with
any steering mode and other steering functionalities (items h and i); they are tried in the
order a), b), h), i), j) (see ambiguity AMB 24501-SM-ModRel-2). -/
@[req "REQ-24501-6.4.2.2-064" "REQ-24501-6.4.2.2-065" "REQ-24501-6.4.2.2-066"
  "REQ-24501-6.4.2.2-067" "REQ-24501-6.4.2.2-068" "REQ-24501-6.4.2.2-069" "REQ-24501-6.4.2.2-070"]
def smfAtsss (ue : UeAtsss) (d : DnnAtsss) : Option (Cap × Cap) :=
  let st := ue.steering
  let allowed := st.subset d.steering
  if st.any && ue.ll == .activeStandby && allowed && d.ll == .any && !d.rttWithoutPmf then
    some (⟨st.noE, .restricted⟩, ⟨st.noE, .activeStandby⟩)
  else if st.any && ue.ll == .activeStandby && allowed && d.ll == .any && d.rttWithoutPmf then
    some (⟨st.noE, .any⟩, ⟨st.noE, .activeStandby⟩)
  else if st.any && ue.ll == .activeStandby && allowed && d.ll == .activeStandby then
    some (⟨st.noE, .activeStandby⟩, ⟨st.noE, .activeStandby⟩)
  else if !st.any && ue.ll == .any && d.ll == .any then
    some (⟨{}, .any⟩, ⟨{}, .any⟩)
  else if st.any && ue.ll == .any && !allowed && d.ll == .any then
    some (⟨{}, .any⟩, ⟨{}, .any⟩)
  else if st.any && ue.ll != .none && !allowed && d.ll != .none then
    some (⟨{}, .activeStandby⟩, ⟨{}, .activeStandby⟩)
  else if st.mpquicIp && !st.mptcp && !st.mpquicUdp && !st.mpquicE && ue.ll == .none &&
      d.steering.mpquicIp then
    some (⟨{ mpquicIp := true }, .none⟩, ⟨{ mpquicIp := true }, .none⟩)
  else none

/-! ## Release (clauses 6.4.3.3, 6.4.3.4 and 6.4.3.6) -/

/-- What the SMF knows when it receives a PDU SESSION RELEASE REQUEST. -/
structure SmfRelIn where
  state : NetState
  ptiInUse : Bool := false
  /-- The SMF does not accept the request for another reason: a protocol error cause. -/
  protocolError : Option Nat := none
  deriving Repr

/-- The causes of the PDU SESSION RELEASE REJECT: #43 for a PDU session in state PDU SESSION
INACTIVE, #35 for a PTI already in use, and the protocol errors #95 to #111. -/
@[req "REQ-24501-6.4.3.6-001"]
def relMandated (i : SmfRelIn) : List Nat :=
  if i.state == .pduSessionInactive then [Cause.invalidPsi]
  else
    (if i.ptiInUse then [Cause.ptiAlreadyInUse] else []) ++
    (match i.protocolError with
     | some c => if Cause.isProtocolError c then [c] else []
     | none => [])

/-- The SMF side of the UE-requested PDU session release procedure: accept (network-requested
release) or send the PDU SESSION RELEASE REJECT. -/
@[req "REQ-24501-6.4.3.3-001" "REQ-24501-6.4.3.4-001" "REQ-24501-6.4.3.4-003"
  "REQ-24501-6.4.3.4-002"]
def smfRel (pol : Policy) (i : SmfRelIn) : SmfOut :=
  match pol.pick (relMandated i) with
  | some c => .sendRelReject c
  | none => .startNetRel

end FiveGLean.TS24501.SM.ModRel
