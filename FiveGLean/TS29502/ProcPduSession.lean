/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29502.ProcReleaseNotifyRetrieve

/-!
# TS 29.502 clauses 5.2.2.9 to 5.2.2.14: operations on the PDU session resource and CIoT data

Release, Notify Status, Send and Transfer MO Data, Transfer MT Data and Retrieve.
-/

namespace FiveGLean.TS29502.Procedures

open FiveGLean.Spec FiveGLean.TS29502.Enums

/-! ## Release, clause 5.2.2.9 -/

structure PduReleaseInput where
  ref : String
  ulClBpInserted : Bool := false
  usageToReport : Bool := false
  localPsaDnai : Option String := none
  data : List String := []
  cause : Option Cause := none

structure PduReleaseRequest where
  method : String := "POST"
  resource : String
  data : List String
  n4UsageReport : Bool
  n4Dnai : Option String
  cause : Option Cause
  deriving DecidableEq, Repr

@[req "REQ-29502-5.2.2.9.1-001" "REQ-29502-5.2.2.9.1-003"
  "REQ-29502-5.2.2.9.1-004" "REQ-29502-5.2.2.9.1-005"]
def pduReleaseRequest (i : PduReleaseInput) : PduReleaseRequest :=
  { resource := "/pdu-sessions/" ++ i.ref ++ "/release"
    data := i.data
    n4UsageReport := i.ulClBpInserted && i.usageToReport
    n4Dnai := if i.ulClBpInserted && i.usageToReport then i.localPsaDnai else none
    cause := i.cause }

@[req "REQ-29502-5.2.2.9.1-006" "REQ-29502-5.2.2.9.1-007" "REQ-29502-5.2.2.9.1-008"]
theorem no_report_without_ulcl (i : PduReleaseInput) (h : i.ulClBpInserted = false) :
    (pduReleaseRequest i).n4UsageReport = false ∧ (pduReleaseRequest i).n4Dnai = none := by
  simp [pduReleaseRequest, h]

/-- The V-SMF may release a session whose H-SMF QoS does not comply with the VPLMN QoS. -/
@[req "REQ-29502-5.2.2.9.1-009"]
def vplmnQosReleaseAllowed (constraintsRequired complies : Bool) : Bool :=
  constraintsRequired && !complies

structure PduReleaseResult where
  status : Nat
  signalAccessAndUe : Bool
  n4Response : Bool
  n4Dnai : Option String
  pcfSrvccCause : Bool
  deriving DecidableEq, Repr

/-- The SMF releases the context at once, without signalling towards the 5G-AN and the UE. -/
@[req "REQ-29502-5.2.2.9.1-002" "REQ-29502-5.2.2.9.1-010"
  "REQ-29502-5.2.2.9.1-011" "REQ-29502-5.2.2.9.1-012"]
def handlePduRelease (r : PduReleaseRequest) (hasData : Bool) :
    PduReleaseResult :=
  { status := releaseStatus (hasData || r.n4UsageReport)
    signalAccessAndUe := false
    n4Response := r.n4UsageReport
    n4Dnai := r.n4Dnai
    pcfSrvccCause := r.cause == some .relDueToPsToCsHo }

@[req "REQ-29502-5.2.2.9.1-013"]
theorem dnai_returned (r : PduReleaseRequest) (d : Bool) :
    (handlePduRelease r d).n4Dnai = r.n4Dnai := rfl

@[req "REQ-29502-5.2.2.9.1-014"]
theorem srvcc_reported (r : PduReleaseRequest) (d : Bool) (h : r.cause = some .relDueToPsToCsHo) :
    (handlePduRelease r d).pcfSrvccCause = true := by
  simp [handlePduRelease, h]

@[req "REQ-29502-5.2.2.9.1-015" "REQ-29502-5.2.2.9.1-016"]
def pduReleaseFailure := failureBody

/-! ## Notify Status, clause 5.2.2.10 -/

/-- What the SMF notifies the V-SMF or I-SMF of. -/
inductive PduNotifyTrigger where
  | releaseNotByConsumer | handoverReleaseSource | handoverReleaseIsmfOnly
  | handoverFailureRelease | handoverFailureUpdate | smfSelectionPerDnai | anchorSmfChanged
  | sliceInactivity | duplicatedSession | duplicatedViaEpdg
  deriving DecidableEq, Repr

@[req "REQ-29502-5.2.2.10.1-001" "REQ-29502-5.2.2.10.1-005"
  "REQ-29502-5.2.2.10.1-006" "REQ-29502-5.2.2.10.1-010"]
def pduStatusAndCause : PduNotifyTrigger → ResourceStatus × Option Cause
  | .releaseNotByConsumer => (.released, none)
  | .handoverReleaseSource => (.released, some .pduSessionHandedOver)
  | .handoverReleaseIsmfOnly => (.updated, some .pduSessionHandedOver)
  | .handoverFailureRelease => (.released, some .pduSessionHandOverFailure)
  | .handoverFailureUpdate => (.updated, some .pduSessionHandOverFailure)
  | .smfSelectionPerDnai => (.unchanged, some .targetDnaiNotification)
  | .anchorSmfChanged => (.updated, some .changedAnchorSmf)
  | .sliceInactivity => (.released, some .relDueToSliceInactivity)
  | .duplicatedSession => (.released, some .relDueToDuplicateSessionId)
  | .duplicatedViaEpdg => (.released, some .relDueToDuplicateSessionEpdg)

@[req "REQ-29502-5.2.2.10.1-007" "REQ-29502-5.2.2.10.1-011"
  "REQ-29502-5.2.2.10.1-012" "REQ-29502-5.2.2.10.1-016"]
theorem pdu_status_cases :
    pduStatusAndCause .smfSelectionPerDnai = (.unchanged, some .targetDnaiNotification) ∧
      pduStatusAndCause .anchorSmfChanged = (.updated, some .changedAnchorSmf) ∧
      (pduStatusAndCause .sliceInactivity).1 = .released := ⟨rfl, rfl, rfl⟩

@[req "REQ-29502-5.2.2.10.1-017" "REQ-29502-5.2.2.10.1-019"]
theorem duplicate_releases :
    (pduStatusAndCause .duplicatedSession).1 = .released ∧
      (pduStatusAndCause .duplicatedViaEpdg).2 = some .relDueToDuplicateSessionEpdg :=
  ⟨rfl, rfl⟩

structure PduNotification where
  method : String
  uri : String
  status : ResourceStatus
  cause : Option Cause
  targetDnai : Option String
  oldPduSessionRef : Option String
  smfInstanceId : Option String
  epsContext : Option String
  anType : Option String
  deriving DecidableEq, Repr

structure PduNotifyData where
  sessionUri : String
  targetDnai : Option String := none
  dnaiNoLongerUsed : Bool := false
  sscMode3 : Bool := false
  oldRef : Option String := none
  newSmfId : Option String := none
  movableWithN26 : Bool := false
  oldEpsContext : Option String := none
  newEpsContext : Option String := none
  anTypeAfterFailure : Option String := none

@[req "REQ-29502-5.2.2.10.1-002" "REQ-29502-5.2.2.10.1-003" "REQ-29502-5.2.2.10.1-004"]
def pduNotification (t : PduNotifyTrigger) (d : PduNotifyData) : PduNotification :=
  { method := "POST"
    uri := d.sessionUri
    status := (pduStatusAndCause t).1
    cause := (pduStatusAndCause t).2
    targetDnai := if t == .smfSelectionPerDnai && !d.dnaiNoLongerUsed then d.targetDnai else none
    oldPduSessionRef := if t == .smfSelectionPerDnai && d.sscMode3 then d.oldRef else none
    smfInstanceId := if t == .anchorSmfChanged then d.newSmfId else none
    epsContext :=
      if t == .anchorSmfChanged && d.movableWithN26 && d.newEpsContext != d.oldEpsContext then
        d.newEpsContext
      else none
    anType := if t == .handoverFailureUpdate then d.anTypeAfterFailure else none }

@[req "REQ-29502-5.2.2.10.1-008" "REQ-29502-5.2.2.10.1-009"]
theorem no_target_dnai_when_unused (d : PduNotifyData) (h : d.dnaiNoLongerUsed = true) :
    (pduNotification .smfSelectionPerDnai d).targetDnai = none := by
  simp [pduNotification, h]

@[req "REQ-29502-5.2.2.10.1-013" "REQ-29502-5.2.2.10.1-014"]
theorem anchor_change_announced (d : PduNotifyData) :
    (pduNotification .anchorSmfChanged d).smfInstanceId = d.newSmfId := rfl

/-- The consumer overwrites its EPS PDN connection context with a received one. -/
@[req "REQ-29502-5.2.2.10.1-015"]
def overwriteEpsContext (stored : String) (received : Option String) : String :=
  received.getD stored

/-- What the V-SMF or I-SMF does on receiving the notification. -/
structure PduNotifyEffect where
  releaseSmContext : Bool
  releasePduSession : Bool
  notifyAmfStatus : Bool
  releaseAssociationInAnchor : Bool
  newAnType : Option String
  status : Nat
  deriving DecidableEq, Repr

/-- A released session releases the SM context; for duplicates no status notification goes to
the AMF, and with the ePDG duplicate the AMF and RAN resources are cleaned up without a second
release towards the anchor. -/
@[req "REQ-29502-5.2.2.10.1-018" "REQ-29502-5.2.2.10.1-020"
  "REQ-29502-5.2.2.10.1-021" "REQ-29502-5.2.2.10.1-022"]
def handlePduNotification (t : PduNotifyTrigger) (anType : Option String) : PduNotifyEffect :=
  { releaseSmContext := (pduStatusAndCause t).1 == .released
    releasePduSession := t == .duplicatedViaEpdg
    notifyAmfStatus := !(t == .duplicatedSession || t == .duplicatedViaEpdg)
    releaseAssociationInAnchor := false
    newAnType := if (pduStatusAndCause t).1 == .updated then anType else none
    status := 204 }

@[req "REQ-29502-5.2.2.10.1-023"]
theorem access_type_updated (a : String) :
    (handlePduNotification .anchorSmfChanged (some a)).newAnType = some a := by
  rfl

@[req "REQ-29502-5.2.2.10.1-024" "REQ-29502-5.2.2.10.1-025"]
def pduNotifyFailure := failureBody

/-! ## MO and MT data, clauses 5.2.2.11 to 5.2.2.13 -/

structure DataRequest where
  method : String := "POST"
  resource : String
  moData : String
  moExceptionCounter : Option Nat := none
  deriving DecidableEq, Repr

@[req "REQ-29502-5.2.2.11.1-001" "REQ-29502-5.2.2.11.1-002"
  "REQ-29502-5.2.2.11.1-003" "REQ-29502-5.2.2.11.1-004"]
def sendMoData (ref data : String) (counter : Option Nat) (rateControl nbIot : Bool) :
    DataRequest :=
  { resource := "/sm-contexts/" ++ ref ++ "/send-mo-data"
    moData := data
    moExceptionCounter := if rateControl && nbIot then counter else none }

@[req "REQ-29502-5.2.2.11.1-005"]
theorem counter_needs_rate_control (ref data : String) (c : Option Nat) (n : Bool) :
    (sendMoData ref data c false n).moExceptionCounter = none := rfl

/-- After the data, the V-SMF or I-SMF updates the anchor SMF. -/
@[req "REQ-29502-5.2.2.11.1-006" "REQ-29502-5.2.2.11.1-007" "REQ-29502-5.2.2.11.1-008"]
def afterSendMoData (upfAnchored counterIncluded hasIntermediate : Bool) : Nat × Bool :=
  (204, upfAnchored && counterIncluded && hasIntermediate)

@[req "REQ-29502-5.2.2.11.1-009" "REQ-29502-5.2.2.11.1-010"]
def sendMoFailure := failureBody

@[req "REQ-29502-5.2.2.12.1-001" "REQ-29502-5.2.2.12.1-002"
  "REQ-29502-5.2.2.12.1-003" "REQ-29502-5.2.2.12.1-004"]
def transferMoData (ref data : String) (counter : Option Nat) : DataRequest :=
  { resource := "/pdu-sessions/" ++ ref ++ "/transfer-mo-data"
    moData := data
    moExceptionCounter := counter }

@[req "REQ-29502-5.2.2.12.1-005"]
theorem counter_forwarded (ref data : String) (n : Nat) :
    (transferMoData ref data (some n)).moExceptionCounter = some n := rfl

@[req "REQ-29502-5.2.2.12.1-006" "REQ-29502-5.2.2.12.1-007" "REQ-29502-5.2.2.12.1-008"]
def transferMoStatus (ok : Bool) (cause : String) : Nat × Option String :=
  if ok then (204, none) else (504, some cause)

/-- What the AMF answers to the forwarded MT data. -/
inductive AmfAnswer where
  | delivered | attemptingToReach | unreachable (maxWaitingTime : Option Nat)
  deriving DecidableEq, Repr

structure MtResponse where
  status : Nat
  cause : Option String
  maxWaitingTime : Option Nat
  deriving DecidableEq, Repr

/-- The SMF forwards the data to the AMF. While the AMF attempts to reach the UE, no answer is
given yet: a later failure notification decides it. -/
@[req "REQ-29502-5.2.2.13.1-005" "REQ-29502-5.2.2.13.1-006" "REQ-29502-5.2.2.13.1-007"]
def mtResponse (amf : AmfAnswer) (laterFailure : Option (Option Nat)) : Option MtResponse :=
  match amf with
  | .delivered => some ⟨204, none, none⟩
  | .attemptingToReach => laterFailure.map fun wait => ⟨504, some "UE_NOT_REACHABLE", wait⟩
  | .unreachable wait => some ⟨504, some "UE_NOT_REACHABLE", wait⟩

/-- The operation, its POST request and its content. -/
@[req "REQ-29502-5.2.2.13.1-001" "REQ-29502-5.2.2.13.1-002"
  "REQ-29502-5.2.2.13.1-003" "REQ-29502-5.2.2.13.1-004"]
def transferMtData (sessionUri data : String) : DataRequest :=
  { resource := sessionUri ++ "/transfer-mt-data", moData := data }

@[req "REQ-29502-5.2.2.13.1-008" "REQ-29502-5.2.2.13.1-009" "REQ-29502-5.2.2.13.1-010"]
theorem waiting_time_included (w : Nat) :
    (mtResponse (.unreachable (some w)) none).map (·.maxWaitingTime) = some (some w) := rfl

/-! ## Retrieve, clause 5.2.2.14 -/

structure PduRetrieveRequest where
  method : String := "POST"
  resource : String
  smallDataRateStatusReq : Bool := false
  afCoordinationInfo : Bool := false
  deriving DecidableEq, Repr

@[req "REQ-29502-5.2.2.14.1-001" "REQ-29502-5.2.2.14.1-002"
  "REQ-29502-5.2.2.14.1-003" "REQ-29502-5.2.2.14.1-004"]
def pduRetrieveRequest (ref : String) (rateStatus rateControl sscMode3Change coordination : Bool) :
    PduRetrieveRequest :=
  { resource := "/pdu-sessions/" ++ ref ++ "/retrieve"
    smallDataRateStatusReq := rateStatus && rateControl
    afCoordinationInfo := sscMode3Change && coordination }

@[req "REQ-29502-5.2.2.14.1-005" "REQ-29502-5.2.2.14.1-006"]
theorem rate_status_needs_control (ref : String) (a b c : Bool) :
    (pduRetrieveRequest ref a false b c).smallDataRateStatusReq = false := by
  simp [pduRetrieveRequest]

@[req "REQ-29502-5.2.2.14.1-007" "REQ-29502-5.2.2.14.1-008" "REQ-29502-5.2.2.14.1-009"]
def pduRetrieveResponse (req : PduRetrieveRequest) (status : Option String) :
    Nat × Option String :=
  (200, if req.smallDataRateStatusReq then status else none)

end FiveGLean.TS29502.Procedures
