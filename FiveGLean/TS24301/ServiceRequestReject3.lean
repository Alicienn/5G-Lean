/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.ServiceRequestReject2

/-!
# TS 24.301 clauses 5.6.1.5A, 5.6.1.5B and 5.6.1.7

Service request not accepted for emergency bearer services (5.6.1.5A) and for UEs attached for
access to RLOS (5.6.1.5B), and the abnormal cases on the network side (5.6.1.7). Every `@[req]`
declaration cites at most four requirements, all of which it encodes.
-/

namespace FiveGLean.TS24301.ServiceRequestReject

open FiveGLean.Spec

/-! ## Emergency bearer services (5.6.1.5A) -/

/-- Which procedure a failed emergency service request follows. -/
inductive FailureProcedure where
  | rejectHandling      -- clause 5.6.1.5
  | authenticationReject -- clause 5.4.2.5
  | abnormalCase        -- clause 5.6.1.6
  deriving DecidableEq, Repr

/-- Outcome after the failure procedure when the UE is still in the PLMN of the last request. -/
inductive EmergencyOutcome where
  | informUpperLayers
  | detachLocallyAndAttachEmergency
  | notInSamePlmn
  deriving DecidableEq, Repr

@[req "REQ-24301-5.6.1.5A-001" "REQ-24301-5.6.1.5A-002"]
def emergencyFailureProcedure (rejectedByNetwork authReject : Bool) : Option FailureProcedure :=
  if authReject then some .authenticationReject
  else if rejectedByNetwork then some .rejectHandling
  else none

@[req "REQ-24301-5.6.1.5A-003" "REQ-24301-5.6.1.5A-004"]
def emergencyOutcome (samePlmn informUpper : Bool) : EmergencyOutcome :=
  if !samePlmn then .notInSamePlmn
  else if informUpper then .informUpperLayers else .detachLocallyAndAttachEmergency

/-- Abnormal case a) of clause 5.6.1.5: perform 5.6.1.6 and inform the upper layers. -/
@[req "REQ-24301-5.6.1.5A-005"]
def emergencyAbnormalA : FailureProcedure × EmergencyOutcome :=
  (.abnormalCase, .informUpperLayers)

/-- Abnormal cases b), c), e), h), l) with the extended wait time ignored and la) with the
extended wait time CP data ignored: perform 5.6.1.6, then the same outcome as for a reject. -/
@[req "REQ-24301-5.6.1.5A-006" "REQ-24301-5.6.1.5A-007" "REQ-24301-5.6.1.5A-008"]
def emergencyAbnormalOther (case : String) (extendedWaitIgnored samePlmn informUpper : Bool) :
    Option (FailureProcedure × EmergencyOutcome) :=
  let listed := ["b", "c", "e", "h"].contains case || (["l", "la"].contains case && extendedWaitIgnored)
  if listed then some (.abnormalCase, emergencyOutcome samePlmn informUpper) else none

/-! ## Access to RLOS (5.6.1.5B) -/

/-- A UE attached for RLOS detaches locally and selects another PLMN when it is in the PLMN of
the rejected request, the cause is not #9, #10 or #40, and T3346 is not running. -/
@[req "REQ-24301-5.6.1.5B-001" "REQ-24301-5.6.1.5B-002" "REQ-24301-5.6.1.5B-003"]
def rlosSelectsOtherPlmn (samePlmn : Bool) (cause : Nat) (t3346Running : Bool) : Bool :=
  samePlmn && cause != 9 && cause != 10 && cause != 40 && !t3346Running

/-- Abnormal cases a), b), c) and e) of clause 5.6.1.6 follow 5.6.1.6, then the UE selects another
PLMN when still in the PLMN of the last request. -/
@[req "REQ-24301-5.6.1.5B-004" "REQ-24301-5.6.1.5B-005" "REQ-24301-5.6.1.5B-006"]
def rlosAbnormal (case : String) (samePlmn : Bool) : Option Bool :=
  if ["a", "b", "c", "e"].contains case then some samePlmn else none

/-! ## Network side abnormal cases (5.6.1.7) -/

/-- EMM causes of the SERVICE REJECT for a protocol error. -/
@[req "REQ-24301-5.6.1.7-001"]
def protocolErrorCauses : List Nat := [96, 99, 100, 111]

/-- A second request whose IEs differ aborts the previous procedure; with identical IEs the
network continues and ignores the repeated message. -/
inductive DuplicateAction where
  | abortPreviousAndProgressNew
  | continuePreviousIgnoreNew
  deriving DecidableEq, Repr

@[req "REQ-24301-5.6.1.7-002" "REQ-24301-5.6.1.7-003"]
def duplicateRequestAction (iesDiffer : Bool) : DuplicateAction :=
  if iesDiffer then .abortPreviousAndProgressNew else .continuePreviousIgnoreNew

/-- ATTACH REQUEST received before the service request completed: the network may run common
procedures, then abort the procedure, delete the EMM context and bearers, and progress the attach. -/
structure PreemptionChoice where
  runsCommonProcedures : Bool
  abortsServiceRequest : Bool
  deletesContext : Bool
  deriving DecidableEq, Repr

@[req "REQ-24301-5.6.1.7-004" "REQ-24301-5.6.1.7-005"]
def attachDuringServiceRequest (authenticationSucceeded : Bool) : PreemptionChoice :=
  { runsCommonProcedures := true, abortsServiceRequest := authenticationSucceeded,
    deletesContext := authenticationSucceeded }

/-- TRACKING AREA UPDATE REQUEST received before the service request completed: common
procedures, then abort the service request and progress the tracking area update. -/
@[req "REQ-24301-5.6.1.7-006" "REQ-24301-5.6.1.7-007"]
def tauDuringServiceRequest (authenticationSucceeded : Bool) : PreemptionChoice :=
  { runsCommonProcedures := true, abortsServiceRequest := authenticationSucceeded,
    deletesContext := false }

/-- Radio or S1 bearer set up failure: the MME locally deactivates the EPS bearer (6.4.4.6). -/
@[req "REQ-24301-5.6.1.7-008"]
def deactivatesBearerOnSetupFailure (setupFailed : Bool) : Bool := setupFailed

/-- Control plane user data for a deactivated bearer: the data container is discarded and a
SERVICE ACCEPT carries the bearer as inactive in the EPS bearer context status. -/
@[req "REQ-24301-5.6.1.7-009" "REQ-24301-5.6.1.7-010"]
def userDataForDeactivatedBearer (bearerActive : Bool) : Bool × Bool :=
  (!bearerActive, !bearerActive)

end FiveGLean.TS24301.ServiceRequestReject
