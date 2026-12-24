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

/-- Which procedure a failed service request follows. -/
inductive FailureProcedure where
  | rejectHandling       -- clause 5.6.1.5
  | authenticationReject -- clause 5.4.2.5
  | abnormalCase         -- clause 5.6.1.6
  deriving DecidableEq, Repr

/-- The abnormal cases of clause 5.6.1.6 named by these clauses. -/
inductive AbnCaseId where
  | a | b | c | e | h | l | la | other
  deriving DecidableEq, Repr

/-! ## Emergency bearer services (5.6.1.5A) -/

/-- A request for an emergency PDN connection that the network cannot accept follows clause
5.6.1.5; one that fails on AUTHENTICATION REJECT follows clause 5.4.2.5. -/
@[req "REQ-24301-5.6.1.5A-001" "REQ-24301-5.6.1.5A-002"]
def emergencyFailureProcedure (forEmergencyPdn rejected authenticationReject : Bool) :
    Option FailureProcedure :=
  if !forEmergencyPdn then none
  else if authenticationReject then some .authenticationReject
  else if rejected then some .rejectHandling
  else none

/-- The two things the UE may do afterwards. -/
inductive EmergencyChoice where
  | informUpperLayers
  | detachLocallyAndAttachForEmergency
  deriving DecidableEq, Repr

/-- After a failure, in the PLMN of the last request, the UE informs the upper layers or detaches
locally and attaches for emergency bearer services. -/
@[req "REQ-24301-5.6.1.5A-003" "REQ-24301-5.6.1.5A-004" "REQ-24301-5.6.1.5A-009"]
def emergencyAfterReject (forEmergencyPdn failed samePlmn : Bool) (choice : EmergencyChoice) :
    Option EmergencyChoice :=
  if forEmergencyPdn && failed && samePlmn then some choice else none

/-- What the UE does for abnormal case a). -/
structure EmergencyAbnormalA where
  procedure : FailureProcedure
  informsUpperLayers : Bool
  deriving DecidableEq, Repr

/-- Abnormal case a): follow clause 5.6.1.6 and inform the upper layers. -/
@[req "REQ-24301-5.6.1.5A-005"]
def emergencyAbnormalA (forEmergencyPdn : Bool) (abn : AbnCaseId) : Option EmergencyAbnormalA :=
  if forEmergencyPdn && abn == .a then
    some { procedure := .abnormalCase, informsUpperLayers := true }
  else none

/-- Cases b), c), e) and h), and l) or la) with the wait time ignored. -/
def emergencyOtherCase (abn : AbnCaseId) (waitTimeIgnored : Bool) : Bool :=
  abn == .b || abn == .c || abn == .e || abn == .h ||
    ((abn == .l || abn == .la) && waitTimeIgnored)

/-- Abnormal cases b), c), e), h), l) with the extended wait time ignored and la) with the
extended wait time CP data ignored follow clause 5.6.1.6. -/
@[req "REQ-24301-5.6.1.5A-006"]
def emergencyAbnormalOther (forEmergencyPdn : Bool) (abn : AbnCaseId) (waitTimeIgnored : Bool) :
    Option FailureProcedure :=
  if forEmergencyPdn && emergencyOtherCase abn waitTimeIgnored then some .abnormalCase else none

/-- Then, in the PLMN of the last request, the UE informs the upper layers or detaches locally and
attaches for emergency bearer services. -/
@[req "REQ-24301-5.6.1.5A-007" "REQ-24301-5.6.1.5A-008" "REQ-24301-5.6.1.5A-010"]
def emergencyAfterAbnormal (forEmergencyPdn : Bool) (abn : AbnCaseId)
    (waitTimeIgnored samePlmn : Bool) (choice : EmergencyChoice) : Option EmergencyChoice :=
  if forEmergencyPdn && emergencyOtherCase abn waitTimeIgnored && samePlmn then some choice
  else none

/-! ## Access to RLOS (5.6.1.5B) -/

/-- A request of a UE attached for RLOS that the network cannot accept follows clause
5.6.1.5. -/
@[req "REQ-24301-5.6.1.5B-001"]
def rlosRejectProcedure (attachedForRlos rejected : Bool) : Option FailureProcedure :=
  if attachedForRlos && rejected then some .rejectHandling else none

/-- Detach locally, if not yet detached, and select a PLMN to attach for RLOS via another one. -/
structure RlosAction where
  detachesLocally : Bool
  selectsOtherPlmn : Bool
  deriving DecidableEq, Repr

/-- In the PLMN of the rejected request, with a cause other than #9, #10 and #40 and T3346 not
running. -/
@[req "REQ-24301-5.6.1.5B-002" "REQ-24301-5.6.1.5B-003"]
def rlosAfterReject (attachedForRlos samePlmn : Bool) (cause : Nat) (t3346Running detached : Bool) :
    Option RlosAction :=
  if attachedForRlos && samePlmn && cause != 9 && cause != 10 && cause != 40 && !t3346Running then
    some { detachesLocally := !detached, selectsOtherPlmn := true }
  else none

def rlosCase (abn : AbnCaseId) : Bool := abn == .a || abn == .b || abn == .c || abn == .e

/-- Abnormal cases a), b), c) and e) follow clause 5.6.1.6. -/
@[req "REQ-24301-5.6.1.5B-004"]
def rlosAbnormalProcedure (attachedForRlos : Bool) (abn : AbnCaseId) : Option FailureProcedure :=
  if attachedForRlos && rlosCase abn then some .abnormalCase else none

/-- Then, in the PLMN of the last request, detach locally and select another PLMN. -/
@[req "REQ-24301-5.6.1.5B-005" "REQ-24301-5.6.1.5B-006"]
def rlosAfterAbnormal (attachedForRlos : Bool) (abn : AbnCaseId) (samePlmn detached : Bool) :
    Option RlosAction :=
  if attachedForRlos && rlosCase abn && samePlmn then
    some { detachesLocally := !detached, selectsOtherPlmn := true }
  else none

/-! ## Network side abnormal cases (5.6.1.7) -/

/-- The causes of a SERVICE REJECT for a protocol error. -/
inductive ProtocolErrorCause where
  | invalidMandatoryInformation -- #96
  | ieNonExistent               -- #99
  | conditionalIeError          -- #100
  | unspecified                 -- #111
  deriving DecidableEq, Repr

def ProtocolErrorCause.value : ProtocolErrorCause → Nat
  | .invalidMandatoryInformation => 96
  | .ieNonExistent => 99
  | .conditionalIeError => 100
  | .unspecified => 111

/-- A request received with a protocol error is rejected with one of the four causes. -/
@[req "REQ-24301-5.6.1.7-001"]
def protocolErrorReject (protocolError : Bool) (cause : ProtocolErrorCause) : Option MmeReject :=
  if protocolError then some { cause := cause.value } else none

/-- A second request before the first is completed: abort the previous procedure and progress the
new one when the IEs differ, otherwise continue and ignore the new one. -/
inductive DuplicateAction where
  | abortPreviousAndProgressNew
  | continuePreviousIgnoreNew
  deriving DecidableEq, Repr

@[req "REQ-24301-5.6.1.7-002" "REQ-24301-5.6.1.7-003"]
def duplicateRequestAction (previousCompletedOrRejected iesDiffer : Bool) :
    Option DuplicateAction :=
  if previousCompletedOrRejected then none
  else some (if iesDiffer then .abortPreviousAndProgressNew else .continuePreviousIgnoreNew)

/-- What the network does with a request that overtakes the service request. -/
structure Preemption where
  runsCommonProcedures : Bool
  abortsServiceRequest : Bool
  deletesContext : Bool
  progressesNewProcedure : Bool
  deriving DecidableEq, Repr

/-- ATTACH REQUEST before the service request is completed or rejected: the network may run common
procedures, and may (for instance after a successful authentication) abort the service request,
delete the EMM context and bearers and progress the attach. Both choices are the network's. -/
@[req "REQ-24301-5.6.1.7-004" "REQ-24301-5.6.1.7-005"]
def attachDuringServiceRequest (completedOrRejected runsCommon preempts : Bool) :
    Option Preemption :=
  if completedOrRejected then none
  else
    some { runsCommonProcedures := runsCommon, abortsServiceRequest := preempts,
           deletesContext := preempts, progressesNewProcedure := preempts }

/-- TRACKING AREA UPDATE REQUEST before the service request is completed or rejected: common
procedures may run, and the network may abort the service request and progress the tracking area
update, keeping the context. -/
@[req "REQ-24301-5.6.1.7-006" "REQ-24301-5.6.1.7-007"]
def tauDuringServiceRequest (completedOrRejected runsCommon preempts : Bool) :
    Option Preemption :=
  if completedOrRejected then none
  else
    some { runsCommonProcedures := runsCommon, abortsServiceRequest := preempts,
           deletesContext := false, progressesNewProcedure := preempts }

/-- What the MME does with control plane user data for a deactivated bearer. -/
structure DeactivatedBearerData where
  discardsContainer : Bool
  sendsServiceAccept : Bool
  marksBearerInactive : Bool
  deriving DecidableEq, Repr

/-- EMM TRANSPORT with user data for a deactivated bearer: the data container is discarded and a
SERVICE ACCEPT marks the bearer inactive in the EPS bearer context status. -/
@[req "REQ-24301-5.6.1.7-009" "REQ-24301-5.6.1.7-010"]
def userDataForDeactivatedBearer (emmTransportUserData bearerDeactivated : Bool) :
    Option DeactivatedBearerData :=
  if emmTransportUserData && bearerDeactivated then
    some { discardsContainer := true, sendsServiceAccept := true, marksBearerInactive := true }
  else none

end FiveGLean.TS24301.ServiceRequestReject
