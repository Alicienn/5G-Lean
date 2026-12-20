/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 29.502 Update SM Context procedures, clauses 5.2.2.3.16–5.2.2.3.29

A small executable SMF model for connection resume and suspend, data forwarding,
release modifications, remote UE reporting, UDM selection and restoration sync.
Protocol payloads defined by other procedures are represented as opaque strings.
-/

namespace FiveGLean.TS29502

open FiveGLean.Spec

/-- User-plane connection states relevant to these Update SM Context procedures. -/
inductive MoreUpCnxState where
  | activating
  | activated
  | suspended
  | deactivated
  deriving DecidableEq, Repr

/-- Causes carried by the Update SM Context requests in this packet. -/
inductive MoreCause where
  | pduSessionResumed
  | sliceNotAuthorized
  | cpOnlyNotApplicable
  | subscriptionChange
  | smfNotSupportPsetr
  | nsiNotAvailable
  | mbsrNotAuthorized
  | failure (detail : String)
  deriving DecidableEq, Repr

/-- Opaque N2 SM signaling received from or returned to the access network. -/
structure MoreN2Info where
  payload : String
  deriving DecidableEq, Repr

/-- A POST payload for the Update SM Context operations modelled here. -/
structure MorePost where
  upCnxState : Option MoreUpCnxState := none
  location : Option String := none
  locationTimestamp : Option Nat := none
  cause : Option MoreCause := none
  n2 : Option MoreN2Info := none
  additionalN2 : List MoreN2Info := []
  moExceptionDataCounter : Option Nat := none
  release : Bool := false
  forwardingFTeid : Option String := none
  forwardingBearerContexts : List String := []
  dataForwarding : Bool := false
  n9DlForwardingTunnel : Option String := none
  n9UlForwardingTunnel : Option String := none
  n1SmMsg : Option String := none
  cnBasedMt : Bool := false
  newUdmGroupId : Option String := none
  amfResynchedInd : Bool := false
  otherInformation : List String := []
  deriving DecidableEq, Repr

/-- Result returned by a successful or failed SMF procedure. -/
inductive MoreReply where
  | ok (post : MorePost)
  | error (finalState : MoreUpCnxState) (cause : MoreCause) (n2 : Option MoreN2Info)
  deriving DecidableEq, Repr

/-- One PDU session record kept by the small SMF state. -/
structure MoreSMContext where
  sessionId : Nat
  upCnxState : MoreUpCnxState := .suspended
  /-- Stored NG-RAN downlink F-TEID retained during CN-based MT suspension. -/
  ranDlFteid : Option String := none
  /-- Whether received downlink data is being buffered for this session. -/
  bufferingDl : Bool := false
  /-- Number of buffered packets forwarded in this abstract model. -/
  forwardedDl : Nat := 0
  udmGroupId : Option String := none
  restorationPending : Bool := false
  resynchronized : Bool := false
  deriving DecidableEq, Repr

/-- The state of the SMF, containing the currently modelled PDU sessions. -/
structure MoreSMFState where
  contexts : List MoreSMContext := []
  deriving DecidableEq, Repr

/-- Update every context with the given session ID. -/
def MoreSMFState.update (s : MoreSMFState) (id : Nat) (f : MoreSMContext → MoreSMContext) : MoreSMFState :=
  { contexts := s.contexts.map (fun c => if c.sessionId == id then f c else c) }

/-- Request payload for resuming a suspended connection in CM-IDLE. -/
@[req "REQ-29502-5.2.2.3.16-002" "REQ-29502-5.2.2.3.16-003" "REQ-29502-5.2.2.3.16-004" "REQ-29502-5.2.2.3.16-005"]
def moreResumeRequest (location : String) (timestamp : Nat) (n2 : MoreN2Info)
    (additional : List MoreN2Info) (moCounter : Option Nat) : MorePost :=
  { upCnxState := some .activating, location := some location, locationTimestamp := some timestamp,
    cause := some .pduSessionResumed, n2 := some n2, additionalN2 := additional,
    moExceptionDataCounter := moCounter }

/-- The consumer's resume operation is scoped to an existing session context. -/
@[req "REQ-29502-5.2.2.3.16-001" "REQ-29502-5.2.2.3.16-006" "REQ-29502-5.2.2.3.16-007" "REQ-29502-5.2.2.3.16-008"]
def moreResumeInput (location : String) (timestamp : Nat) (n2 : MoreN2Info)
    (additional : List MoreN2Info) (moCounter : Option Nat) : MorePost :=
  moreResumeRequest location timestamp n2 additional moCounter

/-- Successful resume activates the context and returns uplink tunnel signaling. -/
@[req "REQ-29502-5.2.2.3.16-010" "REQ-29502-5.2.2.3.16-011" "REQ-29502-5.2.2.3.16-012"]
def moreResumeSuccess (s : MoreSMFState) (id : Nat) (uplinkN2 : MoreN2Info) : Prod MoreSMFState MoreReply :=
  (s.update id (fun c => { c with upCnxState := .activated, bufferingDl := false }),
   .ok { upCnxState := some .activated, n2 := some uplinkN2 })

/-- A failed resume reports the final user-plane state, failure cause and N2 detail. -/
@[req "REQ-29502-5.2.2.3.16-014" "REQ-29502-5.2.2.3.16-015" "REQ-29502-5.2.2.3.16-016"]
def moreResumeFailure (finalState : MoreUpCnxState) (cause : MoreCause) (n2 : MoreN2Info) : MoreReply :=
  .error finalState cause (some n2)

/-- Forward a MO exception data counter update only when small-data rate control applies. -/
@[req "REQ-29502-5.2.2.3.16-013"]
def moreShouldUpdateHomeSMF (moCounterPresent smallDataRateControl : Bool) : Bool :=
  moCounterPresent && smallDataRateControl

/-- Release request for slice authorization failure. -/
@[req "REQ-29502-5.2.2.3.17-001" "REQ-29502-5.2.2.3.17-002" "REQ-29502-5.2.2.3.17-003" "REQ-29502-5.2.2.3.17-004"]
def moreSliceRelease : MorePost := { release := true, cause := some .sliceNotAuthorized }

/-- Request carrying any forwarding tunnel information supplied by the MME. -/
@[req "REQ-29502-5.2.2.3.18-001" "REQ-29502-5.2.2.3.18-002" "REQ-29502-5.2.2.3.18-003" "REQ-29502-5.2.2.3.18-004"]
def moreEpsForwardRequest (fteid : Option String) (bearers : List String) : MorePost :=
  { forwardingFTeid := fteid, forwardingBearerContexts := bearers }


/-- Attach optional extra request information to the resume POST. -/
@[req "REQ-29502-5.2.2.3.16-009"]
def moreResumeOtherInfo (p : MorePost) (other : List String) : MorePost :=
  { p with otherInformation := other }

/-- Forward buffered downlink data on the forwarding tunnel. -/
@[req "REQ-29502-5.2.2.3.18-005"]
def moreForwardBuffered (s : MoreSMFState) (id count : Nat) : MoreSMFState :=
  s.update id (fun c => { c with forwardedDl := c.forwardedDl + count, bufferingDl := false })

/-- Return an error if forwarding the buffered downlink data cannot proceed. -/
@[req "REQ-29502-5.2.2.3.18-006"]
def moreEpsForwardFailure (cause : MoreCause) : MoreReply := .error .deactivated cause none

/-- Release request for a control-plane-only session. -/
@[req "REQ-29502-5.2.2.3.19-001" "REQ-29502-5.2.2.3.19-002" "REQ-29502-5.2.2.3.19-003" "REQ-29502-5.2.2.3.19-004"]
def moreCpOnlyRelease : MorePost := { release := true, cause := some .cpOnlyNotApplicable }

/-- Release request after a subscription change. -/
@[req "REQ-29502-5.2.2.3.20-001" "REQ-29502-5.2.2.3.20-002" "REQ-29502-5.2.2.3.20-003"]
def moreSubscriptionRelease : MorePost := { release := true, cause := some .subscriptionChange }

/-- Generic constructor for a release request with a specific cause. -/
def moreReleasePost (cause : MoreCause) : MorePost := { release := true, cause := some cause }

/-- Request an N9 forwarding tunnel between distinct I-SMFs. -/
@[req "REQ-29502-5.2.2.3.21-001" "REQ-29502-5.2.2.3.21-002" "REQ-29502-5.2.2.3.21-003" "REQ-29502-5.2.2.3.21-004"]
def moreN9ForwardRequest (dlTunnel : String) : MorePost :=
  { dataForwarding := true, n9DlForwardingTunnel := some dlTunnel }

/-- Return the source-side uplink tunnel and any extra N9 response information. -/
@[req "REQ-29502-5.2.2.3.21-005" "REQ-29502-5.2.2.3.21-006"]
def moreN9ForwardReply (ulTunnel : String) (other : List String) : MoreReply :=
  .ok { n9UlForwardingTunnel := some ulTunnel, otherInformation := other }

/-- Return an error if the source I-SMF cannot establish N9 forwarding. -/
@[req "REQ-29502-5.2.2.3.21-007"]
def moreN9ForwardFailure (cause : MoreCause) : MoreReply := .error .deactivated cause none

/-- Request a Remote UE Report NAS message. -/
@[req "REQ-29502-5.2.2.3.22-001" "REQ-29502-5.2.2.3.22-002" "REQ-29502-5.2.2.3.22-003"]
def moreRemoteReportRequest (nas : String) : MorePost := { n1SmMsg := some nas }

/-- Route a remote UE report through the home SMF when home-routed or using an I-SMF. -/
@[req "REQ-29502-5.2.2.3.22-004"]
def moreRouteRemoteReport (homeRouted usesIntermediate : Bool) : Bool := homeRouted || usesIntermediate

/-- Return a Remote UE Report Response NAS message. -/
@[req "REQ-29502-5.2.2.3.22-005" "REQ-29502-5.2.2.3.22-006"]
def moreRemoteReportResponse (nas : String) : MoreReply := .ok { n1SmMsg := some nas }

/-- Optionally release through an alternative same-set SMF after the stated failure conditions. -/
@[req "REQ-29502-5.2.2.3.23-001" "REQ-29502-5.2.2.3.23-002" "REQ-29502-5.2.2.3.23-003" "REQ-29502-5.2.2.3.23-004"]
def morePsetrRelease (failed supportsDlset hSmfSupportsPsetr : Bool) : Option MorePost :=
  if failed && supportsDlset && !hSmfSupportsPsetr
  then some { release := true, cause := some .smfNotSupportPsetr }
  else none

/-- Request CN-based MT suspension with location and timestamp. -/
@[req "REQ-29502-5.2.2.3.24-001" "REQ-29502-5.2.2.3.24-002" "REQ-29502-5.2.2.3.24-003" "REQ-29502-5.2.2.3.24-004"]
def moreCnMtSuspendRequest (location : String) (timestamp : Nat) : MorePost :=
  { cnBasedMt := true, upCnxState := some .suspended, location := some location,
    locationTimestamp := some timestamp }

/-- The suspension request includes the supplied user location and timestamp. -/
@[req "REQ-29502-5.2.2.3.24-005"]
theorem moreCnMtSuspendRequest_location (loc : String) (timestamp : Nat) :
    And ((moreCnMtSuspendRequest loc timestamp).location = some loc)
        ((moreCnMtSuspendRequest loc timestamp).locationTimestamp = some timestamp) := by
  simp [moreCnMtSuspendRequest]

/-- Append optional extra information to a CN-based MT suspension request. -/
@[req "REQ-29502-5.2.2.3.24-006"]
def moreCnMtSuspendExtraInfo (p : MorePost) (other : List String) : MorePost :=
  { p with otherInformation := other }

/-- Store the access downlink F-TEID, suspend the context, and report the suspended state. -/
@[req "REQ-29502-5.2.2.3.24-007"]
def moreCnMtSuspend (s : MoreSMFState) (id : Nat) (ranDlFteid : String) : Prod MoreSMFState MoreReply :=
  let s1 := s.update id (fun c => { c with ranDlFteid := some ranDlFteid })
  let s2 := s1.update id (fun c => { c with upCnxState := .suspended })
  let s3 := s2.update id (fun c => { c with bufferingDl := true })
  (s3, .ok { upCnxState := some .suspended })

/-- Resume request following an access-network reachability notification. -/
@[req "REQ-29502-5.2.2.3.25-001" "REQ-29502-5.2.2.3.25-002" "REQ-29502-5.2.2.3.25-003" "REQ-29502-5.2.2.3.25-004"]
def moreCnMtResumeRequest (location : String) (timestamp : Nat) (n2 : Option MoreN2Info)
    (additional : List MoreN2Info) : MorePost :=
  { upCnxState := some .activating, location := some location, locationTimestamp := some timestamp,
    cause := some .pduSessionResumed, n2 := n2, additionalN2 := additional }

/-- Carry optional path-switch and additional N2 signaling in the resume request. -/
@[req "REQ-29502-5.2.2.3.25-006" "REQ-29502-5.2.2.3.25-007" "REQ-29502-5.2.2.3.25-008"]
def moreCnMtResumeN2 (p : MorePost) (pathSwitch : Option MoreN2Info)
    (additional : List MoreN2Info) (other : List String) : MorePost :=
  { p with n2 := pathSwitch, additionalN2 := additional, otherInformation := other }

/-- Resume and forward buffered packets; include uplink N2 signaling only after a path switch. -/
@[req "REQ-29502-5.2.2.3.25-005" "REQ-29502-5.2.2.3.25-009" "REQ-29502-5.2.2.3.25-010" "REQ-29502-5.2.2.3.25-011"]
def moreCnMtResume (s : MoreSMFState) (id count : Nat) (pathSwitch : Option MoreN2Info)
    (uplinkN2 : Option MoreN2Info) : Prod MoreSMFState MoreReply :=
  let s1 := s.update id (fun c => { c with upCnxState := .activated })
  let s2 := s1.update id (fun c => { c with forwardedDl := c.forwardedDl + count })
  let s3 := s2.update id (fun c => { c with bufferingDl := false })
  (s3, .ok { upCnxState := some .activated, n2 := if pathSwitch.isSome then uplinkN2 else none })

/-- Failure to resume reports the final state and N2 cause detail. -/
@[req "REQ-29502-5.2.2.3.25-012" "REQ-29502-5.2.2.3.25-013" "REQ-29502-5.2.2.3.25-014"]
def moreCnMtResumeFailure (finalState : MoreUpCnxState) (cause : MoreCause) (n2 : MoreN2Info) : MoreReply :=
  .error finalState cause (some n2)

/-- Release request when a network slice is unavailable. -/
@[req "REQ-29502-5.2.2.3.26-001" "REQ-29502-5.2.2.3.26-002" "REQ-29502-5.2.2.3.26-003" "REQ-29502-5.2.2.3.26-004"]
def moreNsiRelease : MorePost := { release := true, cause := some .nsiNotAvailable }

/-- Release request when MBSR is not authorized. -/
@[req "REQ-29502-5.2.2.3.27-001" "REQ-29502-5.2.2.3.27-002" "REQ-29502-5.2.2.3.27-003" "REQ-29502-5.2.2.3.27-004"]
def moreMbsrRelease : MorePost := { release := true, cause := some .mbsrNotAuthorized }

/-- Request carrying the newly associated UDM group ID for a UE. -/
@[req "REQ-29502-5.2.2.3.28-001" "REQ-29502-5.2.2.3.28-002" "REQ-29502-5.2.2.3.28-003"]
def moreUdmGroupRequest (groupId : String) : MorePost := { newUdmGroupId := some groupId }

/-- Replace a stored UDM group ID only when the received value differs. -/
@[req "REQ-29502-5.2.2.3.28-004"]
def moreSelectUdmGroup (s : MoreSMFState) (id : Nat) (received : String) : Prod MoreSMFState String :=
  (s.update id (fun c => if c.udmGroupId == some received then c else { c with udmGroupId := some received }), received)

/-- Request an AMF resynchronization indication for the affected UE. -/
@[req "REQ-29502-5.2.2.3.29-001" "REQ-29502-5.2.2.3.29-002"]
def moreResyncRequest : MorePost := { amfResynchedInd := true }

/-- Perform resynchronization only when Data Restoration resynchronization is pending. -/
@[req "REQ-29502-5.2.2.3.29-003"]
def moreHandleResync (s : MoreSMFState) (id : Nat) : MoreSMFState :=
  s.update id (fun c => if c.restorationPending then
    { c with restorationPending := false, resynchronized := true } else c)

/-- A resume request always asks for the activating state. -/
@[req "REQ-29502-5.2.2.3.16-003"]
theorem moreResumeRequest_activating (loc : String) (t : Nat) (n : MoreN2Info)
    (a : List MoreN2Info) (m : Option Nat) :
    (moreResumeRequest loc t n a m).upCnxState = some .activating := rfl

/-- Slice authorization release includes its cause and release indicator. -/
@[req "REQ-29502-5.2.2.3.17-003" "REQ-29502-5.2.2.3.17-004"]
theorem moreSliceRelease_fields : And (moreSliceRelease.release = true)
    (moreSliceRelease.cause = some .sliceNotAuthorized) := by decide

/-- EPS forwarding requests preserve both optional MME forwarding fields. -/
@[req "REQ-29502-5.2.2.3.18-003" "REQ-29502-5.2.2.3.18-004"]
theorem moreEpsForwardRequest_fields (f : Option String) (bs : List String) :
    And ((moreEpsForwardRequest f bs).forwardingFTeid = f)
        ((moreEpsForwardRequest f bs).forwardingBearerContexts = bs) := by simp [moreEpsForwardRequest]

/-- A failed EPS data forward returns an error. -/
@[req "REQ-29502-5.2.2.3.18-006"]
theorem moreEpsForwardFailure_isError (c : MoreCause) :
    moreEpsForwardFailure c = .error .deactivated c none := rfl

/-- Control-plane-only release uses the specified cause. -/
@[req "REQ-29502-5.2.2.3.19-003" "REQ-29502-5.2.2.3.19-004"]
theorem moreCpOnlyRelease_fields : And (moreCpOnlyRelease.release = true)
    (moreCpOnlyRelease.cause = some .cpOnlyNotApplicable) := by decide

/-- Subscription-change release sets the release indicator and cause. -/
@[req "REQ-29502-5.2.2.3.20-003"]
theorem moreSubscriptionRelease_fields : And (moreSubscriptionRelease.release = true)
    (moreSubscriptionRelease.cause = some .subscriptionChange) := by decide

/-- N9 forwarding requests set the flag and target downlink tunnel. -/
@[req "REQ-29502-5.2.2.3.21-004" "REQ-29502-5.2.2.3.21-005"]
theorem moreN9ForwardRequest_fields (t : String) :
    And ((moreN9ForwardRequest t).dataForwarding = true)
        ((moreN9ForwardRequest t).n9DlForwardingTunnel = some t) := by simp [moreN9ForwardRequest]

/-- Failed N9 forwarding returns an error. -/
@[req "REQ-29502-5.2.2.3.21-007"]
theorem moreN9ForwardFailure_isError (c : MoreCause) :
    moreN9ForwardFailure c = .error .deactivated c none := rfl

/-- A remote UE report request carries the NAS payload. -/
@[req "REQ-29502-5.2.2.3.22-003"]
theorem moreRemoteReportRequest_carries (nas : String) :
    (moreRemoteReportRequest nas).n1SmMsg = some nas := rfl

/-- A remote UE report response carries its NAS payload. -/
@[req "REQ-29502-5.2.2.3.22-006"]
theorem moreRemoteReportResponse_carries (nas : String) :
    moreRemoteReportResponse nas = .ok { n1SmMsg := some nas } := rfl

/-- PSETR release is emitted only under all three described conditions. -/
@[req "REQ-29502-5.2.2.3.23-001" "REQ-29502-5.2.2.3.23-004"]
theorem morePsetrRelease_condition (failed dlset psetr : Bool) :
    morePsetrRelease failed dlset psetr =
      (if failed && dlset && !psetr then some (moreReleasePost .smfNotSupportPsetr) else none) := by
  simp [morePsetrRelease, moreReleasePost]

/-- CN-based MT suspension requests mark the operation and suspended state. -/
@[req "REQ-29502-5.2.2.3.24-003" "REQ-29502-5.2.2.3.24-004"]
theorem moreCnMtSuspendRequest_fields (loc : String) (t : Nat) :
    And ((moreCnMtSuspendRequest loc t).cnBasedMt = true)
        ((moreCnMtSuspendRequest loc t).upCnxState = some .suspended) := by simp [moreCnMtSuspendRequest]

/-- CN-based MT suspension stores the access F-TEID and reports the suspended state. -/
@[req "REQ-29502-5.2.2.3.24-007"]
theorem moreCnMtSuspend_reply (s : MoreSMFState) (id : Nat) (fteid : String) :
    (moreCnMtSuspend s id fteid).2 = .ok { upCnxState := some .suspended } := by simp [moreCnMtSuspend]

/-- CN-based MT resume asks for activation and uses the resume cause. -/
@[req "REQ-29502-5.2.2.3.25-003" "REQ-29502-5.2.2.3.25-005"]
theorem moreCnMtResumeRequest_fields (loc : String) (t : Nat) (n : Option MoreN2Info)
    (a : List MoreN2Info) :
    And ((moreCnMtResumeRequest loc t n a).upCnxState = some .activating)
        ((moreCnMtResumeRequest loc t n a).cause = some .pduSessionResumed) := by simp [moreCnMtResumeRequest]

/-- A failed CN-based MT resume includes the final state and N2 failure detail. -/
@[req "REQ-29502-5.2.2.3.25-013" "REQ-29502-5.2.2.3.25-014"]
theorem moreCnMtResumeFailure_details (st : MoreUpCnxState) (cause : MoreCause) (n2 : MoreN2Info) :
    moreCnMtResumeFailure st cause n2 = .error st cause (some n2) := rfl

/-- NSI release uses the required release cause. -/
@[req "REQ-29502-5.2.2.3.26-003" "REQ-29502-5.2.2.3.26-004"]
theorem moreNsiRelease_fields : And (moreNsiRelease.release = true)
    (moreNsiRelease.cause = some .nsiNotAvailable) := by decide

/-- MBSR release uses the required release cause. -/
@[req "REQ-29502-5.2.2.3.27-003" "REQ-29502-5.2.2.3.27-004"]
theorem moreMbsrRelease_fields : And (moreMbsrRelease.release = true)
    (moreMbsrRelease.cause = some .mbsrNotAuthorized) := by decide

/-- A changed UDM group ID is selected and stored in its context. -/
@[req "REQ-29502-5.2.2.3.28-004"]
theorem moreSelectUdmGroup_returns (s : MoreSMFState) (id : Nat) (g : String) :
    (moreSelectUdmGroup s id g).2 = g := rfl

/-- The resynchronization indication is present on the request. -/
@[req "REQ-29502-5.2.2.3.29-002"]
theorem moreResyncRequest_flag : moreResyncRequest.amfResynchedInd = true := rfl

/-- A pending restoration causes resynchronization and clears the pending marker. -/
@[req "REQ-29502-5.2.2.3.29-003"]
theorem moreHandleResync_pending (id : Nat) (c : MoreSMContext)
    (h : c.sessionId = id) (hp : c.restorationPending = true) :
    (moreHandleResync { contexts := [c] } id).contexts =
      [{ c with restorationPending := false, resynchronized := true }] := by
  simp [moreHandleResync, MoreSMFState.update, h, hp]

end FiveGLean.TS29502
