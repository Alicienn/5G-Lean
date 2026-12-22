/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29502.Enums

/-!
# TS 29.502 clauses 5.2.2.4 to 5.2.2.6: Release, Notify and Retrieve SM Context

The consumer side builds the request from the triggering procedure; the SMF side chooses the
response, the notification content and the content of the retrieved context.
-/

namespace FiveGLean.TS29502.Procedures

open FiveGLean.Spec FiveGLean.TS29502.Enums

/-! ## Release SM Context, clause 5.2.2.4 -/

/-- The procedures that release an SM context. -/
@[req "REQ-29502-5.2.2.4.1-001"]
inductive ReleaseTrigger where
  | registrationSmfChange | serviceRequestSmfChange | ueDeregistration | networkDeregistration
  | mobilityRestriction | afSliceModification | uuaaRevocation | epsIdleOrHandover
  | epsN26NotTransferred | ranHandoverSmfChange | srvcc | w5gan5gRgDeregistration
  | w5ganFnRgDeregistration | w5ganCrgDeregistration | w5gan5gRgRelease | w5ganFnRgRelease
  | w5ganCrgRelease | amfChangeNoMaPdu | hrSboMobility | hrSboXnHandover
  | sNssaiNoLongerAllowed
  deriving DecidableEq, Repr

/-- The listed procedures. -/
@[req "REQ-29502-5.2.2.4.1-002" "REQ-29502-5.2.2.4.1-003"
  "REQ-29502-5.2.2.4.1-004" "REQ-29502-5.2.2.4.1-005"]
def registrationAndDeregistration : List ReleaseTrigger :=
  [.registrationSmfChange, .serviceRequestSmfChange, .ueDeregistration, .networkDeregistration]
@[req "REQ-29502-5.2.2.4.1-006" "REQ-29502-5.2.2.4.1-007"
  "REQ-29502-5.2.2.4.1-008" "REQ-29502-5.2.2.4.1-009"]
def policyAndInterworking : List ReleaseTrigger :=
  [.mobilityRestriction, .afSliceModification, .uuaaRevocation, .epsIdleOrHandover]
@[req "REQ-29502-5.2.2.4.1-010" "REQ-29502-5.2.2.4.1-011"
  "REQ-29502-5.2.2.4.1-012" "REQ-29502-5.2.2.4.1-013"]
def handoverAndSrvcc : List ReleaseTrigger :=
  [.epsN26NotTransferred, .ranHandoverSmfChange, .srvcc, .w5gan5gRgDeregistration]
@[req "REQ-29502-5.2.2.4.1-014" "REQ-29502-5.2.2.4.1-015"
  "REQ-29502-5.2.2.4.1-016" "REQ-29502-5.2.2.4.1-017"]
def wirelineAccess : List ReleaseTrigger :=
  [.w5ganFnRgDeregistration, .w5ganCrgDeregistration, .w5gan5gRgRelease, .w5ganFnRgRelease]
@[req "REQ-29502-5.2.2.4.1-018" "REQ-29502-5.2.2.4.1-019"
  "REQ-29502-5.2.2.4.1-020" "REQ-29502-5.2.2.4.1-021"]
def otherTriggers : List ReleaseTrigger :=
  [.w5ganCrgRelease, .amfChangeNoMaPdu, .hrSboMobility, .hrSboXnHandover]

/-- The state of the session that the consumer releases. -/
structure ReleaseContext where
  homeRouted : Bool := false
  ismf : Bool := false
  ebiAssigned : Bool := false
  access3gpp : Bool := true
  smfChanged : Bool := false
  smfRemoved : Bool := false
  upActive : Bool := true
  secondaryRatUsage : Bool := false
  deriving DecidableEq, Repr

/-- Content of the POST request to the individual SM context. -/
structure ReleaseRequest where
  method : String := "POST"
  resource : String
  vsmfReleaseOnly : Bool := false
  ismfReleaseOnly : Bool := false
  cause : Option Cause := none
  n2SmInfoUsage : Bool := false
  deriving DecidableEq, Repr

@[req "REQ-29502-5.2.2.4.1-023" "REQ-29502-5.2.2.4.1-024"
  "REQ-29502-5.2.2.4.1-025" "REQ-29502-5.2.2.4.1-026"]
def releaseRequest (ref : String) (t : ReleaseTrigger) (c : ReleaseContext) : ReleaseRequest :=
  { resource := "/sm-contexts/" ++ ref ++ "/release"
    vsmfReleaseOnly :=
      (t == .epsIdleOrHandover && c.homeRouted && c.access3gpp && c.ebiAssigned) ||
        ((t == .registrationSmfChange || t == .serviceRequestSmfChange ||
          t == .ranHandoverSmfChange || t == .hrSboMobility || t == .hrSboXnHandover) &&
          c.homeRouted && (c.smfChanged || c.smfRemoved))
    ismfReleaseOnly :=
      (t == .epsIdleOrHandover && c.ismf && c.ebiAssigned) ||
        ((t == .registrationSmfChange || t == .serviceRequestSmfChange ||
          t == .ranHandoverSmfChange) && c.ismf && (c.smfChanged || c.smfRemoved))
    cause :=
      if t == .srvcc then some .relDueToPsToCsHo
      else if t == .sNssaiNoLongerAllowed && !c.upActive then
        some .relDueToSliceNotAvailable
      else if t == .afSliceModification then some .relDueToAfRequestedSliceReplacement
      else none
    n2SmInfoUsage := c.secondaryRatUsage }

/-- With no assigned EBI, the request has no `vsmfReleaseOnly` or `ismfReleaseOnly`, so that the
session is released in the H-SMF or SMF too. -/
@[req "REQ-29502-5.2.2.4.1-027" "REQ-29502-5.2.2.4.1-028"]
theorem no_ebi_releases_session (ref : String) (c : ReleaseContext) (h : c.ebiAssigned = false) :
    (releaseRequest ref .epsIdleOrHandover c).vsmfReleaseOnly = false ∧
      (releaseRequest ref .epsIdleOrHandover c).ismfReleaseOnly = false := by
  simp [releaseRequest, h]

@[req "REQ-29502-5.2.2.4.1-029"]
theorem srvcc_cause (ref : String) (c : ReleaseContext) :
    (releaseRequest ref .srvcc c).cause = some .relDueToPsToCsHo := by
  simp [releaseRequest]

@[req "REQ-29502-5.2.2.4.1-030"]
theorem slice_removed_cause (ref : String) (c : ReleaseContext) (h : c.upActive = false) :
    (releaseRequest ref .sNssaiNoLongerAllowed c).cause = some .relDueToSliceNotAvailable := by
  simp [releaseRequest, h]

@[req "REQ-29502-5.2.2.4.1-031"]
theorem af_slice_cause (ref : String) (c : ReleaseContext) :
    (releaseRequest ref .afSliceModification c).cause =
      some .relDueToAfRequestedSliceReplacement := by
  simp [releaseRequest]

/-- What the receiver of a release does. -/
structure ReleaseEffect where
  releaseContext : Bool
  releaseInAnchor : Bool
  signalAccessAndUe : Bool
  pcfSrvccCause : Bool
  deriving DecidableEq, Repr

/-- The SM context is released without signalling to the 5G-AN and the UE; the release-only
indications keep the session in the H-SMF or SMF; SRVCC is reported to the PCF. -/
@[req "REQ-29502-5.2.2.4.1-022" "REQ-29502-5.2.2.4.1-033"
  "REQ-29502-5.2.2.4.1-034" "REQ-29502-5.2.2.4.1-035"]
def handleRelease (r : ReleaseRequest) : ReleaseEffect :=
  { releaseContext := true
    releaseInAnchor := !(r.vsmfReleaseOnly || r.ismfReleaseOnly)
    signalAccessAndUe := false
    pcfSrvccCause := r.cause == some .relDueToPsToCsHo }

theorem release_only_keeps_anchor (r : ReleaseRequest) (h : r.vsmfReleaseOnly = true) :
    (handleRelease r).releaseInAnchor = false := by
  simp [handleRelease, h]

/-- 200 with `SmContextReleasedData` when there is data to return, else 204. -/
@[req "REQ-29502-5.2.2.4.1-032"]
def releaseStatus (hasData : Bool) : Nat := if hasData then 200 else 204

/-- A failure carries the status of the response table and, for 4xx and 5xx, a
`ProblemDetails` with an application error of that table. -/
@[req "REQ-29502-5.2.2.4.1-036" "REQ-29502-5.2.2.4.1-037"]
def failureBody (status : Nat) (cause : String) : Option (Nat × String) :=
  if 400 ≤ status then some (status, cause) else none

/-! ## Notify SM Context Status, clause 5.2.2.5 -/

/-- What triggers a status notification. -/
inductive NotifyTrigger where
  | releaseNotByConsumer | handoverReleaseSource | handoverReleaseIsmfOnly
  | handoverFailureRelease | handoverFailureUpdate | cnAssistedRanTuning | contextTransferIsmf
  | contextTransferSmf | ddnFailure | alternativeAnchorUsed | anchorSmfChangedNoIntermediate
  | intermediateSmfChanged | anchorSmfChangedWithIntermediate | smfSelectionPerDnai
  | sliceInactivity | insufficientResources
  deriving DecidableEq, Repr

/-- The purposes for which the operation is used. -/
@[req "REQ-29502-5.2.2.5.1-001" "REQ-29502-5.2.2.5.1-002"
  "REQ-29502-5.2.2.5.1-003" "REQ-29502-5.2.2.5.1-004"]
def notifyPurposes : List NotifyTrigger :=
  [.releaseNotByConsumer, .cnAssistedRanTuning, .ddnFailure, .alternativeAnchorUsed]

/-- `resourceStatus` and `cause` of the notification. -/
@[req "REQ-29502-5.2.2.5.1-008" "REQ-29502-5.2.2.5.1-009"
  "REQ-29502-5.2.2.5.1-010" "REQ-29502-5.2.2.5.1-012"]
def statusAndCause (t : NotifyTrigger) : Option ResourceStatus × Option Cause :=
  match t with
  | .handoverReleaseSource => (some .released, some .pduSessionHandedOver)
  | .handoverReleaseIsmfOnly => (some .updated, some .pduSessionHandedOver)
  | .handoverFailureRelease => (some .released, some .pduSessionHandOverFailure)
  | .handoverFailureUpdate => (some .updated, some .pduSessionHandOverFailure)
  | .cnAssistedRanTuning => (some .unchanged, some .cnAssistedRanParameterTuning)
  | .contextTransferIsmf => (none, some .ismfContextTransfer)
  | .contextTransferSmf => (none, some .smfContextTransfer)
  | .ddnFailure => (some .unchanged, some .ddnFailureStatus)
  | .alternativeAnchorUsed => (some .altAnchorSmf, none)
  | .anchorSmfChangedNoIntermediate => (some .updated, some .changedAnchorSmf)
  | .intermediateSmfChanged => (some .updated, some .changedIntermediateSmf)
  | .anchorSmfChangedWithIntermediate => (some .updated, some .changedAnchorSmf)
  | .smfSelectionPerDnai => (some .unchanged, some .targetDnaiNotification)
  | .sliceInactivity => (some .released, some .relDueToSliceInactivity)
  | .insufficientResources => (some .released, some .relDueToInsufficientResourcesSlice)
  | .releaseNotByConsumer => (some .released, none)

@[req "REQ-29502-5.2.2.5.1-013" "REQ-29502-5.2.2.5.1-014"]
theorem transfer_and_ddn :
    (statusAndCause .contextTransferSmf).2 = some .smfContextTransfer ∧
      statusAndCause .ddnFailure = (some .unchanged, some .ddnFailureStatus) := ⟨rfl, rfl⟩

@[req "REQ-29502-5.2.2.5.1-018" "REQ-29502-5.2.2.5.1-020"
  "REQ-29502-5.2.2.5.1-022" "REQ-29502-5.2.2.5.1-023"]
theorem smf_change_updated :
    (statusAndCause .anchorSmfChangedNoIntermediate).1 = some .updated ∧
      (statusAndCause .intermediateSmfChanged).1 = some .updated ∧
      (statusAndCause .anchorSmfChangedWithIntermediate).1 = some .updated := ⟨rfl, rfl, rfl⟩

@[req "REQ-29502-5.2.2.5.1-026" "REQ-29502-5.2.2.5.1-028"]
theorem releases_for_slice :
    (statusAndCause .sliceInactivity).1 = some .released ∧
      (statusAndCause .insufficientResources).1 = some .released := ⟨rfl, rfl⟩

/-- The POST request to the status callback of the consumer. -/
structure StatusNotificationMessage where
  method : String
  uri : String
  resourceStatus : Option ResourceStatus
  cause : Option Cause
  altAnchorSmfUri : Option String := none
  altAnchorSmfId : Option String := none
  smfInstanceId : Option String := none
  targetDnai : Option String := none
  oldPduSessionRef : Option String := none
  oldGuami : Option String := none
  anType : Option String := none
  deriving DecidableEq, Repr

structure NotifyData where
  callback : String
  altSmfUri : Option String := none
  altSmfId : Option String := none
  newSmfId : Option String := none
  targetDnai : Option String := none
  dnaiNoLongerUsed : Bool := false
  oldSessionRef : Option String := none
  sscMode3 : Bool := false
  forwardedToReselectedAmf : Bool := false
  oldGuami : Option String := none
  consumerSupportsAasn : Bool := true
  consumerSupportsCarpt : Bool := true
  consumerSupportsHofail : Bool := true
  anTypeAfterFailure : Option String := none
  dnnSpecificShortage : Bool := false

/-- The notification; none for an alternative anchor SMF when the consumer lacks AASN. -/
@[req "REQ-29502-5.2.2.5.1-005" "REQ-29502-5.2.2.5.1-006"
  "REQ-29502-5.2.2.5.1-007" "REQ-29502-5.2.2.5.1-015"]
def statusNotificationFor (t : NotifyTrigger) (d : NotifyData) :
    Option StatusNotificationMessage :=
  if (t == .alternativeAnchorUsed && !d.consumerSupportsAasn) ||
      (t == .cnAssistedRanTuning && !d.consumerSupportsCarpt) ||
      (t == .handoverFailureUpdate && !d.consumerSupportsHofail) then none
  else
    let (rs, cause) := statusAndCause t
    some
      { method := "POST"
        uri := d.callback
        resourceStatus := rs
        cause :=
          if t == .insufficientResources && d.dnnSpecificShortage then
            some .relDueToInsufficientResourcesSliceDnn
          else cause
        anType := if t == .handoverFailureUpdate then d.anTypeAfterFailure else none
        altAnchorSmfUri := if t == .alternativeAnchorUsed then d.altSmfUri else none
        altAnchorSmfId := if t == .alternativeAnchorUsed then d.altSmfId else none
        smfInstanceId :=
          if t == .anchorSmfChangedNoIntermediate || t == .intermediateSmfChanged ||
              t == .anchorSmfChangedWithIntermediate then d.newSmfId
          else none
        targetDnai :=
          if t == .smfSelectionPerDnai && !d.dnaiNoLongerUsed then d.targetDnai else none
        oldPduSessionRef :=
          if t == .smfSelectionPerDnai && d.sscMode3 then d.oldSessionRef else none
        oldGuami := if d.forwardedToReselectedAmf then d.oldGuami else none }

@[req "REQ-29502-5.2.2.5.1-011"]
def handoverFailureAllowed (consumerHasHofail : Bool) (anType : String) : Bool :=
  (statusNotificationFor .handoverFailureUpdate
    { callback := "", consumerSupportsHofail := consumerHasHofail,
      anTypeAfterFailure := some anType }).isSome

#guard handoverFailureAllowed false "3GPP" == false

@[req "REQ-29502-5.2.2.5.1-016" "REQ-29502-5.2.2.5.1-017"]
theorem aasn_required (d : NotifyData) (h : d.consumerSupportsAasn = false) :
    statusNotificationFor .alternativeAnchorUsed d = none := by
  simp [statusNotificationFor, h]

/-- The new SMF or intermediate SMF gives its instance ID, a new binding indication, or both. -/
@[req "REQ-29502-5.2.2.5.1-019" "REQ-29502-5.2.2.5.1-021"]
def announcesChange (instanceId bindingIndication : Option String) : Bool :=
  instanceId.isSome || bindingIndication.isSome

@[req "REQ-29502-5.2.2.5.1-024"]
theorem removal_without_target_dnai (d : NotifyData) (h : d.dnaiNoLongerUsed = true) :
    (statusNotificationFor .smfSelectionPerDnai d).map (·.targetDnai) = some none := by
  simp [statusNotificationFor, h]

@[req "REQ-29502-5.2.2.5.1-025" "REQ-29502-5.2.2.5.1-027"]
theorem old_guami_when_forwarded (d : NotifyData) (h : d.forwardedToReselectedAmf = true) :
    (statusNotificationFor .ddnFailure d).map (·.oldGuami) = some d.oldGuami := by
  simp [statusNotificationFor, h]

/-- After a rejection for lack of slice or DNN resources, the AMF deprioritizes the SMF. -/
@[req "REQ-29502-5.2.2.5.1-029"]
def deprioritize (smfs : List String) (failed : String) : List String :=
  smfs.filter (· != failed) ++ smfs.filter (· == failed)

/-- The consumer of a notification. -/
structure ConsumerState where
  associated : Bool
  ebis : List Nat
  anType : String
  ismfResources : Bool
  deriving DecidableEq, Repr

@[req "REQ-29502-5.2.2.5.1-030" "REQ-29502-5.2.2.5.1-031"
  "REQ-29502-5.2.2.5.1-032" "REQ-29502-5.2.2.5.1-033"]
def consumeNotification (s : ConsumerState) (t : NotifyTrigger) (anType : Option String) :
    ConsumerState × Nat :=
  let s' :=
    match t with
    | .handoverReleaseIsmfOnly => { s with ismfResources := false }
    | _ =>
      if (statusAndCause t).1 == some .released then { s with associated := false, ebis := [] }
      else
        match anType with
        | some a => { s with anType := a }
        | none => s
  (s', 204)

theorem handover_keeps_session (s : ConsumerState) (a : Option String) :
    (consumeNotification s .handoverReleaseIsmfOnly a).1.associated = s.associated := rfl

/-- A redirection gives the new notification URI, used from then on and for the resend. -/
@[req "REQ-29502-5.2.2.5.1-036" "REQ-29502-5.2.2.5.1-037"]
def followRedirect (current : String) (status : Nat) (location : String) : String × Bool :=
  if status == 307 || status == 308 then (location, true) else (current, false)

@[req "REQ-29502-5.2.2.5.1-034" "REQ-29502-5.2.2.5.1-035"]
def notifyFailureBody := failureBody

/-- When a new consumer requires the notifications, the SMF uses its URI. -/
@[req "REQ-29502-5.2.2.5.1-038"]
def newConsumerUri (current : String) (authority : Option String) : String :=
  match authority with
  | some a =>
    let parts := current.splitOn "/"
    "/".intercalate (parts.set 2 a)
  | none => current

#guard newConsumerUri "https://amf1/notify/1" (some "amf2") == "https://amf2/notify/1"

/-! ## Retrieve SM Context, clause 5.2.2.6 -/

/-- What the request asks for. -/
inductive ContextType where
  | epsPdnConnection | completeContext | afCoordinationInfo
  deriving DecidableEq, Repr

structure RetrieveRequest where
  method : String := "POST"
  resource : String
  targetMmeCapabilities : Option (Bool × Bool × Bool) := none
  contextType : Option ContextType := none
  servingNetwork : Option String := none
  notToTransferEbiList : List Nat := []
  ranUnchangedInd : Bool := false
  hrsboSupportInd : Bool := false
  storedOffloadIds : List String := []
  ismfLomSupportInd : Bool := false
  deriving DecidableEq, Repr

structure RetrieveNeed where
  contextType : Option ContextType := none
  mmeCapabilities : Option (Bool × Bool × Bool) := none
  newInterPlmnSmfPlmn : Option String := none
  ebisNotToTransfer : List Nat := []
  ranTunnelRequired : Bool := false
  targetSupportsHrSbo : Bool := false
  targetSupportsIsmfLom : Bool := false
  offloadIds : List String := []

/-- The request; `notToTransferEbiList` only accompanies a request for the EPS PDN
connection. The MME capabilities are (Ethernet, non-IP, UP integrity protection). -/
@[req "REQ-29502-5.2.2.6.1-002" "REQ-29502-5.2.2.6.1-003"
  "REQ-29502-5.2.2.6.1-004" "REQ-29502-5.2.2.6.1-005"]
def retrieveRequest (ref : String) (n : RetrieveNeed) : RetrieveRequest :=
  { resource := "/sm-contexts/" ++ ref ++ "/retrieve"
    targetMmeCapabilities := n.mmeCapabilities
    contextType := n.contextType
    servingNetwork := n.newInterPlmnSmfPlmn
    notToTransferEbiList :=
      if n.contextType == none || n.contextType == some .epsPdnConnection then n.ebisNotToTransfer
      else []
    ranUnchangedInd := n.ranTunnelRequired
    hrsboSupportInd := n.targetSupportsHrSbo
    storedOffloadIds := n.offloadIds
    ismfLomSupportInd := n.targetSupportsIsmfLom }

/-- The operation retrieves from the (H-)SMF, the V-SMF or the I-SMF, for each kind of
content. -/
@[req "REQ-29502-5.2.2.6.1-001" "REQ-29502-5.2.2.6.1-006" "REQ-29502-5.2.2.6.1-007"]
def contextTypes : List ContextType := [.epsPdnConnection, .completeContext, .afCoordinationInfo]

@[req "REQ-29502-5.2.2.6.1-008" "REQ-29502-5.2.2.6.1-009"
  "REQ-29502-5.2.2.6.1-010" "REQ-29502-5.2.2.6.1-011"]
theorem request_parameters (ref p : String) :
    (retrieveRequest ref { newInterPlmnSmfPlmn := some p }).servingNetwork = some p := rfl

@[req "REQ-29502-5.2.2.6.1-012" "REQ-29502-5.2.2.6.1-013"
  "REQ-29502-5.2.2.6.1-014" "REQ-29502-5.2.2.6.1-015"]
theorem offload_parameters (ref : String) (ids : List String) :
    (retrieveRequest ref { offloadIds := ids, targetSupportsHrSbo := true }).storedOffloadIds =
      ids ∧ (retrieveRequest ref { targetSupportsHrSbo := true }).hrsboSupportInd = true :=
  ⟨rfl, rfl⟩

inductive SessionType where
  | ip | unstructured | ethernet
  deriving DecidableEq, Repr

inductive PdnType where
  | ip | nonIp | ethernet
  deriving DecidableEq, Repr

/-- The PDN type of the EPS bearer context for the target MME, if the session can be
transferred. -/
@[req "REQ-29502-5.2.2.6.1-017" "REQ-29502-5.2.2.6.1-018" "REQ-29502-5.2.2.6.1-019"]
def epsPdnType (s : SessionType) (mmeEthernet mmeNonIp : Bool) : Option PdnType :=
  match s with
  | .ip => some .ip
  | .unstructured => if mmeNonIp then some .nonIp else none
  | .ethernet =>
    if mmeEthernet then some .ethernet else if mmeNonIp then some .nonIp else none

#guard epsPdnType .ethernet false true == some .nonIp
#guard epsPdnType .ethernet true true == some .ethernet
#guard epsPdnType .unstructured true false == none

/-- EPS bearer contexts excluding the EBIs that must not be transferred. -/
@[req "REQ-29502-5.2.2.6.1-020"]
def transferredBearers (ebis notToTransfer : List Nat) : List Nat :=
  ebis.filter fun e => !notToTransfer.contains e

theorem not_transferred (ebis no : List Nat) (e : Nat) (h : e ∈ no) :
    e ∉ transferredBearers ebis no := by
  simp [transferredBearers, h]

/-- The answer to a request for the EPS PDN connection: rejected if the default bearer is in
the list, or if the target MME cannot support the session. -/
@[req "REQ-29502-5.2.2.6.1-016" "REQ-29502-5.2.2.6.1-039"
  "REQ-29502-5.2.2.6.1-040" "REQ-29502-5.2.2.6.1-041"]
def retrieveEps (defaultEbi : Nat) (ebis notToTransfer : List Nat) (mmeCanSupport : Bool) :
    Except (Nat × String) (List Nat) :=
  if notToTransfer.contains defaultEbi then .error (403, "DEFAULT_EBI_NOT_TRANSFERRED")
  else if !mmeCanSupport then .error (403, "TARGET_MME_CAPABILITY")
  else .ok (transferredBearers ebis notToTransfer)

/-- A target MME without User Plane integrity protection cannot take a session that needs it. -/
@[req "REQ-29502-5.2.2.6.1-042"]
def mmeSupports (needsUpIp mmeUpIp : Bool) : Bool := !needsUpIp || mmeUpIp

/-- The UP security policy is included when UE, MME and AMF support UP integrity protection
with EPS and the SMF enabled it. -/
@[req "REQ-29502-5.2.2.6.1-025"]
def includeUpPolicy (ueSupports mmeSupports amfSupports enabled : Bool) : Bool :=
  ueSupports && mmeSupports && amfSupports && enabled

/-- `forwardingInd` is true when downlink packets are buffered at the I-UPF and the complete
context is asked; the receiver then sets up a forwarding tunnel. -/
@[req "REQ-29502-5.2.2.6.1-021" "REQ-29502-5.2.2.6.1-022"]
def forwardingInd (complete buffered : Bool) : Bool := complete && buffered

/-- For an inter-PLMN V-SMF change, the old V-SMF does not hand over the information local to
its PLMN. -/
@[req "REQ-29502-5.2.2.6.1-023"]
def interPlmnChange (requestPlmn : Option String) (ownPlmn : String) : Bool :=
  requestPlmn.isSome && requestPlmn != some ownPlmn

/-- The anchor SMF tells I-SMF from V-SMF by the serving network of the request. -/
@[req "REQ-29502-5.2.2.6.1-024"]
def insertedIsVsmf (servingNetwork : Option String) (anchorPlmn : String) : Bool :=
  interPlmnChange servingNetwork anchorPlmn

/-- A `smfUri` or `hSmfUri` of the retrieved context prevails over a different one received from
the AMF in the Create SM Context request. -/
@[req "REQ-29502-5.2.2.6.1-026"]
def anchorUri (fromAmf : String) (inContext : Option String) : String := inContext.getD fromAmf

/-- HR-SBO information for the target V-SMF: identifiers it knows are sent alone, the others
with their offloading information. -/
@[req "REQ-29502-5.2.2.6.1-027" "REQ-29502-5.2.2.6.1-028"
  "REQ-29502-5.2.2.6.1-029" "REQ-29502-5.2.2.6.1-030"]
def offloadIdsKnown (ids stored : List String) : List String := ids.filter stored.contains

@[req "REQ-29502-5.2.2.6.1-031"]
def offloadInfoNew (infos : List (String × String)) (stored : List String) :
    List (String × String) :=
  infos.filter fun i => !stored.contains i.1

/-- The same split for the source I-SMF, leaving out preconfigured identifiers. -/
@[req "REQ-29502-5.2.2.6.1-032" "REQ-29502-5.2.2.6.1-033" "REQ-29502-5.2.2.6.1-034"]
def localOffloadInfoNew (infos : List (String × String)) (stored preconfigured : List String) :
    List (String × String) :=
  infos.filter fun i => !stored.contains i.1 && !preconfigured.contains i.1

theorem known_not_resent (infos : List (String × String)) (stored : List String)
    (i : String × String) (h : i.1 ∈ stored) : i ∉ offloadInfoNew infos stored := by
  simp [offloadInfoNew, h]

/-- What the target I-SMF or V-SMF does with `qosMonitoringInd` true. -/
inductive QosMonitoringAction where
  | selectUpfWithGpqm | activateGtpuPathMonitoring | activateQosFlowMonitoring
  deriving DecidableEq, Repr

@[req "REQ-29502-5.2.2.6.1-035" "REQ-29502-5.2.2.6.1-036"
  "REQ-29502-5.2.2.6.1-037" "REQ-29502-5.2.2.6.1-038"]
def qosMonitoringActions (ind pathMonitoringActive : Bool) : List QosMonitoringAction :=
  if ind then
    [.selectUpfWithGpqm] ++
      (if pathMonitoringActive then [] else [.activateGtpuPathMonitoring]) ++
      [.activateQosFlowMonitoring]
  else []

#guard qosMonitoringActions true false ==
  [.selectUpfWithGpqm, .activateGtpuPathMonitoring, .activateQosFlowMonitoring]

end FiveGLean.TS29502.Procedures
