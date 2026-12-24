/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 24.301 clause 5.6.2: paging procedure

Computable model of paging for EPS services with the S-TMSI (5.6.2.2.1) and the IMSI (5.6.2.2.2),
paging for CS fallback to the A/Gb or Iu mode (5.6.2.3) and paging for SMS (5.6.2.4). Every
`@[req]` declaration cites at most four requirements, all of which it encodes.
-/

namespace FiveGLean.TS24301.Paging

open FiveGLean.Spec

/-- A UE that is not attached ignores paging for EPS services; so does one attached for RLOS, and
one with a UE-initiated EMM specific or service request procedure ongoing. -/
@[req "REQ-24301-5.6.2.1-001", req "REQ-24301-5.6.2.2.1.3-001",
  req "REQ-24301-5.6.2.2.1.3-002", req "REQ-24301-5.6.2.2.1.1-033"]
def ignoresSTmsiPaging (attached rlos procedureOngoing : Bool) : Bool :=
  !attached || rlos || procedureOngoing

/-! ## 5.6.2.2.1.1 Initiation with the S-TMSI -/

/-- Stored paging restriction. -/
inductive Restriction where
  | none
  | all
  | exceptVoice
  | exceptPdn
  | exceptVoiceAndPdn
  deriving DecidableEq, Repr

/-- The basic condition to page a UE with the S-TMSI and CN domain indicator "PS". -/
@[req "REQ-24301-5.6.2.2.1.1-001", req "REQ-24301-5.6.2.2.1.1-002",
  req "REQ-24301-5.6.2.2.1.1-003", req "REQ-24301-5.6.2.2.1.1-004"]
def basicPaging (somethingPending connectionExists restricted : Bool) : Bool :=
  somethingPending && !connectionExists && !restricted

/-- Pending downlink user data. -/
structure Data where
  voice : Bool
  /-- Data is pending on a PDN connection that the restriction does not cover. -/
  unrestrictedPdn : Bool
  deriving DecidableEq, Repr

/-- Data is pending and all paging is restricted, or restricted except for voice. -/
@[req "REQ-24301-5.6.2.2.1.1-005", req "REQ-24301-5.6.2.2.1.1-006",
  req "REQ-24301-5.6.2.2.1.1-007"]
def dataPagingVoiceOnly : Restriction → Data → Bool
  | .all, _ => false
  | .exceptVoice, d => d.voice
  | _, _ => true

/-- Paging for data under any stored restriction. -/
@[req "REQ-24301-5.6.2.2.1.1-008", req "REQ-24301-5.6.2.2.1.1-009",
  req "REQ-24301-5.6.2.2.1.1-010"]
def dataPaging (r : Restriction) (d : Data) : Bool :=
  match r with
  | .exceptPdn => d.unrestrictedPdn
  | .exceptVoiceAndPdn => d.voice || d.unrestrictedPdn
  | _ => dataPagingVoiceOnly r d

/-- Pending downlink signalling. -/
structure Signalling where
  emm : Bool
  esmVoicePdn : Bool
  esmUnrestrictedPdn : Bool
  deriving DecidableEq, Repr

/-- Signalling paging when everything, or everything except voice, is restricted. -/
@[req "REQ-24301-5.6.2.2.1.1-011", req "REQ-24301-5.6.2.2.1.1-012",
  req "REQ-24301-5.6.2.2.1.1-013"]
def signallingPagingVoiceOnly : Restriction → Signalling → Bool
  | .all, _ => false
  | .exceptVoice, s => s.emm || s.esmVoicePdn
  | _, _ => true

/-- Signalling paging under any stored restriction. -/
@[req "REQ-24301-5.6.2.2.1.1-014", req "REQ-24301-5.6.2.2.1.1-015",
  req "REQ-24301-5.6.2.2.1.1-016", req "REQ-24301-5.6.2.2.1.1-017"]
def signallingPaging (r : Restriction) (s : Signalling) : Bool :=
  match r with
  | .exceptPdn => s.emm || s.esmUnrestrictedPdn
  | .exceptVoiceAndPdn => s.emm || s.esmVoicePdn || s.esmUnrestrictedPdn
  | _ => signallingPagingVoiceOnly r s

/-- Guard timer of a paging procedure. -/
inductive Timer where
  | t3413
  | t3415
  deriving DecidableEq, Repr

/-- The guard timer of the paging procedure. -/
@[req "REQ-24301-5.6.2.2.1.1-019"]
def timerFor (edrxAccepted emergencyPdn : Bool) : Timer :=
  if edrxAccepted && !emergencyPdn then .t3415 else .t3413

/-- What the EMM entity does to initiate the procedure. -/
structure Initiation where
  requestsLowerLayerToPage : Bool
  startsTimer : Timer
  deriving DecidableEq, Repr

/-- The EMM entity asks the lower layer to start paging and starts the guard timer. -/
@[req "REQ-24301-5.6.2.2.1.1-018"]
def initiatePaging (edrxAccepted emergencyPdn : Bool) : Initiation :=
  { requestsLowerLayerToPage := true, startsTimer := timerFor edrxAccepted emergencyPdn }

/-- A started T3415 is shorter than T3-RESPONSE. -/
@[req "REQ-24301-5.6.2.2.1.1-021"]
def validT3415 (t3415 t3Response : Nat) : Bool := t3415 < t3Response

/-- What the EMM entity gives the lower layer with the paging request. -/
structure PagingParameters where
  voiceServiceIndication : Bool
  csgList : Option (List Nat)
  pagingProbability : Option Nat
  deriving DecidableEq, Repr

/-- Parameters of the request. `wantsCsg` is the choice of the EMM entity to send the CSG list. -/
@[req "REQ-24301-5.6.2.2.1.1-020", req "REQ-24301-5.6.2.2.1.1-022",
  req "REQ-24301-5.6.2.2.1.1-023", req "REQ-24301-5.6.2.2.1.1-024"]
def parameters (voiceData voiceIndicationSupported wantsCsg emergencyPdn : Bool)
    (subscribedCsg expiredCsg : List Nat) (probability : Option Nat) : PagingParameters :=
  ⟨voiceData && voiceIndicationSupported,
    if wantsCsg && !emergencyPdn then some (subscribedCsg ++ expiredCsg) else none,
    probability⟩

/-! ## 5.6.2.2.1.1 Response of the UE -/

/-- How the UE responds to the paging indication. -/
inductive Response where
  | serviceRequest
  | trackingAreaUpdate
  | suspendedBehaviour
  deriving DecidableEq, Repr

/-- Actions of the UE upon a paging indication. -/
structure Reaction where
  stopsT3346 : Bool
  response : Response
  resumesConnection : Bool
  deriving DecidableEq, Repr

/-- Without control plane CIoT optimization the UE stops T3346, starts a service request or a
tracking area update and resumes a suspended connection. `update` states that an update is what
the UE starts. -/
@[req "REQ-24301-5.6.2.2.1.1-025", req "REQ-24301-5.6.2.2.1.1-026",
  req "REQ-24301-5.6.2.2.1.1-027"]
def reactionPlain (cpCiot update suspended : Bool) : Option Reaction :=
  if cpCiot then none
  else some ⟨true, if update then .trackingAreaUpdate else .serviceRequest, suspended⟩

/-- With control plane CIoT optimization the UE stops T3346 and starts a service request or a
tracking area update; a suspended connection follows 5.3.1.3. -/
@[req "REQ-24301-5.6.2.2.1.1-028", req "REQ-24301-5.6.2.2.1.1-029",
  req "REQ-24301-5.6.2.2.1.1-030", req "REQ-24301-5.6.2.2.1.1-031"]
def reactionCiot (cpCiot update suspended : Bool) : Option Reaction :=
  if cpCiot then
    some ⟨true,
      if update then .trackingAreaUpdate
      else if suspended then .suspendedBehaviour else .serviceRequest,
      false⟩
  else none

/-- A MUSIM UE may reject the paging with a service request when the network supports it. -/
@[req "REQ-24301-5.6.2.2.1.1-032", req "REQ-24301-5.6.2.3.1-011"]
def mayRejectPaging (networkSupportsReject musim declines : Bool) : Bool :=
  networkSupportsReject && musim && declines

/-! ## 5.6.2.2.1.1 Handling at the MME -/

/-- State of a paging procedure at the MME. -/
structure Mme where
  timer : Option Timer
  priority : Bool := false
  deriving DecidableEq, Repr

/-- An ongoing procedure started by the UE stops the paging timer and goes on. -/
@[req "REQ-24301-5.6.2.2.1.1-034"]
def onUeProcedure (m : Mme) : Mme := { m with timer := none }

/-- Messages that answer a paging. -/
inductive Answer where
  | attachRequest
  | tauRequest
  | serviceRequest
  | extendedServiceRequest
  | detachImsi
  | lowerLayerContextResume
  | lowerLayerPathSwitch
  deriving DecidableEq, Repr

/-- Whether the answer has been checked, and what else the MME knows about it. -/
structure Check where
  integrityOk : Bool
  emergencyPdn : Bool := false
  /-- Security mode control or authentication within the update succeeded. -/
  securityDone : Bool := false
  deriving DecidableEq, Repr

/-- An ATTACH REQUEST during paging is an abnormal case handled by 5.6.2.2.1.2. -/
@[req "REQ-24301-5.6.2.2.1.1-035"]
def isAbnormalAnswer : Answer → Bool
  | .attachRequest => true
  | _ => false

/-- The paging timer stops on a successfully checked response or a lower layer resume or path
switch indication. -/
@[req "REQ-24301-5.6.2.2.1.1-036"]
def stopsOnSuccess (a : Answer) (c : Check) : Bool :=
  c.integrityOk || a = .lowerLayerContextResume || a = .lowerLayerPathSwitch

/-- Otherwise it keeps running, except with an emergency PDN connection or after security has
succeeded within a tracking area update. -/
@[req "REQ-24301-5.6.2.2.1.1-037", req "REQ-24301-5.6.2.2.1.1-038",
  req "REQ-24301-5.6.2.2.1.1-039"]
def onAnswer (m : Mme) (a : Answer) (c : Check) : Mme :=
  if stopsOnSuccess a c || c.emergencyPdn || (a = .tauRequest && c.securityDone) then
    { m with timer := none }
  else m

/-- What the network does after a timer expiry. -/
inductive Expiry where
  | mayRepage
  | abortAndContinue
  deriving DecidableEq, Repr

/-- Expiry of T3413 allows a new paging; expiry of T3415 aborts it. -/
@[req "REQ-24301-5.6.2.2.1.1-040", req "REQ-24301-5.6.2.2.1.1-043"]
def onExpiry : Timer → Expiry
  | .t3413 => .mayRepage
  | .t3415 => .abortAndContinue

/-- The network pages with priority: it receives data or signalling for a priority bearer, an MT
SMS over NAS with MPS priority for messaging, or a Diameter MT SMS with an MPS DRMP value, and
local policy allows it. -/
def priorityDue (priorityBearer mtSmsMps diameterMtSmsMps localPolicyAllows : Bool) : Bool :=
  (priorityBearer || mtSmsMps || diameterMtSmsMps) && localPolicyAllows

/-- A network waiting for the answer to a paging without priority stops the timer and pages with
priority; without an ongoing paging it pages with priority. -/
@[req "REQ-24301-5.6.2.2.1.1-041", req "REQ-24301-5.6.2.2.1.1-042",
  req "REQ-24301-5.6.2.2.2-003", req "REQ-24301-5.6.2.2.2-004"]
def withPriority (m : Mme) (priorityBearer mtSmsMps diameterMtSmsMps localPolicyAllows : Bool)
    (timer : Timer) : Mme :=
  if priorityDue priorityBearer mtSmsMps diameterMtSmsMps localPolicyAllows &&
      !(m.timer.isSome && m.priority) then
    ⟨some timer, true⟩
  else m

/-! ## 5.6.2.2.1.2 Abnormal cases on the network side -/

/-- State of the paging procedure when an ATTACH REQUEST arrives. -/
inductive AttachProgress where
  | abort
  | progress
  deriving DecidableEq, Repr

/-- A checked ATTACH REQUEST aborts the paging; an unchecked one lets it progress until
authentication succeeds. -/
@[req "REQ-24301-5.6.2.2.1.2-001", req "REQ-24301-5.6.2.2.1.2-002",
  req "REQ-24301-5.6.2.2.1.2-003"]
def onAttachDuringPaging (integrityOk authenticationDone : Bool) : AttachProgress :=
  if integrityOk || authenticationDone then .abort else .progress

/-! ## 5.6.2.2.2 Paging with the IMSI -/

/-- Network decision to page with the IMSI, with its tracking area scope. -/
structure ImsiPaging where
  useImsi : Bool
  allTrackingAreas : Bool
  deriving DecidableEq, Repr

/-- EPS update status. -/
inductive UpdateStatus where
  | updated
  | notUpdated
  | roamingNotAllowed
  deriving DecidableEq, Repr

/-- The GMM parameters of TS 24.008. -/
inductive GmmParameter where
  | gmmState | gprsUpdateStatus | pTmsi | pTmsiSignature | rai | gprsCksn
  deriving DecidableEq, Repr

/-- UE registration state affected by a paging with the IMSI. -/
structure Ue where
  procedureOngoing : Bool
  t3346 : Bool
  bearers : List Nat
  attached : Bool
  lastTai : Option Nat
  taiList : List Nat
  guti : Option Nat
  ksiAsme : Option Nat
  status : UpdateStatus
  deregistered : Bool
  t3396 : Bool
  gmmHandled : List GmmParameter := []
  forbiddenListsIgnored : Bool := false
  deriving DecidableEq, Repr

/-- The UE aborts the procedure in progress, stops T3346, deactivates its bearers and detaches
locally. -/
@[req "REQ-24301-5.6.2.2.2-005", req "REQ-24301-5.6.2.2.2-006"]
def localDetach (u : Ue) : Ue :=
  { u with procedureOngoing := false, t3346 := false, bearers := [], attached := false }

/-- It then deletes its registration data and stops the T3396 timers. -/
@[req "REQ-24301-5.6.2.2.2-007", req "REQ-24301-5.6.2.2.2-008", req "REQ-24301-5.6.2.2.2-009"]
def deleteRegistration (u : Ue) : Ue :=
  { u with
    lastTai := none, taiList := [], guti := none, ksiAsme := none
    status := .notUpdated, deregistered := true, t3396 := false }

/-- Full effect of a paging with the IMSI. With A/Gb or Iu mode the GMM parameters are handled
too, and the following attach ignores the forbidden tracking area lists. -/
@[req "REQ-24301-5.6.2.2.2-010", req "REQ-24301-5.6.2.2.2-013"]
def onImsiPaging (u : Ue) (twoGOrThreeG : Bool) : Ue :=
  let d := deleteRegistration (localDetach u)
  { d with
    gmmHandled :=
      if twoGOrThreeG then
        [.gmmState, .gprsUpdateStatus, .pTmsi, .pTmsiSignature, .rai, .gprsCksn]
      else []
    forbiddenListsIgnored := true }

/-- Attach performed after the local detach. -/
inductive Attach where
  | eps
  | combined
  deriving DecidableEq, Repr

/-- A CS/PS mode 1 or 2 UE performs a combined attach. -/
@[req "REQ-24301-5.6.2.2.2-011", req "REQ-24301-5.6.2.2.2-012"]
def attachAfter (csPsMode : Bool) : Attach := if csPsMode then .combined else .eps

/-! ## 5.6.2.3 Paging for CS fallback -/

/-- The network may page for CS fallback a UE that is IMSI attached, unless the stored paging
restriction is "all" or "all except specified PDN connections". -/
@[req "REQ-24301-5.6.2.3.1-001", req "REQ-24301-5.6.2.3.1-002",
  req "REQ-24301-5.6.2.3.1-003", req "REQ-24301-5.6.2.3.1-004"]
def csPagingAllowed (imsiAttached : Bool) (r : Restriction) : Bool :=
  imsiAttached && r ≠ .all && r ≠ .exceptPdn

/-- CSG list of a CS fallback paging, with both the expired and the not expired subscriptions. -/
@[req "REQ-24301-5.6.2.3.1-005", req "REQ-24301-5.6.2.3.1-006"]
def csCsgList (wantsCsg emergencyPdn : Bool) (subscribedCsg expiredCsg : List Nat) :
    Option (List Nat) :=
  if wantsCsg && !emergencyPdn then some (subscribedCsg ++ expiredCsg) else none

/-- CS SERVICE NOTIFICATION, with the optional CS service parameters. -/
structure Notification where
  parameters : Option (List Nat)
  deriving DecidableEq, Repr

/-- With a connection, the MME notifies a mobile terminating CS service other than SMS over SGs
by a CS SERVICE NOTIFICATION. -/
@[req "REQ-24301-5.6.2.3.1-007", req "REQ-24301-5.6.2.3.1-008"]
def notify (connectionExists isSms : Bool) (params : Option (List Nat)) : Option Notification :=
  if connectionExists && !isSms then some ⟨params⟩ else none

/-- How the UE answers a CS paging indication. -/
structure CsReaction where
  update : Bool
  immediately : Bool
  asksUser : Bool
  deriving DecidableEq, Repr

/-- The UE answers with a service request or a combined update; at once in idle mode, and after
upper layer input when it asks for it in connected mode. -/
@[req "REQ-24301-5.6.2.3.1-009", req "REQ-24301-5.6.2.3.1-010",
  req "REQ-24301-5.6.2.3.1-012"]
def csReaction (update idle wantsUser : Bool) : CsReaction :=
  ⟨update, idle, !idle && wantsUser⟩

/-- A UE that asked for "SMS only" may ignore a CS notification or CS paging. -/
def mayIgnoreCs (requestedSmsOnly : Bool) : Bool := requestedSmsOnly

/-- What the MME does with a message received during a CS fallback paging. -/
inductive CsOutcome where
  | attach (p : AttachProgress)
  | progressUpdate
  | progressDetach
  deriving DecidableEq, Repr

/-- Abnormal cases of the CS paging that concern an ATTACH REQUEST. -/
@[req "REQ-24301-5.6.2.3.3-001", req "REQ-24301-5.6.2.3.3-002",
  req "REQ-24301-5.6.2.3.3-003"]
def csOnAttach (integrityOk authenticationDone : Bool) : CsOutcome :=
  .attach (onAttachDuringPaging integrityOk authenticationDone)

/-- A tracking area update or an IMSI or combined detach that answers the notification
progresses. -/
@[req "REQ-24301-5.6.2.3.3-004", req "REQ-24301-5.6.2.3.3-005"]
def csOnAnswer : Answer → Option CsOutcome
  | .tauRequest => some .progressUpdate
  | .detachImsi => some .progressDetach
  | _ => none

/-! ## 5.6.2.4 Paging for SMS -/

/-- UE registration relevant to an incoming SMS. -/
structure SmsUe where
  imsiAttachedNonEpsOrSmsOnly : Bool
  ciotSmsOnlyInNbS1 : Bool
  connectionExists : Bool
  restricted : Bool
  deriving DecidableEq, Repr

/-- The network pages for a mobile terminating SMS. -/
@[req "REQ-24301-5.6.2.4-001"]
def pagesForSms (u : SmsUe) : Bool :=
  (u.imsiAttachedNonEpsOrSmsOnly || u.ciotSmsOnlyInNbS1) && !u.connectionExists &&
    !u.restricted

/-- CN domain indicator. -/
inductive Domain where
  | ps
  | cs
  deriving DecidableEq, Repr

/-- The SMS paging message. -/
structure SmsPaging where
  domain : Domain
  timers : List Timer
  pagingProbability : Option Nat
  priority : Bool
  deriving DecidableEq, Repr

/-- The SMS paging uses the "PS" domain, no timer, the negotiated paging probability and priority
for an MPS SMS allowed by local policy. -/
@[req "REQ-24301-5.6.2.4-002", req "REQ-24301-5.6.2.4-003", req "REQ-24301-5.6.2.4-004",
  req "REQ-24301-5.6.2.4-005"]
def smsPaging (probability : Option Nat) (mps allowed : Bool) : SmsPaging :=
  ⟨.ps, [], probability, mps && allowed⟩

/-! ## Properties -/

/-- Nothing is paged while all paging is restricted. -/
theorem all_restricted_never_pages (d : Data) (s : Signalling) :
    dataPaging .all d = false ∧ signallingPaging .all s = false := ⟨rfl, rfl⟩

/-- A response that passes the integrity check always stops the paging timer. -/
theorem checked_answer_stops_timer (m : Mme) (a : Answer) (c : Check) (h : c.integrityOk = true) :
    (onAnswer m a c).timer = none := by
  simp [onAnswer, stopsOnSuccess, h]

/-- After a paging with the IMSI the UE has no identity left to answer with. -/
theorem imsi_paging_clears (u : Ue) (g : Bool) :
    (onImsiPaging u g).guti = none ∧ (onImsiPaging u g).attached = false := ⟨rfl, rfl⟩

end FiveGLean.TS24301.Paging
