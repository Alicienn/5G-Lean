/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 24.301 clauses 5.1, 5.5.4 to 5.5.6, 5.6.3, 5.6.4 and 5.7

Computable model of the remaining rules of the EMM states, the coordination with GMM and CS/PS
modes, the eCall inactivity procedure, the mandatory-only attach and tracking area update
messages, SMS and generic NAS transport and EMM STATUS. Every `@[req]` declaration cites at most
four requirements, all of which it encodes.
-/

namespace FiveGLean.TS24301.EmmExtra

open FiveGLean.Spec

/-! ## States -/

/-- The procedures a UE may start. -/
inductive Procedure where
  | attach
  | combinedAttach
  | trackingAreaUpdate
  | detach
  | pagingServiceRequest
  | eCall
  | testCall
  | cellReselection
  | plmnReselection
  | other
  deriving DecidableEq, Repr

/-- The states and substates with their own restrictions. -/
inductive Sub where
  /-- EMM-NULL. -/
  | null
  /-- EMM-DEREGISTERED. -/
  | deregistered
  /-- EMM-REGISTERED. -/
  | registered
  | eCallInactive
  | attemptingToUpdate
  | updateNeeded
  | noCell
  | attemptingToUpdateMm
  | imsiDetachInitiated
  | other
  deriving DecidableEq, Repr

/-- What the UE may start in each substate. -/
@[req "REQ-24301-5.1.3.2.3.9-001", req "REQ-24301-5.1.3.2.4.3-001",
  req "REQ-24301-5.1.3.2.4.6-001", req "REQ-24301-5.1.3.2.4.7-001"]
def mayInitiate (s : Sub) (p : Procedure) : Bool :=
  match s with
  | .null => false
  | .eCallInactive => p = .eCall || p = .testCall
  | .attemptingToUpdate => p = .trackingAreaUpdate || p = .detach
  | .updateNeeded => p = .trackingAreaUpdate || p = .detach || p = .pagingServiceRequest
  | .noCell => p = .cellReselection || p = .plmnReselection
  | _ => true

/-- No user data or signalling is exchanged in ATTEMPTING-TO-UPDATE; it is in
ATTEMPTING-TO-UPDATE-MM and IMSI-DETACH-INITIATED. -/
@[req "REQ-24301-5.1.3.2.4.3-002", req "REQ-24301-5.1.3.2.4.8-001",
  req "REQ-24301-5.1.3.2.4.9-001"]
def mayExchangeData (s : Sub) : Bool := s != .attemptingToUpdate

/-- What a registered UE may do. -/
structure Services where
  userData : Bool
  signalling : Bool
  replyToPaging : Bool
  deriving DecidableEq, Repr

/-- In EMM-REGISTERED the UE may exchange user data and signalling and reply to paging. -/
@[req "REQ-24301-5.1.3.2.2.4-001"]
def registeredServices (s : Sub) : Option Services :=
  if s = .registered then some ⟨true, true, true⟩ else none

/-- No EPS mobility management function is performed in EMM-NULL. -/
@[req "REQ-24301-5.1.3.2.2.1-001"]
def performsMmFunction (s : Sub) : Bool := s != .null

/-- A deregistered UE establishes an EMM context by attaching. -/
@[req "REQ-24301-5.1.3.2.2.2-001"]
def establish (s : Sub) (combined : Bool) : Option Procedure :=
  if s = .deregistered then some (if combined then .combinedAttach else .attach) else none

/-- What the MME answers. -/
@[req "REQ-24301-5.1.3.4.1-001", req "REQ-24301-5.1.3.4.1-002", req "REQ-24301-5.1.3.4.1-003"]
def mmeAnswers (contextDetached : Bool) : Procedure → Bool
  | .attach | .combinedAttach | .detach => true
  | .trackingAreaUpdate => contextDetached
  | _ => false

/-! ## Coordination between GMM and EMM -/

/-- The GMM substate. -/
inductive Gmm where
  | deregistered
  | noCell
  | normal
  deriving DecidableEq, Repr

/-- The EMM substate. -/
inductive Emm where
  | deregistered
  | normalService
  | noCellAvailable
  deriving DecidableEq, Repr

/-- The one common registration for GMM and EMM of a UE with both enabled, indicating whether it
is registered for packet services. -/
structure Reg where
  registered : Bool
  gmm : Gmm
  emm : Emm
  deriving DecidableEq, Repr

/-- A registration is consistent only if a UE that is not registered is in GMM-DEREGISTERED and
in EMM-DEREGISTERED. -/
@[req "REQ-24301-5.1.4-002"]
def Reg.consistent (r : Reg) : Bool :=
  r.registered || (r.gmm = .deregistered && r.emm = .deregistered)

/-- A successful attach in S1 mode gives GMM NO-CELL-AVAILABLE and EMM NORMAL-SERVICE, a
successful GPRS attach the other way round; without success the UE stays unregistered. -/
@[req "REQ-24301-5.1.4-003", req "REQ-24301-5.1.4-004"]
def afterAttach (success s1 : Bool) : Reg :=
  if !success then ⟨false, .deregistered, .deregistered⟩
  else if s1 then ⟨true, .noCell, .normalService⟩ else ⟨true, .normal, .noCellAvailable⟩

/-- Every registration after an attach is consistent. -/
theorem afterAttach_consistent (success s1 : Bool) : (afterAttach success s1).consistent = true := by
  cases success <;> cases s1 <;> rfl

/-- The states entered and the procedure initiated at an inter-system change to S1 mode without
an active PDP context. -/
structure Change where
  emm : Emm
  gmm : Gmm
  initiates : Procedure
  deriving DecidableEq, Repr

/-- The change to S1 mode with no active PDP context: without support of EMM-REGISTERED without
PDN connection by both sides, deregistered in EMM and GMM and attach; with it, EMM NORMAL-SERVICE,
GMM NO-CELL-AVAILABLE and a tracking area update. -/
@[req "REQ-24301-5.1.4-005", req "REQ-24301-5.1.4-006"]
def toS1 (pdpContextActive withoutPdnSupportedByBoth : Bool) : Option Change :=
  if pdpContextActive then none
  else some (if withoutPdnSupportedByBoth then ⟨.normalService, .noCell, .trackingAreaUpdate⟩
    else ⟨.deregistered, .deregistered, .attach⟩)

/-- With ISR both registrations and periodic timers are kept. -/
def keepsBoth (isr : Bool) : Bool := isr

/-! ## CS/PS modes -/

/-- The procedures used by CS/PS mode UEs. -/
inductive Combined where
  | combinedAttach
  | combinedUpdate
  | combinedDetach
  deriving DecidableEq, Repr

/-- A UE in CS/PS mode 1 or 2 combines the attach, the updates and the detach for non-EPS
services. -/
@[req "REQ-24301-5.1.5-001", req "REQ-24301-5.1.5-002", req "REQ-24301-5.1.5-003"]
def csPsProcedure (csPsMode attached detachingNonEps : Bool) : Option Combined :=
  if !csPsMode then none
  else if !attached then some .combinedAttach
  else if detachingNonEps then some .combinedDetach else some .combinedUpdate

/-- A UE in CS/PS mode 1 or 2 does not use MM timers of MM specific procedures on E-UTRAN unless
their reactivation is explicitly described. -/
@[req "REQ-24301-5.1.5-004"]
def usesMmTimer (csPsMode onEutran reactivationDescribed : Bool) : Bool :=
  !(csPsMode && onEutran) || reactivationDescribed

/-- A UE in CS/PS mode 1 or 2 does not react on E-UTRAN to the expiry of an already running MM
timer. -/
@[req "REQ-24301-5.1.5-005"]
def reactsToMmTimer (csPsMode onEutran reactivationDescribed : Bool) : Bool :=
  !(csPsMode && onEutran) || reactivationDescribed

/-- The eCall only UE moving to E-UTRAN transfers T3242 and T3243 to T3444 and T3445. -/
def onEcallMove (t3242 t3243 : Option Nat) : Option Nat × Option Nat := (t3242, t3243)

/-! ## eCall inactivity (clause 5.5.4) -/

/-- The facts that start the procedure. -/
structure Facts where
  inPlmnSearch : Bool
  inNoCell : Bool
  registered : Bool
  idle : Bool
  t3444Expired : Bool
  t3444Running : Bool
  t3445Expired : Bool
  t3445Running : Bool
  deriving DecidableEq, Repr

/-- The timer condition: one of them expired and the other not running, or both expired. -/
@[req "REQ-24301-5.5.4-004", req "REQ-24301-5.5.4-005", req "REQ-24301-5.5.4-006"]
def timersExpired (f : Facts) : Bool :=
  (f.t3444Expired && !f.t3445Running) || (f.t3445Expired && !f.t3444Running) ||
    (f.t3444Expired && f.t3445Expired)

/-- When the procedure starts. -/
@[req "REQ-24301-5.5.4-001", req "REQ-24301-5.5.4-002", req "REQ-24301-5.5.4-003"]
def starts (f : Facts) : Bool :=
  f.registered && !f.inPlmnSearch && !f.inNoCell && f.idle && timersExpired f

/-- The identities the procedure deletes. -/
inductive Identity where
  | guti
  | taiList
  | lastVisitedTai
  | equivalentPlmns
  | eksi
  deriving DecidableEq, Repr

/-- The stored items and state after the procedure. -/
structure After where
  keptTimers : List String
  attachAttemptCounter : Nat
  trackingAreaUpdatingAttemptCounter : Nat
  serviceRequestAttemptCounter : Nat
  deleted : List Identity
  handledFiveG : Bool
  eCallInactive : Bool
  deriving DecidableEq, Repr

/-- The actions: stop NAS timers except the listed ones, reset the attempt counters, delete the
identities, handle 5GMM parameters in single registration mode and enter eCALL-INACTIVE. -/
@[req "REQ-24301-5.5.4-007", req "REQ-24301-5.5.4-008", req "REQ-24301-5.5.4-009",
  req "REQ-24301-5.5.4-010"]
def actions (singleRegistration : Bool) : After :=
  { keptTimers := ["T3245", "TD", "TE", "TH", "PLMNs not allowed to operate",
      "LSP PLMNs not allowed to operate"]
    attachAttemptCounter := 0
    trackingAreaUpdatingAttemptCounter := 0
    serviceRequestAttemptCounter := 0
    deleted := [.guti, .taiList, .lastVisitedTai, .equivalentPlmns, .eksi]
    handledFiveG := singleRegistration
    eCallInactive := true }

/-- The final state. -/
@[req "REQ-24301-5.5.4-011"]
theorem actions_state (single : Bool) : (actions single).eCallInactive = true := rfl

/-! ## Mandatory only messages -/

/-- The content of a mandatory-only TRACKING AREA UPDATE REQUEST. -/
structure Tau where
  updateType : String
  eksi : Nat
  oldGuti : Nat
  optional : List String
  deriving DecidableEq, Repr

/-- Only mandatory IEs, "TA updating", the eKSI and the old GUTI. -/
@[req "REQ-24301-5.5.5-001", req "REQ-24301-5.5.5-002", req "REQ-24301-5.5.5-003",
  req "REQ-24301-5.5.5-005"]
def tauMessage (eksi guti : Nat) : Tau := ⟨"TA updating", eksi, guti, []⟩

/-- The security context that protects a message. -/
inductive Context where
  | currentEps
  deriving DecidableEq, Repr

/-- How a message is integrity protected and the uplink NAS COUNT after it. -/
structure Protection where
  context : Context
  uplinkCount : Nat
  deriving DecidableEq, Repr

/-- The TRACKING AREA UPDATE REQUEST and ATTACH REQUEST built for 5GMM are integrity protected
with the current EPS security context and increase the uplink NAS COUNT by one. -/
@[req "REQ-24301-5.5.5-004", req "REQ-24301-5.5.6-004"]
def protect (count : Nat) : Protection := ⟨.currentEps, count + 1⟩

/-- What building the TRACKING AREA UPDATE REQUEST for the change to N1 mode does to the UE. -/
structure Construction where
  procedureInitiated : Bool
  substate : Emm
  deriving DecidableEq, Repr

/-- In NO-CELL-AVAILABLE the tracking area updating procedure counts as not initiated and the UE
remains in that substate. -/
@[req "REQ-24301-5.5.5-006"]
def constructForN1 (substate : Emm) : Construction :=
  ⟨substate != .noCellAvailable, substate⟩

/-- The content of a mandatory-only ATTACH REQUEST. -/
structure Attach where
  attachType : String
  eksi : Nat
  identity : Nat
  networkCapability : List String
  container : String
  optional : List String
  deriving DecidableEq, Repr

/-- Only mandatory IEs, "EPS attach", the capability and an ESM DUMMY MESSAGE, with the eKSI and
the GUTI. -/
@[req "REQ-24301-5.5.6-001", req "REQ-24301-5.5.6-002", req "REQ-24301-5.5.6-006",
  req "REQ-24301-5.5.6-007"]
def attachMessage (eksi guti : Nat) (capability : List String) : Attach :=
  ⟨"EPS attach", eksi, guti, capability, "ESM DUMMY MESSAGE", []⟩

/-- The key identifier and the GUTI of the current context go into the ATTACH REQUEST. -/
@[req "REQ-24301-5.5.6-003", req "REQ-24301-5.5.6-005"]
def attachWithContext (currentEksi associatedGuti : Nat) (capability : List String) : Attach :=
  attachMessage currentEksi associatedGuti capability

/-! ## SMS over NAS -/

/-- SMS transport needs a combined or "SMS only" attach and connected mode; the UE forwards the
container to the SMS entity. -/
@[req "REQ-24301-5.6.3.1-001", req "REQ-24301-5.6.3.3-001"]
def smsForward (combinedOrSmsOnly connected : Bool) (container : List Nat) : Option (List Nat) :=
  if combinedOrSmsOnly && connected then some container else none

/-- The MME may discard an undelivered DOWNLINK NAS TRANSPORT message. -/
@[req "REQ-24301-5.6.3.5-001"]
def mayDiscardDownlink (delivered : Bool) : Bool := !delivered

/-- The dual priority case: a PDN connection without low access priority, while T3346 was started
for a request with low access priority. -/
@[req "REQ-24301-5.6.3.4-004"]
def smsDualPriorityException (dualPriority pdnWithoutLowPriority t3346FromLowPriority : Bool) :
    Bool :=
  dualPriority && pdnWithoutLowPriority && t3346FromLowPriority

/-- The exceptions under which UPLINK NAS TRANSPORT may be sent despite T3346. -/
@[req "REQ-24301-5.6.3.4-001", req "REQ-24301-5.6.3.4-002", req "REQ-24301-5.6.3.4-003"]
def mayUplinkUnderT3346 (t3346 ac11to15 emergencyPdn dualPriorityException : Bool) : Bool :=
  !t3346 || ac11to15 || emergencyPdn || dualPriorityException

/-- With T3447 running, a connected UE that attached without PDN connection sends only if it uses
AC 11 to 15 or a network initiated message was received. -/
@[req "REQ-24301-5.6.3.4-005", req "REQ-24301-5.6.3.4-006", req "REQ-24301-5.6.3.4-007"]
def mayUplinkUnderT3447 (t3447Running connected attachedWithoutPdn ac11to15
    networkSignalled : Bool) : Bool :=
  !(t3447Running && connected && attachedWithoutPdn) || ac11to15 || networkSignalled

/-! ## Generic NAS transport -/

/-- The message of generic transport. -/
structure Generic where
  containerType : Nat
  container : List Nat
  additional : Option (List Nat)
  deriving DecidableEq, Repr

/-- Only with EPS attach and in connected mode. -/
@[req "REQ-24301-5.6.4.1-001"]
def genericAllowed (epsAttached connected : Bool) : Bool := epsAttached && connected

/-- The application's container type and optional additional information, in either direction. -/
def generic (type : Nat) (container : List Nat) (additional : Option (List Nat)) : Generic :=
  ⟨type, container, additional⟩

/-- The receiver hands container, type and additional information to the application. -/
@[req "REQ-24301-5.6.4.2-003", req "REQ-24301-5.6.4.2-004", req "REQ-24301-5.6.4.3-003",
  req "REQ-24301-5.6.4.3-004"]
def deliver (m : Generic) : Nat × List Nat × Option (List Nat) :=
  (m.containerType, m.container, m.additional)

/-- With T3346 running, UPLINK GENERIC NAS TRANSPORT is sent only by a UE using AC 11 to 15,
with an emergency PDN connection, or in the dual priority case. -/
@[req "REQ-24301-5.6.4.4-001"]
def mayUplinkGenericUnderT3346 (t3346Running ac11to15 emergencyPdn dualPriorityException : Bool) :
    Bool :=
  !t3346Running || ac11to15 || emergencyPdn || dualPriorityException

/-- With T3447 running, a connected UE sends only if it uses AC 11 to 15, has an emergency PDN
connection or received a network initiated message. -/
@[req "REQ-24301-5.6.4.4-002", req "REQ-24301-5.6.4.4-003", req "REQ-24301-5.6.4.4-004",
  req "REQ-24301-5.6.4.4-005"]
def mayUplinkGenericUnderT3447 (t3447Running connected ac11to15 emergencyPdn
    networkSignalled : Bool) : Bool :=
  !(t3447Running && connected) || ac11to15 || emergencyPdn || networkSignalled

/-- The MME may discard an undelivered DOWNLINK GENERIC NAS TRANSPORT message. -/
@[req "REQ-24301-5.6.4.5-001"]
def mayDiscardGeneric (delivered : Bool) : Bool := !delivered

/-- An EMM STATUS message causes no state transition. -/
def onStatus (state : Nat) (_cause : Nat) : Nat := state

end FiveGLean.TS24301.EmmExtra
