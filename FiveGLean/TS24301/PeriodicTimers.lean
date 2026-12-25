/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.AreaLists

/-!
# TS 24.301 clauses 5.3.5, 5.3.6, 5.3.9 and 5.3.9A: periodic timers and congestion control

Computable model of the periodic tracking area updating timer, the network reachability timers,
the T3402 value and the mobility management and control plane data congestion control. Every
`@[req]` declaration cites at most four requirements, all of which it encodes.
-/

namespace FiveGLean.TS24301.Periodic

open FiveGLean.Spec
open FiveGLean.TS24301.Areas (Tai)

/-! ## The periodic tracking area updating timer in the UE -/

/-- The value received for T3412. -/
inductive Value where
  | deactivated
  | seconds (n : Nat)
  deriving DecidableEq, Repr

/-- The T3412 value that the UE applies in a tracking area of its TAI list: the newly received
one, else the one it has. -/
@[req "REQ-24301-5.3.5-001"]
def t3412In (taiList : List Tai) (current : Value) (received : Option Value) (tai : Tai) :
    Option Value :=
  if taiList.contains tai then some (received.getD current) else none

/-- A deactivated or zero value means no periodic updating. -/
@[req "REQ-24301-5.3.5-002"]
def periodicActive : Value → Bool
  | .deactivated => false
  | .seconds n => n ≠ 0

/-- The EMM-REGISTERED substates used by the clauses of this file. -/
inductive Substate where
  | normalService
  | noCell
  | plmnSearch
  | updateNeeded
  | limitedService
  | attemptingToUpdate
  | other
  deriving DecidableEq, Repr

/-- With ISR, T3412 expiring in one of these substates starts T3423. -/
@[req "REQ-24301-5.3.5-008", req "REQ-24301-5.3.5-009", req "REQ-24301-5.3.5-010",
  req "REQ-24301-5.3.5-011"]
def startsT3423InSubstate (isr t3412Expired : Bool) (s : Substate) : Bool :=
  isr && t3412Expired &&
    match s with
    | .noCell | .plmnSearch | .updateNeeded | .limitedService => true
    | _ => false

/-- What the UE does when T3412 expires. -/
structure Expiry where
  localDetach : Bool := false
  periodicTauDue : Bool := false
  delayedToNormalService : Bool := false
  t3412SetToInitial : Bool := false
  startT3423 : Bool := false
  deriving DecidableEq, Repr

/-- Expiry of T3412: an emergency UE detaches locally; another UE has a periodic update to do,
later when it is not in NORMAL-SERVICE, and with ISR starts T3423 when T3346 runs or the
substate asks for it. -/
@[req "REQ-24301-5.3.5-003", req "REQ-24301-5.3.5-005", req "REQ-24301-5.3.5-007"]
def onT3412 (attachedForEmergency isr t3346Running : Bool) (s : Substate) : Expiry :=
  if attachedForEmergency then { localDetach := true }
  else
    { periodicTauDue := true
      delayedToNormalService := s != .normalService
      t3412SetToInitial := true
      startT3423 := (isr && t3346Running) || startsT3423InSubstate isr true s }

/-- A UE locally detached from emergency services may attach again on a suitable cell. -/
@[req "REQ-24301-5.3.5-004"]
def mayReattach (locallyDetachedFromEmergency suitableCell : Bool) : Bool :=
  locallyDetachedFromEmergency && suitableCell

/-- The periodic update timers of a UE: T3412 for the MME and T3312 for the SGSN. -/
structure UpdateTimers where
  t3412 : Option Nat := none
  t3312 : Option Nat := none
  deriving DecidableEq, Repr

/-- A T3412 value from the MME: with ISR the T3312 of the SGSN is kept beside it, each timer with
its own value. -/
@[req "REQ-24301-5.3.5-006"]
def storeT3412 (isr : Bool) (value : Nat) (t : UpdateTimers) : UpdateTimers :=
  { t3412 := some value, t3312 := if isr then t.t3312 else none }

/-- The temporary identity used in the next update. -/
inductive Tin where
  | guti
  | ptmsi
  | ratRelatedTmsi
  deriving DecidableEq, Repr

/-- The UE side of T3423 and of the updates it remembers. -/
structure UeTimers where
  t3423Running : Bool := false
  tin : Tin := .guti
  tauMemorized : Bool := false
  imsiAttachMemorized : Bool := false
  deriving DecidableEq, Repr

/-- Expiry of T3423: the TIN is "P-TMSI" and the update is memorized. -/
@[req "REQ-24301-5.3.5-013"]
def onT3423Expiry (u : UeTimers) : UeTimers :=
  { u with t3423Running := false, tin := .ptmsi, tauMemorized := true }

/-- The two timers whose expiry without a cell matters for a UE with non-EPS services. -/
inductive ExpiredTimer where
  | t3412
  | t3423
  deriving DecidableEq, Repr

/-- A UE attached to EPS and non-EPS services remembers an expiry without a cell. -/
def onExpiryWithoutCell (epsAndNonEps : Bool) (t : ExpiredTimer) (s : Substate) (u : UeTimers) :
    UeTimers :=
  let u := match t with
    | .t3423 => onT3423Expiry u
    | .t3412 => u
  if epsAndNonEps && s == .noCell then { u with imsiAttachMemorized := true } else u

/-- The type of the tracking area updating that the memory asks for. -/
inductive UpdateType where
  | combinedTaLaWithImsiAttach
  deriving DecidableEq, Repr

/-- What the UE does on entering EMM-REGISTERED.NORMAL-SERVICE. -/
structure NormalServiceActions where
  ue : UeTimers
  initiateTau : Bool
  updateType : Option UpdateType
  deriving DecidableEq, Repr

/-- Entering NORMAL-SERVICE: the update is initiated when T3423 still runs or one is memorized,
and T3423 is stopped. -/
@[req "REQ-24301-5.3.5-012"]
def onNormalService (u : UeTimers) : NormalServiceActions :=
  { ue := { u with t3423Running := false, tauMemorized := false, imsiAttachMemorized := false }
    initiateTau := u.t3423Running || u.tauMemorized || u.imsiAttachMemorized
    updateType := if u.imsiAttachMemorized then some .combinedTaLaWithImsiAttach else none }

/-- After T3423 expired, the next entry into NORMAL-SERVICE initiates the update. -/
@[req "REQ-24301-5.3.5-014"]
theorem tau_after_t3423_expiry (u : UeTimers) :
    (onNormalService (onT3423Expiry u)).initiateTau = true := by
  simp [onNormalService, onT3423Expiry]

/-- After T3412 or T3423 expired without a cell, a UE attached to EPS and non-EPS services
initiates the combined update with IMSI attach on return to NORMAL-SERVICE. -/
@[req "REQ-24301-5.3.5-015"]
theorem imsi_attach_after_expiry_without_cell (t : ExpiredTimer) (u : UeTimers) :
    let a := onNormalService (onExpiryWithoutCell true t .noCell u)
    a.initiateTau = true ∧ a.updateType = some .combinedTaLaWithImsiAttach := by
  cases t <;> simp [onNormalService, onExpiryWithoutCell]

/-! ## The network reachability timers -/

/-- The mobile reachable timer: longer than T3412, equal to it for an emergency attach. -/
@[req "REQ-24301-5.3.5-016", req "REQ-24301-5.3.5-018"]
def reachableSeconds (t3412 margin : Nat) (emergency : Bool) : Nat :=
  if emergency then t3412 else t3412 + margin + 1

theorem reachable_longer (t margin : Nat) : t < reachableSeconds t margin false := by
  simp [reachableSeconds]; omega

/-- The MME's timers of one UE. -/
structure Mme where
  reachable : Option Nat
  active : Option Nat
  implicit : Bool
  detached : Bool
  paging : Bool
  deriving DecidableEq, Repr

/-- What the MME knows about the T3324 value it gave and the emergency services of the UE. -/
structure Grant where
  /-- T3324 value IE of the ATTACH ACCEPT or of the last TRACKING AREA UPDATE ACCEPT. -/
  t3324 : Option Nat
  attachedForEmergency : Bool
  emergencyPdnAtAccept : Bool
  emergencyPdnEstablishedSince : Bool
  deriving DecidableEq, Repr

/-- The value of the active timer: the T3324 value, unless emergency services are involved. -/
@[req "REQ-24301-5.3.5-024", req "REQ-24301-5.3.5-025"]
def activeTimerValue (g : Grant) : Option Nat :=
  if g.attachedForEmergency || g.emergencyPdnAtAccept || g.emergencyPdnEstablishedSince then none
  else g.t3324

/-- Release of the signalling connection resets and starts the two timers. -/
@[req "REQ-24301-5.3.5-020", req "REQ-24301-5.3.5-026"]
def onRelease (m : Mme) (reachable : Nat) (g : Grant) : Mme :=
  { m with reachable := some reachable, active := activeTimerValue g }

/-- A new signalling connection stops the three timers. -/
@[req "REQ-24301-5.3.5-021", req "REQ-24301-5.3.5-027", req "REQ-24301-5.3.5-029"]
def onConnect (m : Mme) : Mme := { m with reachable := none, active := none, implicit := false }

/-- Expiry of the mobile reachable timer: detach for an emergency UE, else paging stops without
ISR and the implicit detach timer starts. -/
@[req "REQ-24301-5.3.5-019", req "REQ-24301-5.3.5-022"]
def onReachableExpiry (m : Mme) (emergency isr : Bool) : Mme :=
  if emergency then { m with reachable := none, detached := true }
  else { m with reachable := none, implicit := true, paging := m.paging && isr }

/-- The active timer expiry typically stops paging. -/
def onActiveExpiry (m : Mme) : Mme := { m with active := none, paging := false }

/-- Implicit detach when the implicit detach timer runs out. -/
@[req "REQ-24301-5.3.5-023"]
def onImplicitExpiry (m : Mme) : Mme :=
  if m.implicit then { m with implicit := false, detached := true } else m

/-! ## T3402 -/

/-- The T3402 value that the UE holds. -/
inductive Stored where
  | default
  | fromAccept (seconds : Nat) (taiList : List Tai)
  | fromReject (seconds : Nat)
  deriving DecidableEq, Repr

/-- What can change the value. -/
inductive T3402Event where
  | accept (v : Value) (taiList : List Tai)
  | attachReject (v : Value) (integrityProtected : Bool)
  | newPlmnSelected
  deriving DecidableEq, Repr

/-- A value of an accept message other than "deactivated" is stored with its TAI list; one of a
protected ATTACH REJECT lasts until a protected new value or a new PLMN. -/
@[req "REQ-24301-5.3.6-002"]
def t3402After (s : Stored) : T3402Event → Stored
  | .accept (.seconds n) l => .fromAccept n l
  | .accept .deactivated _ => .default
  | .attachReject (.seconds n) true => .fromReject n
  | .attachReject .deactivated true => .default
  | .attachReject _ false =>
    match s with
    | .fromReject n => .fromReject n
    | _ => .default
  | .newPlmnSelected =>
    match s with
    | .fromReject _ => .default
    | s => s

/-- The value applied in a tracking area. -/
def t3402In (s : Stored) (tai : Tai) (defaultSeconds : Nat) : Nat :=
  match s with
  | .default => defaultSeconds
  | .fromAccept n l => if l.contains tai then n else defaultSeconds
  | .fromReject n => n

/-- The value of an accept message applies in every tracking area of the assigned list. -/
@[req "REQ-24301-5.3.6-001"]
theorem t3402_applies_in_list (s : Stored) (n d : Nat) (l : List Tai) (tai : Tai)
    (h : l.contains tai = true) : t3402In (t3402After s (.accept (.seconds n) l)) tai d = n := by
  simp [t3402After, t3402In, List.contains_iff_mem.1 h]

/-! ## Mobility management congestion control -/

/-- The mobility management message that reaches the network. -/
inductive Procedure where
  | attach
  | normalTau
  | periodicTau
  | detachRequest
  | serviceRequest
  deriving DecidableEq, Repr

/-- A mobility management signalling request and the circumstances of its sending. -/
structure MmRequest where
  procedure : Procedure
  forEmergencyBearerServices : Bool := false
  triggeredByPaging : Bool := false
  rrcHighPriorityAccessAc11to15 : Bool := false
  emergencyIndicatedByLowerLayers : Bool := false
  csfbEmergencyCall : Bool := false
  oneXCsfbEmergencyCall : Bool := false
  reportsUnavailabilityForDiscontinuousCoverage : Bool := false
  subscribedApns : List String := []
  deriving DecidableEq, Repr

/-- Whether the message is a tracking area updating request. -/
def Procedure.isTau : Procedure → Bool
  | .normalTau | .periodicTau => true
  | _ => false

/-- Emergency bearer services, DETACH REQUEST and requests triggered by paging should not be
rejected. -/
@[req "REQ-24301-5.3.9-004", req "REQ-24301-5.3.9-005", req "REQ-24301-5.3.9-006"]
def shouldNotRejectForService (r : MmRequest) : Bool :=
  r.forEmergencyBearerServices || r.procedure == .detachRequest ||
    ((r.procedure == .serviceRequest || r.procedure.isTau) && r.triggeredByPaging)

/-- Requests of the high priority access class, and attach or updating with emergency indicated
by the lower layers, should not be rejected. -/
@[req "REQ-24301-5.3.9-007", req "REQ-24301-5.3.9-008"]
def shouldNotRejectForAccess (r : MmRequest) : Bool :=
  r.rrcHighPriorityAccessAc11to15 ||
    ((r.procedure == .attach || r.procedure.isTau) && r.emergencyIndicatedByLowerLayers)

/-- Requests for an emergency fallback call, and updates reporting unavailability, should not be
rejected. -/
@[req "REQ-24301-5.3.9-009", req "REQ-24301-5.3.9-010"]
def shouldNotRejectForCallOrCoverage (r : MmRequest) : Bool :=
  r.csfbEmergencyCall || r.oneXCsfbEmergencyCall ||
    (r.procedure.isTau && r.reportsUnavailabilityForDiscontinuousCoverage)

/-- The whole list of requests that the network should not reject. -/
@[req "REQ-24301-5.3.9-003"]
def shouldNotReject (r : MmRequest) : Bool :=
  shouldNotRejectForService r || shouldNotRejectForAccess r || shouldNotRejectForCallOrCoverage r

/-- The network may reject under general overload, and an attach of a UE subscribed to an APN
whose congestion control is active. -/
@[req "REQ-24301-5.3.9-002", req "REQ-24301-5.3.9-011"]
def mayReject (generalOverload : Bool) (controlledApns : List String) (r : MmRequest) : Bool :=
  !shouldNotReject r &&
    (generalOverload || (r.procedure == .attach && r.subscribedApns.any controlledApns.contains))

/-- The criteria of the subscribed APN based control for one APN. -/
structure ApnCriteria where
  messageRate : Nat
  startThreshold : Nat
  stopThreshold : Nat
  managementStart : Bool := false
  managementStop : Bool := false
  deriving DecidableEq, Repr

/-- The network may start the control: the rate exceeds its threshold or management sets it. -/
@[req "REQ-24301-5.3.9-012", req "REQ-24301-5.3.9-013", req "REQ-24301-5.3.9-014"]
def mayStartApnControl (c : ApnCriteria) : Bool :=
  c.startThreshold < c.messageRate || c.managementStart

/-- The network may stop the control: the rate falls below its threshold or management ends it. -/
@[req "REQ-24301-5.3.9-012", req "REQ-24301-5.3.9-013", req "REQ-24301-5.3.9-014"]
def mayStopApnControl (c : ApnCriteria) : Bool :=
  c.messageRate < c.stopThreshold || c.managementStop

/-- The reject messages that can carry T3346. -/
inductive MmReject where
  | attachReject
  | tauReject
  | serviceReject
  deriving DecidableEq, Repr

/-- The T3346 value of a reject message: while the congestion control is active, the network may
include one; `includes` is its choice. -/
@[req "REQ-24301-5.3.9-015"]
def t3346InReject (_message : MmReject) (controlActive includes : Bool) (value : Nat) :
    Option Nat :=
  if controlActive && includes then some value else none

/-- A back-off value for the UE of this index, spread over `spread` values above the base. -/
def spreadValue (base spread ueIndex : Nat) : Nat := base + ueIndex % spread

/-- The T3346 value for a UE and an APN: the base may depend on the APN. -/
@[req "REQ-24301-5.3.9-017"]
def t3346Selected (base : String → Nat) (apn : String) (spread ueIndex : Nat) : Nat :=
  spreadValue (base apn) spread ueIndex

/-- UEs with different indexes within the spread get different T3346 values. -/
@[req "REQ-24301-5.3.9-016"]
theorem t3346_not_synchronised (base : String → Nat) (apn : String) (spread i j : Nat)
    (hi : i < spread) (hj : j < spread) (h : i ≠ j) :
    t3346Selected base apn spread i ≠ t3346Selected base apn spread j := by
  simp [t3346Selected, spreadValue, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj, h]

/-- What is known at switch off about a running T3346. -/
structure AtSwitchOff where
  /-- `t1`, the time left until T3346 expires; `none` when it is not running. -/
  remaining : Option Nat
  /-- Started due to a NAS request with the low priority indicator set to "MS is configured for
  NAS signalling low priority". -/
  startedByLowPriorityRequest : Bool
  deriving DecidableEq, Repr

/-- What is known when the UE is switched on again. -/
structure AtSwitchOn where
  sameUsim : Bool
  /-- `t`, the time elapsed since switch off; `none` when the UE cannot determine it. -/
  elapsed : Option Nat
  dualPriority : Bool
  deriving DecidableEq, Repr

/-- The restarted timer. -/
structure Restart where
  value : Nat
  dualPriorityHandling : Bool
  deriving DecidableEq, Repr

/-- T3346 after switch on with the same USIM: restarted with `t1 - t`, or with `t1` when `t` is
unknown; a low priority origin keeps the dual priority handling. -/
@[req "REQ-24301-5.3.9-018", req "REQ-24301-5.3.9-020", req "REQ-24301-5.3.9-021",
  req "REQ-24301-5.3.9-022"]
def t3346AtSwitchOn (off : AtSwitchOff) (now : AtSwitchOn) : Option Restart :=
  match off.remaining with
  | none => none
  | some t1 =>
    if !now.sameUsim then none
    else
      let time := match now.elapsed with
        | none => some t1
        | some t => if t < t1 then some (t1 - t) else none
      time.map fun v => ⟨v, off.startedByLowPriorityRequest && now.dualPriority⟩

/-- A UE in a new PLMN that is not equivalent stops T3346 when it initiates mobility
management there. -/
@[req "REQ-24301-5.3.9-023"]
def stopsT3346 (running enteredNewPlmn newPlmnEquivalent initiatingMm : Bool) : Bool :=
  running && enteredNewPlmn && !newPlmnEquivalent && initiatingMm

/-- The EPS update status. -/
inductive UpdateStatus where
  | eu1Updated
  | eu2NotUpdated
  | eu3RoamingNotAllowed
  deriving DecidableEq, Repr

/-- The update status and the registered substate. -/
structure Registration where
  status : UpdateStatus
  substate : Substate
  deriving DecidableEq, Repr

/-- A change to a TAI outside the list while T3346 runs, in EU1: EU2 and attempting to
update. -/
@[req "REQ-24301-5.3.9-024"]
def onTaiChange (newTaiInList t3346Running : Bool) (r : Registration) : Registration :=
  if !newTaiInList && t3346Running && r.status == .eu1Updated then
    ⟨.eu2NotUpdated, .attemptingToUpdate⟩
  else r

/-! ## Control plane data congestion control -/

/-- The downlink messages of the network that can carry T3448. -/
inductive Downlink where
  | attachAccept
  | tauAccept
  | serviceAccept
  | serviceReject
  | other
  deriving DecidableEq, Repr

/-- What the network does about T3448 in one message. -/
structure Informed where
  valueIe : Option Nat
  /-- Stored back-off time per UE. -/
  stored : List (Nat × Nat)
  deriving DecidableEq, Repr

/-- With the control active and the timer supported, the value goes in the four messages and is
stored for the UE. -/
@[req "REQ-24301-5.3.9A-002"]
def informT3448 (controlActive ueSupports : Bool) (m : Downlink) (ue value : Nat)
    (stored : List (Nat × Nat)) : Informed :=
  if controlActive && ueSupports && m != .other then ⟨some value, (ue, value) :: stored⟩
  else ⟨none, stored⟩

/-- Where local policy allows, the network need not include T3448 for a UE of AC 11 to 15. -/
@[req "REQ-24301-5.3.9A-008"]
def mayOmitT3448 (policyAllows configuredForAc11to15 : Bool) : Bool :=
  policyAllows && configuredForAc11to15

/-- The T3448 value of a UE. -/
def t3448Selected (base spread ueIndex : Nat) : Nat := spreadValue base spread ueIndex

/-- UEs with different indexes within the spread get different T3448 values. -/
@[req "REQ-24301-5.3.9A-003"]
theorem t3448_not_synchronised (base spread i j : Nat) (hi : i < spread) (hj : j < spread)
    (h : i ≠ j) : t3448Selected base spread i ≠ t3448Selected base spread j := by
  simp [t3448Selected, spreadValue, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj, h]

/-- The network may reject user data while the stored back-off runs, never for AC 11 to 15
where local policy allows. -/
@[req "REQ-24301-5.3.9A-004", req "REQ-24301-5.3.9A-005"]
def mayRejectData (backoffRunning ac11to15 policyAllows : Bool) : Bool :=
  backoffRunning && !(ac11to15 && policyAllows)

/-- While T3448 runs an idle UE does not send data over the control plane, except exception
data. -/
@[req "REQ-24301-5.3.9A-006"]
def mayUseControlPlane (t3448Running idle exceptionAllowed exceptional : Bool) : Bool :=
  !(t3448Running && idle) || (exceptionAllowed && exceptional)

/-- Whether T3448 keeps running: it stops on deregistration, in a new PLMN that is not
equivalent, or on switch off. -/
@[req "REQ-24301-5.3.9A-007"]
def t3448Keeps (running enteredDeregistered enteredNewPlmn newPlmnEquivalent switchedOff : Bool) :
    Bool :=
  running && !(enteredDeregistered || (enteredNewPlmn && !newPlmnEquivalent) || switchedOff)

end FiveGLean.TS24301.Periodic
