/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 24.301 clauses 5.3.5, 5.3.6, 5.3.9 and 5.3.9A: periodic timers and congestion control

Computable model of the periodic tracking area updating timer, the network reachability timers,
the T3402 value and the mobility management and control plane data congestion control. Every
`@[req]` declaration cites at most four requirements, all of which it encodes.
-/

namespace FiveGLean.TS24301.Periodic

open FiveGLean.Spec

/-! ## The periodic tracking area updating timer in the UE -/

/-- The value received for T3412. -/
inductive Value where
  | deactivated
  | seconds (n : Nat)
  deriving DecidableEq, Repr

/-- A received value applies in all tracking areas of the list until a new one arrives. -/
@[req "REQ-24301-5.3.5-001"]
def storeValue (current : Value) : Option Value → Value
  | some v => v
  | none => current

/-- A deactivated or zero value means no periodic updating. -/
@[req "REQ-24301-5.3.5-002"]
def periodicActive : Value → Bool
  | .deactivated => false
  | .seconds n => n ≠ 0

/-- What the UE does when T3412 expires. -/
inductive Expiry where
  | localDetach
  | periodicTau
  | startT3423
  deriving DecidableEq, Repr

/-- The EMM-REGISTERED substates relevant to the expiry. -/
inductive Sub where
  | normalService
  | noCell
  | plmnSearch
  | updateNeeded
  | limitedService
  | other
  deriving DecidableEq, Repr

/-- The substates in which the expiry only starts T3423 (with ISR). -/
@[req "REQ-24301-5.3.5-008", req "REQ-24301-5.3.5-009", req "REQ-24301-5.3.5-010",
  req "REQ-24301-5.3.5-011"]
def postpones : Sub → Bool
  | .noCell | .plmnSearch | .updateNeeded | .limitedService => true
  | _ => false

/-- Expiry: local detach for an emergency attach, T3423 when T3346 runs or the substate
postpones, else the periodic procedure with the initial value restored. -/
@[req "REQ-24301-5.3.5-003", req "REQ-24301-5.3.5-005", req "REQ-24301-5.3.5-007"]
def onT3412 (emergencyAttach t3346Running : Bool) (s : Sub) : Expiry :=
  if emergencyAttach then .localDetach
  else if t3346Running || postpones s then .startT3423 else .periodicTau

/-- An emergency UE camping on a suitable cell may attach again. -/
@[req "REQ-24301-5.3.5-004"]
def mayReattach (suitableCell : Bool) : Bool := suitableCell

/-- With ISR both T3412 and T3312 are kept. -/
@[req "REQ-24301-5.3.5-006"]
def keptTimers (isr : Bool) : List String := if isr then ["T3412", "T3312"] else ["T3412"]

/-- Return to normal service before T3423 expires: update and stop T3423. -/
@[req "REQ-24301-5.3.5-012"]
def onNormalService (t3423Running : Bool) : Bool × Bool :=
  (t3423Running, false)

/-- Effects of the expiry of T3423: the TIN is set and the update is remembered. -/
structure T3423Effect where
  tinIsPtmsi : Bool
  tauPending : Bool
  deriving DecidableEq, Repr

/-- Expiry of T3423. -/
@[req "REQ-24301-5.3.5-013", req "REQ-24301-5.3.5-014"]
def onT3423 : T3423Effect := ⟨true, true⟩

/-- A combined attach without a cell at the expiry leads to a combined update with IMSI attach. -/
@[req "REQ-24301-5.3.5-015"]
def combinedWithImsiAttach (epsAndNonEps : Bool) (s : Sub) : Bool :=
  epsAndNonEps && s = .noCell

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

/-- Release of the signalling connection starts the reachability timers; the active timer only
with a granted T3324 and no emergency PDN connection. -/
@[req "REQ-24301-5.3.5-020", req "REQ-24301-5.3.5-024", req "REQ-24301-5.3.5-025",
  req "REQ-24301-5.3.5-026"]
def onRelease (m : Mme) (reachable : Nat) (t3324 : Option Nat) (emergency : Bool) : Mme :=
  { m with reachable := some reachable, active := if emergency then none else t3324 }

/-- A new signalling connection stops the three timers. -/
@[req "REQ-24301-5.3.5-021", req "REQ-24301-5.3.5-027", req "REQ-24301-5.3.5-029"]
def onConnect (m : Mme) : Mme := { m with reachable := none, active := none, implicit := false }

/-- Expiry of the mobile reachable timer: detach for an emergency UE, else paging stops and the
implicit detach timer starts. -/
@[req "REQ-24301-5.3.5-017", req "REQ-24301-5.3.5-019", req "REQ-24301-5.3.5-022"]
def onReachableExpiry (m : Mme) (emergency isr : Bool) : Mme :=
  if emergency then { m with reachable := none, detached := true }
  else { m with reachable := none, implicit := true, paging := m.paging && isr }

/-- The active timer expiry typically stops paging. -/
@[req "REQ-24301-5.3.5-028"]
def onActiveExpiry (m : Mme) : Mme := { m with active := none, paging := false }

/-- Implicit detach when the implicit detach timer runs out. -/
@[req "REQ-24301-5.3.5-023"]
def onImplicitExpiry (m : Mme) : Mme :=
  if m.implicit then { m with implicit := false, detached := true } else m

/-! ## T3402 -/

/-- A T3402 value applies until replaced; one from an ATTACH REJECT only when it was
integrity protected, and a new PLMN discards it. -/
@[req "REQ-24301-5.3.6-001", req "REQ-24301-5.3.6-002"]
def t3402After (current : Option Nat) (received : Option Nat) (inReject protected_ newPlmn : Bool) :
    Option Nat :=
  if newPlmn then none
  else match received with
    | some v => if inReject && !protected_ then current else some v
    | none => current

/-! ## Mobility management congestion control -/

/-- A mobility management request reaching the network. -/
inductive Request where
  | emergencyBearer
  | detach
  | pagingResponse
  | highPriorityAccess
  | emergencyIndicated
  | csfbEmergency
  | unavailabilityTau
  | subscribedApnAttach
  | ordinary
  deriving DecidableEq, Repr

/-- The requests the network should not reject. -/
@[req "REQ-24301-5.3.9-003", req "REQ-24301-5.3.9-004", req "REQ-24301-5.3.9-005",
  req "REQ-24301-5.3.9-006"]
def exemptBasic : Request → Bool
  | .emergencyBearer | .detach | .pagingResponse => true
  | _ => false

/-- The further exempt requests. -/
@[req "REQ-24301-5.3.9-007", req "REQ-24301-5.3.9-008", req "REQ-24301-5.3.9-009",
  req "REQ-24301-5.3.9-010"]
def exempt (r : Request) : Bool :=
  exemptBasic r || match r with
    | .highPriorityAccess | .emergencyIndicated | .csfbEmergency | .unavailabilityTau => true
    | _ => false

/-- The network may reject under overload or for a congested subscribed APN. -/
@[req "REQ-24301-5.3.9-001", req "REQ-24301-5.3.9-002", req "REQ-24301-5.3.9-011"]
def mayReject (overload apnCongested : Bool) (r : Request) : Bool :=
  !exempt r && (overload || (apnCongested && r = .subscribedApnAttach))

/-- Criteria for starting or stopping the subscribed APN based control. -/
@[req "REQ-24301-5.3.9-012", req "REQ-24301-5.3.9-013", req "REQ-24301-5.3.9-014"]
def apnControl (rate threshold : Nat) (management : Option Bool) : Bool :=
  management.getD (threshold < rate)

/-- The back-off value given in a reject, spread over UEs, possibly APN dependent. -/
@[req "REQ-24301-5.3.9-015", req "REQ-24301-5.3.9-016", req "REQ-24301-5.3.9-017"]
def t3346Value (base spread ueIndex apnExtra : Nat) : Nat :=
  base + apnExtra + ueIndex % (spread + 1)

/-- Remaining time of a back-off timer after switch off: `t1` left, `t` elapsed if known. -/
@[req "REQ-24301-5.3.9-019", req "REQ-24301-5.3.9-020", req "REQ-24301-5.3.9-021"]
def resume (t1 : Nat) : Option Nat → Option Nat
  | some t => if t < t1 then some (t1 - t) else none
  | none => some t1

/-- T3346 after switch on with the same USIM; a low priority request keeps the dual priority
handling. -/
@[req "REQ-24301-5.3.9-018", req "REQ-24301-5.3.9-022"]
def afterSwitchOn (sameUsim lowPriority dualPriority : Bool) (t1 : Nat) (t : Option Nat) :
    Option Nat × Bool :=
  if sameUsim then
    let r := resume t1 t
    (r, r.isSome && lowPriority && dualPriority)
  else (none, false)

/-- A new non-equivalent PLMN stops T3346 before mobility management there. -/
@[req "REQ-24301-5.3.9-023"]
def t3346OnNewPlmn (running equivalent : Bool) : Bool := running && equivalent

/-- A TAI change outside the list with T3346 running in EU1 leads to EU2 and attempting to
update. -/
@[req "REQ-24301-5.3.9-024"]
def onTaiChange (inList t3346Running updated : Bool) : Bool × Bool :=
  if !inList && t3346Running && updated then (false, true) else (updated, false)

/-! ## Control plane data congestion control -/

/-- The network includes T3448 when the control is active and the UE supports the timer. -/
@[req "REQ-24301-5.3.9A-001", req "REQ-24301-5.3.9A-002", req "REQ-24301-5.3.9A-003"]
def t3448Value (active ueSupports : Bool) (base spread ueIndex : Nat) : Option Nat :=
  if active && ueSupports then some (base + ueIndex % (spread + 1)) else none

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

/-- T3448 stops on deregistration, a new non-equivalent PLMN or switch off. -/
@[req "REQ-24301-5.3.9A-007"]
def t3448Keeps (running deregistered newPlmn switchOff : Bool) : Bool :=
  running && !(deregistered || newPlmn || switchOff)

end FiveGLean.TS24301.Periodic
