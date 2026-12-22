/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.CIoT.Behaviour

/-!
# TS 23.501: power saving and high latency communication (clauses 5.31.7 and 5.31.8)
-/

namespace FiveGLean.TS23501.CIoT

open FiveGLean.Spec

/-! ## Clauses 5.31.7.1 and 5.31.7.2: MICO with extended DRX -/

/-- What the AMF may enable when both are requested. -/
@[req "REQ-23501-5.31.7.1-001"]
inductive Enabled where
  | micoActiveTime
  | mico
  | eDrx
  | both
  deriving DecidableEq, Repr

/-- An extended idle mode DRX configuration. -/
structure EDrx where
  cycle : Nat
  ptw : Nat
  deriving DecidableEq, Repr

/-- The AMF may answer with values other than requested, from subscription and
policy; without an accepted eDRX the UE uses regular DRX. -/
@[req "REQ-23501-5.31.7.2.1-001" "REQ-23501-5.31.7.2.1-005" "REQ-23501-5.31.7.2.1-006"
  "REQ-23501-5.31.7.2.1-007"]
def negotiatedDrx (request : Option EDrx) (amfAccepts : Bool) (subscribed : Option EDrx)
    (regular : Nat) : Nat ⊕ EDrx :=
  match request, amfAccepts with
  | some r, true => .inr (subscribed.getD r)
  | _, _ => .inl regular

theorem negotiatedDrx_rejected (r s g) : negotiatedDrx r false s g = .inl g := by
  cases r <;> rfl

/-- Delay-tolerant UEs ask for eDRX, sending the information element in each
registration while they want it; applications are aware of it. -/
@[req "REQ-23501-5.31.7.2.1-002" "REQ-23501-5.31.7.2.1-003" "REQ-23501-5.31.7.2.1-004"
  "REQ-23501-5.31.7.2.1-014"]
def includeEDrx (allDelayTolerant stillWanted : Bool) : Bool := allDelayTolerant && stillWanted

/-- NG-RAN may choose an inactive cycle longer than 10.24 s when the AMF
supports CN based mobile terminated handling, which buffers. -/
@[req "REQ-23501-5.31.7.2.1-008" "REQ-23501-5.31.7.2.1-009" "REQ-23501-5.31.7.2.1-010"]
def inactiveCycleAllowed (cnMtSupport : Bool) (cycleHundredthsSeconds : Nat) : Bool :=
  cnMtSupport || cycleHundredthsSeconds ≤ 1024

/-- With an emergency session regular DRX applies, eDRX can still be negotiated
and returns when the session is released. -/
@[req "REQ-23501-5.31.7.2.1-011" "REQ-23501-5.31.7.2.1-012" "REQ-23501-5.31.7.2.1-013"]
def activeDrx (emergencySession : Bool) (negotiated : Nat ⊕ EDrx) (regular : Nat) : Nat ⊕ EDrx :=
  if emergencySession then .inl regular else negotiated

theorem activeDrx_emergency (n r) : activeDrx true n r = .inl r := rfl

/-- H-SFNs are loosely synchronized from the GPS epoch with a configured
offset. -/
@[req "REQ-23501-5.31.7.2.2.2-001" "REQ-23501-5.31.7.2.2.2-002"]
def hyperFrame (gpsSeconds offset frameSeconds : Nat) : Nat := (gpsSeconds - offset) / frameSeconds

/-- With mixed eDRX support in the Registration Area the AMF pages at least once
in a Paging Time Window. -/
@[req "REQ-23501-5.31.7.2.3-001"]
def pagingAttempts (requested : Nat) (mixedSupport : Bool) : Nat :=
  if mixedSupport then max 1 requested else requested

/-- NG-RAN may ask the CN to handle MT communication for inactive eDRX UEs, and
the SMF may have the UPF report downlink data size. -/
@[req "REQ-23501-5.31.7.2.4-001" "REQ-23501-5.31.7.2.4-002"]
def reportDlSize (bufferingInUpf cnHandlingIndication : Bool) : Bool :=
  bufferingInUpf && cnHandlingIndication

/-! ## Clause 5.31.7.3: Extended Connected Time -/

/-- With pending downlink traffic the AMF keeps the UE connected at least for the
Extended Connected Time; the target gets it at handover. -/
@[req "REQ-23501-5.31.7.3-001" "REQ-23501-5.31.7.3-002" "REQ-23501-5.31.7.3-003"]
def mayRelease (now lastData inactivity extendedUntil : Nat) : Bool :=
  lastData + inactivity ≤ now && extendedUntil ≤ now

theorem mayRelease_after_ect (n l i e) (h : mayRelease n l i e = true) : e ≤ n := by
  simp only [mayRelease, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

/-! ## Clause 5.31.7.4: MICO Active Time -/

structure ActiveTime where
  value : Nat
  /-- When the timer was started, if running. -/
  startedAt : Option Nat := none
  deriving DecidableEq, Repr

/-- The AMF assigns an Active Time when the UE asks and MICO is allowed, without
an "all PLMN" registration area. -/
@[req "REQ-23501-5.31.7.4-001" "REQ-23501-5.31.7.4-002" "REQ-23501-5.31.7.4-005"
  "REQ-23501-5.31.7.4-006"]
def assignActiveTime (requested : Option Nat) (micoAllowed : Bool) (subscribed : Option Nat) :
    Option Nat :=
  if micoAllowed then requested.map fun r => subscribed.getD r else none

/-- The timer starts on CM-IDLE and is stopped on returning to CM-CONNECTED;
without a negotiated value MICO starts at once. -/
@[req "REQ-23501-5.31.7.4-007" "REQ-23501-5.31.7.4-008" "REQ-23501-5.31.7.4-009"
  "REQ-23501-5.31.7.4-010"]
def onIdle (a : Option ActiveTime) (now : Nat) : Option ActiveTime :=
  a.map fun t => { t with startedAt := some now }

def onConnected (a : Option ActiveTime) : Option ActiveTime :=
  a.map fun t => { t with startedAt := none }

/-- The UE is reachable for paging during the Active Time. -/
@[req "REQ-23501-5.31.7.4-003" "REQ-23501-5.31.7.4-004"]
def reachableForPaging (a : Option ActiveTime) (now : Nat) : Bool :=
  match a with
  | some ⟨v, some s⟩ => decide (now < s + v)
  | _ => false

theorem not_reachable_without_active_time (n) : reachableForPaging none n = false := rfl

theorem reachable_until (v s n) (h : n < s + v) :
    reachableForPaging (some ⟨v, some s⟩) n = true := by simp [reachableForPaging, h]

theorem unreachable_after (v s n) (h : s + v ≤ n) :
    reachableForPaging (some ⟨v, some s⟩) n = false := by
  simp [reachableForPaging, Nat.not_lt.mpr h]

/-! ## Clause 5.31.7.5: periodic registration and expected behaviour -/

inductive DownlinkExpectation where
  | none
  | scheduled (at_ : Nat)
  | unknown
  deriving DecidableEq, Repr

/-- MICO and the periodic registration timer follow the expected downlink
communication; the UE may ask for a timer suiting the latency it needs. -/
@[req "REQ-23501-5.31.7.5-001" "REQ-23501-5.31.7.5-002" "REQ-23501-5.31.7.5-003"]
def periodicTimer (e : DownlinkExpectation) (long requested now : Nat) : Nat :=
  match e with
  | .none => long
  | .scheduled t => min (t - now) long
  | .unknown => requested

/-- The UE performs the update before the scheduled downlink time. -/
theorem periodicTimer_before_schedule (t long r now) (h : now ≤ t) :
    now + periodicTimer (.scheduled t) long r now ≤ t := by
  simp only [periodicTimer]
  omega

/-- The strictly periodic registration timer. -/
structure StrictTimer where
  deadline : Nat
  period : Nat
  strict : Bool
  deriving DecidableEq, Repr

/-- Started when registration completes, neither stopped nor restarted by
connection changes; an indication is offered to supporting UEs. -/
@[req "REQ-23501-5.31.7.5-004" "REQ-23501-5.31.7.5-005" "REQ-23501-5.31.7.5-006"
  "REQ-23501-5.31.7.5-008"]
def startStrict (now period : Nat) (ueSupports amfGives : Bool) : StrictTimer :=
  ⟨now + period, period, ueSupports && amfGives⟩

def onConnectionChange (t : StrictTimer) (now period : Nat) (toIdle : Bool) : StrictTimer :=
  if t.strict || !toIdle then t else { t with deadline := now + period }

theorem strict_unchanged (t n p i) (h : t.strict = true) : onConnectionChange t n p i = t := by
  simp [onConnectionChange, h]

/-- Only on expiry in CM-IDLE is the periodic update performed; disabling MICO
disables the strict indication. -/
@[req "REQ-23501-5.31.7.5-007" "REQ-23501-5.31.7.5-009"]
def periodicUpdateDue (t : StrictTimer) (now : Nat) (idle : Bool) : Bool :=
  idle && decide (t.deadline ≤ now)

def disableMico (t : StrictTimer) : StrictTimer := { t with strict := false }

/-! ## Clause 5.31.8: high latency communication -/

/-- Where mobile terminated data waits. -/
@[req "REQ-23501-5.31.8-003"]
inductive Buffering where
  | upf
  | smf
  deriving DecidableEq, Repr

/-- High latency handling covers unreachable UEs in power saving or
discontinuous coverage; RedCap UEs may be rerouted to a supporting AMF. -/
@[req "REQ-23501-5.31.8-001" "REQ-23501-5.31.8-002"]
def rerouteRedCap (redCap wantsPowerSaving localPolicy : Bool) : Bool :=
  redCap && wantsPowerSaving && localPolicy

/-- Event subscriptions an AF may make, optionally with Idle Status
Indication. -/
@[req "REQ-23501-5.31.8-004" "REQ-23501-5.31.8-005" "REQ-23501-5.31.8-006"
  "REQ-23501-5.31.8-007"]
inductive MtEvent where
  | reachability (once : Bool)
  | availabilityAfterDdnFailure
  | dlDataDeliveryStatus
  deriving DecidableEq, Repr

def notifies : MtEvent → Bool → Bool → Bool
  | .reachability _, reachable, _ => reachable
  | .availabilityAfterDdnFailure, reachable, ddnFailed => reachable && ddnFailed
  | .dlDataDeliveryStatus, _, _ => true

theorem availability_needs_failure (r) : notifies .availabilityAfterDdnFailure r false = false := by
  simp [notifies]

/-- The AF may provide high latency parameters through the NEF; Extended
Connected Time behaves as in clause 5.31.7.3. -/
@[req "REQ-23501-5.31.8-008" "REQ-23501-5.31.8-009" "REQ-23501-5.31.8-010"]
def provisionedEct (af udm : Option Nat) : Option Nat := af <|> udm

end FiveGLean.TS23501.CIoT
