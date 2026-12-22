/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23122.Basic

/-!
# TS 23.122 clause 3.10: minimization of service interruption (MINT)

The configuration of disaster roaming (from the network and from the USIM), the
random wait timers before registering on a PLMN for disaster roaming and before
returning, and the end of the disaster condition. The selection of the PLMN
itself is in `FiveGLean.TS23122.Disaster`.

Status: formalized. Level target: N3 + N4.
-/

namespace FiveGLean.TS23122

open FiveGLean.Spec FiveGLean.TS23003

/-- MINT is an option of the MS and does not apply to SNPNs. -/
@[req "REQ-23122-3.10.1-001"]
def mintApplies (supported snpn : Bool) : Bool := supported && !snpn

/-- A CAG cell of a PLMN providing disaster roaming may be used when one of its
CAG-IDs is authorized. -/
@[req "REQ-23122-3.10.2-001"]
def cagCellForDisaster (authorized : Nat → Bool) (broadcast : List Nat) : Bool :=
  broadcast.any authorized

/-! ## Stored configuration -/

/-- One configuration value kept in the non-volatile memory of the ME, with the
SUPI it was stored with. -/
structure Stored3 (α : Type) where
  value : Option α := none
  supi : Option Nat := none
  deriving Repr

namespace Stored3

variable {α : Type}

/-- A value provided by the network (registration, configuration update or UE
parameters update). -/
@[req "REQ-23122-3.10.2-002" "REQ-23122-3.10.2-003" "REQ-23122-3.10.2-004"
  "REQ-23122-3.10.3-002"]
def provision (v : α) (s : Stored3 α) : Stored3 α := { s with value := some v }

/-- At insertion of a USIM the value of the USIM is copied when the ME has none
or it was stored for another SUPI. -/
@[req "REQ-23122-3.10.2-005" "REQ-23122-3.10.2-006" "REQ-23122-3.10.2-007"
  "REQ-23122-3.10.2-008"]
def usimInserted (s : Stored3 α) (supi : Nat) (usim : Option α) : Stored3 α :=
  match usim with
  | none => s
  | some v => if s.value.isNone || s.supi != some supi then { value := some v, supi := some supi }
    else s

/-- On a USAT REFRESH of the USIM value, the new value is copied. -/
@[req "REQ-23122-3.10.2-010" "REQ-23122-3.10.2-011" "REQ-23122-3.10.2-012"
  "REQ-23122-3.10.2-013"]
def refreshed (s : Stored3 α) (supi : Nat) (v : α) : Stored3 α :=
  { s with value := some v, supi := some supi }

/-- The same for the list of PLMNs to be used in disaster condition of the
HPLMN. -/
@[req "REQ-23122-3.10.2-009" "REQ-23122-3.10.2-014"]
theorem usimInserted_fresh (supi : Nat) (v : α) :
    (usimInserted {} supi (some v)).value = some v ∧ (refreshed {} supi v).value = some v :=
  ⟨rfl, rfl⟩

theorem usimInserted_same_supi (s : Stored3 α) (supi : Nat) (old new : α)
    (hv : s.value = some old) (hs : s.supi = some supi) :
    (usimInserted s supi (some new)).value = some old := by
  simp [usimInserted, hv, hs]

end Stored3

/-- Disaster roaming is performed only when the stored indication says it is
enabled. -/
@[req "REQ-23122-3.10.2-015" "REQ-23122-3.10.3-001" "REQ-23122-3.10.3-003"]
def disasterRoamingEnabled (indication : Option Bool) : Bool := indication == some true

theorem disabled_without_indication : disasterRoamingEnabled none = false := rfl

/-! ## Wait timers -/

/-- A wait range in seconds: `low ≤ high`. -/
structure WaitRange where
  low : Nat
  high : Nat
  deriving Repr

/-- A random number within the range, from an arbitrary draw. -/
def WaitRange.draw (r : WaitRange) (n : Nat) : Nat := r.low + n % (r.high - r.low + 1)

theorem WaitRange.draw_mem (r : WaitRange) (h : r.low ≤ r.high) (n : Nat) :
    r.low ≤ r.draw n ∧ r.draw n ≤ r.high := by
  have : n % (r.high - r.low + 1) < r.high - r.low + 1 := Nat.mod_lt n (Nat.succ_pos _)
  unfold WaitRange.draw
  omega

/-- Whether a disaster roaming wait timer is started: when a range is stored and
no valid access identity exempts the MS. -/
@[req "REQ-23122-3.10.2-016" "REQ-23122-3.10.3-004"]
def roamingWait (range : Option WaitRange) (exempt : Bool) (n : Nat) : Option Nat :=
  if exempt then none else range.map (·.draw n)

/-- Whether a disaster return wait timer is started on the PLMN previously with
disaster condition. -/
@[req "REQ-23122-3.10.2-021" "REQ-23122-3.10.3-009"]
def returnWait (range : Option WaitRange) (exempt : Bool) (n : Nat) : Option Nat :=
  if exempt then none else range.map (·.draw n)

/-- While a wait timer runs, only an emergency registration (or attach) may be
initiated in the selected PLMN. -/
@[req "REQ-23122-3.10.2-017" "REQ-23122-3.10.2-022" "REQ-23122-3.10.3-005"
  "REQ-23122-3.10.3-010"]
def mayRegisterWhileWaiting (running emergency : Bool) : Bool := !running || emergency

/-- An emergency registration does not stop a running wait timer. -/
@[req "REQ-23122-3.10.2-018" "REQ-23122-3.10.2-023" "REQ-23122-3.10.3-006"
  "REQ-23122-3.10.3-011"]
def timerKeptRunning (running _emergency : Bool) : Bool := running

/-- What the MS does when the wait timer expires (or none was started), still
camped on the selected PLMN. -/
inductive AfterWait where
  | registerNow
  | registerAfterEmergencyRelease
  | nothing
  deriving DecidableEq, Repr

@[req "REQ-23122-3.10.2-019" "REQ-23122-3.10.2-020" "REQ-23122-3.10.2-024"
  "REQ-23122-3.10.2-025"]
def afterWait (stillCamped emergencySession : Bool) : AfterWait :=
  if !stillCamped then .nothing
  else if emergencySession then .registerAfterEmergencyRelease
  else .registerNow

@[req "REQ-23122-3.10.3-007" "REQ-23122-3.10.3-008" "REQ-23122-3.10.3-012"
  "REQ-23122-3.10.3-013"]
theorem afterWait_emergency (camped : Bool) : afterWait camped true ≠ .registerNow := by
  cases camped <;> simp [afterWait]

/-! ## End of the disaster condition -/

/-- What the MS observes, for the end of a disaster condition. -/
structure DisasterEndCtx where
  registeredNon3gpp : Bool := false
  epdgPdn : Bool := false
  registeredAllowable : Bool := false
  registeredForDisaster : Bool := false
  /-- The selected cell no longer broadcasts the disaster indication nor the PLMN
  with disaster condition. -/
  cellStoppedAdvertising : Bool := false
  /-- Cause #11 or #13 received while registered for disaster roaming. -/
  rejectedCause : Bool := false
  /-- A mobility registration update made the MS registered for normal
  services. -/
  normalAfterUpdate : Bool := false
  emergencyOnly : Bool := false
  deriving Repr

/-- Whether the MS determines that the disaster condition has ended. -/
def disasterEnded (c : DisasterEndCtx) : Bool :=
  !c.emergencyOnly &&
  (c.registeredNon3gpp || c.epdgPdn ||
   (c.registeredAllowable && !c.registeredForDisaster) ||
   (!c.registeredForDisaster && c.cellStoppedAdvertising) ||
   (c.registeredForDisaster && (c.rejectedCause || c.normalAfterUpdate)))

/-- Registered for disaster roaming, the MS does not conclude from a cell that
stopped advertising the disaster. -/
theorem disasterRoaming_ignores_broadcast (c : DisasterEndCtx) (h1 : c.registeredForDisaster = true)
    (h2 : c.rejectedCause = false) (h3 : c.normalAfterUpdate = false)
    (h4 : c.registeredNon3gpp = false) (h5 : c.epdgPdn = false) : disasterEnded c = false := by
  simp [disasterEnded, h1, h2, h3, h4, h5]

end FiveGLean.TS23122
