/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clauses 5.3.3.6, 5.3.3.7 and 5.3.18: T300 expiry, barring
alleviation beyond T302 and T303, and UL synchronisation on NTN

The T302 alleviation of the basic causes is in `EpcBarring.lean`.
-/

namespace FiveGLean.TS36331.T300Expiry

/-- The penalty applied to the failed cell in reselection. -/
inductive Offset
  | none
  | configured (value : Nat)
  | infinite
  deriving Repr, DecidableEq

/-- What is known when T300 expires. -/
structure Context where
  nbIot : Bool
  /-- `connEstFailOffset` of the system information. -/
  offset : Option Nat
  /-- The offset applies after `connEstFailCount` consecutive failures. -/
  supportsOffset : Bool
  txFailParams : Bool
  consecutive : Nat
  required : Nat
  deriving Repr, DecidableEq

/-- NB-IoT always penalises the cell, with the infinite value by default; other
UEs after enough consecutive failures. -/
@[req "REQ-36331-5.3.3.6-007" "REQ-36331-5.3.3.6-008" "REQ-36331-5.3.3.6-010"]
def qoffset (c : Context) : Offset :=
  if c.nbIot then
    match c.offset with
    | some v => .configured v
    | Option.none => .infinite
  else if c.supportsOffset && c.txFailParams && decide (c.required ≤ c.consecutive) then
    match c.offset with
    | some v => .configured v
    | Option.none => .none
  else .none

/-- Fewer failures leave the cell unpenalised. -/
theorem early_failures (c : Context) (h : c.nbIot = false) (hc : c.consecutive < c.required) :
    qoffset c = .none := by
  have : ¬ c.required ≤ c.consecutive := by omega
  simp [qoffset, h, this]

/-- The connection establishment failure report. -/
structure Report where
  plmn : Nat
  failedCell : Nat
  rsrp : Int
  rsrq : Int
  preambles : Nat
  contention : Bool
  maxPower : Bool
  location : Option (Nat × Option Nat)
  deriving Repr, DecidableEq

/-- The report replaces the stored one; NB-IoT stores none. -/
@[req "REQ-36331-5.3.3.6-011" "REQ-36331-5.3.3.6-012" "REQ-36331-5.3.3.6-013"
  "REQ-36331-5.3.3.6-014"]
def store (nbIot : Bool) (previous : Option Report) (now : Report) : Option Report :=
  if nbIot then previous else some now

/-- The random access fields and location are copied into the report. -/
@[req "REQ-36331-5.3.3.6-015" "REQ-36331-5.3.3.6-016" "REQ-36331-5.3.3.6-017"
  "REQ-36331-5.3.3.6-018"]
theorem stored_latest (p : Option Report) (r : Report) : store false p r = some r := rfl

/-- The last random access field. -/
@[req "REQ-36331-5.3.3.6-019"]
theorem nb_keeps (p : Option Report) (r : Report) : store true p r = p := rfl

/-- What happens to the request and the upper layers. -/
inductive Outcome
  | resumeFailureLeaveInactive
  | informUpperLayers
  deriving Repr, DecidableEq

/-- From RRC_INACTIVE the UE leaves it; otherwise upper layers are informed. -/
@[req "REQ-36331-5.3.3.6-020"]
def outcome (inactive : Bool) : Outcome :=
  if inactive then .resumeFailureLeaveInactive else .informUpperLayers

/-- Barring timers that have their own alleviation when they end. -/
inductive Barring
  | t303
  | t305
  | t306
  | t308
  | t395
  deriving Repr, DecidableEq

/-- When T302 ends: ACDC and disaster roaming alleviation unless their own timer
still runs. -/
@[req "REQ-36331-5.3.3.7-006" "REQ-36331-5.3.3.7-007"]
def onT302 (running : List Barring) : List Barring :=
  [.t308, .t395].filter fun t => !running.contains t

/-- When a cause timer ends, its alleviation is reported unless T302 runs. -/
@[req "REQ-36331-5.3.3.7-008" "REQ-36331-5.3.3.7-009" "REQ-36331-5.3.3.7-010"
  "REQ-36331-5.3.3.7-011"]
def onCauseEnd (t302Running : Bool) (t : Barring) : Option Barring :=
  if t302Running then none else some t

/-- T395 follows the same rule. -/
@[req "REQ-36331-5.3.3.7-012"]
theorem t395_blocked : onCauseEnd true .t395 = none := rfl

/-- UL synchronisation is lost on NTN: T318 runs while SIB31 is acquired. -/
structure Sync where
  lost : Bool
  t318 : Bool
  restored : Bool
  deriving Repr, DecidableEq

/-- Loss of synchronisation. -/
@[req "REQ-36331-5.3.18-002" "REQ-36331-5.3.18-003" "REQ-36331-5.3.18-004"]
def lose : Sync := ⟨true, true, false⟩

/-- Acquisition of SIB31, and SIB33 when the UE acquires it too. -/
@[req "REQ-36331-5.3.18-005" "REQ-36331-5.3.18-006" "REQ-36331-5.3.18-007"
  "REQ-36331-5.3.18-008"]
def acquired (needsSib33 sib31 sib33 : Bool) (s : Sync) : Sync :=
  if sib31 && (!needsSib33 || sib33) then ⟨false, false, true⟩
  else if sib31 then { s with restored := true }
  else s

/-- T318 runs until everything needed is acquired. -/
theorem waits_for_sib33 : (acquired true true false lose).t318 = true := rfl

end FiveGLean.TS36331.T300Expiry
