/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 5.3.3.7: the connection establishment failure report

What happens to `VarConnEstFailReport` and its list when T300 expires.
-/

namespace FiveGLean.TS38331.ConnEstFailReport

open FiveGLean.Spec

/-- The measurements of the failed cell that go with its identity. -/
structure FailedCellResults where
  trackingAreaCode : Nat := 0
  rsrp : Int := 0
  rsrq : Int := 0
  /-- SS/PBCH block index with its RSRP and RSRQ. -/
  ssb : List (Nat × Int × Int) := []
  deriving Repr, DecidableEq

structure Report where
  /-- PLMN, or SNPN in SNPN access mode. -/
  network : Nat
  cell : Nat
  results : FailedCellResults := {}
  fails : Nat := 0
  neighbours : List Nat := []
  perRa : List Nat := []
  deriving Repr, DecidableEq

structure Store where
  current : Option Report := none
  history : List Report := []
  deriving Repr, DecidableEq

structure Failure where
  network : Nat
  cell : Nat
  results : FailedCellResults := {}
  neighbours : List Nat := []
  perRa : List Nat := []
  multipleReports : Bool := false
  maxReports : Nat := 4
  deriving Repr, DecidableEq

/-- The former report joins the list when the failure is in another cell of the
same network and there is room. -/
@[req "REQ-38331-5.3.3.7-005" "REQ-38331-5.3.13.5-002"]
def archive (s : Store) (f : Failure) : List Report :=
  match s.current with
  | some r =>
    if f.multipleReports && r.network == f.network && r.cell != f.cell &&
        s.history.length < f.maxReports then s.history ++ [r]
    else s.history
  | none => s.history

/-- The counter restarts for another network or cell, and stops at 8. -/
@[req "REQ-38331-5.3.3.7-006" "REQ-38331-5.3.3.7-013" "REQ-38331-5.3.13.5-003"
  "REQ-38331-5.3.13.5-011"]
def counter (s : Store) (f : Failure) : Nat :=
  match s.current with
  | some r =>
    if r.network == f.network && r.cell == f.cell then
      (if r.fails < 8 then r.fails + 1 else r.fails)
    else 1
  | none => 1

@[req "REQ-38331-5.3.3.7-007" "REQ-38331-5.3.13.5-004"]
def pruneHistory (f : Failure) (history : List Report) : List Report :=
  if f.multipleReports && !history.any (·.network == f.network) then [] else history

/-- The current report is rebuilt from the failure; only the counter carries
over. -/
@[req "REQ-38331-5.3.3.7-008" "REQ-38331-5.3.3.7-011"]
def fresh (s : Store) (f : Failure) : Report :=
  { network := f.network, cell := f.cell, results := f.results, fails := counter s f,
    neighbours := f.neighbours, perRa := f.perRa }

/-- `networkIdentity` of the report. -/
inductive NetworkIdentity where
  | plmn (identity : Nat)
  | snpn (identity : Nat)
  deriving Repr, DecidableEq

/-- Outside SNPN access mode the report holds the PLMN identity that upper
layers selected from `plmn-IdentityInfoList`, in SNPN access mode the SNPN
identity they selected from `npn-IdentityInfoList`. -/
@[req "REQ-38331-5.3.3.7-009" "REQ-38331-5.3.3.7-010"]
def networkIdentity (snpnAccessMode : Bool) (selectedPlmn selectedSnpn : Nat) : NetworkIdentity :=
  if snpnAccessMode then .snpn selectedSnpn else .plmn selectedPlmn

#guard networkIdentity false 1 2 = .plmn 1
#guard networkIdentity true 1 2 = .snpn 2

def onFailure (s : Store) (f : Failure) : Store :=
  { current := some (fresh s f), history := pruneHistory f (archive s f) }

/-- The report kept after a failure describes the random access of that
failure. -/
@[req "REQ-38331-5.3.3.7-012"]
theorem per_ra_recorded (s : Store) (f : Failure) :
    (onFailure s f).current.map (·.perRa) = some f.perRa := rfl

theorem counter_bounded (s : Store) (f : Failure) (h : ∀ r ∈ s.current, r.fails ≤ 8) :
    counter s f ≤ 8 := by
  unfold counter
  split
  · next r k =>
    have := h r (by simp [k])
    split
    · split <;> omega
    · omega
  · omega

theorem history_bounded (s : Store) (f : Failure) (h : s.history.length ≤ f.maxReports) :
    (onFailure s f).history.length ≤ f.maxReports := by
  have a : (archive s f).length ≤ f.maxReports := by
    unfold archive
    split
    · split
      · next hc =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      · exact h
    · exact h
  simp only [onFailure, pruneHistory]
  split
  · simp
  · exact a

/-! ## Examples -/

#guard (onFailure {} { network := 1, cell := 2 }).current.map (·.fails) = some 1
#guard counter { current := some { network := 1, cell := 2, fails := 8 } }
  { network := 1, cell := 2 } = 8

end FiveGLean.TS38331.ConnEstFailReport
