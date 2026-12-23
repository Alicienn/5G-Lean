/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.213 clauses 23 and 24: on demand SIB1 and switching between PCell and SCell

Times and symbols are absolute indices.
-/

namespace FiveGLean.TS38213.OnDemandSib1

/-! ### On demand SIB1 (clause 23) -/

/-- On the second cell SIB1 need not be monitored, and a PRACH can be sent, when the SS/PBCH
block indicates `k_SSB` above 23 (FR1) or 11 (FR2) and the PRACH conditions hold. -/
@[req "REQ-38213-23-004" "REQ-38213-23-005" "REQ-38213-23-006" "REQ-38213-23-007"]
def prachAllowed (fr1 : Bool) (kSsb : Nat) (conditions : Bool) : Bool :=
  decide ((if fr1 then 23 else 11) < kSsb) && conditions

/-- The SIB1 window: `duration` slots, `offset` slots after the start of the RAR window. -/
@[req "REQ-38213-23-016"]
def sib1Window (rarStart offset duration slot : Nat) : Bool :=
  decide (rarStart + offset ≤ slot ∧ slot < rarStart + offset + duration)

/-- The window has exactly `duration` slots. -/
theorem sib1Window_length (r o d : Nat) :
    ((List.range (r + o + d)).filter (sib1Window r o d)).length = d := by
  have h : ∀ n, ((List.range n).filter (sib1Window r o d)).length = min (n - (r + o)) d := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.filter_append, List.length_append, ih]
      by_cases hs : sib1Window r o d n = true
      · have h1 : r + o ≤ n ∧ n < r + o + d := by
          simpa [sib1Window] using hs
        simp [hs]
        omega
      · have h1 : ¬(r + o ≤ n ∧ n < r + o + d) := by
          simpa [sib1Window] using hs
        simp [hs]
        omega
  rw [h]
  omega

/-- After the PRACH, SIB1 need not be monitored before the RAR with the matching RAPID. -/
@[req "REQ-38213-23-014" "REQ-38213-23-018"]
def sib1MonitoringRequired (rapidReceived : Bool) : Bool := rapidReceived

/-! ### Switching pattern (clause 24) -/

/-- The cell of a slot: the bitmap repeats, 0 for the PCell and 1 for the SCell, starting at
SFN 0. -/
@[req "REQ-38213-24-001" "REQ-38213-24-003" "REQ-38213-24-005" "REQ-38213-24-006"]
def onScell (pattern : List Bool) (slot : Nat) : Bool :=
  (pattern[slot % pattern.length]?).getD false

theorem onScell_periodic (p : List Bool) (s : Nat) : onScell p (s + p.length) = onScell p s := by
  simp [onScell]

/-- The pattern has 40 slots. -/
@[req "REQ-38213-24-007"]
def patternPeriod : Nat := 40

/-- A higher layer configured UL transmission is not sent when one of its symbols is in the
PCell-to-SCell switching gap or in an SCell slot. -/
@[req "REQ-38213-24-009" "REQ-38213-24-011" "REQ-38213-24-012" "REQ-38213-24-014"]
def pcellBlocked (symbols : List (Bool × Bool)) : Bool := symbols.any fun s => s.1 || s.2

/-- On the SCell the symbols of the SCell-to-PCell gap or of PCell slots are not received. -/
@[req "REQ-38213-24-010" "REQ-38213-24-013" "REQ-38213-24-015" "REQ-38213-24-016"]
def scellBlocked (symbols : List (Bool × Bool)) : Bool := symbols.any fun s => s.1 || !s.2

/-- A slot with symbols of one cell only, outside the gaps, is blocked on the other. -/
theorem blocked_disjoint (gap scell : Bool) :
    pcellBlocked [(gap, scell)] = false → scellBlocked [(gap, scell)] = true := by
  cases gap <;> cases scell <;> simp [pcellBlocked, scellBlocked]

end FiveGLean.TS38213.OnDemandSib1
