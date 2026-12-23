/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.214 clause 5.1: HARQ processes and overlapping PDSCHs

* HARQ process numbers of several PDSCHs scheduled by one DCI.
* Which semi-persistent PDSCHs of a slot are received when they overlap.
* Timing restrictions between a PDSCH and the next one of the same process or cell.
-/

namespace FiveGLean.TS38214.PdschHarq

/-! ### HARQ process numbers of multi-PDSCH scheduling -/

/-- The number of HARQ processes: the configured value, else 8. -/
@[req "REQ-38214-5.1-002"]
def processModulus (configured r17 : Option Nat) : Nat := (r17 <|> configured).getD 8

/-- At most 16 processes, or 32 with the capability. -/
@[req "REQ-38214-5.1-001"]
def processCountValid (capability32 : Bool) (n : Nat) : Bool :=
  decide (1 ≤ n ∧ n ≤ if capability32 then 32 else 16)

/-- The process numbers in the scheduled order. `true` marks a PDSCH that is received, one that
overlaps with no UL symbol (nor, if applicable, an invalid symbol type); only those take a
number and advance it. -/
@[req "REQ-38214-5.1-004" "REQ-38214-5.1-005" "REQ-38214-5.1-006" "REQ-38214-5.1-008"]
def assign (modulus : Nat) : Nat → List Bool → List (Option Nat)
  | _, [] => []
  | h, false :: t => none :: assign modulus h t
  | h, true :: t => some (h % modulus) :: assign modulus (h + 1) t

theorem length_assign (m h : Nat) (l : List Bool) : (assign m h l).length = l.length := by
  induction l generalizing h with
  | nil => rfl
  | cons b t ih => cases b <;> simp [assign, ih]

/-- The numbers given are consecutive modulo the number of processes. -/
theorem filterMap_assign (m h : Nat) (l : List Bool) :
    (assign m h l).filterMap id = (List.range (l.count true)).map fun k => (h + k) % m := by
  induction l generalizing h with
  | nil => simp [assign]
  | cons b t ih =>
    cases b with
    | false =>
      have e : (false :: t).count true = t.count true := by simp
      simp only [assign, List.filterMap_cons, id]
      rw [e]
      exact ih h
    | true =>
      have e : (true :: t).count true = t.count true + 1 := by simp
      simp only [assign, List.filterMap_cons, id]
      rw [e, List.range_succ_eq_map, List.map_cons, List.map_map, ih (h + 1)]
      simp only [Nat.add_zero, List.cons.injEq, true_and]
      apply List.map_congr_left
      intro k _
      simp only [Function.comp]
      congr 1
      omega

/-! ### Semi-persistent PDSCHs that overlap -/

/-- A PDSCH without PDCCH in a slot: its `sps-ConfigIndex` and the symbols it occupies. -/
structure Sps where
  index : Nat
  first : Nat
  last : Nat
  deriving DecidableEq, Repr

def Sps.overlaps (a b : Sps) : Bool := decide (a.first ≤ b.last ∧ b.first ≤ a.last)

/-- The candidate with the lowest configuration index. -/
def lowest : List Sps → Option Sps
  | [] => none
  | x :: t =>
    match lowest t with
    | some y => if y.index < x.index then some y else some x
    | none => some x

theorem lowest_mem (l : List Sps) (s : Sps) (h : lowest l = some s) : s ∈ l := by
  induction l generalizing s with
  | nil => cases h
  | cons x t ih =>
    unfold lowest at h
    split at h
    · rename_i y e
      split at h <;> cases h
      · exact List.mem_cons_of_mem _ (ih _ e)
      · exact List.mem_cons_self ..
    · cases h
      exact List.mem_cons_self ..

/-- Steps 1 to 3: receive the candidate of lowest index, drop everything that overlaps it, and
repeat while the number of PDSCHs per slot that the UE supports is not reached. -/
@[req "REQ-38214-5.1-095" "REQ-38214-5.1-097" "REQ-38214-5.1-099" "REQ-38214-5.1-100"]
def survivors : Nat → List Sps → List Sps
  | 0, _ => []
  | n + 1, q =>
    match lowest q with
    | none => []
    | some s => s :: survivors n (q.filter fun x => x != s && !s.overlaps x)

/-- Never more than the supported number of PDSCHs. -/
theorem length_survivors (n : Nat) (q : List Sps) : (survivors n q).length ≤ n := by
  induction n generalizing q with
  | zero => simp [survivors]
  | succ n ih =>
    unfold survivors
    split
    · simp
    · exact Nat.succ_le_succ (ih _)

/-- Every survivor is one of the activated PDSCHs of the slot. -/
theorem survivors_subset (n : Nat) (q : List Sps) : ∀ x ∈ survivors n q, x ∈ q := by
  induction n generalizing q with
  | zero => simp [survivors]
  | succ n ih =>
    intro x hx
    unfold survivors at hx
    split at hx
    · cases hx
    · rename_i s e
      cases List.mem_cons.mp hx with
      | inl h => subst h; exact lowest_mem q _ e
      | inr h => exact (List.mem_filter.mp (ih _ x h)).1

/-- The received PDSCHs do not overlap each other. -/
theorem survivors_disjoint (n : Nat) (q : List Sps) :
    (survivors n q).Pairwise fun a b => a.overlaps b = false := by
  induction n generalizing q with
  | zero => simp [survivors]
  | succ n ih =>
    unfold survivors
    split
    · simp
    · rename_i s _
      refine List.pairwise_cons.mpr ⟨?_, ih _⟩
      intro x hx
      have := (List.mem_filter.mp (survivors_subset n _ x hx)).2
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
      exact this.2

/-! ### Timing restrictions -/

/-- The symbols after an SI-RNTI PDSCH before which the UE need not decode its
retransmission. -/
@[req "REQ-38214-5.1-017"]
def siGap : Nat → Option Nat
  | 0 | 1 => some 13
  | 2 => some 20
  | 3 => some 24
  | 5 => some 96
  | 6 => some 192
  | _ => none

/-- A PDSCH scheduled by PDCCH wins over an overlapping semi-persistent one only when its PDCCH
ends `14 · 2^max(0, μ-3)` symbols before the earliest semi-persistent start. -/
@[req "REQ-38214-5.1-024"]
def dynamicOverridesSps (mu pdcchEnd spsStart : Nat) : Bool :=
  decide (pdcchEnd + 14 * 2 ^ (mu - 3) ≤ spsStart)

/-- With HARQ feedback the next PDSCH of a process starts after the HARQ-ACK; without it, at
least `T_proc,1` after the previous PDSCH. -/
@[req "REQ-38214-5.1-010" "REQ-38214-5.1-012"]
def nextPdschAllowed (feedback : Bool) (ackEnd pdschEnd tproc1 nextStart : Nat) : Bool :=
  if feedback then decide (ackEnd < nextStart) else decide (pdschEnd + tproc1 ≤ nextStart)

/-- A scheduled PDSCH: the end of its PDCCH, its symbols and its `coresetPoolIndex`. -/
structure Grant where
  pdcchEnd : Nat
  start : Nat
  stop : Nat
  pool : Nat
  deriving Repr

/-- Out-of-order scheduling is excluded within one `coresetPoolIndex`: a later PDCCH does not
schedule a PDSCH that starts before the earlier one ends. With the capability, different pool
indices may do so. -/
@[req "REQ-38214-5.1-015" "REQ-38214-5.1-066"]
def inOrder (outOfOrderCapability : Bool) (a b : Grant) : Bool :=
  (outOfOrderCapability && a.pool != b.pool) ||
    decide (a.pdcchEnd < b.pdcchEnd → a.stop < b.start)

/-- Different pool indices are unrestricted with the capability. -/
theorem inOrder_of_pool (a b : Grant) (h : a.pool ≠ b.pool) : inOrder true a b = true := by
  simp [inOrder, h]

/-! ### Tests -/

example : assign 8 6 [true, false, true, true] = [some 6, none, some 7, some 0] := by decide
example : survivors 2 [⟨3, 0, 3⟩, ⟨1, 2, 5⟩, ⟨2, 7, 9⟩] = [⟨1, 2, 5⟩, ⟨2, 7, 9⟩] := by decide
example : dynamicOverridesSps 1 10 24 = true := by decide

end FiveGLean.TS38214.PdschHarq
