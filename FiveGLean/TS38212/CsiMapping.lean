/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38214.CsiPart2Omission

/-!
# TS 38.212 clauses 6.3.1.1.2 and 6.3.2.1.2: mapping CSI reports to UCI bit sequences

How the fields of several CSI reports are concatenated (Tables 6.3.1.1.2-11 to -14 on PUCCH,
6.3.2.1.2-5 to -7 on PUSCH): the first sequence takes part 1 of every report by priority, the
second sequence takes the wideband part (or group 0) of every report, then report by report the
even subbands and the odd subbands (or groups 1 and 2).

Theorems: every bit is mapped exactly once, the second sequence is the concatenation of the
priority levels of TS 38.214 clause 5.2.3, and therefore the omission procedure of that clause
always sends a prefix of it.
-/

namespace FiveGLean.TS38212.CsiMapping

open FiveGLean.TS38214.CsiPart2Omission (Pusch omitLevels omitLevels_prefix)

/-! ## Subband fields: even subbands first -/

/-- The elements at even positions (subbands are numbered from 0). -/
def evens {α : Type} : List α → List α
  | [] => []
  | [x] => [x]
  | x :: _ :: t => x :: evens t

/-- The elements at odd positions. -/
def odds {α : Type} (l : List α) : List α := evens l.tail

theorem flatten_evens_odds {α : Type} (l : List (List α)) :
    (evens l).flatten.length + (odds l).flatten.length = l.flatten.length := by
  induction l using evens.induct with
  | case1 => rfl
  | case2 x => simp [evens, odds]
  | case3 x y t ih =>
    have h : odds (x :: y :: t) = y :: odds t := by
      cases t with
      | nil => rfl
      | cons z u => rfl
    simp only [evens, h, List.flatten_cons, List.length_append]
    omega

/-- The subband fields of one report: per subband, the differential CQI of the second transport
block and the PMI field `X₂`. -/
structure Subbands where
  cqi2 : List (List Bool)
  pmi : List (List Bool)

/-- The fields of the even subbands: differential CQI, then PMI. -/
@[req "REQ-38212-6.3.1.1.2-864" "REQ-38212-6.3.1.1.2-865" "REQ-38212-6.3.2.1.2-1767"
  "REQ-38212-6.3.2.1.2-1768"]
def Subbands.even (s : Subbands) : List Bool := (evens s.cqi2).flatten ++ (evens s.pmi).flatten

/-- The fields of the odd subbands. -/
@[req "REQ-38212-6.3.1.1.2-866" "REQ-38212-6.3.1.1.2-867" "REQ-38212-6.3.2.1.2-1769"
  "REQ-38212-6.3.2.1.2-1770"]
def Subbands.odd (s : Subbands) : List Bool := (odds s.cqi2).flatten ++ (odds s.pmi).flatten

/-- Every subband field is mapped exactly once. -/
theorem Subbands.length_even_odd (s : Subbands) :
    s.even.length + s.odd.length = s.cqi2.flatten.length + s.pmi.flatten.length := by
  have h1 := flatten_evens_odds s.cqi2
  have h2 := flatten_evens_odds s.pmi
  simp only [Subbands.even, Subbands.odd, List.length_append]
  omega

/-! ## Reports -/

/-- Part 2 of a report: what is sent with all reports first, then the two parts that are sent
report by report. -/
structure Part2 where
  head : List Bool
  upper : List Bool
  lower : List Bool

/-- Part 2 with wideband and subband parts; with groups, `head`, `upper` and `lower` are groups
0, 1 and 2. -/
def Part2.ofSubbands (wideband : List Bool) (s : Subbands) : Part2 := ⟨wideband, s.even, s.odd⟩

/-- A CSI report: `part1` is the whole report when it is not of two parts. -/
structure Report where
  priority : Nat
  part1 : List Bool
  part2 : Option Part2

/-- Reports in increasing order of priority value. -/
@[req "REQ-38212-6.3.1.1.2-974" "REQ-38212-6.3.1.1.2-1001" "REQ-38212-6.3.2.1.2-1965"
  "REQ-38212-6.3.2.1.2-1998"]
def byPriority (rs : List Report) : List Report :=
  rs.mergeSort fun a b => decide (a.priority ≤ b.priority)

theorem byPriority_perm (rs : List Report) : (byPriority rs).Perm rs := List.mergeSort_perm _ _

theorem byPriority_sorted (rs : List Report) :
    (byPriority rs).Pairwise fun a b => a.priority ≤ b.priority := by
  have h := List.pairwise_mergeSort (le := fun a b : Report => decide (a.priority ≤ b.priority))
    (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) rs
  unfold byPriority
  exact h.imp fun h => by simpa using h

/-- The first UCI bit sequence (and the only one when no report is of two parts). -/
@[req "REQ-38212-6.3.1.1.2-966" "REQ-38212-6.3.1.1.2-968" "REQ-38212-6.3.1.1.2-971"
  "REQ-38212-6.3.2.1.2-1964"]
def firstSequence (rs : List Report) : List Bool := (byPriority rs).flatMap (·.part1)

/-- The priority levels of the second sequence: all heads, then `upper` and `lower` of each
report. -/
@[req "REQ-38212-6.3.1.1.2-987" "REQ-38212-6.3.1.1.2-993" "REQ-38212-6.3.2.1.2-1979"
  "REQ-38212-6.3.2.1.2-1988"]
def levels (rs : List Report) : List (List Bool) :=
  let p := (byPriority rs).filterMap (·.part2)
  p.flatMap (·.head) :: p.flatMap fun x => [x.upper, x.lower]

/-- The second UCI bit sequence. -/
@[req "REQ-38212-6.3.1.1.2-988" "REQ-38212-6.3.1.1.2-994"]
def secondSequence (rs : List Report) : List Bool := (levels rs).flatten

/-- The order of the reports does not change the length of the first sequence: each report
contributes its whole part 1 once. -/
theorem length_firstSequence (rs : List Report) :
    (firstSequence rs).length = (rs.map fun r => r.part1.length).sum := by
  unfold firstSequence
  rw [List.length_flatMap]
  exact ((byPriority_perm rs).map _).sum_nat

/-- Without two-part reports there is no second sequence. -/
theorem secondSequence_eq_nil (rs : List Report) (h : ∀ r ∈ rs, r.part2 = none) :
    secondSequence rs = [] := by
  have : (byPriority rs).filterMap (·.part2) = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro r hr
    exact h r ((byPriority_perm rs).mem_iff.1 hr)
  simp [secondSequence, levels, this]

/-- With `n` two-part reports there are `2n + 1` priority levels. -/
theorem length_levels (rs : List Report) :
    (levels rs).length = 2 * ((byPriority rs).filterMap (·.part2)).length + 1 := by
  have h : ∀ p : List Part2, (p.flatMap fun x => [x.upper, x.lower]).length = 2 * p.length := by
    intro p
    induction p with
    | nil => rfl
    | cons x t ih =>
      simp only [List.flatMap_cons, List.length_append, ih, List.length_cons, List.length_nil]
      omega
  simp only [levels, List.length_cons, h]

/-! ## Omission of part 2 (TS 38.214 clause 5.2.3) -/

/-- The omission procedure keeps whole levels, and what it keeps is a prefix of the second
sequence: no bit of the mapping has to move when low priority levels are dropped. -/
theorem omitted_sends_prefix (p : Pusch) (limit : Nat) (rs : List Report) :
    ∃ k, omitLevels p limit ((levels rs).map List.length) =
        ((levels rs).take k).map List.length ∧
      ((levels rs).take k).flatten <+: secondSequence rs := by
  have h := omitLevels_prefix p limit ((levels rs).map List.length)
  refine ⟨(omitLevels p limit ((levels rs).map List.length)).length, ?_, ?_⟩
  · rw [List.map_take]
    exact List.prefix_iff_eq_take.1 h
  · refine ⟨((levels rs).drop (omitLevels p limit ((levels rs).map List.length)).length).flatten,
      ?_⟩
    rw [secondSequence, ← List.flatten_append, List.take_append_drop]

end FiveGLean.TS38212.CsiMapping
