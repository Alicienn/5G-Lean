/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36213.PucchTddF3

/-!
# TS 36.213 clause 10.1.3.2.3: TDD HARQ-ACK with PUCCH format 4

The fallbacks to format 1a/1b and channel selection are those of format 3. With more than 22
bits of HARQ-ACK, SR and periodic CSI the UE uses format 4, else format 3. Without the adaptive
codebook the resource is indicated as for format 3; with it, by the assignments of the latest
subframe with an assignment.
-/

namespace FiveGLean.TS36213.Pucch

/-! ### Without adaptive codebook (clause 10.1.3.2.3.1) -/

/-- What a UE with format 4 transmits. -/
inductive TddLarge where
  /-- A format 1a/1b transmission or channel selection, as with format 3. -/
  | fallback (choice : TddChoice)
  | fmt3
  | fmt4
deriving DecidableEq, Repr

/-- The format 3 choice, with format 4 above 22 bits. -/
@[req "REQ-36213-10.1.3.2.3.1-001" "REQ-36213-10.1.3.2.3.1-006" "REQ-36213-10.1.3.2.3.1-007"
  "REQ-36213-10.1.3.2.3.1-008"]
def tddFormat4Choice (bits : Nat) (base : TddChoice) : TddLarge :=
  if base = .fmt3 then (if 22 < bits then .fmt4 else .fmt3) else .fallback base

/-- Format 4 is used exactly when the fallbacks do not apply and there are more than 22
bits. -/
theorem tddFormat4Choice_fmt4 (bits : Nat) (base : TddChoice) :
    tddFormat4Choice bits base = .fmt4 ↔ base = .fmt3 ∧ 22 < bits := by
  unfold tddFormat4Choice
  by_cases h : base = .fmt3
  · by_cases h2 : 22 < bits <;> simp [h, h2]
  · simp [h]

/-- With two antenna ports, the format 1a/1b resource of port 1 follows that of port 0. -/
@[req "REQ-36213-10.1.3.2.3.1-002" "REQ-36213-10.1.3.2.3.1-003" "REQ-36213-10.1.3.2.3.1-004"
  "REQ-36213-10.1.3.2.3.1-005"]
theorem pdcchTddResource_port1 (nRbDl c bigM m nCce n1 : Nat) :
    pdcchTddResource nRbDl c bigM m nCce n1 1 = pdcchTddResource nRbDl c bigM m nCce n1 0 + 1 := by
  simp only [pdcchTddResource]
  omega

/-- The format 3 or 4 resource: the indication of the assignments, read in the configuration
of the format in use. -/
@[req "REQ-36213-10.1.3.2.3.1-009" "REQ-36213-10.1.3.2.3.1-011" "REQ-36213-10.1.3.2.3.1-013"
  "REQ-36213-10.1.3.2.3.1-015"]
def largeTddResource {α : Type} (bits : Nat) (format3 format4 : Fin 4 → α)
    (primary : List (Nat × Fin 4)) (secondary : List (Fin 4)) : Option α :=
  format3Resource (if 22 < bits then format4 else format3) primary secondary

/-- Assignments on secondary cells with one value give that configured resource. -/
@[req "REQ-36213-10.1.3.2.3.1-017" "REQ-36213-10.1.3.2.3.1-022" "REQ-36213-10.1.3.2.3.1-027"
  "REQ-36213-10.1.3.2.3.1-032"]
theorem largeTddResource_secondary {α : Type} (bits n : Nat) (a b : Fin 4 → α) (f : Fin 4) :
    largeTddResource bits a b [] (List.replicate (n + 1) f) =
      some (if 22 < bits then b f else a f) := by
  rw [largeTddResource, format3Resource_secondary]
  split <;> rfl

/-- On the primary cell, the assignments after the first one indicate the resource. -/
@[req "REQ-36213-10.1.3.2.3.1-018" "REQ-36213-10.1.3.2.3.1-020" "REQ-36213-10.1.3.2.3.1-023"
  "REQ-36213-10.1.3.2.3.1-025"]
theorem largeTddResource_primary {α : Type} (bits n : Nat) (a b : Fin 4 → α) (g f : Fin 4) :
    largeTddResource bits a b ((1, g) :: List.replicate (n + 1) (2, f)) [] =
      some (if 22 < bits then b f else a f) := by
  rw [largeTddResource, format3Resource_primary]
  split <;> rfl

/-- Disagreeing fields give no resource: the UE may assume they agree. -/
theorem tpcResource_disagree {α : Type} (c : Fin 4 → α) (f g : Fin 4) (h : f ≠ g)
    (l : List (Fin 4)) : tpcResource c (f :: g :: l) = none := by
  unfold tpcResource
  rw [ite_eq_right (by simp [h])]

/-- The same value on the PDCCH assignments of secondary cells. -/
@[req "REQ-36213-10.1.3.2.3.1-010" "REQ-36213-10.1.3.2.3.1-012" "REQ-36213-10.1.3.2.3.1-014"
  "REQ-36213-10.1.3.2.3.1-016"]
theorem largeTddResource_disagree_secondary {α : Type} (bits : Nat) (a b : Fin 4 → α)
    (f g : Fin 4) (h : f ≠ g) (l : List (Fin 4)) :
    largeTddResource bits a b [] (f :: g :: l) = none := by
  simp only [largeTddResource, format3Resource, ariFields, List.nil_append]
  exact tpcResource_disagree _ f g h l

/-- The same value on the primary assignments that indicate the resource. -/
@[req "REQ-36213-10.1.3.2.3.1-019" "REQ-36213-10.1.3.2.3.1-021" "REQ-36213-10.1.3.2.3.1-024"
  "REQ-36213-10.1.3.2.3.1-026"]
theorem largeTddResource_disagree_primary {α : Type} (bits : Nat) (a b : Fin 4 → α)
    (e f g : Fin 4) (h : f ≠ g) (l : List (Fin 4)) :
    largeTddResource bits a b [(1, e), (2, f), (2, g)] l = none := by
  simp only [largeTddResource, format3Resource, ariFields_first, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append]
  exact tpcResource_disagree _ f g h l

/-- The same value on primary and secondary assignments together. -/
@[req "REQ-36213-10.1.3.2.3.1-029" "REQ-36213-10.1.3.2.3.1-031" "REQ-36213-10.1.3.2.3.1-034"
  "REQ-36213-10.1.3.2.3.1-036"]
theorem largeTddResource_disagree_cells {α : Type} (bits : Nat) (a b : Fin 4 → α)
    (e f g : Fin 4) (h : f ≠ g) :
    largeTddResource bits a b [(1, e), (2, f)] [g] = none := by
  simp only [largeTddResource, format3Resource, ariFields_first, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append]
  exact tpcResource_disagree _ f g h []

/-- Format 3 (at most 22 bits) with the indications of the primary and secondary cells. -/
@[req "REQ-36213-10.1.3.2.3.1-028" "REQ-36213-10.1.3.2.3.1-030" "REQ-36213-10.1.3.2.3.1-033"
  "REQ-36213-10.1.3.2.3.1-035"]
theorem largeTddResource_format3 {α : Type} (bits : Nat) (h : bits ≤ 22) (a b : Fin 4 → α)
    (p : List (Nat × Fin 4)) (s : List (Fin 4)) :
    largeTddResource bits a b p s = format3Resource a p s := by
  unfold largeTddResource
  rw [ite_eq_right (show ¬22 < bits by omega)]

/-! ### With adaptive codebook (clause 10.1.3.2.3.2) -/

/-- The fallbacks with the adaptive codebook: a single primary assignment is one whose counter
DAI and total DAI are both 1. -/
@[req "REQ-36213-10.1.3.2.3.2-001" "REQ-36213-10.1.3.2.3.2-006" "REQ-36213-10.1.3.2.3.2-007"
  "REQ-36213-10.1.3.2.3.2-008"]
def tddAdaptiveChoice (sps secondary : Bool) (primary : List (Nat × Nat)) : TddChoice :=
  if secondary then .fmt3 else
    match sps, primary with
    | true, [] => .fmt1Sps
    | false, [(counter, total)] =>
      if counter == 1 && total == 1 then .fmt1Assignment else .fmt3
    | true, [(counter, total)] =>
      if counter == 1 && total == 1 then .selectionSps else .fmt3
    | _, _ => .fmt3

/-- A total DAI above 1 shows a missed assignment, so the UE does not fall back. -/
theorem tddAdaptiveChoice_total (sps : Bool) (counter total : Nat) (h : total ≠ 1) :
    tddAdaptiveChoice sps false [(counter, total)] = .fmt3 := by
  cases sps <;> simp [tddAdaptiveChoice, h]

/-- The smallest `k` with a detected assignment on any cell (the latest subframe), from the
detected assignments as `(k, TPC field)`. -/
def smallestK (detected : List (Nat × Fin 4)) : Option Nat := (detected.map (·.1)).min?

/-- The adaptive-codebook resource: from the fields of the assignments in subframe
`n - k_smallest` on any cell, with format 4 above 22 bits and format 3 otherwise. -/
@[req "REQ-36213-10.1.3.2.3.2-009" "REQ-36213-10.1.3.2.3.2-010" "REQ-36213-10.1.3.2.3.2-012"
  "REQ-36213-10.1.3.2.3.2-013"]
def adaptiveTddResource {α : Type} (bits : Nat) (format3 format4 : Fin 4 → α)
    (detected : List (Nat × Fin 4)) : Option α :=
  match smallestK detected with
  | some k => tpcResource (if 22 < bits then format4 else format3)
      ((detected.filter fun a => a.1 == k).map (·.2))
  | none => none

/-- Assignments of earlier subframes do not change the resource. -/
@[req "REQ-36213-10.1.3.2.3.2-011" "REQ-36213-10.1.3.2.3.2-014"]
theorem adaptiveTddResource_latest {α : Type} (bits k k' : Nat) (h : k < k') (a b : Fin 4 → α)
    (f g : Fin 4) :
    adaptiveTddResource bits a b [(k', g), (k, f)] = some (if 22 < bits then b f else a f) := by
  have hmin : smallestK [(k', g), (k, f)] = some k := by
    simp only [smallestK, List.map_cons, List.map_nil]
    rw [List.min?_eq_some_iff]
    constructor
    · simp
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      omega
  have hne : (k' == k) = false := by
    rw [beq_eq_false_iff_ne]
    omega
  simp only [adaptiveTddResource, hmin, List.filter_cons, hne, beq_self_eq_true,
    Bool.false_eq_true, ite_false, ite_true, List.filter_nil, List.map_cons, List.map_nil]
  have : ∀ c : Fin 4 → α, tpcResource c [f] = some (c f) := fun c => tpcResource_agree c f 0
  rw [this]
  split <;> rfl

/-- With the adaptive codebook the fallback to format 1a/1b uses the PDCCH resource of the
association set, or with eIMTA the resource of the two sets, as for format 3. -/
@[req "REQ-36213-10.1.3.2.3.2-002" "REQ-36213-10.1.3.2.3.2-003" "REQ-36213-10.1.3.2.3.2-004"]
def adaptiveFallbackPdcch (eimta : Bool) (nRbDl c : Nat) (kSet kPrime kA : List Nat)
    (k nCce n1 nA p : Nat) : Option Nat :=
  if eimta then eimtaPdcchResource nRbDl c kPrime kA k nCce n1 nA p
  else some (pdcchTddResource nRbDl c kSet.length (kSet.idxOf k) nCce n1 p)

/-- The EPDCCH fallback resource with the adaptive codebook. -/
@[req "REQ-36213-10.1.3.2.3.2-005"]
def adaptiveFallbackEpdcch (localized : Bool) (nEcce nRbEcce nPrime p : Nat) (prev : List Nat)
    (aro : Int) (start : Nat) : Int :=
  format3EpdcchResource localized nEcce nRbEcce nPrime p prev aro start

end FiveGLean.TS36213.Pucch
