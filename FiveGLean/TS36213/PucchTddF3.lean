/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36213.PucchTddCa

/-!
# TS 36.213 clause 10.1.3.2.2: TDD HARQ-ACK with PUCCH format 3

Which PUCCH format a UE with PUCCH format 3 and several cells uses, the fallbacks to format
1a/1b and to channel selection with a single primary assignment, the eIMTA resources of the two
association sets `K'` and `K^A`, and the assignments whose TPC field or resource offset field
indicates the format 3 resource.
-/

namespace FiveGLean.TS36213.Pucch

/-- What a UE with format 3 transmits in an uplink subframe. -/
inductive TddChoice where
  /-- Format 1a/1b with the resource of the one primary assignment. -/
  | fmt1Assignment
  /-- Format 1a/1b with the semi-persistent resource of Table 9.2-2. -/
  | fmt1Sps
  /-- Format 1b with channel selection: semi-persistent PDSCH plus one assignment. -/
  | selectionSps
  | fmt3
deriving DecidableEq, Repr

/-- The choice from the DAI values of the detected primary assignments, whether a
semi-persistent PDSCH occurs, whether anything was received on a secondary cell, and whether
the primary cell uses UL/DL configuration 0 (no DAI). -/
@[req "REQ-36213-10.1.3.2.2-001" "REQ-36213-10.1.3.2.2-006" "REQ-36213-10.1.3.2.2-007"
  "REQ-36213-10.1.3.2.2-008"]
def tddFormat3Choice (sps secondary config0 : Bool) (primaryDais : List Nat) : TddChoice :=
  if secondary then .fmt3 else
    match sps, primaryDais with
    | true, [] => .fmt1Sps
    | false, [d] => if config0 || d == 1 then .fmt1Assignment else .fmt3
    | true, [d] => if d == 1 then .selectionSps else .fmt3
    | _, _ => .fmt3

/-- A secondary assignment always gives format 3, and so does a primary assignment whose DAI
shows that another one was missed. -/
theorem tddFormat3Choice_fmt3 (sps : Bool) (l : List Nat) (d : Nat) (hd : d ≠ 1) :
    tddFormat3Choice sps true false l = .fmt3 ∧
      tddFormat3Choice sps false false [d] = .fmt3 := by
  cases sps <;> simp [tddFormat3Choice, hd]

/-- The resources of the fallback to channel selection: the semi-persistent one, that of the
assignment, and the next one for a second transport block. -/
@[req "REQ-36213-10.1.3.2.2-007" "REQ-36213-10.1.3.2.2-008"]
def fallbackResources (twoBlocks : Bool) (spsResource cceResource : Nat) : List Nat :=
  [spsResource, cceResource] ++ if twoBlocks then [cceResource + 1] else []

/-- `A = 3` with two transport blocks and 2 otherwise, the tables of 10.1.3.2-2 and -1. -/
theorem fallbackResources_length (t : Bool) (a b : Nat) :
    (fallbackResources t a b).length = if t then 3 else 2 := by
  cases t <;> rfl

/-! ### eIMTA: the two association sets -/

/-- The PDCCH resource with eIMTA (or shortened processing): within `K'` from `N1`, within
`K^A` from the separate start. -/
@[req "REQ-36213-10.1.3.2.2-002" "REQ-36213-10.1.3.2.2-003"]
def eimtaPdcchResource (nRbDl c : Nat) (kPrime kA : List Nat) (k nCce n1 nA p : Nat) :
    Option Nat :=
  if k ∈ kPrime then
    some (pdcchTddResource nRbDl c kPrime.length (kPrime.idxOf k) nCce n1 p)
  else if k ∈ kA then
    some (pdcchTddResource nRbDl c kA.length (kA.idxOf k) nCce nA p)
  else none

/-- With the reference configuration of Table 10.1.3.1-1A, every subframe of the reference set
gets a resource: it is in the configured set `K'` or in `K^A`. -/
theorem eimtaResource_defined (ref sa : Fin 7) (hp : (ref, sa) ∈ eimtaPairs) (n : Nat)
    (hn : n < 10) (k : Nat) (hk : k ∈ assocSet ref n) (nRbDl c nCce n1 nA p : Nat) :
    (eimtaPdcchResource nRbDl c (assocSet sa n) (eimtaSet ref sa n) k nCce n1 nA p).isSome =
      true := by
  unfold eimtaPdcchResource
  by_cases h : k ∈ assocSet sa n
  · simp [h]
  · have hmem : k ∈ eimtaSet ref sa n := by
      rw [(eimta_difference (ref, sa) hp n hn).mem_iff, List.mem_filter]
      exact ⟨hk, by simpa using h⟩
    simp [h, hmem]

/-- The ECCEs before an assignment with eIMTA: those of the earlier subframes of `K'`
(`.inl i2`), or all of `K'` and the earlier ones of `K^A` (`.inr i3`). -/
@[req "REQ-36213-10.1.3.2.2-005"]
def eimtaPrev (nK nA : List Nat) : Nat ⊕ Nat → List Nat
  | .inl i2 => nK.take i2
  | .inr i3 => nK ++ nA.take i3

/-- Both cases are prefixes of the ECCEs of `K'` followed by those of `K^A`, so the resources
of the two sets do not overlap (`epdcchTdd_disjoint`). -/
theorem eimtaPrev_take (nK nA : List Nat) (i : Nat) (h : i ≤ nK.length) :
    eimtaPrev nK nA (.inl i) = (nK ++ nA).take i ∧
      eimtaPrev nK nA (.inr i) = (nK ++ nA).take (nK.length + i) := by
  constructor
  · rw [eimtaPrev, List.take_append_of_le_length h]
  · rw [eimtaPrev, List.take_length_add_append]

/-- The EPDCCH resource, without eIMTA (`prev` the earlier subframes of the set) or with it
(`eimtaPrev`). -/
@[req "REQ-36213-10.1.3.2.2-004" "REQ-36213-10.1.3.2.2-005"]
def format3EpdcchResource (localized : Bool) (nEcce nRbEcce nPrime p : Nat) (prev : List Nat)
    (aro : Int) (start : Nat) : Int :=
  epdcchTddResource localized nEcce nRbEcce nPrime p prev aro start

/-! ### The resource indication of format 3 -/

/-- The indication fields of the assignments used for the format 3 resource: every assignment
with a DAI above 1, and those with DAI 1 after the first one with DAI 1. `seenOne` records
whether an assignment with DAI 1 came before. -/
@[req "REQ-36213-10.1.3.2.2-009" "REQ-36213-10.1.3.2.2-011" "REQ-36213-10.1.3.2.2-014"
  "REQ-36213-10.1.3.2.2-016"]
def ariFields (seenOne : Bool) : List (Nat × Fin 4) → List (Fin 4)
  | [] => []
  | (dai, f) :: rest =>
    if dai == 1 && !seenOne then ariFields true rest else f :: ariFields seenOne rest

/-- After the first DAI 1, every field indicates the resource. -/
theorem ariFields_seen (l : List (Nat × Fin 4)) : ariFields true l = l.map (·.2) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨dai, f⟩ := a
    simp [ariFields, ih]

/-- When the first detected assignment has DAI 1, exactly its field is left for power control
and all later ones indicate the resource, also when the DAI wraps around to 1 again. -/
theorem ariFields_first (f : Fin 4) (rest : List (Nat × Fin 4)) :
    ariFields false ((1, f) :: rest) = rest.map (·.2) := by
  simp [ariFields, ariFields_seen]

/-- The format 3 resource: the configured value of the agreeing fields, `none` when there is
no field or they disagree. -/
@[req "REQ-36213-10.1.3.2.2-010" "REQ-36213-10.1.3.2.2-012" "REQ-36213-10.1.3.2.2-015"
  "REQ-36213-10.1.3.2.2-017"]
def format3Resource {α : Type} (configured : Fin 4 → α) (primary : List (Nat × Fin 4))
    (secondary : List (Fin 4)) : Option α :=
  tpcResource configured (ariFields false primary ++ secondary)

/-- With one field value everywhere, the UE gets that resource. -/
@[req "REQ-36213-10.1.3.2.2-013" "REQ-36213-10.1.3.2.2-018"]
theorem format3Resource_secondary {α : Type} (configured : Fin 4 → α) (f : Fin 4) (n : Nat) :
    format3Resource configured [] (List.replicate (n + 1) f) = some (configured f) := by
  simp only [format3Resource, ariFields, List.nil_append]
  exact tpcResource_agree configured f n

/-- The same indications from primary assignments after the first one. -/
@[req "REQ-36213-10.1.3.2.2-019" "REQ-36213-10.1.3.2.2-020" "REQ-36213-10.1.3.2.2-021"
  "REQ-36213-10.1.3.2.2-022"]
theorem format3Resource_primary {α : Type} (configured : Fin 4 → α) (g f : Fin 4) (n : Nat) :
    format3Resource configured ((1, g) :: List.replicate (n + 1) (2, f)) [] =
      some (configured f) := by
  simp only [format3Resource, ariFields_first, List.map_replicate, List.append_nil]
  exact tpcResource_agree configured f n

end FiveGLean.TS36213.Pucch
