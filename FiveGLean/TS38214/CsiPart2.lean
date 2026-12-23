/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import Mathlib.Tactic.Linarith
import FiveGLean.Core.Spec
import FiveGLean.TS38214.CsiPriority

/-!
# TS 38.214 clause 5.2.3: two-part CSI on PUSCH and omission of Part 2

* Which report quantities are sent in a single part.
* The fields of Part 1 for each codebook family.
* The priority levels of Part 2 (Table 5.2.3-1), including the reports with `valueOfM`.
* The priority value `Pri(l, i, f)` of the reported coefficients, with proofs that different
  coefficients have different values (the order of omission is total).
* The split of the coefficients of an enhanced Type II report into Group 1 and Group 2.
-/

namespace FiveGLean.TS38214.CsiPart2

/-! ### Triggering and number of parts -/

/-- Report quantities whose feedback is a single part. -/
inductive Quantity where
  | criRsrp | ssbRsrp | criSinr | ssbSinr | criRsrpIndex | ssbRsrpIndex | criSinrIndex
  | ssbSinrIndex | tdcp | cliRssi | cliSrsRsrp | cjtcDd | cjtcF | cjtcDdF | cjtcP
  | pCri | pCriRsrp | pSsbIndex | pSsbIndexRsrp | rsPai | csiPai
  /-- Any PMI/CQI report quantity (Type I or Type II feedback). -/
  | pmiCqi
  deriving DecidableEq, Repr

/-- The CSI feedback consists of a single part exactly for the quantities other than PMI/CQI
reports; those reports comprise two parts. -/
@[req "REQ-38214-5.2.3-016" "REQ-38214-5.2.3-048"]
def parts : Quantity → Nat
  | .pmiCqi => 2
  | _ => 1

theorem parts_two_iff (q : Quantity) : parts q = 2 ↔ q = .pmiCqi := by
  cases q <;> simp [parts]

/-- Activation of a semi-persistent PUSCH report ends when the DL or UL BWP changes. -/
@[req "REQ-38214-5.2.3-145" "REQ-38214-5.2.3-146"]
def semiPersistentActive (activated bwpChangedSinceActivation : Bool) : Bool :=
  activated && !bwpChangedSinceActivation

/-! ### Cell of an aperiodic report -/

/-- An aperiodic report is sent once a DCI triggers an aperiodic CSI trigger state: with DCI
format 0_1 or 0_2 on the serving cell `c` of the PUSCH, with DCI format 0_3 on the scheduled
serving cell with the smallest index. -/
@[req "REQ-38214-5.2.3-001" "REQ-38214-5.2.3-002"]
def aperiodicReportCell (triggersCsi format03 : Bool) (puschCell : Nat)
    (scheduled : List Nat) : Option Nat :=
  if !triggersCsi then none else if format03 then scheduled.min? else some puschCell

/-! ### Part 1 -/

/-- Codebook families with their Part 1 contents. -/
inductive Family where
  /-- Type I single panel, with or without two resource groups. -/
  | typeI
  | typeIPairs
  /-- `valueOfM` with `typeI-SinglePanel` or `typeII-r16`. -/
  | typeImultiCri
  | typeIImultiCri
  /-- Type II (Release 15). -/
  | typeII
  /-- Enhanced, further enhanced and refined Type II with `N4 = 1`. -/
  | enhancedTypeII
  /-- Enhanced Type II for CJT. -/
  | cjtTypeII
  /-- Predicted PMI with `N4 > 1`, `tdCQI` equal to `'2'` or not. -/
  | predicted (tdCqi2 : Bool)
  deriving DecidableEq, Repr

/-- Fields of Part 1 (and of Part 2 for the CQI of the second codeword). -/
inductive Field where
  | ri | cri | cqi | cqiSecondCodeword | firstCqi | secondCqi | li | pmi
  /-- Number of non-zero wideband amplitude coefficients of each layer. -/
  | nzPerLayer
  /-- Total number of reported non-zero amplitude coefficients. -/
  | nzTotal
  /-- Bitmap selecting `N` CSI-RS resources. -/
  | resourceBitmap
  /-- Combination of `{L_1, …}` or `{α_1, …}`. -/
  | combination
  deriving DecidableEq, Repr

/-- The fields of Part 1. -/
@[req "REQ-38214-5.2.3-027" "REQ-38214-5.2.3-033" "REQ-38214-5.2.3-039"
  "REQ-38214-5.2.3-043"]
def part1 : Family → List Field
  | .typeI => [.ri, .cri, .cqi]
  | .typeIPairs => [.ri, .cri, .cqi]
  | .typeImultiCri => [.cri, .ri, .cqi]
  | .typeIImultiCri => [.cri, .ri, .cqi]
  | .typeII => [.ri, .cqi, .nzPerLayer]
  | .enhancedTypeII => [.ri, .cqi, .nzTotal]
  | .cjtTypeII => [.ri, .cqi, .nzTotal, .resourceBitmap, .combination]
  | .predicted false => [.ri, .cqi, .nzTotal]
  | .predicted true => [.ri, .firstCqi, .nzTotal]

/-- The fields of Part 2. -/
@[req "REQ-38214-5.2.3-029" "REQ-38214-5.2.3-035" "REQ-38214-5.2.3-045"]
def part2 : Family → List Field
  | .typeI => [.cqiSecondCodeword, .li, .pmi]
  | .typeIPairs => [.cqiSecondCodeword, .li, .pmi]
  | .typeImultiCri => [.cqiSecondCodeword, .li, .pmi]
  | .typeIImultiCri => [.pmi]
  | .typeII => [.pmi, .li]
  | .enhancedTypeII => [.pmi]
  | .cjtTypeII => [.pmi]
  | .predicted false => [.pmi]
  | .predicted true => [.secondCqi, .pmi]

/-- The second-codeword CQI is in Part 2 only when the rank is larger than 4. -/
def part2HasSecondCqi (rank : Nat) : Bool := decide (4 < rank)

/-- Part 1 is padded with zeros to its fixed size. -/
def padPart1 (size : Nat) (bits : List Bool) : List Bool :=
  bits ++ List.replicate (size - bits.length) false

theorem length_padPart1 (size : Nat) (bits : List Bool) (h : bits.length ≤ size) :
    (padPart1 size bits).length = size := by
  unfold padPart1
  rw [List.length_append, List.length_replicate]
  omega

/-- Part 1 is sent entirely before Part 2. -/
@[req "REQ-38214-5.2.3-018"]
def payload (p1 p2 : List Bool) : List Bool := p1 ++ p2

theorem take_payload (p1 p2 : List Bool) : (payload p1 p2).take p1.length = p1 := by
  simp [payload]

/-- Part 1 and Part 2 are encoded separately: each is coded on its own, then they are sent one
after the other. -/
@[req "REQ-38214-5.2.3-032" "REQ-38214-5.2.3-038" "REQ-38214-5.2.3-046"]
def encodeParts (encode : List Bool → List Bool) (p1 p2 : List Bool) : List Bool × List Bool :=
  (encode p1, encode p2)

/-- The coded Part 1 does not depend on Part 2. -/
theorem encodeParts_fst (encode : List Bool → List Bool) (p1 p2 p2' : List Bool) :
    (encodeParts encode p1 p2).1 = (encodeParts encode p1 p2').1 := rfl

/-- Part 1 of a `typeI-SinglePanel` report with two Resource Groups and `N` Resource Pairs: the
RI(s), the CRI(s) and the CQI(s) of the first codeword, zero padded to the fixed size. -/
@[req "REQ-38214-5.2.3-021" "REQ-38214-5.2.4-015"]
def pairsPart1 (size : Nat) (ris cris firstCqis : List (List Bool)) : List Bool :=
  padPart1 size (ris.flatten ++ cris.flatten ++ firstCqis.flatten)

/-- Part 1 of a report of `M` CRIs (`valueOfM`, `typeI-SinglePanel` or `typeII-r16`): `M` CRIs,
or `M - M_R` with `mr-SelectedResources`, `M` RIs and `M` CQIs, zero padded to the fixed
size. -/
@[req "REQ-38214-5.2.3-025" "REQ-38214-5.2.3-036" "REQ-38214-5.2.4-019"]
def multiCriPart1 (size m mR : Nat) (mrSelectedResources : Bool)
    (cri ri cqi : Nat → List Bool) : List Bool :=
  let cris := if mrSelectedResources then m - mR else m
  padPart1 size
    ((List.range cris).flatMap cri ++ (List.range m).flatMap ri ++ (List.range m).flatMap cqi)

/-- What a sub-configuration, a CRI of `valueOfM` or a resource of a pair has to report. -/
structure ReportedSet where
  cqiReported : Bool
  pmiReported : Bool
  liReported : Bool
  rank : Nat
  deriving DecidableEq, Repr

/-- Part 2 of Type I CSI for several sets: for each one the PMI and LI, if reported, and the CQI
of the second codeword, if reported, when the rank is larger than 4. -/
@[req "REQ-38214-5.2.3-022" "REQ-38214-5.2.3-024" "REQ-38214-5.2.3-026" "REQ-38214-5.2.4-016"]
def part2Sets (sets : List ReportedSet) : List (List CsiField) :=
  sets.map fun s =>
    (typeIParts false false s.cqiReported s.pmiReported s.liReported s.rank).2

/-- The elements of the wideband indices are reported by increasing index, the lowest index on the
most significant bits: each element of `width` bits is appended in order. -/
@[req "REQ-38214-5.2.3-030" "REQ-38214-5.2.3-031"]
def packElements (width : Nat) (xs : List Nat) : Nat :=
  xs.foldl (fun acc x => acc * 2 ^ width + x % 2 ^ width) 0

theorem packElements_cons_two (width a b : Nat) :
    packElements width [a, b] = (a % 2 ^ width) * 2 ^ width + b % 2 ^ width := by
  simp [packElements]

/-! ### Priority levels of Part 2 (Table 5.2.3-1) -/

/-- What a priority level contains for one report. -/
inductive Content where
  /-- Group 0 (enhanced Type II) or wideband Part 2 CSI. -/
  | wideband (report : Nat)
  /-- Group 1 or the even subbands. -/
  | group1 (report : Nat)
  /-- Group 2 or the odd subbands. -/
  | group2 (report : Nat)
  deriving DecidableEq, Repr

/-- Priority `p` of Table 5.2.3-1 for reports `1, …, nRep`: priority 0 holds the wideband part of
every report, priorities `2n - 1` and `2n` the two halves of report `n`. -/
@[req "REQ-38214-5.2.3-097" "REQ-38214-5.2.3-099" "REQ-38214-5.2.3-101"
  "REQ-38214-5.2.3-107"]
def level (nRep p : Nat) : List Content :=
  if p = 0 then (List.range nRep).map fun i => .wideband (i + 1)
  else if 2 * nRep < p then []
  else if p % 2 = 1 then [.group1 ((p + 1) / 2)] else [.group2 (p / 2)]

/-- Priority `2n - 1` is the first half of report `n` and priority `2n` the second half. -/
theorem level_report (nRep n : Nat) (h1 : 1 ≤ n) (h2 : n ≤ nRep) :
    level nRep (2 * n - 1) = [.group1 n] ∧ level nRep (2 * n) = [.group2 n] := by
  have a : ¬ 2 * n - 1 = 0 := by omega
  have b : ¬ 2 * nRep < 2 * n - 1 := by omega
  have c : (2 * n - 1) % 2 = 1 := by omega
  have d : (2 * n - 1 + 1) / 2 = n := by omega
  have e : ¬ 2 * n = 0 := by omega
  have f : ¬ 2 * nRep < 2 * n := by omega
  have g : ¬ (2 * n) % 2 = 1 := by omega
  have i : 2 * n / 2 = n := by omega
  unfold level
  rw [ite_eq_right a, ite_eq_right b, ite_eq_left c, d, ite_eq_right e, ite_eq_right f,
    ite_eq_right g, i]
  exact ⟨rfl, rfl⟩

/-- Part 2 is omitted level by level from the lowest priority (largest number) until the rest
fits: the number of levels kept, out of `2 · nRep + 1`, is the longest prefix within
`capacity`. -/
@[req "REQ-38214-5.2.3-050"]
def levelsKept (capacity : Nat) (sizes : List Nat) : Nat :=
  cpuUpdated capacity 0 sizes

theorem levelsKept_fits (capacity : Nat) (sizes : List Nat) :
    (sizes.take (levelsKept capacity sizes)).sum ≤ capacity := by
  have := cpuUpdated_fits capacity 0 sizes
  simpa [levelsKept] using this

/-- No longer prefix fits: omission stops at the first level that makes the payload fit. -/
theorem levelsKept_max (capacity : Nat) (sizes : List Nat) (j : Nat)
    (h1 : levelsKept capacity sizes < j) (h2 : j ≤ sizes.length) :
    capacity < (sizes.take j).sum := by
  have := cpuUpdated_max capacity 0 sizes j h1 h2
  omega

/-- The priority levels of a report with `valueOfM` (other than priority 0): the two halves of
each non-reported resource first, in the configured order, then those of each reported CRI. -/
@[req "REQ-38214-5.2.3-053" "REQ-38214-5.2.3-054" "REQ-38214-5.2.3-058" "REQ-38214-5.2.3-060"]
def multiCriLevels (nonReported reported : List Nat) : List (Bool × Nat × Bool) :=
  (nonReported.flatMap fun c => [(false, c, false), (false, c, true)]) ++
    (reported.flatMap fun c => [(true, c, false), (true, c, true)])

/-- There are `2 M` levels for `M` resources; the odd half of each follows its even half. -/
theorem length_multiCriLevels (a b : List Nat) :
    (multiCriLevels a b).length = 2 * (a.length + b.length) := by
  have h : ∀ (f : Bool) (l : List Nat),
      (l.flatMap fun c => [(f, c, false), (f, c, true)]).length = 2 * l.length := by
    intro f l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
      simp only [List.length_cons, List.length_nil]
      omega
  unfold multiCriLevels
  rw [List.length_append, h, h]
  omega

/-- The priority level, counted from 1, of one half of the `k`-th (from 0) CRI of a report with
`valueOfM`: the CRIs that are not reported come first, then the reported ones; the even subbands
or Group 1 come before the odd subbands or Group 2. -/
@[req "REQ-38214-5.2.3-055" "REQ-38214-5.2.3-059" "REQ-38214-5.2.3-061"]
def multiCriPriority (nonReportedCount : Nat) (isReported : Bool) (k : Nat) (odd : Bool) : Nat :=
  (if isReported then 2 * nonReportedCount else 0) + 2 * k + (if odd then 2 else 1)

/-- What is kept of the priority level at which omission stops. A level of Part 2 subband CSI
with CSI sub-reports, listed as `(reportSubConfigId, bits)`, is omitted sub-configuration by
sub-configuration, the lower `reportSubConfigId` having the higher priority; any other level is
omitted as a whole. -/
@[req "REQ-38214-5.2.3-063" "REQ-38214-5.2.3-094"]
def keptOfDroppedLevel (subbandWithSubReports : Bool) (fits : Nat → Bool)
    (level : List (Nat × Nat)) : List (Nat × Nat) :=
  if subbandWithSubReports then
    let ordered := level.mergeSort fun a b => decide (a.1 ≤ b.1)
    ordered.take (keptLevels fits (ordered.map (·.2)))
  else []

/-- The CSI report `n` of Table 5.2.3-1 is the one with the `n`-th smallest
`Pri_i,CSI(y, k, c, s)` value. -/
@[req "REQ-38214-5.2.3-052"]
def part2Report (p : PriParams) (reports : List CsiReport) (n : Nat) : Option CsiReport :=
  if n = 0 then none else (sortByPriority p reports)[n - 1]?

/-- The priority levels of Group 1 and Group 2, or of the even and odd subbands, of report `n`
in Table 5.2.3-1. -/
@[req "REQ-38214-5.2.3-066" "REQ-38214-5.2.3-103" "REQ-38214-5.2.3-105" "REQ-38214-5.2.3-109"]
def subbandLevels (n : Nat) : Nat × Nat := (part2Level n .group1, part2Level n .group2)

/-! ### Priority value of the coefficients -/

/-- `π(f) = min(2 n, 2 (N3 - n) - 1)` for the frequency index `n = n⁽ᶠ⁾_{3,l} < N3`. -/
def piF (n3 n : Nat) : Nat := min (2 * n) (2 * (n3 - n) - 1)

/-- `π` orders the frequency indices 0, `N3-1`, 1, `N3-2`, …: it is injective. -/
theorem piF_injective (n3 a b : Nat) (ha : a < n3) (hb : b < n3) (h : piF n3 a = piF n3 b) :
    a = b := by
  unfold piF at h
  omega

theorem piF_zero (n3 : Nat) (_h : 0 < n3) : piF n3 0 = 0 := by
  unfold piF
  omega

theorem piF_lt (n3 n : Nat) (h : n < n3) : piF n3 n < n3 := by
  unfold piF
  omega

/-- `Pri = width · υ · π + υ · i + l`, the common form of the priority values, with `width`
coefficients per layer. -/
def priForm (width v pi i l : Nat) : Nat := width * v * pi + v * i + l

/-- Different coefficients have different priority values, for `i < width` and `1 ≤ l ≤ υ`. -/
theorem priForm_injective (width v pi i l pi' i' l' : Nat) (hi : i < width) (hi' : i' < width)
    (hl : 1 ≤ l) (hlv : l ≤ v) (hl' : 1 ≤ l') (hlv' : l' ≤ v)
    (h : priForm width v pi i l = priForm width v pi' i' l') : pi = pi' ∧ i = i' ∧ l = l' := by
  have key : v * (width * pi + i) + (l - 1) = v * (width * pi' + i') + (l' - 1) := by
    have e1 : v * (width * pi + i) = width * v * pi + v * i := by ring
    have e2 : v * (width * pi' + i') = width * v * pi' + v * i' := by ring
    unfold priForm at h
    omega
  obtain ⟨h1, h2⟩ := divmod_inj v _ (l - 1) _ (l' - 1) (by omega) (by omega) key
  obtain ⟨h3, h4⟩ := divmod_inj width _ i _ i' hi hi' h1
  exact ⟨h3, h4, by omega⟩

/-- Enhanced Type II (`N4 = 1`): `2 L υ π(f) + υ i + l`. -/
@[req "REQ-38214-5.2.3-064"]
def priEnhanced (L v n3 n i l : Nat) : Nat := priForm (2 * L) v (piF n3 n) i l

/-- Further enhanced port selection Type II: `K1 υ f + υ i + l`. -/
@[req "REQ-38214-5.2.3-070"]
def priPortSelection (k1 v f i l : Nat) : Nat := priForm k1 v f i l

/-- Enhanced Type II for CJT: the coefficients of resource `j` follow those of the earlier
resources; `before` is `Σ_{k<j} L_σk` and `total` is `Σ_k L_σk`. -/
@[req "REQ-38214-5.2.3-076"]
def priCjt (total before v n3 n i l : Nat) : Nat :=
  priForm (2 * total) v (piF n3 n) (2 * before + i) l

/-- Further enhanced port selection Type II for CJT. -/
@[req "REQ-38214-5.2.3-082"]
def priCjtPortSelection (total before v f i l : Nat) : Nat := priForm total v f (before + i) l

/-- Predicted PMI with `N4 > 1`: `2 L υ M τ + 2 L υ f + υ i + l`, `τ ∈ {0, 1}`. -/
@[req "REQ-38214-5.2.3-088"]
def priDoppler (L v M tau f i l : Nat) : Nat := priForm (2 * L) v (M * tau + f) i l

theorem priEnhanced_injective (L v n3 n i l n' i' l' : Nat) (hn : n < n3) (hn' : n' < n3)
    (hi : i < 2 * L) (hi' : i' < 2 * L) (hl : 1 ≤ l) (hlv : l ≤ v) (hl' : 1 ≤ l') (hlv' : l' ≤ v)
    (h : priEnhanced L v n3 n i l = priEnhanced L v n3 n' i' l') : n = n' ∧ i = i' ∧ l = l' := by
  obtain ⟨h1, h2, h3⟩ := priForm_injective _ _ _ _ _ _ _ _ hi hi' hl hlv hl' hlv' h
  exact ⟨piF_injective n3 n n' hn hn' h1, h2, h3⟩

theorem priDoppler_injective (L v M tau f i l tau' f' i' l' : Nat) (hf : f < M) (hf' : f' < M)
    (hi : i < 2 * L) (hi' : i' < 2 * L) (hl : 1 ≤ l) (hlv : l ≤ v) (hl' : 1 ≤ l') (hlv' : l' ≤ v)
    (h : priDoppler L v M tau f i l = priDoppler L v M tau' f' i' l') :
    tau = tau' ∧ f = f' ∧ i = i' ∧ l = l' := by
  obtain ⟨h1, h2, h3⟩ := priForm_injective _ _ _ _ _ _ _ _ hi hi' hl hlv hl' hlv' h
  obtain ⟨h4, h5⟩ := divmod_inj M tau f tau' f' hf hf' h1
  exact ⟨h4, h5, h2, h3⟩

/-- The coefficients in order of priority: the lower the value `Pri`, the higher the
priority. -/
@[req "REQ-38214-5.2.3-065" "REQ-38214-5.2.3-071" "REQ-38214-5.2.3-077" "REQ-38214-5.2.3-083"]
def byPriority {α : Type} (pri : α → Nat) (elements : List α) : List α :=
  elements.mergeSort fun a b => decide (pri a ≤ pri b)

/-- The `count` elements with the highest priority, that is with the lowest values `Pri`. -/
@[req "REQ-38214-5.2.3-089"]
def highestPriority {α : Type} (pri : α → Nat) (count : Nat) (elements : List α) : List α :=
  (byPriority pri elements).take count

/-! ### Group 1 and Group 2 -/

/-- Number of elements of the bitmap `i_{1,7}` in Group 1 and Group 2: the `⌊K^NZ/2⌋` lowest
priority ones go to Group 2. `bits` is the size of the bitmap, `υ 2 L M_υ` (or its CJT, port
selection or Doppler form). -/
def bitmapSplit (bits knz : Nat) : Nat × Nat := (bits - knz / 2, knz / 2)

/-- Number of amplitude (`i_{2,4}`) and phase (`i_{2,5}`) coefficients in Group 1 and Group 2:
`max(0, ⌈K^NZ/2⌉ - υ)` and `min(K^NZ - υ, ⌊K^NZ/2⌋)`. -/
def coefficientSplit (knz v : Nat) : Nat × Nat := ((knz + 1) / 2 - v, min (knz - v) (knz / 2))

/-- Both groups together hold the whole bitmap. -/
theorem bitmapSplit_sum (bits knz : Nat) (h : knz ≤ bits) :
    (bitmapSplit bits knz).1 + (bitmapSplit bits knz).2 = bits := by
  unfold bitmapSplit
  simp only
  omega

/-- Both groups together hold the `K^NZ - υ` reported coefficients (every layer has one strongest
coefficient that is not reported). -/
theorem coefficientSplit_sum (knz v : Nat) (h : v ≤ knz) :
    (coefficientSplit knz v).1 + (coefficientSplit knz v).2 = knz - v := by
  unfold coefficientSplit
  simp only
  omega

/-! ### Tests -/

example : (List.range 8).map (piF 8) = [0, 2, 4, 6, 7, 5, 3, 1] := by decide
example : level 2 0 = [.wideband 1, .wideband 2] := by decide
example : level 2 3 = [.group1 2] := by decide
example : coefficientSplit 9 2 = (3, 4) := by decide
example : bitmapSplit 24 9 = (20, 4) := by decide
example : levelsKept 10 [4, 3, 3, 1] = 3 := by decide
#guard aperiodicReportCell true true 5 [3, 1, 2] == some 1
#guard multiCriPriority 2 false 0 true == 2
#guard multiCriPriority 2 true 0 false == 5
#guard highestPriority id 2 [5, 1, 3] == [1, 3]
#guard keptOfDroppedLevel true (fun b => decide (b ≤ 7)) [(2, 4), (1, 5)] == [(1, 5)]

end FiveGLean.TS38214.CsiPart2
