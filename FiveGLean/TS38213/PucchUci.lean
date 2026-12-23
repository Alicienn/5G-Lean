/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.213 clauses 9.2 and 9.3: PUCCH resources and UCI multiplexing

* Table 9.2.1-1: PUCCH resource sets before dedicated configuration.
* PUCCH resource set selection by the number of UCI bits (clause 9.2.1).
* PUCCH resource indicator and the resource index `r_PUCCH` (clauses 9.2.1
  and 9.2.3), PDSCH-to-HARQ feedback slot.
* Multiplexing of HARQ-ACK, SR and CSI in a PUCCH (clauses 9.2.5, 9.2.5.1).
* Beta offsets for UCI on PUSCH (Tables 9.3-1, 9.3-2, clause 9.3).

The equations of the clauses are absent from the converted text; they are
written from the specification (AMB-3801). Beta offsets are in thousandths.
-/

namespace FiveGLean.TS38213.PucchUci

/-! ### Table 9.2.1-1 -/

structure CommonRes where
  format : Nat
  firstSymbol : Nat
  nSymbols : Nat
  prbOffset : Option Nat
  csSet : List Nat
  deriving Repr, DecidableEq

/-- Table 9.2.1-1, rows 0 to 3. -/
@[req "REQ-38213-9.2.1-033" "REQ-38213-9.2.1-034" "REQ-38213-9.2.1-035" "REQ-38213-9.2.1-036"]
def commonRows0 : List CommonRes := [
  ⟨0, 12, 2, some 0, [0, 3]⟩,
  ⟨0, 12, 2, some 0, [0, 4, 8]⟩,
  ⟨0, 12, 2, some 3, [0, 4, 8]⟩,
  ⟨1, 10, 4, some 0, [0, 6]⟩]

/-- Table 9.2.1-1, rows 4 to 7. -/
@[req "REQ-38213-9.2.1-037" "REQ-38213-9.2.1-038" "REQ-38213-9.2.1-039" "REQ-38213-9.2.1-040"]
def commonRows1 : List CommonRes := [
  ⟨1, 10, 4, some 0, [0, 3, 6, 9]⟩,
  ⟨1, 10, 4, some 2, [0, 3, 6, 9]⟩,
  ⟨1, 10, 4, some 4, [0, 3, 6, 9]⟩,
  ⟨1, 4, 10, some 0, [0, 6]⟩]

/-- Table 9.2.1-1, rows 8 to 11. -/
@[req "REQ-38213-9.2.1-041" "REQ-38213-9.2.1-042" "REQ-38213-9.2.1-043" "REQ-38213-9.2.1-044"]
def commonRows2 : List CommonRes := [
  ⟨1, 4, 10, some 0, [0, 3, 6, 9]⟩,
  ⟨1, 4, 10, some 2, [0, 3, 6, 9]⟩,
  ⟨1, 4, 10, some 4, [0, 3, 6, 9]⟩,
  ⟨1, 0, 14, some 0, [0, 6]⟩]

/-- Table 9.2.1-1, rows 12 to 15. Row 15 has no PRB offset. -/
@[req "REQ-38213-9.2.1-045" "REQ-38213-9.2.1-046" "REQ-38213-9.2.1-047" "REQ-38213-9.2.1-048"]
def commonRows3 : List CommonRes := [
  ⟨1, 0, 14, some 0, [0, 3, 6, 9]⟩,
  ⟨1, 0, 14, some 2, [0, 3, 6, 9]⟩,
  ⟨1, 0, 14, some 4, [0, 3, 6, 9]⟩,
  ⟨1, 0, 14, none, [0, 3, 6, 9]⟩]

/-- Table 9.2.1-1: the sixteen common PUCCH resources of a PUCCH resource set. -/
@[req "REQ-38213-9.2.1-001" "REQ-38213-9.2.1-003"]
def commonTable : List CommonRes :=
  commonRows0 ++ commonRows1 ++ commonRows2 ++ commonRows3

/-- The table has sixteen rows, and every resource fits in a slot. -/
theorem commonTable_wf : commonTable.length = 16 ∧
    commonTable.all (fun r => r.firstSymbol + r.nSymbols ≤ 14 && r.format ≤ 1) = true := by
  decide

/-! ### Resource set selection -/

/-- Maximum payload `N` of a resource set; `1706` if `maxPayloadSize` is not
provided. -/
def maxUci : Nat := 1706

/-- Upper UCI size bounds of the four sets: `2`, `N₂`, `N₃`, `1706`, where
`N₂`, `N₃` are `maxPayloadSize` of sets 1 and 2 or `1706`. `cfg i` is
`none` if set `i` is not provided, else its optional `maxPayloadSize`. -/
@[req "REQ-38213-9.2.1-078" "REQ-38213-9.2.1-080" "REQ-38213-9.2.1-083" "REQ-38213-9.2.1-084"]
def setBound (cfg : Nat → Option (Option Nat)) : Nat → Nat
  | 0 => 2
  | 1 => ((cfg 1).bind id).getD maxUci
  | 2 => ((cfg 2).bind id).getD maxUci
  | _ => maxUci

/-- The PUCCH resource set `pucch-ResourceSetId` for `o` UCI bits that include
HARQ-ACK: the provided set `i` with `bound(i-1) < o ≤ bound(i)`. Set 0 is
always provided. -/
@[req "REQ-38213-9.2.1-084" "REQ-38213-9.2.1-085" "REQ-38213-9.2.1-086" "REQ-38213-9.2.1-087"]
def selectSet (cfg : Nat → Option (Option Nat)) (o : Nat) : Option Nat :=
  [0, 1, 2, 3].find? fun i =>
    (i == 0 || (cfg i).isSome) && (i == 0 || setBound cfg (i - 1) < o) && o ≤ setBound cfg i

/-- A selected set index is at most 3, is provided (or is set 0), and the UCI
size is at most 1706 bits or 2 bits for set 0. -/
theorem selectSet_spec (cfg : Nat → Option (Option Nat)) (o i : Nat)
    (h : selectSet cfg o = some i) :
    i ≤ 3 ∧ (i = 0 ∨ (cfg i).isSome = true) ∧ o ≤ setBound cfg i := by
  unfold selectSet at h
  have hm := List.mem_of_find?_eq_some h
  have hp := List.find?_some h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
  obtain ⟨⟨h1, _⟩, h3⟩ := hp
  refine ⟨by omega, ?_, h3⟩
  rcases h1 with h1 | h1
  · exact Or.inl h1
  · exact Or.inr h1

/-- With a single bit or two bits of UCI the first set is selected. -/
theorem selectSet_small (cfg : Nat → Option (Option Nat)) (o : Nat) (h : o ≤ 2) :
    selectSet cfg o = some 0 := by
  unfold selectSet; simp [setBound, h]

/-! ### PUCCH resource indicator -/

/-- Resource index `r_PUCCH` before dedicated configuration (set of 16
resources): `⌊2 n_CCE / N_CCE⌋ + 2 Δ_PRI`. -/
@[req "REQ-38213-9.2.1-008" "REQ-38213-9.2.1-003"]
def rPucchCommon (nCce nCceTotal pri : Nat) : Nat := 2 * nCce / nCceTotal + 2 * pri

/-- The index is one of the sixteen resources of Table 9.2.1-1. -/
theorem rPucchCommon_lt (n N pri : Nat) (hn : n < N) (hp : pri < 8) :
    rPucchCommon n N pri < 16 := by
  unfold rPucchCommon
  have : 2 * n / N < 2 := by
    apply Nat.div_lt_of_lt_mul; omega
  omega

/-- Resource index in the first dedicated set with `R` resources: `Δ_PRI`
for `R ≤ 8`, otherwise the CCE based formula of clause 9.2.3. -/
@[req "REQ-38213-9.2.3-037" "REQ-38213-9.2.3-038"]
def rPucchDedicated (R nCce nCceTotal pri : Nat) : Nat :=
  if R ≤ 8 then pri
  else if pri < R % 8 then nCce * ((R + 7) / 8) / nCceTotal + pri * ((R + 7) / 8)
  else nCce * (R / 8) / nCceTotal + pri * (R / 8) + R % 8

/-- The selected resource index is inside the set. -/
theorem rPucchDedicated_lt (R n N pri : Nat) (hn : n < N) (hp : pri < 8)
    (hR : 8 < R ∨ pri < R) : rPucchDedicated R n N pri < R := by
  unfold rPucchDedicated
  by_cases h8 : R ≤ 8
  · simp [h8]; omega
  · simp only [h8, ite_false]
    have hq : 1 ≤ R / 8 := by omega
    have hN : 0 < N := by omega
    by_cases hm : pri < R % 8
    · simp only [hm, ite_true]
      have e : (R + 7) / 8 = R / 8 + 1 := by omega
      rw [e]
      have h1 : n * (R / 8 + 1) / N < R / 8 + 1 :=
        Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right hn (by omega))
      obtain ⟨m', hm'⟩ : ∃ m', R % 8 = m' + 1 := ⟨R % 8 - 1, by omega⟩
      have h2 : pri * (R / 8 + 1) ≤ m' * (R / 8 + 1) := Nat.mul_le_mul_right _ (by omega)
      have h4 : m' * (R / 8) ≤ 6 * (R / 8) := Nat.mul_le_mul_right _ (by omega)
      have h5 : pri * (R / 8 + 1) = pri * (R / 8) + pri := by rw [Nat.mul_add, Nat.mul_one]
      have h6 : m' * (R / 8 + 1) = m' * (R / 8) + m' := by rw [Nat.mul_add, Nat.mul_one]
      omega
    · simp only [hm, ite_false]
      have h1 : n * (R / 8) / N < R / 8 :=
        Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right hn (by omega))
      have h2 : pri * (R / 8) ≤ 7 * (R / 8) := Nat.mul_le_mul_right _ (by omega)
      omega

/-- Slot of the PUCCH carrying the HARQ-ACK of a PDSCH ending in DL slot `nD`: `n + k`, with `n`
the last UL slot overlapping `nD`, given by `lastUl`. -/
@[req "REQ-38213-9.2.3-014"]
def pucchSlot (lastUl : Nat → Nat) (nD k : Nat) : Nat := lastUl nD + k

/-- Table 9.2.3-1: a timing indicator field value selects the value of
`dl-DataToUL-ACK` with that index. -/
@[req "REQ-38213-9.2.3-021" "REQ-38213-9.2.3-022" "REQ-38213-9.2.3-023"]
def timingValue (dataToUlAck : List Nat) (field : Nat) : Option Nat := dataToUlAck[field]?

/-- Table 9.2.3-2: a PUCCH resource indicator field with `bits ∈ {1,2,3}`
selects among the first `2^bits` entries of `resourceList` (at most eight);
absent field selects the first one. -/
@[req "REQ-38213-9.2.3-033" "REQ-38213-9.2.3-034" "REQ-38213-9.2.3-035"]
def resourceFromList (resourceList : List Nat) (bits : Nat) (field : Nat) : Option Nat :=
  if field < 2 ^ bits ∧ field < 8 then resourceList[field]? else none

/-- A selected resource belongs to the resource list. -/
theorem resourceFromList_mem (l : List Nat) (b f r : Nat)
    (h : resourceFromList l b f = some r) : r ∈ l := by
  unfold resourceFromList at h
  split at h
  · exact List.mem_of_getElem? h
  · cases h

/-! ### Multiplexing of HARQ-ACK, SR and CSI in PUCCH -/

inductive Fmt | f0 | f1 | f2 | f3 | f4
  deriving DecidableEq, Repr

/-- What is transmitted in the PUCCH when HARQ-ACK and an SR occasion collide:
`harqOnSrRes` = HARQ-ACK in the SR's PUCCH resource. -/
inductive SrAction
  | harqOnly (fmt : Fmt)          -- HARQ-ACK on its own resource, SR not sent
  | harqCsShifted                 -- format 0, cyclic shift carries SR
  | harqOnSrResource              -- format 1, HARQ-ACK sent in the SR resource
  | srBitsAppended (fmt : Fmt)    -- format 2/3/4: SR bits appended to UCI
  deriving DecidableEq, Repr

/-- Clause 9.2.5.1, HARQ-ACK on a PUCCH format 0 resource: with a positive SR and at most two
HARQ-ACK bits the cyclic shift carries the SR, otherwise only the HARQ-ACK is sent. -/
@[req "REQ-38213-9.2.5.1-005" "REQ-38213-9.2.5.1-007"]
def srWithHarqF0 (harqBits : Nat) (srPositive : Bool) : SrAction :=
  if srPositive && harqBits ≤ 2 then .harqCsShifted else .harqOnly .f0

/-- Clause 9.2.5.1, HARQ-ACK on a PUCCH format 1 resource: the SR resource of format 0 is dropped;
a positive SR on a format 1 resource with at most two HARQ-ACK bits moves the HARQ-ACK to the SR
resource, otherwise only the HARQ-ACK is sent. -/
@[req "REQ-38213-9.2.5.1-026" "REQ-38213-9.2.5.1-027" "REQ-38213-9.2.5.1-028"]
def srWithHarqF1 (harqBits : Nat) (srFmt : Fmt) (srPositive : Bool) : SrAction :=
  if srFmt = .f0 then .harqOnly .f1
  else if srPositive && srFmt = .f1 && harqBits ≤ 2 then .harqOnSrResource
  else .harqOnly .f1

/-- Clause 9.2.5.1. `harqBits`: number of HARQ-ACK bits, `srFmt` the format
of the SR resource, `harqFmt` the format of the HARQ-ACK resource, `srPositive`
whether the SR is positive. For formats 2, 3 and 4 the SR bits are appended to the UCI. -/
@[req "REQ-38213-9.2.5.1-029"]
def srWithHarq (harqBits : Nat) (harqFmt srFmt : Fmt) (srPositive : Bool) : SrAction :=
  match harqFmt with
  | .f0 => srWithHarqF0 harqBits srPositive
  | .f1 => srWithHarqF1 harqBits srFmt srPositive
  | f => .srBitsAppended f

/-- Table 9.2.5-1: cyclic shift selection of format 0 with a positive SR and one HARQ-ACK bit,
`{0 ↦ 3, 1 ↦ 9}` in units of `N_cs/12` of 12. The table is empty in the converted text
(AMB-3801), values from TS 38.213. -/
@[req "REQ-38213-9.2.5.1-008" "REQ-38213-9.2.5.1-009" "REQ-38213-9.2.5.1-010"]
def srCyclicShift1 : List Bool → Option Nat
  | [false] => some 3 | [true] => some 9
  | _ => none

/-- Table 9.2.5-2: cyclic shift selection of format 0 with a positive SR and two HARQ-ACK bits,
`{00 ↦ 1, 01 ↦ 4, 11 ↦ 7, 10 ↦ 10}` in units of `N_cs/12` of 12. The table is empty in the
converted text (AMB-3801), values from TS 38.213. -/
@[req "REQ-38213-9.2.5.1-015" "REQ-38213-9.2.5.1-016" "REQ-38213-9.2.5.1-017"]
def srCyclicShift2 : List Bool → Option Nat
  | [false, false] => some 1 | [false, true] => some 4
  | [true, true] => some 7 | [true, false] => some 10
  | _ => none

/-- Cyclic shift selection of format 0 with a positive SR: the shift offset
(in units of `N_cs/12` of 12) for one bit (Table 9.2.5-1) and for two bits (Table 9.2.5-2). -/
@[req "REQ-38213-9.2.5.1-006"]
def srCyclicShift : List Bool → Option Nat
  | [b] => srCyclicShift1 [b]
  | [a, b] => srCyclicShift2 [a, b]
  | _ => none

/-- UCI content of a PUCCH when HARQ-ACK and CSI overlap: both only with
`simultaneousHARQ-ACK-CSI`, otherwise the CSI report(s) are dropped. -/
@[req "REQ-38213-9.2.5-008"]
def harqCsiContent (simultaneous : Bool) (hasHarq hasCsi : Bool) : Bool × Bool :=
  (hasHarq, hasCsi && (!hasHarq || simultaneous))

/-- Without simultaneous reporting HARQ-ACK and CSI never share a PUCCH. -/
theorem harqCsiContent_exclusive (h c : Bool) :
    ¬ ((harqCsiContent false h c).1 = true ∧ (harqCsiContent false h c).2 = true) := by
  cases h <;> cases c <;> simp [harqCsiContent]

/-- Choice of the CSI report resources: the highest priority report gets
the first resource; a second one is added if the first uses format 2 and a
non overlapping format 2 resource remains, or the first is format 3/4 and a
non overlapping format 2 resource remains. -/
@[req "REQ-38213-9.2.5-004" "REQ-38213-9.2.5-005" "REQ-38213-9.2.5-006"]
def additionalCsiResource (first : Fmt) (remainingNonOverlapping : List Fmt) : Option Fmt :=
  match first with
  | .f2 => remainingNonOverlapping.head?
  | .f3 | .f4 => remainingNonOverlapping.find? (· = .f2)
  | _ => none

/-! ### Beta offsets (clause 9.3) -/

/-- Table 9.3-1 (HARQ-ACK, CG-UCI, UTO-UCI), in thousandths; reserved
indexes `21..31` give `none`. -/
@[req "REQ-38213-9.3-012" "REQ-38213-9.3-031" "REQ-38213-9.3-033" "REQ-38213-9.3-054"]
def betaAckTable (idx : Nat) : Option Nat :=
  [1000, 2000, 2500, 3125, 4000, 5000, 6250, 8000, 10000, 12625, 15875, 20000,
   31000, 50000, 80000, 126000, 600, 400, 200, 100, 50][idx]?

/-- Table 9.3-2 (CSI Part 1 and Part 2), in thousandths; reserved indexes
`19..31` give `none`. -/
@[req "REQ-38213-9.3-018" "REQ-38213-9.3-065"]
def betaCsiTable (idx : Nat) : Option Nat :=
  [1125, 1250, 1375, 1625, 1750, 2000, 2250, 2500, 2875, 3125, 3500, 4000,
   5000, 6250, 8000, 10000, 12625, 15875, 20000][idx]?

/-- The index used for HARQ-ACK: first index for up to 2 bits, second for 3 to
11 bits, third for more than 11 bits. -/
@[req "REQ-38213-9.3-013" "REQ-38213-9.3-015" "REQ-38213-9.3-017"]
def ackIndexChoice (oAck : Nat) (i1 i2 i3 : Nat) : Nat :=
  if oAck ≤ 2 then i1 else if oAck ≤ 11 then i2 else i3

/-- The index used for CSI: first index for up to 11 bits, second otherwise. -/
@[req "REQ-38213-9.3-019" "REQ-38213-9.3-020"]
def csiIndexChoice (oCsi : Nat) (i1 i2 : Nat) : Nat := if oCsi ≤ 11 then i1 else i2

/-- The 32 index space has 21 valid HARQ-ACK values and 19 valid CSI values. -/
theorem beta_valid_counts :
    ((List.range 32).filter (fun i => (betaAckTable i).isSome)).length = 21 ∧
    ((List.range 32).filter (fun i => (betaCsiTable i).isSome)).length = 19 := by
  decide

/-- The CSI table is strictly increasing over its 19 valid entries. -/
theorem betaCsi_strictMono :
    (List.range 18).all (fun i => match betaCsiTable i, betaCsiTable (i + 1) with
      | some a, some b => decide (a < b)
      | _, _ => false) = true := by
  decide

end FiveGLean.TS38213.PucchUci
