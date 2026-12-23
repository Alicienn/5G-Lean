/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.213 clause 9.1: HARQ-ACK codebooks

* Counter and total DAI (Table 9.1.3-1 and 9.1.3-1A): modulo arithmetic.
* Type-2 (dynamic) HARQ-ACK codebook (clause 9.1.3.1): the pseudo-code that
  turns the received counter and total DAI values into codebook positions,
  with NACK for every position not received.
* Type-1 (semi-static) HARQ-ACK codebook (clause 9.1.2.1): the set of
  occasions for candidate PDSCH receptions of one slot timing value, obtained
  by the "smallest last OFDM symbol" grouping of the PDSCH time domain
  allocation rows, and the resulting codebook size.

The formulas of the pseudo-code were compared with the rendered specification
(the plain converted text loses them, AMB-3801). The
model covers the single-carrier-group base case: one HARQ-ACK bit group per
{serving cell, monitoring occasion} pair (`nTB` bits when two transport
blocks are configured without spatial bundling, one bit otherwise). CBG-based
sub-codebooks, multicast, multi-PDSCH DCI and SPS appending are out of scope.
-/

namespace FiveGLean.TS38213.HarqAck

/-! ### DAI fields (Table 9.1.3-1, 9.1.3-1A) -/

/-- Table 9.1.3-1: the DAI field `(MSB, LSB)` as a number `0..3` stands for the
value `V_DAI = field + 1`. -/
@[req "REQ-38213-9.1.3.1-022" "REQ-38213-9.1.3.1-405" "REQ-38213-9.1.3.1-408"]
def daiValue (field : Fin 4) : Nat := field.val + 1

/-- Table 9.1.3-1A: a one bit counter DAI field stands for `field + 1`. -/
@[req "REQ-38213-9.1.3.1-413" "REQ-38213-9.1.3.1-414"]
def daiValue1 (field : Fin 2) : Nat := field.val + 1

/-- The DAI field the gNB sends for an accumulated count `n ≥ 1` of
{serving cell, PDCCH monitoring occasion} pairs: the count modulo 4. -/
def daiField (n : Nat) : Fin 4 := ⟨(n - 1) % 4, Nat.mod_lt _ (by decide)⟩

/-- A DAI value is always between 1 and 4. -/
theorem daiValue_pos_le (f : Fin 4) : 1 ≤ daiValue f ∧ daiValue f ≤ 4 := by
  unfold daiValue; omega

/-- The DAI value is the count modulo 4, with `0` represented by `4`. -/
theorem daiValue_daiField (n : Nat) (hn : 1 ≤ n) : daiValue (daiField n) % 4 = n % 4 := by
  unfold daiValue daiField; simp only; omega

/-- The DAI field wraps around after four counts. -/
theorem daiField_add_four (n : Nat) (hn : 1 ≤ n) : daiField (n + 4) = daiField n := by
  apply Fin.ext; unfold daiField; simp only; omega

/-! ### Type-2 codebook (clause 9.1.3.1) -/

/-- A detected DCI format that schedules a PDSCH (or has associated HARQ-ACK
information) for one {serving cell, PDCCH monitoring occasion} pair: its
counter DAI field, the total DAI field of the DCI format of that monitoring
occasion if present, and the HARQ-ACK bit(s) of the pair. -/
structure Detection where
  cField : Fin 4
  tField : Option (Fin 4)
  acks : List Bool

/-- State of the pseudo-code: `j`, `V_temp`, `V_temp2`, and the positions set. -/
structure T2State where
  j : Nat := 0
  vTemp : Nat := 0
  vTemp2 : Nat := 0
  positions : List (Nat × Bool) := []

/-- One iteration of the pseudo-code for a detected DCI format, with `nTB`
bits per pair and `T_D = 2^(number of counter DAI bits)` (4 for a two bit field,
2 for a one bit field): the counter value is `field mod T_D + 1` and the bits
take the positions `nTB · (T_D j + V - 1) + i`. The detections are processed in
the order of the pseudo-code: monitoring occasion first, serving cell second. -/
@[req "REQ-38213-9.1.3.1-042" "REQ-38213-9.1.3.1-043" "REQ-38213-9.1.3.1-045" "REQ-38213-9.1.3.1-061"]
def t2Step (nTB : Nat) (s : T2State) (d : Detection) (tD : Nat := 4) : T2State :=
  let c := d.cField.val % tD + 1
  let j := if c ≤ s.vTemp then s.j + 1 else s.j
  let t2 := match d.tField with
    | none => c
    | some t => daiValue t
  let base := nTB * (tD * j + c - 1)
  let new := (List.range nTB).map fun i => (base + i, d.acks.getD i false)
  { j := j, vTemp := c, vTemp2 := t2, positions := s.positions ++ new }

/-- A detection adds `nTB` consecutive positions to `V_s`, from
`nTB (T_D j + V_C-DAI - 1)`. -/
@[req "REQ-38213-9.1.3.1-264" "REQ-38213-9.1.3.1-309"]
theorem t2Step_positions (nTB tD : Nat) (s : T2State) (d : Detection) :
    (t2Step nTB s d tD).positions.map Prod.fst = s.positions.map Prod.fst ++
      (List.range nTB).map (nTB * (tD * (t2Step nTB s d tD).j + (t2Step nTB s d tD).vTemp - 1) + ·)
    := by
  simp [t2Step, Function.comp_def]

/-- The final codebook size `O^ACK` (clause 9.1.3.1, after the loops):
`V_temp` becomes `(j mod (4 / T_D)) · (4 / T_D) + V_temp`; with a one bit
counter DAI (`T_D = 2`) on PUCCH the total DAI is not used and
`V_temp2 = V_temp`; `j` becomes `⌊j · T_D / 4⌋`, plus one if
`V_temp2 < V_temp`; the size is `nTB · (4 j + V_temp2)`. For `T_D = 4` only the
last two steps have an effect. -/
@[req "REQ-38213-9.1.3.1-069" "REQ-38213-9.1.3.1-071" "REQ-38213-9.1.3.1-073" "REQ-38213-9.1.3.1-074"]
def t2Size (nTB : Nat) (s : T2State) (tD : Nat := 4) : Nat :=
  let v := s.j % (4 / tD) * (4 / tD) + s.vTemp
  let v2 := if tD = 2 then v else s.vTemp2
  let j := s.j * tD / 4
  let j := if v2 < v then j + 1 else j
  nTB * (4 * j + v2)

/-- The Type-2 codebook: size per `t2Size`, bits at the recorded positions and
NACK (`false`) at every other position (clause 9.1.3.1 pseudo-code). -/
@[req "REQ-38213-9.1.3.1-025" "REQ-38213-9.1.3.1-078" "REQ-38213-9.1.3.1-080" "REQ-38213-9.1.3.1-082"]
def type2Codebook (nTB : Nat) (ds : List Detection) (tD : Nat := 4) : List Bool :=
  let s := ds.foldl (fun s d => t2Step nTB s d tD) {}
  (List.range (t2Size nTB s tD)).map fun p =>
    match s.positions.reverse.find? (·.1 = p) with
    | some (_, b) => b
    | none => false

/-- Number of the HARQ-ACK bits of the codebook. -/
def type2Size (nTB : Nat) (ds : List Detection) (tD : Nat := 4) : Nat :=
  (type2Codebook nTB ds tD).length

/-- The codebook has exactly `t2Size` bits. -/
theorem type2Codebook_length (nTB : Nat) (ds : List Detection) (tD : Nat) :
    type2Size nTB ds tD = t2Size nTB (ds.foldl (fun s d => t2Step nTB s d tD) {}) tD := by
  simp [type2Size, type2Codebook]

private def inv (tD n : Nat) (s : T2State) : Prop :=
  tD * s.j + s.vTemp ≤ tD * n ∧ s.vTemp ≤ tD ∧ s.vTemp2 ≤ 4

private theorem inv_zero (tD : Nat) : inv tD 0 ({} : T2State) := by simp [inv]

private theorem inv_step (nTB n tD : Nat) (htD : tD = 2 ∨ tD = 4) (s : T2State)
    (d : Detection) (h : inv tD n s) : inv tD (n + 1) (t2Step nTB s d tD) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hd := d.cField.isLt
  unfold inv t2Step
  rcases htD with rfl | rfl <;> rcases ht : d.tField with _ | t
  · by_cases hle : d.cField.val % 2 + 1 ≤ s.vTemp <;> simp [hle, Nat.mul_add] <;> omega
  · have ht' := daiValue_pos_le t
    by_cases hle : d.cField.val % 2 + 1 ≤ s.vTemp <;> simp [hle, Nat.mul_add] <;> omega
  · by_cases hle : d.cField.val % 4 + 1 ≤ s.vTemp <;> simp [hle] <;> omega
  · have ht' := daiValue_pos_le t
    by_cases hle : d.cField.val % 4 + 1 ≤ s.vTemp <;> simp [hle] <;> omega

private theorem inv_foldl (nTB tD : Nat) (htD : tD = 2 ∨ tD = 4) (ds : List Detection) :
    inv tD ds.length (ds.foldl (fun s d => t2Step nTB s d tD) {}) := by
  suffices h : ∀ (ds : List Detection) (s : T2State) (n : Nat), inv tD n s →
      inv tD (n + ds.length) (ds.foldl (fun s d => t2Step nTB s d tD) s) by
    simpa using h ds {} 0 (inv_zero tD)
  intro ds
  induction ds with
  | nil => intro s n h; simpa using h
  | cons d ds ih =>
    intro s n h
    have := ih _ _ (inv_step nTB n tD htD s d h)
    simpa [Nat.add_assoc, Nat.add_comm 1 ds.length] using this

/-- **Codebook size bound.** With `n` detected DCI formats the Type-2 codebook
has at most `nTB · 4 · (n + 1)` bits, for a one or two bit counter DAI: the
counter wraps modulo `T_D`, so every detection adds at most `T_D` positions,
plus the trailing total DAI. -/
theorem type2Size_le (nTB : Nat) (ds : List Detection) (tD : Nat) (htD : tD = 2 ∨ tD = 4) :
    type2Size nTB ds tD ≤ nTB * (4 * ds.length + 4) := by
  rw [type2Codebook_length]
  obtain ⟨h1, h2, h3⟩ := inv_foldl nTB tD htD ds
  unfold t2Size
  apply Nat.mul_le_mul_left
  rcases htD with rfl | rfl
  · simp only [ite_true]
    split <;> omega
  · simp only [show (4 : Nat) ≠ 2 by decide, ite_false]
    split <;> omega

/-- The codebook of no detections is empty. -/
theorem type2Codebook_nil (nTB : Nat) : type2Codebook nTB [] = [] := by
  simp [type2Codebook, t2Size]

/-! ### Type-1 codebook (clause 9.1.2.1) -/

/-- A row of the PDSCH time domain allocation table reduced to its SLIV:
start symbol and length (`≥ 1`, TS 38.214). -/
structure Sliv where
  start : Nat
  len : Nat
  deriving DecidableEq, Repr

/-- Last OFDM symbol of the PDSCH (`S + L - 1`; the exclusive end `S + L` is
used for comparisons, which is equivalent). -/
def Sliv.stop (r : Sliv) : Nat := r.start + r.len

/-- Number of occasions for candidate PDSCH receptions obtained from a set of
rows in one DL slot when the UE cannot receive more than one unicast PDSCH per
slot is handled separately (`one`). In the multi-PDSCH case the rows are
grouped: take the smallest last symbol `l`, all rows starting before the end
of that row form one occasion, remove them, repeat. `fuel` bounds the number
of rounds (the number of rows suffices). -/
@[req "REQ-38213-9.1.2.1-120" "REQ-38213-9.1.2.1-124" "REQ-38213-9.1.2.1-132" "REQ-38213-9.1.2.1-134"]
def groupOccasions : Nat → List Sliv → Nat
  | 0, _ => 0
  | _ + 1, [] => 0
  | n + 1, r :: rs =>
    let lmin := (r :: rs).foldl (fun a x => min a x.stop) r.stop
    1 + groupOccasions n ((r :: rs).filter fun x => lmin ≤ x.start)

/-- The number of rows bounds the number of occasions. -/
theorem groupOccasions_le (fuel : Nat) (rs : List Sliv) :
    groupOccasions fuel rs ≤ fuel := by
  induction fuel generalizing rs with
  | zero => simp [groupOccasions]
  | succ n ih =>
    cases rs with
    | nil => simp [groupOccasions]
    | cons r rs => simp only [groupOccasions]; have := ih ((r :: rs).filter fun x =>
        ((r :: rs).foldl (fun a x => min a x.stop) r.stop) ≤ x.start); omega

/-- Rows of the table remaining after removing those with at least one symbol
configured as UL (clause 11.1) in the DL slot associated with the slot timing
value; `ulOverlap` tells whether a row overlaps an UL symbol. -/
def usableRows (ulOverlap : Sliv → Bool) (rows : List Sliv) : List Sliv :=
  rows.filter fun r => !ulOverlap r

/-- Occasions in one DL slot: at most one if the UE cannot receive more than
one unicast PDSCH per slot (and some row is usable), else the grouping. -/
@[req "REQ-38213-9.1.2.1-115" "REQ-38213-9.1.2.1-116" "REQ-38213-9.1.2.1-172" "REQ-38213-9.1.2.1-173"]
def slotOccasions (multiPdsch : Bool) (ulOverlap : Sliv → Bool) (rows : List Sliv) : Nat :=
  let rs := usableRows ulOverlap rows
  if multiPdsch then groupOccasions rs.length rs
  else if rs.isEmpty then 0 else 1

/-- Total number of occasions `M_{A,c}` of one serving cell: sum over the slot
timing values (one DL slot each; `ulOverlapAt k` is the UL-overlap predicate of
the DL slot `n_U - k`). -/
@[req "REQ-38213-9.1.2.1-076" "REQ-38213-9.1.2.1-087" "REQ-38213-9.1.2.1-217"]
def cellOccasions (multiPdsch : Bool) (k1 : List Nat) (ulOverlapAt : Nat → Sliv → Bool)
    (rows : List Sliv) : Nat :=
  (k1.map fun k => slotOccasions multiPdsch (ulOverlapAt k) rows).sum

/-- The Type-1 codebook size: for each serving cell, one `nTB`-bit group per
occasion, where `nTB = 2` if two transport blocks are configured and spatial
bundling is not provided, otherwise `1`. It depends on the configuration only,
not on what was received: unreceived occasions are reported as NACK. -/
def type1Size (cells : List (Nat × Nat)) : Nat :=
  (cells.map fun (m, nTB) => m * nTB).sum

/-- Slot timing values of DCI format 1_0 (clause 9.1.2.1 a): by the SCS of the
PUCCH, `μ ≤ 3` → `{1..8}`, `μ = 5` → `{7, 8, 12, 16, 20, 24, 28, 32}`,
`μ = 6` → `{13, 16, 24, 32, 40, 48, 56, 64}`. The specification says `μ ≤ 3`
for the first set; no PUCCH uses `μ = 4`, which the model puts in that set. -/
def k1Dci10 (mu : Nat) : List Nat :=
  if mu ≤ 4 then [1, 2, 3, 4, 5, 6, 7, 8]
  else if mu = 5 then [7, 8, 12, 16, 20, 24, 28, 32]
  else [13, 16, 24, 32, 40, 48, 56, 64]

/-- DCI format 1_0 always offers eight slot timing values. -/
theorem k1Dci10_length (mu : Nat) : (k1Dci10 mu).length = 8 := by
  unfold k1Dci10; split <;> (try split) <;> rfl

end FiveGLean.TS38213.HarqAck
