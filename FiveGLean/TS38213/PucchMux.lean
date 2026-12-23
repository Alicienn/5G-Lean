/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import Mathlib.Data.Nat.Log
import FiveGLean.Core.Spec

/-!
# TS 38.213 clauses 9.2.2 to 9.2.5: PUCCH formats, SR bits and multiplexing in a PUCCH

* PUCCH format selection by duration and UCI size (clause 9.2.2).
* PDSCH-to-HARQ feedback values of DCI format 1_0 and the PUCCH resource indicator
  (clause 9.2.3).
* Cyclic shifts of format 0 (Tables 9.2.3-3 and 9.2.3-4).
* Number of PRBs of PUCCH formats 2 and 3, interlaces (clauses 9.2.3, 9.2.5.1, 9.2.5.2,
  9.2.5.3) and the code rate of `maxCodeRate` (Table 9.2.5.2-1).
* SR, LRR and UEI report indicator bits (clauses 9.2.4, 9.2.4A, 9.2.5.1).
* Multiplexing of HARQ-ACK of two priorities (clause 9.2.5.3).

Code rates are in hundredths, resource element counts per PRB include the DM-RS
exclusion.
-/

namespace FiveGLean.TS38213.PucchMux

/-! ### Format selection (clause 9.2.2) -/

/-- What determines the PUCCH format of a resource. -/
structure ResShape where
  symbols : Nat
  uciBits : Nat
  /-- the resource includes an orthogonal cover code -/
  occ : Bool := false
  /-- `useInterlacePUCCH-PUSCH` in `BWP-UplinkDedicated` -/
  interlace : Bool := false
  deriving Repr, DecidableEq

inductive Format | f0 | f1 | f2 | f3 | f4
  deriving Repr, DecidableEq

/-- Formats 0 and 2 take one or two symbols, formats 1, 3 and 4 four or more; formats 0 and 1
carry one or two HARQ-ACK/SR bits, the others more; format 4 has an orthogonal cover code
without interlaces. -/
@[req "REQ-38213-9.2.2-002" "REQ-38213-9.2.2-005" "REQ-38213-9.2.2-008"
  "REQ-38213-9.2.2-015"]
def selectFormat (r : ResShape) : Option Format :=
  if r.symbols = 1 ∨ r.symbols = 2 then
    if r.uciBits ≤ 2 then some .f0 else some .f2
  else if 4 ≤ r.symbols then
    if r.uciBits ≤ 2 then some .f1
    else if r.occ && !r.interlace then some .f4 else some .f3
  else none

/-- A short PUCCH is format 0 or 2, a long one format 1, 3 or 4. -/
theorem selectFormat_duration (r : ResShape) (f : Format) (h : selectFormat r = some f) :
    (f = .f0 ∨ f = .f2 ↔ r.symbols ≤ 2) := by
  unfold selectFormat at h
  split at h
  · rename_i hs
    split at h <;> cases h <;> simp <;> omega
  · rename_i hs
    split at h
    · split at h
      · cases h; simp; omega
      · split at h <;> (cases h; simp; omega)
    · cases h

/-! ### HARQ-ACK PUCCH (clause 9.2.3) -/

/-- The PDSCH-to-HARQ_feedback values of DCI format 1_0 for the SCS of the PUCCH. -/
@[req "REQ-38213-9.2.3-007"]
def dci10Values (mu : Nat) : List Nat :=
  if mu ≤ 3 then [1, 2, 3, 4, 5, 6, 7, 8]
  else if mu = 5 then [7, 8, 12, 16, 20, 24, 28, 32]
  else [13, 16, 24, 32, 40, 48, 56, 64]

/-- No HARQ-ACK bits, no PUCCH that only carries HARQ-ACK. -/
@[req "REQ-38213-9.2.3-005"]
def harqOnlyPucch (oAck : Nat) : Bool := oAck != 0

/-- Without a PUCCH resource indicator field the first value of Table 9.2.3-2 is used; a one or
two bit field maps to the first two or four values. -/
@[req "REQ-38213-9.2.3-034" "REQ-38213-9.2.3-035" "REQ-38213-9.2.3-036"
  "REQ-38213-9.2.3-046"]
def resourceIndicator (bits : Nat) (field : Nat) : Nat := if bits = 0 then 0 else field

theorem resourceIndicator_lt (bits field : Nat) (hb : bits ≤ 3) (hf : field < 2 ^ bits) :
    resourceIndicator bits field < 8 := by
  unfold resourceIndicator
  split
  · omega
  · have : 2 ^ bits ≤ 2 ^ 3 := Nat.pow_le_pow_right (by omega) hb
    omega

/-- Format 0: cyclic shift `m_CS` of one HARQ-ACK bit (Table 9.2.3-3). -/
@[req "REQ-38213-9.2.3-064" "REQ-38213-9.2.3-065" "REQ-38213-9.2.3-066"]
def mcs1 (ack : Bool) : Nat := if ack then 6 else 0

/-- Format 0: cyclic shift `m_CS` of two HARQ-ACK bits (Table 9.2.3-4). -/
@[req "REQ-38213-9.2.3-072" "REQ-38213-9.2.3-073"]
def mcs2 : Bool → Bool → Nat
  | false, false => 0
  | false, true => 3
  | true, true => 6
  | true, false => 9

/-- The four bit pairs have distinct cyclic shifts, three apart (a Gray code). -/
theorem mcs2_injective (a b c d : Bool) (h : mcs2 a b = mcs2 c d) : a = c ∧ b = d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp [mcs2] at h ⊢

/-! ### Number of PRBs (clauses 9.2.3, 9.2.5.1, 9.2.5.2) -/

/-- Capacity of `m` PRBs in bits times 100: `N_sc,ctrl^RB` subcarriers per PRB,
`N_symb-UCI^PUCCH` symbols, `Q_m` bits per symbol, code rate `r` in hundredths. -/
def capacity (m nSc nSymb qm r : Nat) : Nat := m * nSc * nSymb * qm * r

/-- `M_RB,min`: the smallest number of PRBs, at most `nrofPRBs`, whose capacity holds the UCI
and CRC bits; all `nrofPRBs` when they do not suffice. -/
@[req "REQ-38213-9.2.3-084" "REQ-38213-9.2.3-086" "REQ-38213-9.2.5.1-035"
  "REQ-38213-9.2.5.1-037"]
def minPrbs (nrof bits nSc nSymb qm r : Nat) : Nat :=
  ((List.range nrof).find? fun m => decide (100 * bits ≤ capacity (m + 1) nSc nSymb qm r)).elim
    nrof (· + 1)

theorem minPrbs_le (nrof bits nSc nSymb qm r : Nat) : minPrbs nrof bits nSc nSymb qm r ≤ nrof := by
  unfold minPrbs
  cases h : (List.range nrof).find? fun m =>
      decide (100 * bits ≤ capacity (m + 1) nSc nSymb qm r) with
  | none => exact Nat.le_refl _
  | some m =>
    have := List.mem_range.1 (List.mem_of_find?_eq_some h)
    simp only [Option.elim]
    omega

/-- When some number of PRBs holds the bits, `M_RB,min` does. -/
theorem minPrbs_holds (nrof bits nSc nSymb qm r m : Nat) (hm : m < nrof)
    (h : 100 * bits ≤ capacity (m + 1) nSc nSymb qm r) :
    100 * bits ≤ capacity (minPrbs nrof bits nSc nSymb qm r) nSc nSymb qm r := by
  unfold minPrbs
  cases hf : (List.range nrof).find? fun k =>
      decide (100 * bits ≤ capacity (k + 1) nSc nSymb qm r) with
  | none =>
    rw [List.find?_eq_none] at hf
    have := hf m (List.mem_range.2 hm)
    simp [h] at this
  | some k =>
    have := List.find?_some hf
    simpa using this

/-- A number of the form `2^α2 · 3^α3 · 5^α5`, as PUCCH format 3 requires. -/
def isSmooth (n : Nat) : Bool :=
  decide (0 < n) && decide (n ∣ 2 ^ 9 * 3 ^ 6 * 5 ^ 4)

/-- Format 3 rounds `M_RB,min` up to the next allowed value of `nrofPRBs`. -/
@[req "REQ-38213-9.2.3-085" "REQ-38213-9.2.5.1-036"]
def nextSmooth (m nrof : Nat) : Nat :=
  ((List.range (nrof + 1 - m)).map (m + ·)).find? isSmooth |>.getD nrof

theorem nextSmooth_le (m nrof : Nat) : nextSmooth m nrof ≤ nrof := by
  unfold nextSmooth
  cases h : ((List.range (nrof + 1 - m)).map (m + ·)).find? isSmooth with
  | none => exact Nat.le_refl _
  | some k =>
    have := List.mem_of_find?_eq_some h
    simp only [List.mem_map, List.mem_range] at this
    obtain ⟨i, hi, rfl⟩ := this
    simp only [Option.getD]
    omega

/-- With two interlaces the PUCCH takes the first one when it holds the bits, otherwise both. -/
@[req "REQ-38213-9.2.3-087" "REQ-38213-9.2.5.1-038"]
def interlacesUsed (bits m0 nSc nSymb qm r : Nat) (hasSecond : Bool) : Nat :=
  if 100 * bits ≤ capacity m0 nSc nSymb qm r then 1 else if hasSecond then 2 else 1

/-! ### Code rate (Table 9.2.5.2-1) -/

/-- `maxCodeRate` to the code rate in hundredths; 7 is reserved. -/
@[req "REQ-38213-9.2.5.2-005" "REQ-38213-9.2.5.2-015" "REQ-38213-9.2.5.2-058"]
def codeRate : Nat → Option Nat
  | 0 => some 8 | 1 => some 15 | 2 => some 25 | 3 => some 35 | 4 => some 45 | 5 => some 60
  | 6 => some 80 | _ => none

theorem codeRate_mono (a b x y : Nat) (hab : a < b) (ha : codeRate a = some x)
    (hb : codeRate b = some y) : x < y := by
  unfold codeRate at ha hb
  split at ha <;> split at hb <;> simp_all <;> omega

/-! ### SR, LRR and UEI report indicator bits -/

/-- The `⌈log2(K + 1)⌉` bits of `K` SRs and UEI report indicators; all zero is negative. -/
@[req "REQ-38213-9.2.5.1-029" "REQ-38213-9.2.5.1-031" "REQ-38213-9.2.5.1-034"]
def srBits (k : Nat) : Nat := Nat.clog 2 (k + 1)

/-- The bits tell every SR occasion and the negative value apart. -/
theorem srBits_enough (k : Nat) : k + 1 ≤ 2 ^ srBits k := Nat.le_pow_clog (by omega) _

theorem srBits_zero : srBits 0 = 0 := by simp [srBits]

/-- One of `K` SRs or UEIRIs, in the order of the configuration. -/
structure SrEntry where
  id : Nat
  positive : Bool
  lrr : Bool := false
  ueir : Bool := false
  deriving Repr, DecidableEq

/-- The reported value: a positive LRR first, else a positive UEIRI, else a positive SR, 0 for
all negative. -/
@[req "REQ-38213-9.2.5.1-030" "REQ-38213-9.2.5.1-032" "REQ-38213-9.2.5.1-033"]
def srValue (es : List SrEntry) : Nat :=
  let pick := (es.find? fun e => e.positive && e.lrr).orElse fun _ =>
    (es.find? fun e => e.positive && e.ueir).orElse fun _ => es.find? (·.positive)
  match pick with
  | some e => e.id
  | none => 0

theorem srValue_negative (es : List SrEntry) (h : ∀ e ∈ es, e.positive = false) :
    srValue es = 0 := by
  have h1 : (es.find? fun e => e.positive && e.lrr) = none :=
    List.find?_eq_none.2 fun e he => by simp [h e he]
  have h2 : (es.find? fun e => e.positive && e.ueir) = none :=
    List.find?_eq_none.2 fun e he => by simp [h e he]
  have h3 : (es.find? (·.positive)) = none :=
    List.find?_eq_none.2 fun e he => by simp [h e he]
  simp [srValue, h1, h2, h3]

/-- An SR PUCCH yields to a UEIRI PUCCH, which yields to an LRR PUCCH. -/
inductive SrKind | sr | ueir | lrr
  deriving Repr, DecidableEq

@[req "REQ-38213-9.2.4A-010" "REQ-38213-9.2.4A-011"]
def srKindKept : SrKind → SrKind → SrKind
  | .lrr, _ => .lrr
  | _, .lrr => .lrr
  | .ueir, _ => .ueir
  | _, .ueir => .ueir
  | .sr, .sr => .sr

theorem srKindKept_comm (a b : SrKind) : srKindKept a b = srKindKept b a := by
  cases a <;> cases b <;> rfl

/-- A PUCCH with a UEIRI is sent only when the indicator is positive, in an occasion with
enough symbols. -/
@[req "REQ-38213-9.2.4A-006" "REQ-38213-9.2.4A-007"]
def ueirTransmit (positive : Bool) (available nrofSymbols : Nat) : Bool :=
  positive && decide (nrofSymbols ≤ available)

/-- The UEIRI periodicity of one slot has offset zero and every slot is an occasion. -/
@[req "REQ-38213-9.2.4A-003" "REQ-38213-9.2.4A-004"]
def ueirSlotOccasion (slot offset period : Nat) : Bool := (slot + period - offset) % period == 0

theorem ueirSlotOccasion_every (n : Nat) : ueirSlotOccasion n 0 1 = true := by
  simp [ueirSlotOccasion, Nat.mod_one]

/-! ### Two priorities in one PUCCH (clause 9.2.5.3) -/

/-- One HARQ-ACK bit of each priority: the bit of priority 1 is first, for Table 9.2.3-4
(format 0) or the QPSK symbol (format 1). -/
@[req "REQ-38213-9.2.5.3-019" "REQ-38213-9.2.5.3-020" "REQ-38213-9.2.5.3-021"]
def twoPriorityBits (highAck lowAck : Bool) : Bool × Bool := (highAck, lowAck)

/-- The format 0 cyclic shift of one bit of each priority. -/
def mixedMcs (highAck lowAck : Bool) : Nat :=
  mcs2 (twoPriorityBits highAck lowAck).1 (twoPriorityBits highAck lowAck).2

/-- The PUCCH resource set is chosen for `O_ACK,0 + O_ACK,1`, the SR bits of priority 1 counting
with the second. -/
@[req "REQ-38213-9.2.5.3-005" "REQ-38213-9.2.5.3-008" "REQ-38213-9.2.5.3-009"]
def mixedUci (oAck0 oAck1 oSr1 : Nat) (format234 : Bool) : Nat :=
  oAck0 + oAck1 + (if format234 then oSr1 else 0)

/-- The capacity test of two code rates `r_0` (priority 0) and `r_1` (priority 1):
`(O_0 + O_CRC0) r_1 + (O_1 + O_CRC1) r_0 ≤ M N_sc N_symb Q_m r_0 r_1`, rates in hundredths. -/
@[req "REQ-38213-9.2.5.3-011" "REQ-38213-9.2.5.3-025"]
def mixedFits (o0 o1 m nSc nSymb qm r0 r1 : Nat) : Bool :=
  decide (100 * (o0 * r1 + o1 * r0) ≤ m * nSc * nSymb * qm * r0 * r1)

/-- With equal rates the test is the single rate one for `O_0 + O_1` bits. -/
theorem mixedFits_equal_rate (o0 o1 m nSc nSymb qm r : Nat) (hr : 0 < r) :
    mixedFits o0 o1 m nSc nSymb qm r r = decide (100 * (o0 + o1) ≤ capacity m nSc nSymb qm r) := by
  unfold mixedFits capacity
  have e1 : 100 * (o0 * r + o1 * r) = 100 * (o0 + o1) * r := by
    rw [← Nat.add_mul, ← Nat.mul_assoc]
  have e2 : m * nSc * nSymb * qm * r * r = (m * nSc * nSymb * qm * r) * r := rfl
  rw [e1, e2]
  exact decide_eq_decide.2 (Nat.mul_le_mul_right_iff hr)

/-- Over interlaces both are used when the first alone does not fit the bits. -/
@[req "REQ-38213-9.2.5.3-023" "REQ-38213-9.2.5.3-024" "REQ-38213-9.2.5.3-026"
  "REQ-38213-9.2.5.3-027"]
def mixedInterlaces (o0 o1 m0 nSc nSymb qm r0 r1 : Nat) (hasSecond : Bool) : Nat :=
  if hasSecond && !mixedFits o0 o1 m0 nSc nSymb qm r0 r1 then 2 else 1

/-! ### SL HARQ-ACK against DL UCI (clause 9.2.5.0) -/

/-- Which PUCCH wins: `true` for the sidelink HARQ-ACK PUCCH. With a priority index 1 second
PUCCH the sidelink one needs `sl-PriorityThreshold-UL-URLLC`. -/
@[req "REQ-38213-9.2.5.0-002" "REQ-38213-9.2.5.0-005" "REQ-38213-9.2.5.0-007"
  "REQ-38213-9.2.5.0-009"]
def slWins (slPriority : Nat) (secondHighPriority : Bool) (urllcThreshold threshold : Option Nat) :
    Bool :=
  if secondHighPriority then urllcThreshold.any (decide <| slPriority < ·)
  else threshold.any (decide <| slPriority < ·)

theorem slWins_urllc_unset (p : Nat) (t : Option Nat) : slWins p true none t = false := by
  simp [slWins]

end FiveGLean.TS38213.PucchMux
