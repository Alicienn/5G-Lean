/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38212.DciSize
import FiveGLean.TS38214.CsiCommon
import Mathlib.Data.Nat.Prime.Basic

/-!
# TS 38.212 clauses 7.3.1.1.1 and 7.3.1.2.1: the fallback DCI formats 0_0 and 1_0

The field layouts of DCI formats 0_0 and 1_0 for every RNTI, as functions of the cell
configuration, and a field codec.

Theorems: decoding returns the encoded field values; in a common search space every variant
of format 1_0 has the same size; format 0_0 can always be fitted to the size of format 1_0;
all ones in the frequency domain assignment is never a valid allocation, so it can mark a
PDCCH order. In a UE-specific search space of FR2-2 with `ChannelAccessMode2-r17`, the PDCCH
order is two bits shorter than format 1_0 (`order_size_mismatch`).
-/

namespace FiveGLean.TS38212.Fallback

/-- `⌈log₂ n⌉`, with `0` for `n ≤ 1`. -/
abbrev clog : Nat → Nat := FiveGLean.TS38214.Csi.ceilLog2

/-! ## Field codec -/

/-- `w` bits of `v`, most significant first. -/
def natBits (w v : Nat) : Bits :=
  (List.range w).reverse.map fun i => (v / 2 ^ i) % 2 == 1

/-- The value of bits written most significant first. -/
def bitsVal (b : Bits) : Nat := b.foldl (fun n x => 2 * n + x.toNat) 0

theorem length_natBits (w v : Nat) : (natBits w v).length = w := by
  simp [natBits]

theorem natBits_succ (w v : Nat) : natBits (w + 1) v = natBits w (v / 2) ++ [v % 2 == 1] := by
  unfold natBits
  rw [List.range_succ_eq_map, List.reverse_cons, List.map_append]
  congr 1
  · rw [← List.map_reverse, List.map_map]
    apply List.map_congr_left
    intro i _
    simp only [Function.comp, Nat.pow_succ]
    rw [Nat.mul_comm, ← Nat.div_div_eq_div_mul]
  · simp

theorem bitsVal_append_bit (b : Bits) (x : Bool) :
    bitsVal (b ++ [x]) = 2 * bitsVal b + x.toNat := by
  simp [bitsVal, List.foldl_append]

theorem bitsVal_natBits (w v : Nat) (h : v < 2 ^ w) : bitsVal (natBits w v) = v := by
  induction w generalizing v with
  | zero =>
    simp at h
    subst h
    rfl
  | succ w ih =>
    rw [natBits_succ, bitsVal_append_bit, ih (v / 2) (by rw [Nat.pow_succ] at h; omega)]
    rcases Nat.mod_two_eq_zero_or_one v with hm | hm <;> simp [hm] <;> omega

/-- The bits of a list of `(width, value)` fields, the first field first and the most
significant bit of each field first. -/
@[req "REQ-38212-7.3.1-030"]
def encodeFields : List (Nat × Nat) → Bits
  | [] => []
  | (w, v) :: fs => natBits w v ++ encodeFields fs

/-- Split `b` into fields of the given widths. -/
def decodeFields : List Nat → Bits → List Nat
  | [], _ => []
  | w :: ws, b => bitsVal (b.take w) :: decodeFields ws (b.drop w)

theorem length_encodeFields (fs : List (Nat × Nat)) :
    (encodeFields fs).length = (fs.map (·.1)).sum := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [encodeFields, length_natBits, ih]

/-- A receiver which knows the field widths reads back every value that fits its field, also
when padding follows the fields. -/
theorem decode_encode (fs : List (Nat × Nat)) (pad : Bits) (h : ∀ f ∈ fs, f.2 < 2 ^ f.1) :
    decodeFields (fs.map (·.1)) (encodeFields fs ++ pad) = fs.map (·.2) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    obtain ⟨w, v⟩ := f
    have hv : v < 2 ^ w := h (w, v) (List.mem_cons_self ..)
    simp only [List.map_cons, decodeFields, encodeFields, List.append_assoc]
    rw [List.take_left' (length_natBits w v), List.drop_left' (length_natBits w v),
      bitsVal_natBits w v hv, ih fun f hf => h f (List.mem_cons_of_mem _ hf)]

/-! ## Widths which depend on the configuration -/

/-- `⌈log₂(N(N+1)/2)⌉`: resource allocation type 1 over `N` resource blocks. -/
@[req "REQ-38212-7.3.1.2.1-005" "REQ-38212-7.3.1.1.1-011"]
def fdraBits (nRB : Nat) : Nat := clog (nRB * (nRB + 1) / 2)

/-- What of the cell decides the widths of the fallback formats. -/
structure Cell where
  /-- Shared spectrum channel access in frequency range 1. -/
  shared1 : Bool := false
  /-- Frequency range 2-2. -/
  fr22 : Bool := false
  /-- `ChannelAccessMode2-r17` is provided. -/
  mode2 : Bool := false
  /-- The DCI format is monitored in a common search space. -/
  css : Bool := true
  deriving DecidableEq, Repr

/-- `ChannelAccess-CPext`. -/
@[req "REQ-38212-7.3.1.2.1-067" "REQ-38212-7.3.1.1.1-024"]
def Cell.chan (c : Cell) : Nat := if c.shared1 || (c.fr22 && c.mode2) then 2 else 0

/-- The reserved bits which follow `ChannelAccess-CPext` in formats 1_0. -/
@[req "REQ-38212-7.3.1.2.1-068" "REQ-38212-7.3.1.2.1-131"]
def Cell.chanReserved (c : Cell) : Nat := if c.css && c.fr22 && c.chan = 0 then 2 else 0

/-- Shared spectrum in FR1 or FR2-2: the wider reserved fields of P-RNTI, SI-RNTI and
RA-RNTI. -/
def Cell.wide (c : Cell) : Bool := c.shared1 || c.fr22

/-! ## Format 1_0 -/

/-- C-RNTI, CS-RNTI or MCS-C-RNTI: identifier, frequency and time domain assignment. -/
@[req "REQ-38212-7.3.1.2.1-003" "REQ-38212-7.3.1.2.1-005" "REQ-38212-7.3.1.2.1-057"
  "REQ-38212-7.3.1.2.1-058"]
def crntiHead (nRB : Nat) : List Nat := [1, fdraBits nRB, 4, 1]

/-- MCS, new data indicator, redundancy version and HARQ process number. -/
@[req "REQ-38212-7.3.1.2.1-059" "REQ-38212-7.3.1.2.1-060" "REQ-38212-7.3.1.2.1-061"
  "REQ-38212-7.3.1.2.1-062"]
def crntiData : List Nat := [5, 1, 2, 4]

/-- DAI, PUCCH power command, PUCCH resource and HARQ timing. -/
@[req "REQ-38212-7.3.1.2.1-063" "REQ-38212-7.3.1.2.1-064" "REQ-38212-7.3.1.2.1-065"
  "REQ-38212-7.3.1.2.1-066"]
def crntiHarq : List Nat := [2, 2, 3, 3]

def crnti10 (c : Cell) (nRB : Nat) : List Nat :=
  crntiHead nRB ++ crntiData ++ crntiHarq ++ [c.chan, c.chanReserved]

/-- Step 4A of clause 7.3.1.0: the fields of format 1_0 monitored in a UE-specific search space,
determined as in clause 7.3.1.2.1 with the number of resource blocks of `dciStep4ARbs`. -/
@[req "REQ-38212-7.3.1.0-037"]
def step4AFormat10 (c : Cell) (coreset0 : Option Nat) (initialDlBwp : Nat) : List Nat :=
  crnti10 { c with css := false } (dciStep4ARbs coreset0 initialDlBwp)

/-- P-RNTI, `m` bits of TRS availability indication. -/
@[req "REQ-38212-7.3.1.2.1-070" "REQ-38212-7.3.1.2.1-072" "REQ-38212-7.3.1.2.1-075"
  "REQ-38212-7.3.1.2.1-092"]
def prnti10 (c : Cell) (nRB m : Nat) : List Nat :=
  [2, 8, fdraBits nRB, 4, 1, 5, 2, m, (if c.wide then 8 else 6) - m]

/-- SI-RNTI. -/
@[req "REQ-38212-7.3.1.2.1-094" "REQ-38212-7.3.1.2.1-099" "REQ-38212-7.3.1.2.1-100"
  "REQ-38212-7.3.1.2.1-101"]
def sirnti10 (c : Cell) (nRB : Nat) : List Nat :=
  [fdraBits nRB, 4, 1, 5, 2, 1, if c.wide then 17 else 15]

/-- RA-RNTI or MsgB-RNTI, `a` bits of SFN. -/
@[req "REQ-38212-7.3.1.2.1-103" "REQ-38212-7.3.1.2.1-108" "REQ-38212-7.3.1.2.1-110"]
def rarnti10 (c : Cell) (nRB a : Nat) : List Nat :=
  [fdraBits nRB, 4, 1, 5, 2, a, (if c.wide then 18 else 16) - a]

/-- TC-RNTI. -/
@[req "REQ-38212-7.3.1.2.1-112" "REQ-38212-7.3.1.2.1-118" "REQ-38212-7.3.1.2.1-124"
  "REQ-38212-7.3.1.2.1-127"]
def tcrnti10 (c : Cell) (nRB : Nat) : List Nat :=
  [1, fdraBits nRB, 4, 1, 5, 1, 2, 4, 2, 2, 3, 3, c.chan, c.chanReserved]

/-- The optional fields of a PDCCH order. `candidates` is the number of candidate cells of
`EarlyUL-SyncConfig` (`0` when it is not configured). -/
structure Order where
  candidates : Nat := 0
  association : Bool := false
  pathlossOffset : Bool := false
  prachResource : Bool := false
  rachOccasion : Bool := false
  deriving DecidableEq, Repr

/-- Width of the cell indicator. -/
def Order.cellBits (o : Order) : Nat := if o.candidates = 0 then 0 else clog (o.candidates + 1)

/-- `Y₁`: the cell indicator and the retransmission indicator. -/
@[req "REQ-38212-7.3.1.2.1-051"]
def Order.y1 (o : Order) : Nat := if o.candidates = 0 then 0 else o.cellBits + 1

/-- The reserved bits of a PDCCH order: `12` or `10` minus `Y₁ … Y₅`, where `Y₂ … Y₅` are one
for each of the four optional one-bit fields that is present. -/
@[req "REQ-38212-7.3.1.2.1-048" "REQ-38212-7.3.1.2.1-049" "REQ-38212-7.3.1.2.1-052"
  "REQ-38212-7.3.1.2.1-053"]
def orderReserved (c : Cell) (o : Order) : Nat :=
  (if c.shared1 || (c.fr22 && c.css) then 12 else 10) - o.y1 - o.association.toNat -
    o.pathlossOffset.toNat - o.prachResource.toNat - o.rachOccasion.toNat

attribute [req "REQ-38212-7.3.1.2.1-054" "REQ-38212-7.3.1.2.1-055"] orderReserved

/-- PDCCH order: format 1_0 with C-RNTI and all ones in the frequency domain assignment. -/
@[req "REQ-38212-7.3.1.2.1-007" "REQ-38212-7.3.1.2.1-012" "REQ-38212-7.3.1.2.1-014"]
def order10 (c : Cell) (nRB : Nat) (o : Order) : List Nat :=
  [1, fdraBits nRB, 6, 1, 6, 4, o.cellBits, o.association.toNat,
    if o.candidates = 0 then 0 else 1, o.pathlossOffset.toNat, o.prachResource.toNat,
    o.rachOccasion.toNat, orderReserved c o]

/-- Size of the variants of format 1_0 in a common search space. -/
def commonSize10 (c : Cell) (nRB : Nat) : Nat := fdraBits nRB + if c.wide then 30 else 28

theorem crnti10_size (c : Cell) (nRB : Nat) :
    (crnti10 c nRB).sum = fdraBits nRB + 28 + c.chan + c.chanReserved := by
  simp [crnti10, crntiHead, crntiData, crntiHarq]
  omega

theorem chan_add_reserved (c : Cell) (hcss : c.css = true)
    (hfr : ¬(c.shared1 = true ∧ c.fr22 = true)) :
    c.chan + c.chanReserved = if c.wide then 2 else 0 := by
  obtain ⟨s, f, m, x⟩ := c
  simp only at hcss hfr
  subst hcss
  cases s <;> cases f <;> cases m <;> simp_all [Cell.chan, Cell.chanReserved, Cell.wide]

/-- In a common search space all the variants of format 1_0 have the same size, so a UE needs
one size for them. -/
theorem common10_sizes (c : Cell) (nRB m a : Nat) (o : Order) (hcss : c.css = true)
    (hfr : ¬(c.shared1 = true ∧ c.fr22 = true)) (hm : m ≤ 6) (ha : a ≤ 2)
    (ho : o.cellBits ≤ 5) :
    (crnti10 c nRB).sum = commonSize10 c nRB ∧ (prnti10 c nRB m).sum = commonSize10 c nRB ∧
      (sirnti10 c nRB).sum = commonSize10 c nRB ∧
      (rarnti10 c nRB a).sum = commonSize10 c nRB ∧
      (tcrnti10 c nRB).sum = commonSize10 c nRB ∧
      (order10 c nRB o).sum = commonSize10 c nRB := by
  have h2 := chan_add_reserved c hcss hfr
  have horder : (if c.shared1 || (c.fr22 && c.css) then 12 else 10) =
      if c.wide then 12 else 10 := by
    simp [Cell.wide, hcss]
  have hy : o.y1 + o.association.toNat + o.pathlossOffset.toNat + o.prachResource.toNat +
      o.rachOccasion.toNat ≤ 10 := by
    have := Bool.toNat_le o.association
    have := Bool.toNat_le o.pathlossOffset
    have := Bool.toNat_le o.prachResource
    have := Bool.toNat_le o.rachOccasion
    have : o.y1 ≤ 6 := by unfold Order.y1; split <;> omega
    omega
  have hy1 : o.cellBits + (if o.candidates = 0 then 0 else 1) = o.y1 := by
    unfold Order.y1 Order.cellBits
    split <;> simp
  unfold commonSize10
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [crnti10_size]
    split at h2 <;> simp [*] <;> omega
  · simp only [prnti10, List.sum_cons, List.sum_nil]
    split <;> omega
  · simp only [sirnti10, List.sum_cons, List.sum_nil]
    split <;> omega
  · simp only [rarnti10, List.sum_cons, List.sum_nil]
    split <;> omega
  · simp only [tcrnti10, List.sum_cons, List.sum_nil]
    split at h2 <;> simp [*] <;> omega
  · simp only [order10, orderReserved, horder, List.sum_cons, List.sum_nil]
    generalize (if o.candidates = 0 then 0 else 1) = z at hy1 ⊢
    split <;> omega

/-- The PDCCH order has the size of format 1_0 with C-RNTI, except in a UE-specific search
space of FR2-2 with `ChannelAccessMode2-r17`. -/
theorem order_size_eq (c : Cell) (nRB : Nat) (o : Order) (ho : o.cellBits ≤ 5)
    (hfr : ¬(c.shared1 = true ∧ c.fr22 = true))
    (hc : c.css = true ∨ ¬(c.fr22 = true ∧ c.mode2 = true)) :
    (order10 c nRB o).sum = (crnti10 c nRB).sum := by
  have hres : c.chan + c.chanReserved =
      if c.shared1 || (c.fr22 && c.css) then 2 else 0 := by
    obtain ⟨s, f, m, x⟩ := c
    simp only at hc hfr
    cases s <;> cases f <;> cases m <;> cases x <;>
      simp_all [Cell.chan, Cell.chanReserved]
  have hy : o.y1 + o.association.toNat + o.pathlossOffset.toNat + o.prachResource.toNat +
      o.rachOccasion.toNat ≤ 10 := by
    have := Bool.toNat_le o.association
    have := Bool.toNat_le o.pathlossOffset
    have := Bool.toNat_le o.prachResource
    have := Bool.toNat_le o.rachOccasion
    have : o.y1 ≤ 6 := by unfold Order.y1; split <;> omega
    omega
  have hy1 : o.cellBits + (if o.candidates = 0 then 0 else 1) = o.y1 := by
    unfold Order.y1 Order.cellBits
    split <;> simp
  rw [crnti10_size]
  simp only [order10, orderReserved, List.sum_cons, List.sum_nil]
  generalize (if o.candidates = 0 then 0 else 1) = z at hy1 ⊢
  split at hres <;> simp [*] <;> omega

/-- In a UE-specific search space of FR2-2 with `ChannelAccessMode2-r17`, the PDCCH order is
two bits shorter than the format it shares its identifier and RNTI with. -/
theorem order_size_mismatch (nRB : Nat) (o : Order) (ho : o.cellBits ≤ 5) :
    let c : Cell := { fr22 := true, mode2 := true, css := false }
    (order10 c nRB o).sum + 2 = (crnti10 c nRB).sum := by
  intro c
  have hy : o.y1 + o.association.toNat + o.pathlossOffset.toNat + o.prachResource.toNat +
      o.rachOccasion.toNat ≤ 10 := by
    have := Bool.toNat_le o.association
    have := Bool.toNat_le o.pathlossOffset
    have := Bool.toNat_le o.prachResource
    have := Bool.toNat_le o.rachOccasion
    have : o.y1 ≤ 6 := by unfold Order.y1; split <;> omega
    omega
  have hy1 : o.cellBits + (if o.candidates = 0 then 0 else 1) = o.y1 := by
    unfold Order.y1 Order.cellBits
    split <;> simp
  rw [crnti10_size]
  simp only [order10, orderReserved, List.sum_cons, List.sum_nil, c, Cell.chan,
    Cell.chanReserved]
  generalize (if o.candidates = 0 then 0 else 1) = z at hy1 ⊢
  simp
  omega

/-! ## All ones marks a PDCCH order -/

/-- `N(N+1)/2` is not a power of two for `N ≥ 2`. -/
theorem triangular_ne_two_pow (n k : Nat) (h : 2 ≤ n) : n * (n + 1) / 2 ≠ 2 ^ k := by
  intro he
  have heven : n * (n + 1) % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;>
      simp [Nat.mul_mod, Nat.add_mod, hn]
  have h2 : n * (n + 1) = 2 ^ (k + 1) := by
    rw [Nat.pow_succ]
    omega
  have key : ∀ d, d ∣ 2 ^ (k + 1) → d % 2 = 1 → d = 1 := by
    intro d hd hodd
    obtain ⟨i, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    rcases i with - | i
    · rfl
    · rw [Nat.pow_succ] at hodd
      omega
  rcases Nat.mod_two_eq_zero_or_one n with hn | hn
  · have := key (n + 1) ⟨n, by rw [← h2, Nat.mul_comm]⟩ (by omega)
    omega
  · have := key n ⟨n + 1, h2.symm⟩ hn
    omega

/-- With at least two resource blocks, the all-ones value of the frequency domain assignment
is not below `N(N+1)/2`, the number of type 1 allocations. -/
theorem allOnes_not_allocation (nRB : Nat) (h : 2 ≤ nRB) :
    nRB * (nRB + 1) / 2 ≤ 2 ^ fdraBits nRB - 1 := by
  have hle : nRB * (nRB + 1) / 2 ≤ 2 ^ clog (nRB * (nRB + 1) / 2) :=
    FiveGLean.TS38214.Csi.le_two_pow_ceilLog2 _
  have hne := triangular_ne_two_pow nRB (clog (nRB * (nRB + 1) / 2)) h
  unfold fdraBits
  omega

/-- Format 1_0 with the given frequency domain assignment is a PDCCH order: its CRC is
scrambled by C-RNTI and all bits of the assignment are ones. -/
@[req "REQ-38212-7.3.1.2.1-006"]
def isPdcchOrder (cRnti : Bool) (nRB fdra : Nat) : Bool :=
  cRnti && fdra == 2 ^ fdraBits nRB - 1

/-- With at least two resource blocks a PDCCH order is never a type 1 allocation. -/
theorem isPdcchOrder_not_allocation (nRB fdra : Nat) (h : 2 ≤ nRB)
    (ho : isPdcchOrder true nRB fdra = true) : nRB * (nRB + 1) / 2 ≤ fdra := by
  have hf : fdra = 2 ^ fdraBits nRB - 1 := by simpa [isPdcchOrder] using ho
  have hle : nRB * (nRB + 1) / 2 ≤ 2 ^ clog (nRB * (nRB + 1) / 2) :=
    FiveGLean.TS38214.Csi.le_two_pow_ceilLog2 _
  have hne := triangular_ne_two_pow nRB (clog (nRB * (nRB + 1) / 2)) h
  unfold fdraBits at hf
  omega

/-! ## Format 0_0 -/

/-- The frequency domain assignment of format 0_0: with interlaced allocation 5 or 6 bits plus
`Y`, else resource allocation type 1 (with frequency hopping the offset takes the most
significant of these bits). -/
@[req "REQ-38212-7.3.1.1.1-006" "REQ-38212-7.3.1.1.1-013" "REQ-38212-7.3.1.1.1-014"
  "REQ-38212-7.3.1.1.1-016"]
def fdra00 (interlace : Option (Bool × Nat)) (css : Bool) (nRB : Nat) : Nat :=
  match interlace with
  | some (scs30, nRBSets) => (if scs30 then 5 else 6) + if css then 0 else fdraBits nRBSets
  | none => fdraBits nRB

/-- Format 0_0 without padding: identifier, assignments and hopping flag, then MCS, new data
indicator, redundancy version, HARQ process, power command and channel access. -/
@[req "REQ-38212-7.3.1.1.1-003" "REQ-38212-7.3.1.1.1-017" "REQ-38212-7.3.1.1.1-018"]
def head00 (fdra : Nat) : List Nat := [1, fdra, 4, 1]

@[req "REQ-38212-7.3.1.1.1-019" "REQ-38212-7.3.1.1.1-020" "REQ-38212-7.3.1.1.1-021"
  "REQ-38212-7.3.1.1.1-022"]
def data00 : List Nat := [5, 1, 2, 4]

@[req "REQ-38212-7.3.1.1.1-023" "REQ-38212-7.3.1.1.1-024"]
def tail00 (c : Cell) : List Nat := [2, c.chan]

def format00 (c : Cell) (fdra : Nat) : List Nat := head00 fdra ++ data00 ++ tail00 c

theorem format00_size (c : Cell) (fdra : Nat) : (format00 c fdra).sum = fdra + 20 + c.chan := by
  simp [format00, head00, data00, tail00]
  omega

/-- Format 0_0 can always be fitted to the size of format 1_0 in the common search space: when
it is too long, its frequency domain assignment has enough bits to truncate. -/
theorem fit00_possible (c : Cell) (pre fdra post : Bits) (nRB : Nat)
    (hpre : pre.length = 1) (hpost : post.length = 19 + c.chan) :
    (dci00Fit pre fdra post (commonSize10 c nRB)).length = commonSize10 c nRB := by
  refine length_dci00Fit _ _ _ _ ?_
  have hc : c.chan ≤ 2 := by unfold Cell.chan; split <;> omega
  unfold commonSize10
  split <;> omega

/-- The UL/SUL indicator takes the last bit, after the padding: present when the cell has a
supplementary uplink and format 1_0 is longer than format 0_0 before padding. -/
@[req "REQ-38212-7.3.1.1.1-025" "REQ-38212-7.3.1.1.1-026" "REQ-38212-7.3.1.1.1-027"]
def withSulIndicator (sul : Bool) (fields : Bits) (indicator : Bool) (size10 : Nat) : Bits :=
  if sul && fields.length < size10 then dciPadTo (size10 - 1) fields ++ [indicator]
  else dciPadTo size10 fields

theorem length_withSulIndicator (sul : Bool) (fields : Bits) (x : Bool) (size10 : Nat)
    (h : fields.length ≤ size10) : (withSulIndicator sul fields x size10).length = size10 := by
  unfold withSulIndicator
  split
  · next hc =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    simp only [List.length_append, length_dciPadTo, List.length_cons, List.length_nil]
    omega
  · rw [length_dciPadTo]
    omega

/-! ## Example -/

/-- A 20 MHz cell with 51 resource blocks: format 1_0 has 39 bits in every variant, and the
fields of a C-RNTI assignment are read back. -/
example :
    fdraBits 51 = 11 ∧ (crnti10 {} 51).sum = 39 ∧ (sirnti10 {} 51).sum = 39 ∧
      decodeFields (crnti10 {} 51) (encodeFields ((crnti10 {} 51).zip
        [1, 700, 3, 0, 20, 1, 2, 5, 1, 2, 4, 2, 0, 0])) =
        [1, 700, 3, 0, 20, 1, 2, 5, 1, 2, 4, 2, 0, 0] := by
  decide +kernel

end FiveGLean.TS38212.Fallback
