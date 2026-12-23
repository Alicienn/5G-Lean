/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.PrachOccasions

/-!
# TS 38.213 clauses 8.1A to 8.4: MsgA, MsgB, Msg3 and Msg4

The MsgA PUSCH occasions and their mapping to preambles, the MsgB and RAR windows and
their follow-up, the frequency domain assignment of a RAR UL grant and the hopping offset of
Table 8.3-1, and the minimum processing times. Times are in microseconds, symbols and slots
are counted from the start of the period considered.
-/

namespace FiveGLean.TS38213.Type2Access

/-! ### MsgA PUSCH occasions (clause 8.1A) -/

/-- Number of consecutive preambles mapped to one PUSCH occasion and DMRS resource:
`ceil(T_preamble / T_PUSCH)`. -/
@[req "REQ-38213-8.1A-034" "REQ-38213-8.1A-038" "REQ-38213-8.1A-043"]
def preamblesPerPo (tPreamble tPusch : Nat) : Nat := (tPreamble + tPusch - 1) / tPusch

/-- PUSCH resource (occasion and DMRS) of the preamble with position `p` in the preamble
order. -/
@[req "REQ-38213-8.1A-035" "REQ-38213-8.1A-036" "REQ-38213-8.1A-037" "REQ-38213-8.1A-006"]
def resourceOfPreamble (nPreamble p : Nat) : Nat := p / nPreamble

/-- Position of a PUSCH resource: frequency occasion, DMRS resource, time occasion in the
slot, slot, in this order. -/
@[req "REQ-38213-8.1A-039" "REQ-38213-8.1A-040" "REQ-38213-8.1A-041" "REQ-38213-8.1A-042"]
def resourceIndex (nF nDmrs nT f d t s : Nat) : Nat := ((s * nT + t) * nDmrs + d) * nF + f

/-- At most `nPreamble` preambles share one PUSCH resource. -/
theorem resourceOfPreamble_block (n r p : Nat) (hn : 0 < n) :
    resourceOfPreamble n p = r ↔ r * n ≤ p ∧ p < (r + 1) * n := by
  unfold resourceOfPreamble
  constructor
  · intro h
    subst h
    refine ⟨Nat.div_mul_le_self _ _, ?_⟩
    have h1 := Nat.div_add_mod p n
    have h2 := Nat.mod_lt p hn
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (p / n)]
    omega
  · intro ⟨h1, h2⟩
    exact Nat.div_eq_of_lt_le h1 h2

/-- The mapping has room for all preambles: `T_PUSCH` resources of `N_preamble` preambles
hold `T_preamble` preambles. -/
theorem preamblesPerPo_covers (tp tq : Nat) (h : 0 < tq) : tp ≤ preamblesPerPo tp tq * tq := by
  unfold preamblesPerPo
  have h1 := Nat.div_add_mod (tp + tq - 1) tq
  have h2 := Nat.mod_lt (tp + tq - 1) h
  rw [Nat.mul_comm] at h1
  omega

/-- The UE sends the MsgA PUSCH only if its occasion is mapped to a preamble of a valid
PRACH occasion that was transmitted. -/
@[req "REQ-38213-8.1A-001" "REQ-38213-8.1A-004"]
def msgAPuschSent (mappedToValid preambleSent : Bool) : Bool := mappedToValid && preambleSent

/-- A preamble without a valid PUSCH occasion can still be sent. -/
@[req "REQ-38213-8.1A-005"]
def preambleSendable (validRo _mappedToValidPo : Bool) : Bool := validRo

/-- The MsgA PUSCH uses RV 0. -/
@[req "REQ-38213-8.1A-002"]
def msgARv : Nat := 0

/-- The PUSCH starts at least `N` symbols after the PRACH (`Prach.separationSymbols`). -/
@[req "REQ-38213-8.1A-003"]
def msgAGapOk (mu gap : Nat) : Bool := (Prach.separationSymbols mu).any (· ≤ gap)

/-- MsgA PUSCH configuration of the active UL BWP, else the one of the initial UL BWP. -/
@[req "REQ-38213-8.1A-007" "REQ-38213-8.1A-008"]
def msgAConfig {α : Type} (active initial : Option α) : Option α := active.or initial

/-- First RB of the frequency occasion `k`: offset of the first one, then occasions of
`nRb` RBs separated by `guard` RBs. -/
@[req "REQ-38213-8.1A-009" "REQ-38213-8.1A-010" "REQ-38213-8.1A-011" "REQ-38213-8.1A-012"]
def poFirstRb (first nRb guard k : Nat) : Nat := first + k * (nRb + guard)

/-- Occasions do not overlap. -/
theorem poFirstRb_apart (f n g k k' : Nat) (h : k < k') :
    poFirstRb f n g k + n ≤ poFirstRb f n g k' := by
  unfold poFirstRb
  have := Nat.mul_le_mul_right (n + g) (Nat.succ_le_of_lt h)
  rw [Nat.succ_mul] at this
  omega

/-- First symbol of the time occasion `t` of a slot: occasions of equal duration separated
by the guard period. -/
@[req "REQ-38213-8.1A-022" "REQ-38213-8.1A-023" "REQ-38213-8.1A-024"]
def poFirstSymbol (s len guard t : Nat) : Nat := s + t * (len + guard)

/-- In a PRACH or PUSCH slot, the UE does not send both a preamble and a MsgA PUSCH. -/
@[req "REQ-38213-8.1A-021"]
def msgASlotOk (preamble pusch : Bool) : Bool := !(preamble && pusch)

/-- A PUSCH occasion is valid if it overlaps no valid PRACH occasion and either lies within
uplink symbols, or does not precede an SS/PBCH block of its slot and starts `gap` symbols
after the last downlink and SS/PBCH symbols. -/
@[req "REQ-38213-8.1A-044" "REQ-38213-8.1A-049" "REQ-38213-8.1A-050" "REQ-38213-8.1A-052"]
def poValid (overlapsRo : Bool) (gap : Nat) (o : Prach.Occasion) : Bool :=
  !overlapsRo && Prach.validFirst gap o

/-- Without a common TDD configuration only the SS/PBCH blocks constrain the occasion. -/
@[req "REQ-38213-8.1A-046" "REQ-38213-8.1A-047" "REQ-38213-8.1A-048"]
def poValidNoTdd (overlapsRo : Bool) (gap : Nat) (o : Prach.Occasion) : Bool :=
  !overlapsRo && !o.precedesSsb && decide (o.lastSsbEnd + gap ≤ o.start)

/-- With interlaced PUCCH/PUSCH the MsgA PUSCH does not hop. -/
@[req "REQ-38213-8.1A-029"]
def msgAHopping (interlace intraSlotHop : Bool) : Bool := !interlace && intraSlotHop

/-- With a guard period, the second hop starts that many symbols after the first one. -/
@[req "REQ-38213-8.1A-028"]
def secondHopStart (firstEnd : Nat) (guard : Option Nat) : Nat := firstEnd + 1 + guard.getD 0

/-! ### RAR and MsgB windows (clauses 8.2, 8.2A) -/

/-- The window starts at the first Type1 CORESET symbol at least one symbol after the last
symbol of the PUSCH (or PRACH, if the preamble has no valid PUSCH occasion). -/
@[req "REQ-38213-8.2A-002" "REQ-38213-8.2A-006"]
def msgBWindowStart (coresets : List Nat) (last : Nat) : Option Nat :=
  coresets.find? (last + 1 < ·)

/-- With a nonzero `N_TA,adj` (non-terrestrial or air to ground), the start moves by
`T_TA + k_mac`. -/
@[req "REQ-38213-8.2A-003"]
def ntnWindowStart (start tTa kMac : Nat) (adjusted : Bool) : Nat :=
  if adjusted then start + tTa + kMac else start

/-- The UE accepts the MsgB transport block when the LSBs of the SFN field, if present,
match the SFN of its PRACH. -/
@[req "REQ-38213-8.2A-008" "REQ-38213-8.2A-021"]
def sfnMatches (lsbField : Option Nat) (bits prachSfn : Nat) : Bool :=
  lsbField.all (· == prachSfn % 2 ^ bits)

/-- Values of the HARQ feedback timing field `k` of a successRAR, by SCS configuration. -/
@[req "REQ-38213-8.2A-013"]
def successRarK (mu field : Nat) : Option Nat :=
  if mu ≤ 3 then [1, 2, 3, 4, 5, 6, 7, 8][field]?
  else if mu = 5 then [7, 8, 12, 16, 20, 24, 28, 32][field]?
  else if mu = 6 then [13, 16, 24, 32, 40, 48, 56, 64][field]?
  else none

/-- The values grow with the field. -/
theorem successRarK_mono : ∀ mu ∈ [0, 1, 2, 3, 5, 6], ∀ a ∈ List.range 8, ∀ b ∈ List.range 8,
    a < b → ∀ x ∈ successRarK mu a, ∀ y ∈ successRarK mu b, x < y := by
  decide

/-- The first PUCCH symbol of a successRAR HARQ-ACK is not expected before
`N_T1 + 0.5 ms` after the PDSCH; the same bound applies to Msg4. -/
@[req "REQ-38213-8.2A-014" "REQ-38213-8.4-005"]
def ackTimeOk (nT1 gapUs : Nat) : Bool := nT1 + 500 ≤ gapUs

/-- After a window without success, the UE is ready for a new PRACH within
`N_T1 + 0.75 ms`; for 1.25 and 5 kHz preambles `N_1` assumes `mu = 0`. -/
@[req "REQ-38213-8.2A-022" "REQ-38213-8.2-010" "REQ-38213-8.2-012"]
def prachReadyUs (nT1 : Nat) : Nat := nT1 + 750

/-- `N_1` for `mu = 0`. -/
@[req "REQ-38213-8.2A-023" "REQ-38213-8.2-011" "REQ-38213-8.4-006" "REQ-38213-8.3-051"]
def n10 : Nat := 14

/-! ### RAR UL grant and Msg3 (clause 8.3) -/

/-- Smallest number of bits that codes `n` values. -/
def bitsFor (n : Nat) : Nat := if n ≤ 1 then 0 else Nat.log2 (n - 1) + 1

/-- Number of RBs above which the RAR frequency assignment field is too short: 180, or 90
with shared spectrum access. -/
@[req "REQ-38213-8.3-007"]
def shortField (shared : Bool) (nBwp : Nat) : Bool := nBwp ≤ if shared then 90 else 180

/-- Width of the RIV of a bandwidth of `n` RBs. -/
def rivBits (n : Nat) : Nat := bitsFor (n * (n + 1) / 2)

/-- Width of the field of the RAR UL grant: 14 bits, 12 with shared spectrum access. -/
def fieldBits (shared : Bool) : Nat := if shared then 12 else 14

/-- A short field is truncated to the RIV width; a long one is interpreted after inserting
zeros after the hopping bits. Returns the number of bits dropped or inserted. -/
@[req "REQ-38213-8.3-008" "REQ-38213-8.3-010" "REQ-38213-8.3-011" "REQ-38213-8.3-012"]
def adjustField (shared : Bool) (nBwp : Nat) : Nat ⊕ Nat :=
  if shortField shared nBwp then .inl (fieldBits shared - rivBits nBwp)
  else .inr (rivBits nBwp - fieldBits shared)

/-- After inserting `k` zeros after the `nHop` hopping bits of a `w`-bit field `v`, the
value is the field with a gap: the hopping bits stay most significant. -/
@[req "REQ-38213-8.3-013"]
def insertZeros (w nHop k v : Nat) : Nat :=
  v / 2 ^ (w - nHop) * 2 ^ (w - nHop + k) + v % 2 ^ (w - nHop)

/-- Removing the inserted zeros gives back the field. -/
theorem insertZeros_parts (w nHop k v : Nat) :
    insertZeros w nHop k v % 2 ^ (w - nHop) = v % 2 ^ (w - nHop) ∧
      insertZeros w nHop k v / 2 ^ (w - nHop + k) = v / 2 ^ (w - nHop) := by
  have hp : 0 < 2 ^ (w - nHop) := Nat.two_pow_pos _
  have hlt : v % 2 ^ (w - nHop) < 2 ^ (w - nHop + k) :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ hp) (Nat.pow_le_pow_right (by omega) (by omega))
  unfold insertZeros
  constructor
  · rw [Nat.pow_add, ← Nat.mul_assoc, Nat.mul_comm (v / 2 ^ (w - nHop) * 2 ^ (w - nHop)),
      ← Nat.mul_assoc, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_mod]
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlt,
      Nat.zero_add]

/-- Number of hopping bits of Table 8.3-1: 1 below 50 RBs, else 2; 0 without hopping. -/
@[req "REQ-38213-8.3-028" "REQ-38213-8.3-031"]
def nUlHop (hopping : Bool) (nBwp : Nat) : Nat :=
  if !hopping then 0 else if nBwp < 50 then 1 else 2

/-- Frequency offset (in RBs, negative values downwards) of the second hop, Table 8.3-1. -/
@[req "REQ-38213-8.3-029" "REQ-38213-8.3-030" "REQ-38213-8.3-032" "REQ-38213-8.3-033"]
def hopOffset (nBwp bits : Nat) : Option Int :=
  if nBwp < 50 then
    match bits with
    | 0 => some (nBwp / 2 : Nat)
    | 1 => some (nBwp / 4 : Nat)
    | _ => none
  else
    match bits with
    | 0 => some (nBwp / 2 : Nat)
    | 1 => some (nBwp / 4 : Nat)
    | 2 => some (-((nBwp / 4 : Nat) : Int))
    | _ => none

/-- The value `11` of the two hopping bits is reserved. -/
@[req "REQ-38213-8.3-035" "REQ-38213-8.3-023" "REQ-38213-8.3-024"]
theorem hopOffset_reserved (n : Nat) : hopOffset n 3 = none := by
  unfold hopOffset
  split <;> rfl

/-- From 50 RBs, the value `10` of the hopping bits moves the second hop downwards. -/
@[req "REQ-38213-8.3-034"]
theorem hopOffset_down (n : Nat) (h : 50 ≤ n) : hopOffset n 2 = some (-((n / 4 : Nat) : Int)) := by
  simp [hopOffset, Nat.not_lt.2 h]

/-- In SBFD symbols after a second PRACH occasion, `N` is the number of RBs both in the
active UL BWP and the UL sub-band. -/
@[req "REQ-38213-8.3-015"]
def hopBandwidth (sbfdSecond : Bool) (bwpRbs overlapRbs : Nat) : Nat :=
  if sbfdSecond then overlapRbs else bwpRbs

/-- The initial UL BWP (when the active one includes it with the same SCS and CP, or is it)
gives the numbering; otherwise the numbering starts at the active BWP with the initial
BWP's size. Returns (first RB, size). -/
@[req "REQ-38213-8.3-003" "REQ-38213-8.3-004"]
def msg3Band (sameNumerology activeContainsInitial : Bool) (activeStart initialStart initialSize :
    Nat) : Nat × Nat :=
  if sameNumerology && activeContainsInitial then (initialStart, initialSize)
  else (activeStart, initialSize)

/-- Truncation of the field to `X` LSBs with interlaces: 6 bits for `mu = 0`, 5 for
`mu = 1`. -/
@[req "REQ-38213-8.3-018"]
def interlaceBits (mu : Nat) : Option Nat :=
  if mu = 0 then some 6 else if mu = 1 then some 5 else none

/-- Interlaced allocation of a RAR UL grant: the `X` LSBs of the frequency field (MSB first)
give the interlaces, and the RB set is the one of the PRACH transmission. -/
@[req "REQ-38213-8.3-019" "REQ-38213-8.3-020"]
def interlaceAllocation (mu : Nat) (field : List Bool) (prachRbSet : Nat) :
    Option (List Bool × Nat) :=
  (interlaceBits mu).map fun x => (field.drop (field.length - x), prachRbSet)

/-- A long enough field gives exactly `X` interlace bits, and the RB set never depends on the
field. -/
theorem interlaceAllocation_spec (mu x set : Nat) (field bits : List Bool) (r : Nat)
    (hx : interlaceBits mu = some x) (hl : x ≤ field.length)
    (h : interlaceAllocation mu field set = some (bits, r)) :
    bits.length = x ∧ r = set := by
  simp only [interlaceAllocation, hx, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨by simp; omega, rfl⟩

/-- Redundancy version 0 for a RAR-scheduled PUSCH without repetitions, on the carrier of
the PRACH. -/
@[req "REQ-38213-8.3-037" "REQ-38213-8.3-038"]
def msg3Carrier (prachCarrier : Nat) (repetitions : Bool) : Nat × Option Nat :=
  (prachCarrier, if repetitions then none else some 0)

/-- Number of repetitions: the 2 MSBs of the MCS field pick one of four configured values;
the MCS is the 2 LSBs (RAR grant) or 3 LSBs (DCI format 0_0). -/
@[req "REQ-38213-8.3-046" "REQ-38213-8.3-047"]
def msg3Mcs (dci00 : Bool) (mcsField : Nat) : Nat × Nat :=
  if dci00 then (mcsField / 8, mcsField % 8) else (mcsField / 4, mcsField % 4)

/-- Repetition slots: the first `n` slots from `start` without a downlink symbol in the
repetition (unpaired), or consecutive slots (paired). -/
@[req "REQ-38213-8.3-048" "REQ-38213-8.3-049"]
def repetitionSlots (paired : Bool) (usable : Nat → Bool) (start n horizon : Nat) : List Nat :=
  (((List.range horizon).map (start + ·)).filter fun s => paired || usable s).take n

theorem repetitionSlots_after (p : Bool) (u : Nat → Bool) (a n h s : Nat)
    (hs : s ∈ repetitionSlots p u a n h) : a ≤ s := by
  have := List.mem_of_mem_take hs
  simp only [List.mem_filter, List.mem_map, List.mem_range] at this
  obtain ⟨⟨i, _, rfl⟩, _⟩ := this
  omega

theorem repetitionSlots_count (p : Bool) (u : Nat → Bool) (a n h : Nat) :
    (repetitionSlots p u a n h).length ≤ n := by
  exact List.length_take_le _ _

/-- The minimum time from the RAR PDSCH to the Msg3 PUSCH is `N_T1 + N_T2 + 0.5 ms`. -/
@[req "REQ-38213-8.3-050"]
def msg3MinUs (nT1 nT2 : Nat) : Nat := nT1 + nT2 + 500

/-! ### Msg4 (clause 8.4) -/

end FiveGLean.TS38213.Type2Access
