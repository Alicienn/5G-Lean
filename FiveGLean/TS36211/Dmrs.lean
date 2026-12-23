/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36211.Scrambling
import FiveGLean.TS36211.Pusch

/-!
# TS 36.211 clauses 5.5 and 9.8: uplink and sidelink demodulation reference signals

Sequence group and sequence hopping, the cyclic shift and orthogonal cover of Table 5.5.2.1.1-1,
the positions of Tables 5.5.2.1.2-1 and 5.5.2.1.2-2, the mapping rules of PUSCH, PUCCH and
SPUCCH reference signals, and the exceptions of the sidelink. Tables were read from the
rendered document.
-/

namespace FiveGLean.TS36211.Dmrs

open FiveGLean.TS36211.Scrambling

/-! ## Group and sequence hopping (clause 5.5.1) -/

/-- Value of eight bits of the pseudo-random sequence, starting at `start`, LSB first. -/
def byteAt (c : Nat → Nat) (start : Nat) : Nat :=
  (List.range 8).foldl (fun acc i => acc + c (start + i) * 2 ^ i) 0

/-- The channels using the base sequences. -/
inductive Use | pusch | pucch | srs
  deriving DecidableEq, Repr

/-- Sequence-shift pattern `f_ss`: PUSCH may use `N_ID + Δ_ss`, the others `n_ID^RS`. -/
def seqShift (use : Use) (nIdRs cell deltaSs : Nat) (hasVirtualId : Bool) : Nat :=
  match use with
  | .pusch => if hasVirtualId then nIdRs % 30 else (cell + deltaSs) % 30
  | .pucch | .srs => nIdRs % 30

/-- Group hopping pattern `f_gh(n_s)`; it may differ between PUSCH, (S)PUCCH and SRS because
each uses its own `n_ID^RS` for the pseudo-random sequence. -/
@[req "REQ-36211-5.5.1.3-001"]
def groupHop (enabled : Bool) (c : Nat → Nat) (ns : Nat) : Nat :=
  if enabled then byteAt c (8 * ns) % 30 else 0

/-- The group number `u` and, for long sequences, the sequence number `v` vary with the slot. -/
@[req "REQ-36211-5.5.1-001"]
def groupAndSequence (groupHopping seqHopping : Bool) (c : Nat → Nat) (fss ns mRs : Nat) :
    Nat × Nat :=
  ((groupHop groupHopping c ns + fss) % 30,
    if 6 * 12 ≤ mRs ∧ groupHopping = false ∧ seqHopping = true then c ns else 0)

theorem groupAndSequence_group_lt (gh sh : Bool) (c : Nat → Nat) (fss ns m : Nat) :
    (groupAndSequence gh sh c fss ns m).1 < 30 := Nat.mod_lt _ (by decide)

/-- Short sequences never hop between the two base sequences of a group. -/
theorem short_sequence_no_v (gh sh : Bool) (c : Nat → Nat) (fss ns m : Nat) (h : m < 72) :
    (groupAndSequence gh sh c fss ns m).2 = 0 := by
  unfold groupAndSequence
  simp; omega

/-- Group hopping initialisation at the start of each radio frame: `⌊n_ID^RS / 30⌋`. -/
@[req "REQ-36211-5.5.1.3-002"]
def groupHopCinit (nIdRs : Nat) : Nat := nIdRs / 30

/-- Sequence hopping initialisation for PUSCH and PUCCH format 4 of at least 6 resource blocks,
and for SRS. -/
@[req "REQ-36211-5.5.1.4-001"]
def seqHopCinitPusch (nIdRs fss : Nat) : Nat := nIdRs / 30 * 2 ^ 5 + fss

/-- Sequence hopping initialisation for SRS: `⌊n_ID^RS / 30⌋ · 2^5 + (n_ID^RS + Δ_ss) mod 30`. -/
@[req "REQ-36211-5.5.1.4-002"]
def seqHopCinitSrs (nIdRs deltaSs : Nat) : Nat := nIdRs / 30 * 2 ^ 5 + (nIdRs + deltaSs) % 30

/-! ## PUSCH demodulation reference signal (clause 5.5.2.1) -/

/-- `n_PN` initialisation at the start of each frame, from the cell or the virtual identity. -/
@[req "REQ-36211-5.5.2.1.1-003"]
def nPnCinit (virtualId : Option Nat) (cell deltaSs : Nat) : Nat :=
  match virtualId with
  | none => cell / 30 * 2 ^ 5 + (cell + deltaSs) % 30
  | some n => n / 30 * 2 ^ 5 + n % 30

/-- One row of Table 5.5.2.1.1-1: `n_DMRS^(2)` and whether `w = [1, -1]` for layers 0 to 3. -/
structure CsRow where
  n2 : List Nat
  neg : List Bool
  deriving Repr, DecidableEq

/-- Table 5.5.2.1.1-1, indexed by the cyclic shift field. -/
def csTable : List CsRow :=
  [⟨[0, 6, 3, 9], [false, false, true, true]⟩, ⟨[6, 0, 9, 3], [true, true, false, false]⟩,
   ⟨[3, 9, 6, 0], [true, true, false, false]⟩, ⟨[4, 10, 7, 1], [false, false, false, false]⟩,
   ⟨[2, 8, 5, 11], [false, false, false, false]⟩, ⟨[8, 2, 11, 5], [true, true, true, true]⟩,
   ⟨[10, 4, 1, 7], [true, true, true, true]⟩, ⟨[9, 3, 0, 6], [false, false, true, true]⟩]

/-- Without an uplink DCI for the transport block the first row is used, and BL/CE UEs assume
the field `000`. -/
@[req "REQ-36211-5.5.2.1.1-001" "REQ-36211-5.5.2.1.1-002"]
def csRow (blCe : Bool) (dciField : Option Nat) : CsRow :=
  let i := if blCe then 0 else dciField.getD 0
  (csTable[i]?).getD ⟨[0, 6, 3, 9], [false, false, true, true]⟩

theorem csRow_blCe (f : Option Nat) : csRow true f = csRow false none := rfl

/-- In every row the four layers get different cyclic shifts, which differ by multiples of 3,
so they stay different whatever the common offset `n_DMRS^(1) + n_PN` is. -/
theorem csTable_shifts_distinct :
    ∀ r ∈ csTable, r.n2.length = 4 ∧ r.n2.Nodup ∧ ∀ a ∈ r.n2, a % 3 = (r.n2.headD 0) % 3 := by
  decide

/-- `n_cs,λ = (n^(1) + n^(2)_λ + n_PN) mod 12`. -/
def dmrsShift (n1 n2 nPn : Nat) : Nat := (n1 + n2 + nPn) % 12

theorem dmrsShift_inj {n1 nPn a b : Nat} (ha : a < 12) (hb : b < 12)
    (e : dmrsShift n1 a nPn = dmrsShift n1 b nPn) : a = b := by
  unfold dmrsShift at e; omega

/-- The reference signal vector of the layers is precoded with the matrix `W` of the PUSCH of the
same subframe (clause 5.3.3A.2); a single port uses `W = 1`. -/
@[req "REQ-36211-5.5.2.1.1-004" "REQ-36211-5.5.2.1.1-005"]
def precodeRs {R : Type} [Zero R] [Add R] [Mul R] (w : List (List R)) (r : List R) : List R :=
  w.map fun row => (List.zipWith (· * ·) row r).foldl (· + ·) 0

/-- The sequence is scaled by `√(1+δ) · β_PUSCH` and mapped from its first element. -/
@[req "REQ-36211-5.5.2.1.2-001"]
def dmrsScaled {α : Type} [Mul α] (sqrtOnePlusDelta beta : α) (r : List α) : List α :=
  r.map (sqrtOnePlusDelta * beta * ·)

/-! ## Mapping of the PUSCH reference signal (clause 5.5.2.1.2) -/

/-- Symbol of the reference signal in a slot: 3 (normal CP), 2 (extended). -/
@[req "REQ-36211-5.5.2.1.2-009"]
def dmrsSymbol (ext : Bool) : Nat := if ext then 2 else 3

/-- Subcarriers: all of them, or only those with `k mod 2 = ϖ` when the IFDMA comb is used. -/
@[req "REQ-36211-5.5.2.1.2-002" "REQ-36211-5.5.2.1.2-004" "REQ-36211-5.5.2.1.2-006"]
def combSubcarriers (ifdma : Bool) (omega : Nat) (ks : List Nat) : List Nat :=
  if ifdma then ks.filter fun k => k % 2 == omega else ks

theorem comb_disjoint (ks : List Nat) :
    ∀ k ∈ combSubcarriers true 0 ks, k ∉ combSubcarriers true 1 ks := by
  intro k h0 h1
  simp [combSubcarriers] at h0 h1
  omega

/-- Slot and subslot PUSCH map the reference signal in the slot they use only, in increasing
order of `k`; subframe PUSCH in both slots, `k` first. -/
@[req "REQ-36211-5.5.2.1.2-003" "REQ-36211-5.5.2.1.2-005"]
def dmrsElements (onlySlot : Option Nat) (ks : List Nat) : List (Nat × Nat) :=
  Mapper.kThenL ks (match onlySlot with | some s => [s] | none => [0, 1])

/-- Table 5.5.2.1.2-1: `l` of subslot-PUSCH reference signals by DMRS-pattern field and subslot. -/
def subslotDmrsTable : List (List (Option Nat)) :=
  [[some 0, some 3, some 5, some 0, some 2, some 4],
   [some 2, some 4, none, some 1, some 3, none],
   [none, none, none, some 2, none, none],
   [none, some 5, none, none, some 4, none]]

/-- Position of the reference signal of a subslot; no signal if the table has a dash, or if the
subslot has no valid PUSCH starting symbol. -/
@[req "REQ-36211-5.5.2.1.2-008"]
def subslotDmrs (pattern subslot : Nat) : Option Nat := do
  let _ ← Pusch.subslotStart pattern subslot
  (subslotDmrsTable[pattern]?).bind fun row => (row[subslot]?).bind id

/-- With DMRS-pattern `00` the PUSCH starts right after its reference signal. -/
theorem subslot_dmrs_precedes_data :
    ∀ n < 6, (subslotDmrs 0 n).map (· + 1) = Pusch.subslotStart 0 n := by decide

/-- Table 5.5.2.1.2-2: semi-persistent scheduling with a one-subslot period; a longer period
takes the first row. -/
@[req "REQ-36211-5.5.2.1.2-007"]
def spsSubslotDmrs (longPeriod pattern10 : Bool) (subslot : Nat) : Option Nat :=
  (if pattern10 && !longPeriod then [0, 5, 5, 2, 2, 4] else [0, 3, 5, 0, 2, 4])[subslot]?

/-- No demodulation reference signal in UpPTS when `dmrsLess-UpPts` is set. -/
@[req "REQ-36211-5.5.2.1.2-010"]
def upPtsHasDmrs (dmrsLess : Bool) : Bool := !dmrsLess

/-! ## Sub-PRB and control channel reference signals -/

/-- Group hopping initialisation of sub-PRB PUSCH reference signals: `⌊N_ID / M_seq^RU⌋`. -/
@[req "REQ-36211-5.5.2.1A.3-001"]
def subPrbGroupCinit (cell mSeqRu : Nat) : Nat := cell / mSeqRu

/-- The reference sequence is scaled and mapped to the subcarriers of the sub-PRB PUSCH, in
increasing order of first `k`, then `l`, then the slot. -/
@[req "REQ-36211-5.5.2.1A.4-001" "REQ-36211-5.5.2.1A.4-002" "REQ-36211-5.5.2.1A.4-003"
  "REQ-36211-5.5.2.1A.2-001"]
def subPrbElements (puschSubcarriers : List Nat) (slots : List Nat) : List (Nat × Nat) :=
  Mapper.kThenL puschSubcarriers slots

/-- PUCCH (and SPUCCH) reference signals: scaled by the channel's amplitude factor, mapped in
order of `k`, then `l`, then the slot, on the subcarriers of the control channel itself. -/
@[req "REQ-36211-5.5.2.2.2-001" "REQ-36211-5.5.2.2.2-002" "REQ-36211-5.5.2.2.2-003"]
def pucchRsElements (channelSubcarriers : List Nat) (symbols slots : List Nat) :
    List (Nat × Nat × Nat) :=
  slots.flatMap fun s => (Mapper.kThenL channelSubcarriers symbols).map fun e => (e.1, e.2, s)

/-- SPUCCH reference signals follow the same order within one slot. -/
@[req "REQ-36211-5.5.2.3.2-001" "REQ-36211-5.5.2.3.2-002" "REQ-36211-5.5.2.3.2-003"]
def spucchRsElements (channelSubcarriers symbols : List Nat) : List (Nat × Nat) :=
  Mapper.kThenL channelSubcarriers symbols

/-! ## Sidelink reference signals (clause 9.8) -/

/-- Sidelink physical channels carrying a demodulation reference signal. -/
inductive Sidelink | pssch | psccch | psdch | psbch
  deriving DecidableEq, Repr

/-- Symbols of the reference signal in the two slots of a subframe: the PUSCH symbols except for
transmission modes 3 and 4. -/
@[req "REQ-36211-9.8-001" "REQ-36211-9.8-007" "REQ-36211-9.8-008"]
def sidelinkDmrsSymbols (mode34 ext : Bool) (ch : Sidelink) : List Nat × List Nat :=
  if mode34 then
    match ch with
    | .psbch => ([4, 6], [2])
    | .pssch | .psccch => ([2, 5], [1, 4])
    | .psdch => ([dmrsSymbol ext], [dmrsSymbol ext])
  else ([dmrsSymbol ext], [dmrsSymbol ext])

/-- Group hopping of PSSCH reference signals restarts at slots with `n_ss^PSSCH = 0` (modes 1
and 2) or even (modes 3 and 4). -/
@[req "REQ-36211-9.8-009" "REQ-36211-9.8-010"]
def sidelinkHoppingInit (mode34 : Bool) (nssPssch : Nat) : Bool :=
  if mode34 then nssPssch % 2 == 0 else nssPssch == 0

/-- The reference signal uses the resource blocks and, without IFDMA, the subcarriers of the
channel it accompanies. -/
@[req "REQ-36211-9.8-005" "REQ-36211-9.8-006"]
def sidelinkDmrsElements (channelSubcarriers symbols : List Nat) : List (Nat × Nat) :=
  Mapper.kThenL channelSubcarriers symbols

/-- Values of `m` (number of reference symbols) of clause 5.5.2.1.1 on the sidelink. Clause 9.8
gives no value for PSCCH in modes 3 and 4; 4 is taken, the length of its orthogonal sequence
(AMB-3621102). -/
def sidelinkMValues (mode34 : Bool) (ch : Sidelink) : Nat :=
  if mode34 then (match ch with | .pssch | .psccch => 4 | .psbch => 3 | .psdch => 2) else 2

end FiveGLean.TS36211.Dmrs
