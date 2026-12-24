/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38211.Channels
import FiveGLean.TS38211.Sync
import Mathlib.Data.List.Nodup

/-!
# TS 38.211: physical broadcast channel, from coded bits to the SS/PBCH block

* 7.3.3.1: scrambling of the 864 bits delivered by the coding of TS 38.212.
* 7.3.3.2: QPSK modulation.
* 7.4.3.1: mapping of PSS, SSS, PBCH and its demodulation reference signals to the
  4 symbols and 240 subcarriers of an SS/PBCH block.

A resource element holds an exact point `Modulation.Pt`. For the QPSK points of the PBCH
and of its reference signals the common factor `1/√2` of clause 5.1.3 is implicit; PSS and
SSS values are real. The power scaling factors `β` of TS 38.213 are parameters.
-/

namespace FiveGLean.TS38211.Pbch

open Sequences Modulation Sync

/-! ## Scrambling and modulation (7.3.3) -/

/-- Clause 7.3.3.1: `b̃(i) = (b(i) + c(i + v M_bit)) mod 2`, where `c` is the Gold sequence
of clause 5.2.1 initialised with `c_init = N_ID^cell` at the start of the SS/PBCH block and
`M_bit` is the number of bits of the block. -/
@[req "REQ-38211-7.3.3.1-003" "REQ-38211-7.3.3.1-004" "REQ-38211-7.3.3.1-005"]
def scramble (nCell v : Nat) (b : List Bool) : List Bool :=
  let c := (gold (Channels.pbchCinit nCell) (v * b.length + b.length)).toArray
  b.mapIdx fun i x => xor x (c.getD (i + v * b.length) 0 == 1)

theorem scramble_length (nCell v : Nat) (b : List Bool) :
    (scramble nCell v b).length = b.length := by
  simp [scramble]

/-- Scrambling twice gives back the bits: a receiver descrambles with the same function. -/
theorem scramble_scramble (nCell v : Nat) (b : List Bool) :
    scramble nCell v (scramble nCell v b) = b := by
  apply List.ext_getElem
  · simp [scramble_length]
  · intro i h1 h2
    simp [scramble]

/-- QPSK modulation of consecutive pairs of bits (clause 5.1.3). -/
def qpskPairs : List Bool → List Pt
  | b0 :: b1 :: rest => qpsk b0.toNat b1.toNat :: qpskPairs rest
  | _ => []

/-- Clauses 7.3.3.1 and 7.3.3.2: the block of bits is scrambled prior to modulation, then
QPSK modulated, giving the symbols `d_PBCH(0), …`. -/
@[req "REQ-38211-7.3.3.1-001" "REQ-38211-7.3.3.2-001"]
def pbchSymbols (nCell v : Nat) (b : List Bool) : List Pt :=
  qpskPairs (scramble nCell v b)

/-! ## Mapping to the SS/PBCH block (7.4.3.1) -/

/-- `v = N_ID^cell mod 4`, the frequency shift of the PBCH DM-RS in Table 7.4.3.1-1. -/
@[req "REQ-38211-7.4.3.1-005"]
def dmrsShift (nCell : Nat) : Nat := nCell % 4

/-- The resource elements `(l, k)` of one kind, in increasing order of first the subcarrier
`k` and then the symbol `l`: all the elements of a symbol come before those of the next. -/
def positions (ν : Nat) (kd : ReKind) : List (Nat × Nat) :=
  ((List.range ssbSymbols).flatMap fun l => (List.range ssbSubcarriers).map fun k => (l, k)).filter
    fun p => reKind ν p.1 p.2 == some kd

/-- A value scaled by the real factor `β`. -/
def scaled (β : Int) (p : Pt) : Pt := ⟨β * p.re, β * p.im⟩

/-- The value of the element `p` when the sequence `s` is mapped in order, from `s(0)`,
to the elements `pos`. -/
def mappedValue (pos : List (Nat × Nat)) (s : List Pt) (p : Nat × Nat) : Pt :=
  s.getD (pos.idxOf p) ⟨0, 0⟩

/-- Clause 7.4.3.1.3: the PBCH symbols `d_PBCH(0), …` are scaled by `β_PBCH` and mapped in
sequence, starting with `d_PBCH(0)`, to the elements of the PBCH that are not used for its
reference signals, in increasing order of first `k` and then `l`. -/
@[req "REQ-38211-7.4.3.1.3-001" "REQ-38211-7.4.3.1.3-003"]
def pbchValue (ν : Nat) (β : Int) (d : List Pt) (p : Nat × Nat) : Pt :=
  scaled β (mappedValue (positions ν .pbch) d p)

/-- Clause 7.4.3.1.3: the reference symbols `r(0), …, r(143)` are scaled by `β_PBCH^DM-RS`
and mapped in increasing order of first `k` and then `l`. -/
@[req "REQ-38211-7.4.3.1.3-004"]
def dmrsValue (ν : Nat) (β : Int) (r : List Pt) (p : Nat × Nat) : Pt :=
  scaled β (mappedValue (positions ν .dmrs) r p)

/-- Clause 7.4.3.1.1: `d_PSS(0), …, d_PSS(126)` are scaled by `β_PSS` and mapped in
increasing order of `k`. The values are real and the factor belongs to any ring: relative to
the SSS, TS 38.213 clause 4.1 allows 3 dB, a factor `√2`, which no integer expresses. -/
@[req "REQ-38211-7.4.3.1.1-001"]
def pssSample {R : Type} [Ring R] (ν n2 : Nat) (β : R) (p : Nat × Nat) : R :=
  β * ((mappedValue (positions ν .pss)
    ((List.range syncLength).map fun n => ⟨pss n2 n, 0⟩) p).re : R)

/-- The PSS elements of the integer block `ssbGrid`, for an integer factor. -/
def pssValue (ν n2 : Nat) (β : Int) (p : Nat × Nat) : Pt :=
  scaled β (mappedValue (positions ν .pss) ((List.range syncLength).map fun n => ⟨pss n2 n, 0⟩) p)

/-- Clause 7.4.3.1.2: `d_SSS(0), …, d_SSS(126)` are scaled by `β_SSS` and mapped in
increasing order of `k`. -/
@[req "REQ-38211-7.4.3.1.2-001"]
def sssValue (ν n1 n2 : Nat) (β : Int) (p : Nat × Nat) : Pt :=
  scaled β (mappedValue (positions ν .sss) ((List.range syncLength).map fun n => ⟨sss n1 n2 n, 0⟩) p)

/-- The power scaling factors of the four signals of an integer block. A factor such as the
`√2` of a 3 dB PSS does not fit here: see `pssSample`. -/
structure Scaling where
  pss : Int := 1
  sss : Int := 1
  pbch : Int := 1
  dmrs : Int := 1
  deriving Repr

/-- The value of the resource element `(l, k)` of the SS/PBCH block of cell `nCell`, for the
PBCH symbols `d` and reference symbols `r`. The elements "Set to 0" of Table 7.4.3.1-1 are
zero. -/
@[req "REQ-38211-7.4.3.1-004"]
def ssbValue (nCell : Nat) (β : Scaling) (d r : List Pt) (p : Nat × Nat) : Pt :=
  let ν := dmrsShift nCell
  match reKind ν p.1 p.2 with
  | some .pss => pssValue ν (cellInGroup nCell) β.pss p
  | some .sss => sssValue ν (cellGroup nCell) (cellInGroup nCell) β.sss p
  | some .pbch => pbchValue ν β.pbch d p
  | some .dmrs => dmrsValue ν β.dmrs r p
  | _ => ⟨0, 0⟩

/-- The 4 symbols of 240 subcarriers of the SS/PBCH block. -/
def ssbGrid (nCell : Nat) (β : Scaling) (d r : List Pt) : List (List Pt) :=
  (List.range ssbSymbols).map fun l =>
    (List.range ssbSubcarriers).map fun k => ssbValue nCell β d r (l, k)

/-- The reference symbols of the block of index `i_SSB` in the half frame `n_hf`
(clause 7.4.1.4.1). -/
def dmrsSymbols (lMax iSsb nHf nCell : Nat) : List Pt :=
  pbchDmrs (pbchDmrsCinit (iBar lMax iSsb nHf) nCell) 144

/-! ## Properties of the mapping -/

/-- With an integer factor, the element of the block is the general PSS sample. -/
theorem pssValue_re (ν n2 : Nat) (β : Int) (p : Nat × Nat) :
    (pssValue ν n2 β p).re = pssSample ν n2 β p := by
  simp [pssValue, pssSample, scaled]

theorem positions_nodup (ν : Nat) (kd : ReKind) : (positions ν kd).Nodup := by
  refine List.Pairwise.filter _ (List.nodup_flatMap.2 ⟨fun l _ => ?_, ?_⟩)
  · exact List.nodup_range.map fun a b h => by simpa using h
  · refine List.nodup_range.imp fun {a b} hab => ?_
    simp only [Function.onFun, List.disjoint_left, List.mem_map]
    rintro p ⟨_, _, rfl⟩ ⟨_, _, h⟩
    exact hab (Prod.mk.inj h).1.symm

/-- The kind of an element depends on the cell only through the DM-RS shift, below 4. -/
theorem positions_length : ∀ ν ∈ [0, 1, 2, 3],
    (positions ν .pbch).length = 432 ∧ (positions ν .dmrs).length = 144 := by
  decide +kernel

/-- Reading back the elements of a sequence in the mapping order gives the sequence. -/
theorem map_mappedValue (pos : List (Nat × Nat)) (s : List Pt) (hp : pos.Nodup)
    (h : s.length = pos.length) : pos.map (mappedValue pos s) = s := by
  apply List.ext_getElem
  · simp [h]
  · intro i h1 h2
    have hi : i < pos.length := by simpa using h1
    simp [mappedValue, hp.idxOf_getElem i hi, List.getD_eq_getElem?_getD, h2]

end FiveGLean.TS38211.Pbch
