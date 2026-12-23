/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36211.Scrambling
import FiveGLean.TS36211.Mapper
import FiveGLean.TS36211.Discovery
import FiveGLean.TS36211.Crs

/-!
# TS 36.211: narrowband downlink channels NPDSCH, NPBCH and NPDCCH (clauses 10.2.3 to 10.2.5)

A resource element of the narrowband carrier is `(k, l)`, with `k < 12` and `l < 14` counted over
the subframe (normal cyclic prefix).
-/

namespace FiveGLean.TS36211.NbDownlink

open FiveGLean.Spec

/-! ## Scrambling, ports and the phase of repetitions -/

/-- NPDSCH bits are scrambled as those of the shared channel (clause 6.3.1). -/
@[req "REQ-36211-10.2.3.1-001"]
def npdschScrambled (bcch : Bool) (rnti nf sf cell : Nat) (b : List Nat) : List Nat :=
  Scrambling.scramble (Scrambling.gold (Scrambling.npdschCinit bcch rnti nf sf cell) b.length) b

/-- NPBCH bits are scrambled as PBCH bits (clause 6.6.1); there are 1600 of them. -/
@[req "REQ-36211-10.2.4.1-001"]
def npbchScrambled (cell : Nat) (b : List Nat) : List Nat :=
  Scrambling.scramble (Scrambling.gold cell 1600) b

/-- NPDCCH bits are scrambled as PDCCH bits (clause 6.8.2). -/
@[req "REQ-36211-10.2.5.2-001"]
def npdcchScrambled (sf cell : Nat) (b : List Nat) : List Nat :=
  Scrambling.scramble (Scrambling.gold (Scrambling.npdcchCinit sf cell) b.length) b

/-- NPDSCH and NPDCCH use the antenna ports of the NPBCH: one or two, mapped as the PBCH. -/
@[req "REQ-36211-10.2.3.3-001" "REQ-36211-10.2.5.4-001" "REQ-36211-10.2.4.3-001"]
def ports (npbchPorts : Nat) : Option (List Nat) :=
  if npbchPorts = 1 then some [2000] else if npbchPorts = 2 then some [2000, 2001] else none

/-- A UE assumes that the NPBCH is sent on ports 2000 and 2001. -/
@[req "REQ-36211-10.2.4.3-002"]
def assumedNpbchPorts : List Nat := [2000, 2001]

theorem assumed_ports : ports 2 = some assumedNpbchPorts := rfl

/-- The symbol multiplied by `theta`, given as a power of `j`, from the two bits of the sequence;
used by NPDSCH and NPDCCH repetitions. -/
@[req "REQ-36211-10.2.3.4-012" "REQ-36211-10.2.5.5-011"]
def thetaPower (c : Nat → Nat) (i : Nat) : Nat := Discovery.theta (c (2 * i)) (c (2 * i + 1))

/-! ## NPBCH mapping (clause 10.2.4.4) -/

/-- Subframes of the NPBCH: 64 subframes, in blocks of 8 that each carry the same 100 symbols of
the 800. The index in `y` of the `i`-th symbol of radio frame `f = n_f mod 64`. -/
def npbchIndex (f i : Nat) : Nat := 100 * (f / 8) + i

theorem npbchIndex_lt (f i : Nat) (hf : f < 64) (hi : i < 100) : npbchIndex f i < 800 := by
  unfold npbchIndex
  omega

/-- Cell-specific reference positions assumed in the NPBCH mapping: ports 0 to 3, with the
frequency shift of the narrowband cell identity. -/
@[req "REQ-36211-10.2.4.4-005" "REQ-36211-10.2.4.4-006"]
def assumedCrs (nCell : Nat) (e : Nat × Nat) : Bool :=
  [0, 1, 2, 3].any fun p => (Crs.symbols .normal p).contains (e.2 % 7) &&
    e.1 % 6 == (Crs.vShiftPort p (e.2 % 7) (e.2 / 7) + nCell % 6) % 6

/-- Narrowband reference positions assumed: ports 2000 and 2001, in the last two symbols of each
slot. -/
def assumedNrs (nCell : Nat) (e : Nat × Nat) : Bool :=
  (e.2 % 7 == 5 || e.2 % 7 == 6) && (e.1 % 3 == nCell % 6 % 3)

/-- The elements of the NPBCH: not in the first three symbols, not reserved for reference signals,
in increasing order of `k` then `l`. -/
@[req "REQ-36211-10.2.4.4-003" "REQ-36211-10.2.4.4-004"]
def npbchElements (nCell : Nat) : List (Nat × Nat) :=
  (Mapper.kThenL (List.range 12) (List.range' 3 11)).filter fun e =>
    !assumedCrs nCell e && !assumedNrs nCell e

private theorem npbchElements_mod (nCell : Nat) :
    npbchElements nCell = npbchElements (nCell % 6) := by
  simp only [npbchElements, assumedCrs, assumedNrs, Nat.mod_mod]

/-- Whatever the cell, the elements left are exactly the 100 of one NPBCH subframe. -/
theorem npbchElements_length (nCell : Nat) : (npbchElements nCell).length = 100 := by
  have h : ∀ v < 6, (npbchElements v).length = 100 := by decide +kernel
  rw [npbchElements_mod]
  exact h _ (Nat.mod_lt _ (by decide))

/-- The 100 symbols of the subframe are mapped in sequence on these elements. -/
@[req "REQ-36211-10.2.4.4-002"]
def npbchMapping {α : Type} (nCell : Nat) (y : List α) : List ((Nat × Nat) × α) :=
  (npbchElements nCell).zip y

/-! ## NPDSCH and NPDCCH: the elements of a subframe (clauses 10.2.3.4 and 10.2.5.5) -/

/-- What is known about a subframe and the carrier. -/
structure Ctx where
  /-- The subframe is used for NPBCH, NPSS or NSSS at this element. -/
  broadcastSync : Nat × Nat → Bool
  /-- NRS position. -/
  nrs : Nat × Nat → Bool
  /-- CRS position, if any. -/
  crs : Nat × Nat → Bool
  /-- `l_DataStart` or `l_NPDCCHStart`, in the first slot. -/
  start : Nat
  /-- Special subframe of frame structure type 2. -/
  special : Bool
  /-- The element is in DwPTS. -/
  dwpts : Nat × Nat → Bool
  /-- NRS position of a subframe that is not special. -/
  nrsNormal : Nat × Nat → Bool

/-- Conditions that hold for one transmission and for repeated ones: not NPBCH, NPSS or NSSS, not
CRS, from the start symbol on. -/
@[req "REQ-36211-10.2.3.4-003" "REQ-36211-10.2.3.4-005" "REQ-36211-10.2.3.4-006"]
def baseOk (c : Ctx) (e : Nat × Nat) : Bool :=
  !c.broadcastSync e && !c.crs e && decide (c.start ≤ e.2)

/-- NRS positions are excluded, except in a special subframe of a repeated transmission. -/
@[req "REQ-36211-10.2.3.4-004" "REQ-36211-10.2.5.5-004"]
def nrsOk (c : Ctx) (repeated : Bool) (e : Nat × Nat) : Bool :=
  (c.special && repeated) || !c.nrs e

/-- In a special subframe: one transmission only uses DwPTS; a repeated one avoids the NRS
positions of the other subframes. -/
@[req "REQ-36211-10.2.3.4-007" "REQ-36211-10.2.3.4-008" "REQ-36211-10.2.3.4-009"]
def specialOk (c : Ctx) (repeated : Bool) (e : Nat × Nat) : Bool :=
  !c.special || (if repeated then !c.nrsNormal e else c.dwpts e)

/-- The elements of an NPDSCH: all the criteria of clause 10.2.3.4. -/
@[req "REQ-36211-10.2.3.4-002"]
def npdschAvailable (c : Ctx) (repeated : Bool) (e : Nat × Nat) : Bool :=
  baseOk c e && nrsOk c repeated e && specialOk c repeated e

/-- The elements of an NPDCCH: in addition, in the NCCEs assigned (6 subcarriers each). -/
@[req "REQ-36211-10.2.5.5-002" "REQ-36211-10.2.5.5-003" "REQ-36211-10.2.5.5-005"
  "REQ-36211-10.2.5.5-006"]
def npdcchAvailable (c : Ctx) (repeated : Bool) (ncces : List Nat) (e : Nat × Nat) : Bool :=
  ncces.contains (e.1 / 6) && baseOk c e && nrsOk c repeated e

/-- The same special subframe rules as the NPDSCH. -/
@[req "REQ-36211-10.2.5.5-007" "REQ-36211-10.2.5.5-008" "REQ-36211-10.2.5.5-009"]
def npdcchSpecialOk (c : Ctx) (repeated : Bool) (e : Nat × Nat) : Bool := specialOk c repeated e

/-- In a repeated special subframe, elements outside DwPTS and the NRS positions of the normal
subframes (at `l = N_symb - 5, N_symb - 4`) are counted but not used, as are the reserved symbols
of a partially reserved subframe. -/
@[req "REQ-36211-10.2.3.4-015" "REQ-36211-10.2.5.5-014"]
def status (available counted : Nat × Nat → Bool) (e : Nat × Nat) : Mapper.Status :=
  if counted e then .counted else if available e then .sent else .skipped

/-- Order of the elements: increasing `k`, then `l` over the two slots. -/
@[req "REQ-36211-10.2.3.4-010" "REQ-36211-10.2.5.5-010"]
def order : List (Nat × Nat) := Mapper.kThenL (List.range 12) (List.range 14)

/-- The mapping of the symbols of one antenna port in one subframe. -/
@[req "REQ-36211-10.2.5.5-001"]
def mapping {α : Type} (available counted : Nat × Nat → Bool) (y : List α) :
    List ((Nat × Nat) × α) :=
  Mapper.mapSymbols (status available counted) order y

theorem mapping_available {α : Type} (av ct : Nat × Nat → Bool) (y : List α) :
    ∀ p ∈ mapping av ct y, av p.1 = true ∧ ct p.1 = false := by
  intro p hp
  have h := Mapper.mapSymbols_sent _ _ _ p hp
  unfold status at h
  split at h
  · cases h
  · split at h
    · rename_i hc ha
      exact ⟨ha, by simpa using hc⟩
    · cases h

/-! ## Repetitions -/

/-- An NPDSCH codeword takes `nSf` subframes and is sent `mRep` times. -/
@[req "REQ-36211-10.2.3.4-001"]
def npdschSubframes (nSf mRep : Nat) : Nat := nSf * mRep

/-- Without BCCH, each subframe is sent `min(M_rep, 4)` times before the next one. -/
@[req "REQ-36211-10.2.3.4-011"]
def subframeOrder (bcch : Bool) (nSf mRep : Nat) : List Nat :=
  let r := if bcch then 1 else min mRep 4
  (List.range (mRep / r)).flatMap fun _ => (List.range nSf).flatMap fun s => List.replicate r s

theorem subframeOrder_length (bcch : Bool) (nSf mRep : Nat)
    (h : (if bcch then 1 else min mRep 4) ∣ mRep) :
    (subframeOrder bcch nSf mRep).length = npdschSubframes nSf mRep := by
  have key : ∀ r q, ((List.range q).flatMap fun _ =>
      (List.range nSf).flatMap fun s => List.replicate r s).length = q * (nSf * r) := by
    intro r q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, ih]
      simp [List.length_flatMap, List.map_const', Nat.succ_mul]
  simp only [subframeOrder, npdschSubframes, key]
  generalize (if bcch then 1 else min mRep 4) = r at h ⊢
  rw [Nat.mul_left_comm, Nat.div_mul_cancel h]

/-- A UE expects no NPDSCH in a subframe that is not an NB-IoT downlink one, except the
SystemInformationBlockType1-NB in subframes 3 and 4 (type 1) or 0, 4 and 5 (type 2). -/
@[req "REQ-36211-10.2.3.4-014"]
def npdschPossible (dlSubframe sib1 frameType2 : Bool) (sf : Nat) : Bool :=
  dlSubframe || (sib1 && (if frameType2 then [0, 4, 5] else [3, 4]).contains sf)

/-- A UE expects no NPDCCH in a subframe that is not an NB-IoT downlink one. -/
@[req "REQ-36211-10.2.5.5-013"]
def npdcchPossible (dlSubframe : Bool) : Bool := dlSubframe

end FiveGLean.TS36211.NbDownlink
