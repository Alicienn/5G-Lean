/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36211.Discovery
import FiveGLean.TS36211.Ofdm

/-!
# TS 36.211: narrowband signals (clauses 10.2.6, 10.2.6A, 10.2.6B and 10.2.7)

Narrowband reference, positioning, wake-up and synchronization signals. A resource element is
`(k, l)` with `k < 12` and the symbol `l` of the slot or of the subframe, as said for each.
-/

namespace FiveGLean.TS36211.NbSignals

open FiveGLean.Spec

/-! ## Narrowband reference signals: positions (clause 10.2.6.2) -/

/-- Symbols of the reference signal in slot `slot` (0 or 1) of a subframe, `special` the special
subframe configuration of frame structure type 2. There is none in configurations 0 and 5. -/
@[req "REQ-36211-10.2.6.2-006"]
def nrsSymbols (special : Option Nat) (slot : Nat) : List Nat :=
  match special with
  | none => [5, 6]
  | some c =>
    if c ∈ [3, 4, 8] then [2, 3]
    else if c ∈ [9, 10] then (if slot = 0 then [2, 3] else [])
    else if c ∈ [1, 2, 6, 7] then (if slot = 0 then [5, 6] else [])
    else []

/-- `v` of port `p` (2000 or 2001) in symbol `l`. -/
def v (p l : Nat) : Nat := if (l == 5 || l == 2) == (p == 2000) then 0 else 3

/-- The elements of port `p` in a slot: `k = 6 m + (v + v_shift) mod 6`, `m = 0, 1`. -/
@[req "REQ-36211-10.2.6.2-003"]
def nrsElements (p nCell : Nat) (special : Option Nat) (slot : Nat) : List (Nat × Nat) :=
  (nrsSymbols special slot).flatMap fun l =>
    [0, 1].map fun m => (6 * m + (v p l + nCell % 6) % 6, l)

/-- Index in the sequence of the `m`-th symbol: `m' = m + N_RB^max,DL - 1`. -/
def nrsSequenceIndex (nRbMax m : Nat) : Nat := m + nRbMax - 1

/-- The elements of a port of a slot are not used by the other port: an element of the reference
signals of either port is set to zero on the other. -/
@[req "REQ-36211-10.2.6.2-004"]
def nrsReserved (nCell : Nat) (special : Option Nat) (slot : Nat) (e : Nat × Nat) : Bool :=
  (nrsElements 2000 nCell special slot).contains e ||
    (nrsElements 2001 nCell special slot).contains e

theorem nrs_ports_disjoint (nCell : Nat) (special : Option Nat) (slot : Nat) :
    ∀ e ∈ nrsElements 2000 nCell special slot, e ∉ nrsElements 2001 nCell special slot := by
  intro e he h
  simp only [nrsElements, List.mem_flatMap, List.mem_map] at he h
  obtain ⟨l, _, m, hm, rfl⟩ := he
  obtain ⟨l', _, m', hm', h⟩ := h
  simp only [Prod.mk.injEq] at h
  obtain ⟨hk, rfl⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm hm'
  unfold v at hk
  cases hb : (l' == 5 || l' == 2) <;> simp [hb] at hk <;> omega

/-- No narrowband reference signal in a subframe with NPSS or NSSS. -/
@[req "REQ-36211-10.2.6.2-005"]
def nrsInSubframe (npss nsss : Bool) : Bool := !npss && !nsss

/-- What a UE may assume about the cell-specific reference signals. -/
structure CrsAssumption where
  ports : Nat
  /-- They are present in all subframes where the narrowband ones are. -/
  inNrsSubframes : Bool
  /-- `v_shift`, when given by the narrowband identity. -/
  vShift : Option Nat
  deriving DecidableEq, Repr

/-- Told that the cell identities are equal: as many CRS ports as NRS ports, ports 0 and 1 being
ports 2000 and 2001. Otherwise `eutra-NumCRS-Ports` and the shift of the narrowband identity. -/
@[req "REQ-36211-10.2.6.2-001" "REQ-36211-10.2.6.2-002"]
def crsAssumption (samePci : Bool) (nrsPorts eutraCrsPorts nCell : Nat) : CrsAssumption :=
  if samePci then ⟨nrsPorts, true, none⟩ else ⟨eutraCrsPorts, true, some (nCell % 6)⟩

/-! ## Narrowband reference signals: subframes (clause 10.2.6) -/

/-- Before `operationModeInfo` is known: subframes 0 and 4 and 9 without NSSS (type 1), 9 and 0
without NSSS (type 2), or 0, 3, 4, 6, 7, 8 and 9 without NSSS among the downlink subframes of an
IoT NTN TDD pattern. -/
@[req "REQ-36211-10.2.6-001" "REQ-36211-10.2.6-002" "REQ-36211-10.2.6-003"]
def beforeModeInfo (frameType2 ntnTdd nsss : Bool) (sf : Nat) : Bool :=
  if ntnTdd then [0, 3, 4, 6, 7, 8].contains sf || (sf == 9 && !nsss)
  else if frameType2 then sf == 9 || (sf == 0 && !nsss)
  else sf == 0 || sf == 4 || (sf == 9 && !nsss)

/-- Guard band and standalone, before SystemInformationBlockType1-NB. -/
@[req "REQ-36211-10.2.6-004" "REQ-36211-10.2.6-005"]
def guardBeforeSib1 (frameType2 sib1In4 nsss : Bool) (sf : Nat) : Bool :=
  if frameType2 then sf == 9 || (sf == 0 && !nsss) || (sf == 4 && sib1In4)
  else [0, 1, 3, 4].contains sf || (sf == 9 && !nsss)

/-- Guard band and standalone, after it: also the NB-IoT downlink subframes; IoT NTN TDD keeps its
own set. -/
@[req "REQ-36211-10.2.6-006" "REQ-36211-10.2.6-007" "REQ-36211-10.2.6-008"]
def guardAfterSib1 (frameType2 ntnTdd sib1In4 nsss nbDl : Bool) (sf : Nat) : Bool :=
  if ntnTdd then beforeModeInfo false true nsss sf
  else guardBeforeSib1 frameType2 sib1In4 nsss sf || nbDl

/-- A non-anchor carrier for SystemInformationBlockType1-NB with frame structure type 2: subframes
0 and 5, and afterwards the subframes of `tdd-SI-SubframesBitmap`. -/
@[req "REQ-36211-10.2.6-009" "REQ-36211-10.2.6-010"]
def sib1NonAnchor (sib1Obtained bitmap : Bool) (sf : Nat) : Bool :=
  sf == 0 || sf == 5 || (sib1Obtained && bitmap)

/-- In-band, before SystemInformationBlockType1-NB. -/
@[req "REQ-36211-10.2.6-028" "REQ-36211-10.2.6-029"]
def inbandBeforeSib1 (frameType2 sib1In3 sib1In4 nsss : Bool) (sf : Nat) : Bool :=
  if frameType2 then sf == 9 || (sf == 0 && !nsss) || (sf == 4 && sib1In4)
  else sf == 0 || sf == 4 || (sf == 9 && !nsss) || (sf == 3 && sib1In3)

/-- In-band, after it: also the NB-IoT downlink subframes. -/
@[req "REQ-36211-10.2.6-030" "REQ-36211-10.2.6-031"]
def inbandAfterSib1 (frameType2 sib1In3 sib1In4 nsss nbDl : Bool) (sf : Nat) : Bool :=
  inbandBeforeSib1 frameType2 sib1In3 sib1In4 nsss sf || nbDl

/-- In-band operation never adds subframes to what guard band operation offers (type 1, subframes
0, 1, 3, 4, 9). -/
theorem inband_subset_guard (sib1In3 sib1In4 nsss : Bool) (sf : Nat)
    (h : inbandBeforeSib1 false sib1In3 sib1In4 nsss sf = true) :
    guardBeforeSib1 false sib1In4 nsss sf = true := by
  simp only [inbandBeforeSib1, guardBeforeSib1, Bool.false_eq_true, ite_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq, List.mem_cons,
    List.not_mem_nil, or_false] at h ⊢
  rcases h with ((h | h) | h) | h <;> simp [h]

/-- Other cases with frame structure type 1: subframes 0, 4, 9 and the NB-IoT downlink subframes,
and also 1 and 3 when there is no `inbandCarrierInfo`; none elsewhere. -/
@[req "REQ-36211-10.2.6-027" "REQ-36211-10.2.6-048" "REQ-36211-10.2.6-049"
  "REQ-36211-10.2.6-050"]
def otherCases (inbandInfo nbDl : Bool) (sf : Nat) : Bool :=
  [0, 4, 9].contains sf || (!inbandInfo && (sf == 1 || sf == 3)) || nbDl

/-- While both a random access DCI and its NPDSCH are received. -/
@[req "REQ-36211-10.2.6-020" "REQ-36211-10.2.6-041"]
def randomAccessBoth (inbandInfo : Bool) (sf : Nat) : Bool := otherCases inbandInfo false sf

/-! ### Subframes around paging and random access on a non-anchor carrier -/

/-- The `n` subframes before `start` that count (NB-IoT downlink subframes with NRS), latest
first. -/
def before (counted : Nat → Bool) (start n : Nat) : List Nat :=
  ((List.range start).reverse.filter counted).take n

/-- The `n` that count after `stop`, among the next `horizon`. -/
def after (counted : Nat → Bool) (stop horizon n : Nat) : List Nat :=
  ((List.range' (stop + 1) horizon).filter counted).take n

theorem before_lt (c : Nat → Bool) (s n : Nat) :
    ∀ i ∈ before c s n, i < s ∧ c i = true := by
  intro i hi
  have h := List.mem_of_mem_take hi
  simp only [List.mem_filter, List.mem_reverse, List.mem_range] at h
  exact h

/-- Which of the NB-IoT downlink subframes before the search space carry NRS, by `nB`: the 10th
one (`fourT`), the 9th and 10th (`twoT`), the 6th to 10th (`oneT`), else all ten. -/
def nbPositions : String → List Nat
  | "fourT" => [10]
  | "twoT" => [9, 10]
  | "oneT" => [6, 7, 8, 9, 10]
  | _ => [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]

/-- The subframes of `nrs-NonAnchorConfig` before a paging search space, without
`inbandCarrierInfo`. -/
@[req "REQ-36211-10.2.6-011" "REQ-36211-10.2.6-012" "REQ-36211-10.2.6-013"
  "REQ-36211-10.2.6-014"]
def pagingOccasion (counted : Nat → Bool) (nB : String) (start : Nat) : List Nat :=
  (nbPositions nB).filterMap fun j => (before counted start 10)[j - 1]?

/-- The same with `inbandCarrierInfo`. -/
@[req "REQ-36211-10.2.6-032" "REQ-36211-10.2.6-033" "REQ-36211-10.2.6-034"
  "REQ-36211-10.2.6-035"]
def pagingOccasionInband (counted : Nat → Bool) (nB : String) (start : Nat) : List Nat :=
  pagingOccasion counted nB start

/-- The candidate with a P-RNTI DCI carries NRS. -/
@[req "REQ-36211-10.2.6-015" "REQ-36211-10.2.6-036"]
def pagingCandidate (candidate : List Nat) : List Nat := candidate

/-- A search space or candidate from `start` to `stop`, with 10 subframes before and 4 after:
paging, random access, contention resolution and EDT, without `inbandCarrierInfo`. -/
@[req "REQ-36211-10.2.6-016" "REQ-36211-10.2.6-018" "REQ-36211-10.2.6-021"
  "REQ-36211-10.2.6-023"]
def searchSpaceWindow (counted : Nat → Bool) (space : List Nat) (start stop horizon : Nat) :
    List Nat :=
  before counted start 10 ++ space ++ after counted stop horizon 4

/-- The same with `inbandCarrierInfo`. -/
@[req "REQ-36211-10.2.6-037" "REQ-36211-10.2.6-039" "REQ-36211-10.2.6-042"
  "REQ-36211-10.2.6-044"]
def searchSpaceWindowInband (counted : Nat → Bool) (space : List Nat)
    (start stop horizon : Nat) : List Nat :=
  searchSpaceWindow counted space start stop horizon

/-- A scheduled NPDSCH from `start` to `stop`, with 4 subframes before and after. -/
@[req "REQ-36211-10.2.6-017" "REQ-36211-10.2.6-019" "REQ-36211-10.2.6-022"
  "REQ-36211-10.2.6-024"]
def scheduledWindow (counted : Nat → Bool) (pdsch : List Nat) (start stop horizon : Nat) :
    List Nat :=
  before counted start 4 ++ pdsch ++ after counted stop horizon 4

/-- The same with `inbandCarrierInfo`. -/
@[req "REQ-36211-10.2.6-038" "REQ-36211-10.2.6-040" "REQ-36211-10.2.6-043"
  "REQ-36211-10.2.6-045"]
def scheduledWindowInband (counted : Nat → Bool) (pdsch : List Nat)
    (start stop horizon : Nat) : List Nat :=
  scheduledWindow counted pdsch start stop horizon

/-- Type1A and Type2A common search spaces (10 before, 4 after), and NPDSCH scheduled with G-RNTI
or SC-RNTI (4 before and after). -/
@[req "REQ-36211-10.2.6-025" "REQ-36211-10.2.6-026" "REQ-36211-10.2.6-046"
  "REQ-36211-10.2.6-047"]
def multicastWindow (searchSpace : Bool) (counted : Nat → Bool) (occasion : List Nat)
    (start stop horizon : Nat) : List Nat :=
  if searchSpace then searchSpaceWindow counted occasion start stop horizon
  else scheduledWindow counted occasion start stop horizon

/-- NRS are not assumed in the subframes of `nprsBitmap`. -/
@[req "REQ-36211-10.2.6-051"]
def nrsAssumed (nprsSubframe assumed : Bool) : Bool := assumed && !nprsSubframe

/-! ## Narrowband positioning reference signal (clause 10.2.6A) -/

/-- Only on carriers configured for NPRS. -/
@[req "REQ-36211-10.2.6A-001"]
def nprsCarrierAllowed (configured : Bool) : Bool := configured

/-- Symbol start times are those of a subframe with one cyclic prefix length throughout. -/
@[req "REQ-36211-10.2.6A-002"]
def nprsSymbolStart (l : Nat) : Nat := Ofdm.symbolStart (.khz15 .normal) l

/-- Symbols of the slot of parity `slot` in-band, with `pbchPorts` antenna ports. -/
def inbandSymbols (pbchPorts slot : Nat) : List Nat :=
  if slot % 2 = 0 then [3, 5, 6]
  else if pbchPorts = 4 then [2, 3, 5, 6] else [1, 2, 3, 5, 6]

/-- In-band NPRS never use a symbol with cell-specific reference signals: symbols 0 and 4, and
also 1 with four antenna ports. -/
theorem inband_no_crs (slot : Nat) :
    (∀ l ∈ inbandSymbols 4 slot, l ≠ 0 ∧ l ≠ 1 ∧ l ≠ 4) ∧
      ∀ ports, ∀ l ∈ inbandSymbols ports slot, l ≠ 0 ∧ l ≠ 4 := by
  refine ⟨fun l hl => ?_, fun ports l hl => ?_⟩
  · unfold inbandSymbols at hl
    split at hl <;> simp only [ite_true, List.mem_cons, List.not_mem_nil, or_false] at hl <;> omega
  · unfold inbandSymbols at hl
    split at hl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      omega
    · split at hl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hl <;> omega

/-- `k = 6 m + (6 - l + v_shift) mod 6`. -/
def nprsSubcarrier (vShift l m : Nat) : Nat := 6 * m + (6 - l + vShift % 6) % 6

/-- The sequence index: `m'` for type 1, shifted with the frame number for type 2, over the 220
values. -/
@[req "REQ-36211-10.2.6A.2-001"]
def nprsSequenceIndex (type2 : Bool) (m' nf : Nat) : Nat :=
  if type2 then (m' + 2 * (nf % 64)) % 220 else m'

/-- Without `nprsBitmap`, symbols 5 and 6 of each slot carry no NPRS. -/
@[req "REQ-36211-10.2.6A.2-002"]
def nprsSymbolUsed (bitmapConfigured : Bool) (l : Nat) : Bool :=
  bitmapConfigured || !(l == 5 || l == 6)

/-- With different periods, an element of type 1 NPRS is not used for type 2. -/
@[req "REQ-36211-10.2.6A.2-003"]
def type2Elements (type1 type2 : List (Nat × Nat)) : List (Nat × Nat) :=
  type2.filter fun e => !type1.contains e

theorem type2_not_type1 (a b : List (Nat × Nat)) : ∀ e ∈ type2Elements a b, e ∉ a := by
  intro e he
  simpa [type2Elements] using (List.mem_filter.mp he).2

/-- The periodic configuration: period, offset `alpha T` in subframes, and number of consecutive
downlink subframes. -/
structure Periodic where
  period : Nat
  offset : Nat
  count : Nat

/-- The first subframe of an instance: `(10 n_f + n_s/2 - alpha T) mod T = 0`. -/
@[req "REQ-36211-10.2.6A.3-006"]
def instanceStart (p : Periodic) (nf sf : Nat) : Bool :=
  (10 * nf + sf + p.period - p.offset % p.period) % p.period == 0

/-- Whether absolute downlink subframe `i` (counted over downlink subframes) is in an instance. -/
def inPeriodic (p : Periodic) (i : Nat) : Bool :=
  decide ((i + p.period - p.offset % p.period) % p.period < p.count)

/-- A subframe has NPRS when allowed by every configured parameter: the bitmap, the periodic
configuration, or both; never a special subframe of frame structure type 2. -/
@[req "REQ-36211-10.2.6A.3-001" "REQ-36211-10.2.6A.3-002" "REQ-36211-10.2.6A.3-003"
  "REQ-36211-10.2.6A.3-004"]
def nprsSubframe (bitmap : Option (Nat → Bool)) (periodic : Option Periodic)
    (specialSubframe : Bool) (i : Nat) : Bool :=
  !specialSubframe &&
  match bitmap, periodic with
  | some b, some p => b i && inPeriodic p i
  | some b, none => b i
  | none, some p => inPeriodic p i
  | none, none => false

/-- An in-band configuration includes `nprsBitmap`. -/
@[req "REQ-36211-10.2.6A.3-005"]
def validNprsConfig (inband bitmapConfigured : Bool) : Bool := !inband || bitmapConfigured

/-- NPRS are not mapped on the resource blocks of NPBCH, NPSS, NSSS or
SystemInformationBlockType1-NB. -/
@[req "REQ-36211-10.2.6A.3-007"]
def nprsMapped (broadcastOrSib1 : Bool) : Bool := !broadcastOrSib1

/-! ## Narrowband wake-up signal (clause 10.2.6B) -/

/-- The common signal of a resource not shared with non-group NWUS uses `g = 126`. -/
@[req "REQ-36211-10.2.6B.1-001"]
def nwusShift (group : Option Nat) (common : Bool) : Nat := Discovery.mwusShift group common

/-- One port for the symbols of a subframe; with one NRS port all subframes, else the pairs
`w0 + 2n, w0 + 2n + 1`. -/
@[req "REQ-36211-10.2.6B.2-001" "REQ-36211-10.2.6B.2-003"]
def nwusSamePort (nrsPorts w0 a b : Nat) : Bool := Discovery.mwusSamePort nrsPorts w0 a b

/-- Elements `(k, l)` of one subframe in the order of the mapping: 12 subcarriers, symbols 3 to
13. -/
def nwusElements : List (Nat × Nat) := Discovery.mwusElements 7

theorem nwusElements_length : nwusElements.length = 132 := Discovery.mwusElements_length

/-- A subframe with SystemInformationBlockType1-NB (subframe 4) or an SI message is counted but not
used. -/
@[req "REQ-36211-10.2.6B.2-004"]
def nwusSubframeUsed (sib1 siMessage : Bool) : Bool := !sib1 && !siMessage

/-- In guard band and standalone operation, `(k, 0..2)` repeats `(k, 7..9)`. -/
def controlCopy {α : Type} (mapped : List ((Nat × Nat) × α)) : List ((Nat × Nat) × α) :=
  mapped.filterMap fun p =>
    if 7 ≤ p.1.2 ∧ p.1.2 < 10 then some ((p.1.1, p.1.2 - 7), p.2) else none

theorem controlCopy_first_symbols {α : Type} (m : List ((Nat × Nat) × α)) :
    ∀ p ∈ controlCopy m, p.1.2 < 3 := by
  intro p hp
  simp only [controlCopy, List.mem_filterMap, Option.ite_none_right_eq_some,
    Option.some.injEq] at hp
  obtain ⟨q, _, h, rfl⟩ := hp
  simp only []
  omega

/-- An element with a cell-specific or narrowband reference signal is counted but not used. -/
@[req "REQ-36211-10.2.6B.2-005"]
def nwusSymbols {α : Type} (rs : Nat × Nat → Bool) (w : List α) : List ((Nat × Nat) × α) :=
  (nwusElements.zip w).filter fun p => !rs p.1

/-! ## Narrowband synchronization signals (clause 10.2.7) -/

/-- Table 10.2.7.1.1-1: the signs `S(l)` of the symbols `l = 3 .. 13` of the NPSS. -/
def npssSigns : List Int := [1, 1, 1, 1, -1, -1, 1, 1, 1, -1, 1]

/-- Phase of element `n < 11` of the NPSS of symbol `l`, in units of `pi / 11`, root `u = 5`:
`-5 n (n + 1)`. -/
def npssPhase (n : Nat) : Nat := (22 - 5 * (n * (n + 1)) % 22) % 22

/-- The NPSS elements `(k, l)` of subframe 5: 11 subcarriers, then symbols 3 to 13. -/
@[req "REQ-36211-10.2.7.1.2-004"]
def npssElements : List (Nat × Nat) :=
  (List.range' 3 11).flatMap fun l => (List.range 11).map fun k => (k, l)

theorem npss_shape : npssSigns.length = 11 ∧ npssElements.length = 11 * 11 := by
  decide +kernel

/-- One antenna port for all symbols of a narrowband synchronization signal in a subframe. -/
@[req "REQ-36211-10.2.7.1.2-001" "REQ-36211-10.2.7.2.2-001"]
def syncPort (firstSymbolPort _symbol : Nat) : Nat := firstSymbolPort

/-- `q` and the Zadoff-Chu root `u` of the NSSS of a cell. -/
def nsssParameters (nCell : Nat) : Nat × Nat := (nCell / 126, nCell % 126 + 3)

/-- The 504 cells have different parameters, with `q < 4`: the NSSS identifies the cell. -/
theorem nsssParameters_injective (a b : Nat) (h : nsssParameters a = nsssParameters b) :
    a = b := by
  simp only [nsssParameters, Prod.mk.injEq] at h
  omega

/-- Table 10.2.7.2.1-1: the sequences `b_q` are the rows 0, 31, 63 and 127 of the Hadamard matrix
of order 128 (Sylvester form). -/
def b (q m : Nat) : Int :=
  let r := [0, 31, 63, 127].getD q 0
  if ((List.range 7).countP fun i => (r &&& m).testBit i) % 2 = 0 then 1 else -1

/-- The four sequences are orthogonal. -/
theorem b_orthogonal : ∀ p < 4, ∀ q < 4,
    ((List.range 128).map fun m => b p m * b q m).sum = if p = q then 128 else 0 := by
  decide +kernel

/-- The phase shift `theta_f = 33/132 (n_f/2) mod 4` of frame `n_f`, in quarters of a cycle. Since
`4 * 33/132 = 1`, both readings of the precedence of `mod` give the same phase. -/
def thetaQuarter (nf : Nat) : Nat := nf / 2 % 4

/-- The NSSS elements: 12 subcarriers, then the last 11 symbols, of subframe 9 (type 1) or 0
(type 2) of even frames. -/
@[req "REQ-36211-10.2.7.2.2-005"]
def nsssElements : List (Nat × Nat) :=
  (List.range' 3 11).flatMap fun l => (List.range 12).map fun k => (k, l)

theorem nsssElements_length : nsssElements.length = 132 := by decide +kernel

/-- Whether the frame and subframe carry the NSSS. -/
def nsssSubframe (frameType2 : Bool) (nf sf : Nat) : Bool :=
  nf % 2 == 0 && sf == if frameType2 then 0 else 9

end FiveGLean.TS36211.NbSignals
