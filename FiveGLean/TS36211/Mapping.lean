/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38211.Modulation

/-!
# TS 36.211 clauses 5, 6, 9 and 10: modulation schemes and layer mapping

The LTE constellations of clause 7.1 are those of TS 38.211 clause 5.1, which is reused (the
16QAM, 64QAM and 256QAM tables were compared entry by entry, the 1024QAM equation was read).
This module records which schemes each physical channel may use, the PUCCH symbol tables, and
the codeword-to-layer mappings of Tables 5.3.2A.2-1, 6.3.3.2-1 and 6.3.3.3-1.
-/

namespace FiveGLean.TS36211.Mapping

open FiveGLean.TS38211.Modulation

/-! ## Modulation schemes per physical channel -/

/-- LTE physical channels. -/
inductive Channel
  | pusch | puschSubPrb | pucch2 | pucch3 | pucch4 | pucch5
  | pdsch | pmch | pbch | pcfich | phich | pdcch | epdcch | mpdcch | spdcch
  | pssch | psccch | psdch | psbch
  | npusch1Single | npusch1Multi | npusch2 | npdsch | npbch | npdcch
  deriving DecidableEq, Repr

/-- Uplink shared channel: Table 5.3.2-1 (sub-PRB: π/2-BPSK and QPSK only). -/
@[req "REQ-36211-5.3.2-001"]
def uplinkSchemes (subPrb : Bool) : List Scheme :=
  if subPrb then [.piHalfBpsk, .qpsk] else [.piHalfBpsk, .qpsk, .qam16, .qam64, .qam256]

/-- Downlink shared and multicast channels: Table 6.3.2-1. -/
@[req "REQ-36211-6.3.2-001"]
def downlinkSchemes (pmch : Bool) : List Scheme :=
  if pmch then [.qpsk, .qam16, .qam64, .qam256]
  else [.qpsk, .qam16, .qam64, .qam256, .qam1024]

/-- PUCCH formats 2 to 5 use QPSK. -/
@[req "REQ-36211-5.4.2-003" "REQ-36211-5.4.2A-003" "REQ-36211-5.4.2B-003"
  "REQ-36211-5.4.2C-003"]
def pucchSchemes : List Scheme := [.qpsk]

/-- Short PUCCH format 4 uses QPSK. -/
@[req "REQ-36211-5.4A.4.1-002"]
def spucchSchemes : List Scheme := [.qpsk]

/-- PBCH, PCFICH: QPSK; PHICH: BPSK. -/
@[req "REQ-36211-6.6.2-001" "REQ-36211-6.7.2-001" "REQ-36211-6.9.1-001"]
def broadcastSchemes : Channel → List Scheme
  | .phich => [.bpsk]
  | _ => [.qpsk]

/-- Downlink control channels: PDCCH, EPDCCH, MPDCCH and SPDCCH use QPSK. -/
@[req "REQ-36211-6.8.3-001" "REQ-36211-6.8A.3-001" "REQ-36211-6.8B.3-001"
  "REQ-36211-6.8C.3-001"]
def controlSchemes : List Scheme := [.qpsk]

/-- Sidelink channels modulate as the uplink shared channel; discovery and broadcast use QPSK. -/
@[req "REQ-36211-9.3.2-001" "REQ-36211-9.4.2-001" "REQ-36211-9.5.2-001" "REQ-36211-9.6.2-001"]
def sidelinkSchemes : Channel → List Scheme
  | .pssch => [.qpsk, .qam16, .qam64]
  | .psdch | .psbch | .psccch => [.qpsk]
  | _ => []

/-- NPUSCH: format 1 single tone BPSK or QPSK, multi tone QPSK or 16QAM; format 2 BPSK. -/
@[req "REQ-36211-10.1.3.2-001"]
def npuschSchemes : Channel → List Scheme
  | .npusch1Single => [.bpsk, .qpsk]
  | .npusch1Multi => [.qpsk, .qam16]
  | .npusch2 => [.bpsk]
  | _ => []

/-- NB-IoT downlink: NPDSCH uses QPSK or 16QAM (Table 10.2.3-1), NPBCH and NPDCCH QPSK. -/
@[req "REQ-36211-10.2.3.2-001" "REQ-36211-10.2.4.2-001" "REQ-36211-10.2.5.3-001"]
def narrowbandDlSchemes : Channel → List Scheme
  | .npdsch => [.qpsk, .qam16]
  | .npbch | .npdcch => [.qpsk]
  | _ => []

/-! ## PUCCH symbols (Tables 5.4.1-1 and 5.4.2-1) -/

/-- The value of a unit complex symbol as a power of `j`: `d = j^p`. -/
abbrev QuarterPhase := Fin 4

/-- `d(0)` of PUCCH formats 1a (one bit) and 1b (two bits). Table 5.4.1-1, also used for `d(10)`
of formats 2a and 2b by Table 5.4.2-1. -/
def ackSymbol : List Nat → Option QuarterPhase
  | [0] => some 0
  | [1] => some 2
  | [0, 0] => some 0
  | [0, 1] => some 3
  | [1, 0] => some 1
  | [1, 1] => some 2
  | _ => none

/-- PUCCH formats 1a and 1b modulate their explicit bits by Table 5.4.1-1. -/
@[req "REQ-36211-5.4.1-002"]
def format1Symbol (bits : List Nat) : Option QuarterPhase := ackSymbol bits

/-- For PUCCH format 1 (scheduling request) `d(0) = 1`. -/
@[req "REQ-36211-5.4.1-001"]
def format1SrSymbol : QuarterPhase := 0

/-- Formats 2a and 2b modulate bits `b(20..)` into `d(10)`, carried by the reference signal. -/
@[req "REQ-36211-5.4.2-005"]
def format2Symbol10 (bits : List Nat) : Option QuarterPhase := ackSymbol bits

/-- The two-bit mapping of Table 5.4.1-1 is a Gray mapping: the four symbols are distinct. -/
theorem ackSymbol_two_bits_injective :
    ([[0, 0], [0, 1], [1, 0], [1, 1]].map ackSymbol).Nodup := by decide

/-! ## Layer mapping -/

/-- Serial-to-parallel split of one codeword over `ν` layers: layer `p` gets the symbols
`d(ν i + p)`. -/
def splitLayers {α : Type} [Inhabited α] (ν : Nat) (d : List α) : List (List α) :=
  (List.range ν).map fun p => (List.range (d.length / ν)).map fun i => d[ν * i + p]!

theorem splitLayers_count {α : Type} [Inhabited α] (ν : Nat) (d : List α) :
    (splitLayers ν d).length = ν := by simp [splitLayers]

theorem splitLayers_layer_length {α : Type} [Inhabited α] (ν : Nat) (d : List α) :
    ∀ l ∈ splitLayers ν d, l.length = d.length / ν := by
  intro l hl
  simp [splitLayers] at hl
  obtain ⟨p, _, rfl⟩ := hl
  simp

/-- The symbol of codeword index `n` is found in layer `n mod ν` at position `n / ν`. -/
theorem splitLayers_get {α : Type} [Inhabited α] (ν : Nat) (d : List α) (n : Nat) (hν : 0 < ν)
    (h : ν ∣ d.length) (hn : n < d.length) :
    ((splitLayers ν d)[n % ν]!)[n / ν]! = d[n]! := by
  have hp : n % ν < ν := Nat.mod_lt _ hν
  have hi : n / ν < d.length / ν := Nat.div_lt_div_of_lt_of_dvd h hn
  have e : ν * (n / ν) + n % ν = n := Nat.div_add_mod n ν
  simp [splitLayers, hp, hi, e]

/-- Spatial multiplexing: with one codeword all `ν` layers take it; with two codewords the first
takes `⌊ν/2⌋` layers and the second the remaining ones. -/
def spatialLayers {α : Type} [Inhabited α] (ν : Nat) (d0 : List α) (d1 : Option (List α)) :
    List (List α) :=
  match d1 with
  | none => splitLayers ν d0
  | some d1 => splitLayers (ν / 2) d0 ++ splitLayers (ν - ν / 2) d1

/-- Downlink Table 6.3.3.2-1 (1 to 8 layers). -/
@[req "REQ-36211-6.3.3.2-001"]
def dlSpatialLayers {α : Type} [Inhabited α] (ν : Nat) (d0 : List α) (d1 : Option (List α)) :=
  spatialLayers ν d0 d1

/-- Uplink Table 5.3.2A.2-1 (1 to 4 layers). -/
@[req "REQ-36211-5.3.2A.2-001"]
def ulSpatialLayers {α : Type} [Inhabited α] (ν : Nat) (d0 : List α) (d1 : Option (List α)) :=
  spatialLayers ν d0 d1

theorem spatialLayers_count {α : Type} [Inhabited α] (ν : Nat) (d0 : List α)
    (d1 : Option (List α)) : (spatialLayers ν d0 d1).length = ν := by
  cases d1 with
  | none => simp [spatialLayers, splitLayers]
  | some d => simp [spatialLayers, splitLayers]; omega

/-- Three layers and two codewords: one layer for the first codeword, two for the second. -/
theorem spatial_three_layers :
    spatialLayers 3 [1, 2] (some [3, 4, 5, 6]) = [[1, 2], [3, 5], [4, 6]] := by decide

/-- A single antenna port uses one layer equal to the codeword. -/
@[req "REQ-36211-5.3.2A-001" "REQ-36211-10.1.3.3-001"]
def singlePortLayers {α : Type} (d : List α) : List (List α) := [d]

/-- Sidelink channels use a single antenna port and one layer. -/
@[req "REQ-36211-9.3.3-001" "REQ-36211-9.4.3-001" "REQ-36211-9.5.3-001"]
def sidelinkLayers {α : Type} (d : List α) : List (List α) := singlePortLayers d

/-- Transmit diversity: `ν ∈ {2, 4}` layers, one codeword. With 4 layers and a number of
symbols that is not a multiple of 4, two null symbols (`none`) are appended first. -/
def diversityInput {α : Type} (ν : Nat) (d : List α) : List (Option α) :=
  let s := d.map some
  if ν = 4 ∧ d.length % 4 ≠ 0 then s ++ [none, none] else s

/-- Table 6.3.3.3-1. -/
@[req "REQ-36211-6.3.3.3-001" "REQ-36211-6.3.3.3-002"]
def diversityLayers {α : Type} [Inhabited α] (ν : Nat) (d : List α) : List (List (Option α)) :=
  splitLayers ν (diversityInput ν d)

/-- With an even number of symbols, the padded input fills four layers exactly. -/
theorem diversity_four_fills {α : Type} (d : List α) (h : d.length % 2 = 0) :
    (diversityInput 4 d).length % 4 = 0 := by
  unfold diversityInput
  split <;> rename_i c <;> simp at c ⊢ <;> omega

/-- Layer mapping of the control channels: PBCH, PCFICH, PDCCH and PHICH use the single-port or
transmit-diversity mapping. -/
@[req "REQ-36211-6.3.3-001" "REQ-36211-6.6.3-001" "REQ-36211-6.7.3-001" "REQ-36211-6.8.4-001"]
def controlLayers {α : Type} [Inhabited α] (ports : Nat) (d : List α) : List (List (Option α)) :=
  if ports = 1 then [d.map some] else diversityLayers ports d

/-- EPDCCH and MPDCCH symbols are mapped to a single layer. -/
@[req "REQ-36211-6.8A.4-001" "REQ-36211-6.8B.4-001"]
def enhancedControlLayers {α : Type} (d : List α) : List (List α) := singlePortLayers d

/-- SPDCCH: CRS-based as PDCCH, DMRS-based as EPDCCH. -/
@[req "REQ-36211-6.8C.4-001" "REQ-36211-6.8C.4-002"]
def spdcchLayers {α : Type} [Inhabited α] (dmrsBased : Bool) (ports : Nat) (d : List α) :
    List (List (Option α)) :=
  if dmrsBased then [d.map some] else controlLayers ports d

/-- The PMCH is mapped assuming a single antenna port; it is sent on antenna port 4 and has no
transmit diversity. -/
@[req "REQ-36211-6.5-002" "REQ-36211-6.5-003"]
def pmchLayers {α : Type} (d : List α) : Nat × List (List α) := (4, singlePortLayers d)

/-- The PHICH is transmitted on the antenna ports of the PBCH; so are the PCFICH and PDCCH. -/
@[req "REQ-36211-6.7.3-002" "REQ-36211-6.8.4-002" "REQ-36211-6.9.2-003"]
def controlAntennaPorts (pbchPorts : Nat) : List Nat := List.range pbchPorts

end FiveGLean.TS36211.Mapping
