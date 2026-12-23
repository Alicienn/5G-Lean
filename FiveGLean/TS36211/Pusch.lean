/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36211.Frame
import FiveGLean.TS36211.Mapper
import FiveGLean.TS36211.Pucch

/-!
# TS 36.211 clauses 5.3 and 9.3 to 9.6: transform precoding and mapping of the shared channels

PUSCH excludes some resource elements from the mapping and counts others without transmitting
them. Which is which is decided per SC-FDMA symbol by `puschStatus`; the sidelink channels
follow the same pattern. Tables 5.3.4-1 and 5.3.4-2 were read from the rendered document.
-/

namespace FiveGLean.TS36211.Pusch

open FiveGLean.TS36211.Mapper

/-! ## Transform precoding (clause 5.3.3) -/

variable {R : Type} [Zero R] [Add R] [Mul R]

/-- One DFT of size `M` with root `ω`: output `k` is `Σ_i x(i) ω^{ik}`. -/
def dftBlock (pow : Nat → R) (M : Nat) (x : List R) : List R :=
  (List.range M).map fun k =>
    (List.range M).foldl (fun acc i => acc + (x[i]?).getD 0 * pow (i * k % M)) 0

/-- Transform precoding: the layer is split into blocks of `M` symbols, one per SC-FDMA symbol,
and each is transformed (`pow e` stands for `e^{-j2πe/M}`, the factor `1/√M` being common). -/
@[req "REQ-36211-5.3.3-001" "REQ-36211-5.4.2A-006" "REQ-36211-5.4.2B-004"]
def transformPrecode (pow : Nat → R) (M : Nat) (x : List R) : List R :=
  (List.range (x.length / M)).flatMap fun l => dftBlock pow M ((x.drop (l * M)).take M)

theorem dftBlock_length (pow : Nat → R) (M : Nat) (x : List R) :
    (dftBlock pow M x).length = M := by simp [dftBlock]

theorem transformPrecode_length (pow : Nat → R) (M : Nat) (x : List R) :
    (transformPrecode pow M x).length = x.length / M * M := by
  unfold transformPrecode
  induction x.length / M with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp [dftBlock_length, Nat.succ_mul]

/-- `M_sc^PUSCH = M_RB · 12` with `M_RB = 2^a 3^b 5^c ≤ N_RB^UL`. -/
@[req "REQ-36211-5.3.3-002"]
def puschBandwidthOk (mRb nUlRb : Nat) : Bool := Pucch.is235 mRb && mRb ≤ nUlRb

/-- NPUSCH uses the PUSCH transform precoding with one resource block and `M_sc^NPUSCH`
subcarriers; the sidelink channels replace the bandwidth by their own. -/
@[req "REQ-36211-10.1.3.4-001" "REQ-36211-9.3.4-001" "REQ-36211-9.4.4-001"
  "REQ-36211-9.5.4-001"]
def otherTransformPrecode (pow : Nat → R) (M : Nat) (x : List R) : List R :=
  transformPrecode pow M x

/-- The sidelink broadcast channel is transform precoded in the same way. -/
@[req "REQ-36211-9.6.4-001"]
def psbchTransformPrecode (pow : Nat → R) (M : Nat) (x : List R) : List R :=
  otherTransformPrecode pow M x

/-- SPUCCH format 4 reuses the PUCCH format 4 transform precoding with its own size and number
of symbols. -/
@[req "REQ-36211-5.4A.4.1-003" "REQ-36211-5.4A.3.1-002" "REQ-36211-5.4.2C-006"]
def spucchTransformPrecode (pow : Nat → R) (M : Nat) (x : List R) : List R :=
  transformPrecode pow M x

/-! ## PUSCH mapping (clause 5.3.4) -/

/-- How one SC-FDMA symbol of a PUSCH subframe is seen by the mapping. `l` counts over the two
slots (0 to 13 with the normal cyclic prefix). -/
structure SymbolInfo where
  l : Nat
  nSymb : Nat := 7
  /-- The symbol carries a reference signal. -/
  isRs : Bool := false
  /-- The UE sends SRS in this subframe on the cell. -/
  ownSrs : Bool := false
  /-- The subframe is a cell-specific SRS subframe and the PUSCH overlaps the SRS bandwidth. -/
  cellSrsOverlap : Bool := false
  /-- Reserved for aperiodic (type 1) SRS. -/
  type1Reserved : Bool := false
  /-- Reserved for periodic (type 0) SRS with several timing advance groups. -/
  type0ReservedTags : Bool := false
  deriving Repr, Inhabited

/-- DCI and capability information restricting the symbols. -/
structure Grant where
  /-- PUSCH starting position other than `00`. -/
  lateStart : Bool := false
  /-- PUSCH ending symbol bit. -/
  earlyEnd : Bool := false
  mode2 : Bool := false
  mode3 : Bool := false
  /-- BL/CE UE in CE mode B. -/
  ceModeB : Bool := false
  deriving Repr, Inhabited

/-- Whether the symbol is excluded from the mapping (not counted). -/
def excluded (g : Grant) (s : SymbolInfo) : Bool :=
  let last := s.l + 1 == 2 * s.nSymb
  s.isRs
    || (last && s.ownSrs)
    || (last && s.cellSrsOverlap && !g.ceModeB)
    || s.type1Reserved
    || s.type0ReservedTags
    || (g.lateStart && !g.mode2 && s.l == 0)
    || (g.lateStart && g.mode2 && s.l == s.nSymb)
    || (g.earlyEnd && !g.mode3 && last)
    || (!g.earlyEnd && g.mode3 && s.nSymb ≤ s.l)
    || (g.earlyEnd && g.mode3 && 5 ≤ s.l && s.l ≤ 13)

/-- Elements not used for the reference signals: the first criterion. -/
@[req "REQ-36211-5.3.4-002" "REQ-36211-5.3.4-003"]
theorem excluded_rs (g : Grant) (s : SymbolInfo) (h : s.isRs = true) : excluded g s = true := by
  simp [excluded, h]

/-- The last symbol is not used when the UE sends SRS, nor when it overlaps cell-specific SRS
(except for CE mode B, where it is counted). -/
@[req "REQ-36211-5.3.4-004" "REQ-36211-5.3.4-005"]
theorem excluded_srs (g : Grant) (s : SymbolInfo) (hl : s.l + 1 = 2 * s.nSymb)
    (h : s.ownSrs = true ∨ (s.cellSrsOverlap = true ∧ g.ceModeB = false)) :
    excluded g s = true := by
  have hl' : (s.l + 1 == 2 * s.nSymb) = true := by simp [hl]
  rcases h with h | ⟨h, h'⟩ <;> simp [excluded, *]

/-- Symbols reserved for aperiodic or (with several TAGs) periodic SRS are excluded. -/
@[req "REQ-36211-5.3.4-006" "REQ-36211-5.3.4-007"]
theorem excluded_reserved (g : Grant) (s : SymbolInfo)
    (h : s.type1Reserved = true ∨ s.type0ReservedTags = true) : excluded g s = true := by
  rcases h with h | h <;> simp [excluded, h]

/-- A late starting position removes the first symbol of the subframe, or of the second slot in
mode 2. -/
@[req "REQ-36211-5.3.4-008" "REQ-36211-5.3.4-009"]
theorem excluded_late_start (g : Grant) (s : SymbolInfo) (h : g.lateStart = true)
    (hl : (g.mode2 = false ∧ s.l = 0) ∨ (g.mode2 = true ∧ s.l = s.nSymb)) :
    excluded g s = true := by
  rcases hl with ⟨hm, hl⟩ | ⟨hm, hl⟩ <;> simp [excluded, h, hm, hl]

/-- Ending symbol `1` without mode 3 removes the last symbol. -/
@[req "REQ-36211-5.3.4-010"]
theorem excluded_early_end (g : Grant) (s : SymbolInfo) (he : g.earlyEnd = true)
    (hm : g.mode3 = false) (hl : s.l + 1 = 2 * s.nSymb) : excluded g s = true := by
  have hl' : (s.l + 1 == 2 * s.nSymb) = true := by simp [hl]
  simp [excluded, he, hm, hl']

/-- In mode 3, ending symbol `0` removes the second slot and `1` removes symbols 5 to 13. -/
@[req "REQ-36211-5.3.4-011" "REQ-36211-5.3.4-012"]
theorem excluded_mode3 (g : Grant) (s : SymbolInfo) (hm : g.mode3 = true)
    (h : (g.earlyEnd = false ∧ s.nSymb ≤ s.l) ∨ (g.earlyEnd = true ∧ 5 ≤ s.l ∧ s.l ≤ 13)) :
    excluded g s = true := by
  rcases h with ⟨he, hl⟩ | ⟨he, h1, h2⟩
  · simp [excluded, hm, he, hl]
  · simp [excluded, hm, he, h1, h2]

/-- Reasons for counting a symbol in the mapping without transmitting it. -/
structure Punct where
  /-- CE mode B: last symbol of a cell-specific SRS subframe. -/
  ceCellSrs : Bool := false
  /-- BL/CE retuning guard period. -/
  retuning : Bool := false
  /-- SRS carrier switching on another carrier overlaps this symbol. -/
  srsSwitching : Bool := false
  /-- PUSCH mode 1 transmission starting in the second slot: the first slot. -/
  mode1FirstSlot : Bool := false
  /-- Autonomous uplink: symbol given up by the ending or starting symbol indication. -/
  aul : Bool := false
  /-- Partially reserved subframe, or an uplink gap (CE or NTN). -/
  reserved : Bool := false
  deriving Repr, Inhabited

/-- Whether a symbol is counted but not sent. -/
def Punct.any (p : Punct) : Bool :=
  p.ceCellSrs || p.retuning || p.srsSwitching || p.mode1FirstSlot || p.aul || p.reserved

/-- The status of the elements of a PUSCH symbol. -/
def puschStatus (g : Grant) (p : Punct) (s : SymbolInfo) : Status :=
  if excluded g s then .skipped else if p.any then .counted else .sent

/-- CE mode B, retuning, carrier switching, mode 1 and autonomous uplink symbols are counted in
the mapping and not transmitted. -/
@[req "REQ-36211-5.3.4-021" "REQ-36211-5.3.4-022" "REQ-36211-5.3.4-023"
  "REQ-36211-5.3.4-026"]
theorem counted_not_sent (g : Grant) (p : Punct) (s : SymbolInfo) (h : excluded g s = false)
    (hp : p.ceCellSrs = true ∨ p.retuning = true ∨ p.srsSwitching = true ∨
      p.mode1FirstSlot = true) : puschStatus g p s = .counted := by
  have : p.any = true := by rcases hp with h | h | h | h <;> simp [Punct.any, h]
  simp [puschStatus, h, this]

/-- Autonomous uplink and reserved or gap symbols are likewise counted. -/
@[req "REQ-36211-5.3.4-027" "REQ-36211-5.3.4-028" "REQ-36211-5.3.4-030"
  "REQ-36211-5.3.4-034"]
theorem counted_aul_reserved (g : Grant) (p : Punct) (s : SymbolInfo) (h : excluded g s = false)
    (hp : p.aul = true ∨ p.reserved = true) : puschStatus g p s = .counted := by
  have : p.any = true := by rcases hp with h | h <;> simp [Punct.any, h]
  simp [puschStatus, h, this]

/-- Which symbol carries the carrier-switching gap: if the last symbol is counted the overlap is
tested on it, otherwise on the second-to-last one. -/
@[req "REQ-36211-5.3.4-024" "REQ-36211-5.3.4-025"]
def srsSwitchingSymbol (nSymb : Nat) (lastCounted : Bool) : Nat :=
  if lastCounted then 2 * nSymb - 1 else 2 * nSymb - 2

/-- The symbols mapped on PUSCH, in order of subcarrier then symbol. -/
@[req "REQ-36211-5.3.4-001" "REQ-36211-5.3.4-013"]
def puschMap {α : Type} (g : Grant) (p : Nat → Punct) (info : Nat → SymbolInfo)
    (ks ls : List Nat) (z : List α) : List ((Nat × Nat) × α) :=
  mapSymbols (fun e => puschStatus g (p e.2) (info e.2)) (kThenL ks ls) z

theorem puschMap_only_sent {α : Type} (g : Grant) (p : Nat → Punct) (info : Nat → SymbolInfo)
    (ks ls : List Nat) (z : List α) :
    ∀ e ∈ puschMap g p info ks ls z, excluded g (info e.1.2) = false := by
  intro e he
  have := mapSymbols_sent _ _ _ e he
  simp only [puschStatus] at this
  split at this
  · cases this
  · simpa using ‹¬excluded g (info e.1.2) = true›

/-! ## Start and end of the mapping -/

/-- Slot-PUSCH starts at `l = 0` of its slot; mode 2 starts in the second slot. -/
@[req "REQ-36211-5.3.4-014" "REQ-36211-5.3.4-015"]
def firstSymbol (mode2 : Bool) (slot nSymb : Nat) : Nat := if mode2 then nSymb else slot * nSymb

/-- Table 5.3.4-1 (`none` for the dashes): rows are the DMRS-pattern field, columns the subslot. -/
def subslotTable : List (List (Option Nat)) :=
  [[some 1, some 4, some 6, some 1, some 3, some 5],
   [some 0, some 3, some 5, some 0, some 2, some 4],
   [none, some 3, none, some 0, some 2, none],
   [none, some 3, none, none, some 2, none]]

/-- Starting symbol of subslot-PUSCH, by DMRS-pattern field and subslot. -/
@[req "REQ-36211-5.3.4-016"]
def subslotStart (dmrsPattern subslot : Nat) : Option Nat :=
  (subslotTable[dmrsPattern]?).bind fun row => (row[subslot]?).bind id

/-- Table 5.3.4-2: semi-persistent subslot-PUSCH with a one-subslot period or repetitions
(DMRS-pattern `00` or `10`). -/
@[req "REQ-36211-5.3.4-017" "REQ-36211-5.3.4-018"]
def spsSubslotStart (pattern10 : Bool) (subslot : Nat) : Option Nat :=
  (if pattern10 then [1, 3, 6, 0, 3, 5] else [1, 4, 6, 1, 3, 5])[subslot]?

/-- With a longer semi-persistent period the first row of Table 5.3.4-2 is used. -/
@[req "REQ-36211-5.3.4-019"]
def longSpsSubslotStart (subslot : Nat) : Option Nat := spsSubslotStart false subslot

/-- Every start of Table 5.3.4-1 lies inside the slot. -/
theorem subslotStart_lt : ∀ p < 4, ∀ n < 6, (subslotStart p n).all (· < 7) = true := by decide

/-- UpPTS: the mapping starts at `l = 1` and ends at `symPUSCH_UpPts` (DMRS-less) or one symbol
later, in the second slot. -/
@[req "REQ-36211-5.3.4-020"]
def upPtsSpan (dmrsLess : Bool) (sym : Nat) : Nat × Nat := (1, if dmrsLess then sym else sym + 1)

/-! ## Transmission gaps of BL/CE and NTN UEs -/

/-- Time units after which a gap of `40 · 30720 T_s` is inserted: `256 · 30720 T_s`. -/
def ceGapPeriod : Nat := 256 * 30720

/-- Length of the gap. -/
def ceGapLength : Nat := 40 * 30720

/-- Whether time `t` (from the start of the transmission) falls in a periodic gap inserted after
every `period` time units of transmission. -/
def inGap (period gap t : Nat) : Bool := period ≤ t % (period + gap)

/-- CE mode B (frame structure type 1): subframes in the gap are counted for the mapping and not
used. The same applies to random access message 3 with PRACH CE level 2 or 3. -/
@[req "REQ-36211-5.3.4-033" "REQ-36211-5.3.4-035" "REQ-36211-5.3.4-036"]
def ceUplinkPunct (t : Nat) : Bool := inGap ceGapPeriod ceGapLength t

/-- NTN pre-compensation gaps, with the configured segment and gap lengths. -/
@[req "REQ-36211-5.3.4-037" "REQ-36211-5.4.3-006"]
def ntnPunct (segment gap t : Nat) : Bool := inGap segment gap t

theorem inGap_first_period (period gap t : Nat) (h : t < period) :
    inGap period gap t = false := by
  unfold inGap
  rw [Nat.mod_eq_of_lt (by omega)]
  simp; omega

/-- A BL/CE UE transmits only in BL/CE uplink subframes of the `N_abs` window. -/
@[req "REQ-36211-5.3.4-031" "REQ-36211-5.3.4-032"]
def ceTransmitAllowed (isBlCeUplinkSubframe : Bool) : Bool := isBlCeUplinkSubframe

/-! ## Sidelink mapping (clauses 9.3 to 9.6) -/

/-- Status of a sidelink data element: reference and synchronisation signals are skipped; the
last symbol is skipped in SCI format 1 with transmission format 1 and counted otherwise. -/
def sidelinkStatus (skipLast : Bool) (nSymb l : Nat) (isRsOrSync : Bool) : Status :=
  if isRsOrSync then .skipped
  else if l + 1 == 2 * nSymb then (if skipLast then .skipped else .counted)
  else .sent

/-- PSSCH: with transmission format 1 the last symbol is not considered, otherwise it is counted
and not sent. -/
@[req "REQ-36211-9.3.6-002" "REQ-36211-9.3.6-003" "REQ-36211-9.3.6-004"]
def psschMap {α : Type} (txFormat1 : Bool) (nSymb : Nat) (isRs : Nat → Nat → Bool)
    (ks : List Nat) (z : List α) : List ((Nat × Nat) × α) :=
  mapSymbols (fun e => sidelinkStatus txFormat1 nSymb e.2 (isRs e.1 e.2))
    (kThenL ks (List.range (2 * nSymb))) z

/-- The last symbol of a sidelink subframe never carries PSCCH, PSDCH or PSBCH data: it is
counted and not transmitted. -/
@[req "REQ-36211-9.4.6-002" "REQ-36211-9.4.6-003" "REQ-36211-9.5.6-002"
  "REQ-36211-9.5.6-003"]
def psccchPsdchMap {α : Type} (nSymb : Nat) (isRs : Nat → Nat → Bool) (ks : List Nat)
    (z : List α) : List ((Nat × Nat) × α) :=
  psschMap false nSymb isRs ks z

/-- PSBCH: reference and synchronisation signals are skipped. -/
@[req "REQ-36211-9.6.6-003" "REQ-36211-9.6.6-004"]
def psbchMap {α : Type} (nSymb : Nat) (isRsOrSync : Nat → Nat → Bool) (ks : List Nat)
    (z : List α) : List ((Nat × Nat) × α) :=
  psschMap false nSymb isRsOrSync ks z

theorem sidelink_last_symbol_not_sent {α : Type} (f : Bool) (nSymb : Nat)
    (isRs : Nat → Nat → Bool) (ks : List Nat) (z : List α) :
    ∀ e ∈ psschMap f nSymb isRs ks z, e.1.2 + 1 ≠ 2 * nSymb := by
  intro e he h
  have := mapSymbols_sent _ _ _ e he
  have h' : (e.1.2 + 1 == 2 * nSymb) = true := by simp [h]
  simp only [sidelinkStatus, h', ite_true] at this
  split at this
  · cases this
  · split at this <;> cases this

/-- The PSBCH uses the resource blocks of the sidelink synchronisation signal. -/
@[req "REQ-36211-9.6.6-002"]
def psbchResourceBlocks (slssBlocks : List Nat) : List Nat := slssBlocks

/-- Sidelink mapping multiplies by the amplitude factor before mapping. -/
@[req "REQ-36211-9.3.6-001" "REQ-36211-9.4.6-001" "REQ-36211-9.5.6-001"
  "REQ-36211-9.6.6-001"]
def scaled {α : Type} [Mul α] (beta : α) (z : List α) : List α := z.map (beta * ·)

/-- With a single hop only inter-subframe hopping is used on the sidelink. -/
@[req "REQ-36211-9.3.6-005"]
def sidelinkHoppingIntraSubframe : Bool := false

end FiveGLean.TS36211.Pusch
