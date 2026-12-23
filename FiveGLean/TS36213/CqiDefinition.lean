/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36213.CsiGeneral
import FiveGLean.TS38214.CsiTables

/-!
# TS 36.213 clause 7.2.3: channel quality indicator (CQI) definition

The CQI tables, the choice of a CQI index, the reference signals and resources the channel and
interference are measured on, the averaging restrictions, what makes a downlink subframe
valid, and the assumptions about the CSI reference resource.

Tables 7.2.3-1, 7.2.3-2 and 7.2.3-4 have the same rows as the NR tables of TS 38.214, which are
reused here. How a UE decides that a transport block "could be received" is implementation
dependent, so it is a predicate argument.
-/

namespace FiveGLean.TS36213.Csi

open FiveGLean.TS38214 (CqiEntry cqiRows1 cqiRows2 cqiRows4 cqiSelect)

/-! ### CQI tables -/

/-- Table 7.2.3-3: up to 16QAM, indices 1 to 10 (11 to 15 are reserved). -/
def cqiRows36t3 : List CqiEntry :=
  [⟨2, 40, 781⟩, ⟨2, 78, 1523⟩, ⟨2, 120, 2344⟩, ⟨2, 193, 3770⟩, ⟨2, 308, 6016⟩,
    ⟨2, 449, 8770⟩, ⟨2, 602, 11758⟩, ⟨4, 378, 14766⟩, ⟨4, 490, 19141⟩, ⟨4, 616, 24063⟩]

/-- Table 7.2.3-5: up to 64QAM with low code rates, indices 1 to 15. -/
def cqiRows36t5 : List CqiEntry :=
  cqiRows36t3 ++ [⟨6, 466, 27305⟩, ⟨6, 567, 33223⟩, ⟨6, 666, 39023⟩, ⟨6, 772, 45234⟩,
    ⟨6, 873, 51152⟩]

/-- Table 7.2.3-6: modulation order, code rate times 1024 and repetitions, indices 1 to 15. -/
def cqiRows36t6 : List (Nat × Nat × Nat) :=
  [(2, 56, 32), (2, 207, 16), (2, 266, 4), (2, 195, 2), (2, 142, 1), (2, 266, 1),
    (2, 453, 1), (2, 637, 1), (4, 423, 1), (4, 557, 1), (4, 696, 1), (4, 845, 1),
    (6, 651, 1), (6, 780, 1), (6, 888, 1)]

/-- The rows of a CQI table with a printed efficiency; Table 7.2.3-6 has none. -/
def cqiRowsOf : CqiTable → List CqiEntry
  | .t1 => cqiRows1
  | .t2 => cqiRows2
  | .t3 => cqiRows36t3
  | .t4 => cqiRows4
  | .t5 => cqiRows36t5
  | .t6 => []

/-- Every printed efficiency is the modulation order times the code rate, rounded to four
decimals. -/
theorem cqiRows_efficiency (t : CqiTable) :
    ∀ e ∈ cqiRowsOf t, e.eff10000 = (e.qm * e.rate1024 * 20000 + 1024) / 2048 := by
  cases t <;> decide +kernel

/-- Efficiencies increase strictly with the CQI index. -/
theorem cqiRows_increasing (t : CqiTable) :
    (cqiRowsOf t).Pairwise (fun a b => a.eff10000 < b.eff10000) := by
  cases t <;> decide +kernel

/-- The number of CQI indices of each table. -/
theorem cqiRows_length : (cqiRowsOf .t1).length = 15 ∧ (cqiRowsOf .t2).length = 15 ∧
    (cqiRowsOf .t3).length = 10 ∧ (cqiRowsOf .t4).length = 15 ∧
    (cqiRowsOf .t5).length = 15 ∧ cqiRows36t6.length = 15 := by decide +kernel

/-- In Table 7.2.3-6 the data per resource element over the repetitions, `Qm · R / rep`,
increases strictly with the index. -/
theorem cqiRows36t6_increasing :
    cqiRows36t6.Pairwise (fun a b => a.1 * a.2.1 * b.2.2 < b.1 * b.2.1 * a.2.2) := by
  decide +kernel

/-! ### CQI index -/

/-- The reported CQI index: the highest index that could be received with a transport block
error probability of at most 0.1, and 0 if index 1 does not qualify. -/
@[req "REQ-36213-7.2.3-001" "REQ-36213-7.2.3-002"]
def lteCqiIndex (ok : Nat → Bool) : Nat := if ok 1 then cqiSelect ok else 0

/-- The index is at most 15. -/
theorem lteCqiIndex_le (ok : Nat → Bool) : lteCqiIndex ok ≤ 15 := by
  unfold lteCqiIndex cqiSelect
  split
  · exact FiveGLean.TS38214.cqiSelectAux_le ok 15
  · omega

/-- When a transport block that can be received at one index can also be received at every
lower index, the LTE condition on index 1 changes nothing: the NR and LTE choices agree. -/
theorem lteCqiIndex_monotone (ok : Nat → Bool)
    (mono : ∀ i, 1 ≤ i → ok (i + 1) = true → ok i = true) : lteCqiIndex ok = cqiSelect ok := by
  unfold lteCqiIndex
  split
  · rfl
  · rename_i h1
    have key : ∀ n, ok (n + 1) = false := by
      intro n
      induction n with
      | zero => simpa using h1
      | succ n ih =>
        cases hk : ok (n + 2)
        · rfl
        · exact absurd (mono (n + 1) (by omega) hk) (by simp [ih])
    simp [cqiSelect, FiveGLean.TS38214.cqiSelectAux, key]

/-- The index of a BL/CE UE is chosen the same way, from Table 7.2.3-3, 7.2.3-5 or 7.2.3-6. -/
@[req "REQ-36213-7.2.3-003" "REQ-36213-7.2.3-004"]
def lteCqiIndexBlCe (ok : Nat → Bool) : Nat := lteCqiIndex ok

/-! ### Channel measurement -/

/-- The reference signals a quantity is measured on. -/
inductive MeasSignal where
  | crs
  | csiRs
deriving DecidableEq, Repr

/-- The resource measured. -/
inductive MeasResource where
  /-- The resource configured for the CSI process. -/
  | configured
  /-- The configured resource indicated by the CRI. -/
  | criConfigured
  /-- The activated resource indicated by the CRI. -/
  | criActivated
deriving DecidableEq, Repr

/-- `eMIMO-Type` as it matters for measurements. -/
inductive EMimo where
  | none
  | classA
  /-- CLASS B with `resources` configured (or, with `multiShot`, activated) resources. -/
  | classB (resources : Nat) (multiShot : Bool)
deriving DecidableEq, Repr

/-- The measurement: signal, resource, and whether only the latest occurrence no later than
the reference resource counts. -/
structure Measurement where
  signal : MeasSignal
  resource : MeasResource
  mostRecentOnly : Bool
deriving DecidableEq, Repr

/-- The signal a CQI channel measurement uses: a non-BL/CE UE uses CSI-RS in mode 10 and in
mode 9 with `pmi-RI-Report`, else CRS; a BL/CE UE uses CSI-RS only with `ce-CSI-RS-Feedback`,
mode 9 and 8 ports. -/
def channelSignal (blce : Bool) (mode : Nat) (pmiRiReport ceCsiRs : Bool) (ports : Nat) :
    MeasSignal :=
  if blce then (if ceCsiRs && mode == 9 && ports == 8 then .csiRs else .crs)
  else if mode == 10 || (mode == 9 && pmiRiReport) then .csiRs else .crs

/-- Mode 9 with `pmi-RI-Report` and no `eMIMO-Type` measures on the non-zero power CSI-RS;
otherwise modes 1 to 9 without it use CRS. -/
@[req "REQ-36213-7.2.3-005" "REQ-36213-7.2.3-006"]
theorem channelSignal_nonBlce (mode : Nat) (hm : 1 ≤ mode ∧ mode ≤ 8) (b c : Bool) (p : Nat) :
    channelSignal false 9 true c p = .csiRs ∧ channelSignal false 9 false c p = .crs ∧
      channelSignal false mode b c p = .crs := by
  obtain ⟨h1, h2⟩ := hm
  have : mode ≠ 10 ∧ mode ≠ 9 := by omega
  simp [channelSignal, this.1, this.2]

/-- A BL/CE UE uses CSI-RS exactly with the feedback parameter, mode 9 and 8 ports. -/
@[req "REQ-36213-7.2.3-007"]
theorem channelSignal_blce (mode p : Nat) (b c : Bool) :
    channelSignal true mode b c p = .csiRs ↔ c = true ∧ mode = 9 ∧ p = 8 := by
  cases c <;> simp [channelSignal]

/-- The channel measurement of a CSI process from non-zero power CSI-RS: with several
resources under CLASS B, the one the CRI indicates; with `channelMeasRestriction`, only its
most recent occurrence. -/
def channelMeasurement (e : EMimo) (restricted : Bool) : Measurement :=
  let r := match e with
    | .classB k multiShot =>
      if 1 < k then (if multiShot then .criActivated else .criConfigured) else .configured
    | _ => .configured
  let recent := match e with
    | .classB _ _ => restricted
    | _ => false
  { signal := .csiRs, resource := r, mostRecentOnly := recent }

/-- Without `eMIMO-Type`, and with CLASS A or one CLASS B resource, the configured resource is
averaged over time. -/
@[req "REQ-36213-7.2.3-008" "REQ-36213-7.2.3-009"]
theorem channelMeasurement_configured (r m : Bool) :
    channelMeasurement .none r = ⟨.csiRs, .configured, false⟩ ∧
      channelMeasurement .classA r = ⟨.csiRs, .configured, false⟩ ∧
      channelMeasurement (.classB 1 m) false = ⟨.csiRs, .configured, false⟩ :=
  ⟨rfl, rfl, rfl⟩

/-- With more than one configured or activated resource, the CRI chooses. -/
@[req "REQ-36213-7.2.3-010" "REQ-36213-7.2.3-011"]
theorem channelMeasurement_cri (k : Nat) (hk : 1 < k) :
    channelMeasurement (.classB k false) false = ⟨.csiRs, .criConfigured, false⟩ ∧
      channelMeasurement (.classB k true) false = ⟨.csiRs, .criActivated, false⟩ := by
  simp [channelMeasurement, hk]

/-- With `channelMeasRestriction` only the latest occurrence is used. -/
@[req "REQ-36213-7.2.3-012" "REQ-36213-7.2.3-013" "REQ-36213-7.2.3-014"]
theorem channelMeasurement_restricted (k : Nat) (hk : 1 < k) (m : Bool) :
    channelMeasurement (.classB 1 m) true = ⟨.csiRs, .configured, true⟩ ∧
      channelMeasurement (.classB k false) true = ⟨.csiRs, .criConfigured, true⟩ ∧
      channelMeasurement (.classB k true) true = ⟨.csiRs, .criActivated, true⟩ := by
  simp [channelMeasurement, hk]

/-! ### Interference measurement -/

/-- The CSI-IM resource used for interference: the one associated with the CSI process, or
with the CSI-RS resource the CRI indicates; with `interferenceMeasRestriction` only its latest
occurrence. -/
def interferenceMeasurement (e : EMimo) (restricted : Bool) : MeasResource × Bool :=
  let r := match e with
    | .classB k multiShot =>
      if 1 < k then (if multiShot then .criActivated else .criConfigured) else .configured
    | _ => .configured
  (r, restricted && decide (e ≠ .none))

/-- Without `eMIMO-Type` the CSI-IM resource of the CSI process is used. -/
@[req "REQ-36213-7.2.3-015"]
theorem interference_plain (r : Bool) :
    interferenceMeasurement .none r = (.configured, false) := by cases r <;> rfl

/-- With `eMIMO-Type` and the restriction, only the latest occurrence. -/
@[req "REQ-36213-7.2.3-016"]
theorem interference_restricted (e : EMimo) (h : e ≠ .none) :
    (interferenceMeasurement e true).2 = true := by simp [interferenceMeasurement, h]

/-- With several resources the CSI-IM of the CRI's resource is used, latest only under the
restriction. -/
@[req "REQ-36213-7.2.3-017" "REQ-36213-7.2.3-018" "REQ-36213-7.2.3-019"]
theorem interference_cri (k : Nat) (hk : 1 < k) (r : Bool) :
    interferenceMeasurement (.classB k false) r = (.criConfigured, r) ∧
      interferenceMeasurement (.classB k true) r = (.criActivated, r) := by
  cases r <;> simp [interferenceMeasurement, hk]

/-! ### Averaging over subframes -/

/-- Which OFDM symbols of which subframes are occupied, on a serving cell where transmissions
are not continuous. -/
abbrev Occupancy := Nat → Nat → Bool

/-- All symbols in `from_` to `to_ - 1` of subframe `n` are occupied. -/
def occupiedSymbols (occ : Occupancy) (n from_ to_ : Nat) : Bool :=
  (List.range' from_ (to_ - from_)).all (occ n)

/-- CSI-RS in `n1` may be averaged with CSI-RS in a later `n2` only if every symbol of the
subframes `n1` to `n2` is occupied (normal cyclic prefix, 14 symbols). -/
@[req "REQ-36213-7.2.3-020"]
def mayAverageCsiRs (occ : Occupancy) (n1 n2 : Nat) : Bool :=
  (List.range' n1 (n2 + 1 - n1)).all fun n => occupiedSymbols occ n 0 14

/-- CRS needs the second slot of `n1`, all of `n1 + 1` to `n2 - 1` and the first three symbols
of `n2`. -/
@[req "REQ-36213-7.2.3-021"]
def mayAverageCrs (occ : Occupancy) (n1 n2 : Nat) : Bool :=
  occupiedSymbols occ n1 7 14 &&
    ((List.range' (n1 + 1) (n2 - (n1 + 1))).all fun n => occupiedSymbols occ n 0 14) &&
    occupiedSymbols occ n2 0 3

/-- Whatever allows averaging CSI-RS allows averaging CRS. -/
theorem mayAverageCrs_of_csiRs (occ : Occupancy) (n1 n2 : Nat) (h : n1 < n2)
    (hc : mayAverageCsiRs occ n1 n2 = true) : mayAverageCrs occ n1 n2 = true := by
  simp only [mayAverageCsiRs, mayAverageCrs, occupiedSymbols, List.all_eq_true,
    List.mem_range'_1, Bool.and_eq_true] at hc ⊢
  refine ⟨⟨fun s hs => hc n1 ?_ s ?_, fun n hn s hs => hc n ?_ s hs⟩,
    fun s hs => hc n2 ?_ s ?_⟩ <;> omega

/-- Interference measurements use only subframes with occupied symbols. -/
@[req "REQ-36213-7.2.3-022"]
def interferenceSubframes (occ : Occupancy) (candidates : List Nat) : List Nat :=
  candidates.filter fun n => (List.range 14).any (occ n)

/-! ### Valid downlink subframes -/

/-- What decides whether a downlink subframe, slot or subslot is valid. -/
structure DlTime where
  configuredDl : Bool
  mbsfn : Bool := false
  /-- Length of the DwPTS in OFDM symbols of a special subframe, if it is one. -/
  dwpts : Option Nat := none
  /-- Second slot of the subframe, for slot based transmission. -/
  secondSlot : Option Bool := none
  specialConfig : Nat := 0
  crsLessDwpts : Bool := false
  inMeasurementGap : Bool := false
  /-- LAA cell: an unoccupied symbol, a condition of TS 36.211 6.10.1.1, or a missing CSI-RS
  resource of the process. -/
  laaUnoccupied : Bool := false
  laaExcluded : Bool := false
  laaCsiRsMissing : Bool := false

/-- Validity. `mode910` exempts non-BL/CE UEs in transmission modes 9 and 10 from the MBSFN
rule; `dwptsLimit` is the DwPTS length up to which a special subframe does not count. -/
def validDlTime (blce : Bool) (mode : Nat) (dwptsLimit : Nat) (t : DlTime) : Bool :=
  t.configuredDl
  && (!t.mbsfn || (!blce && (mode == 9 || mode == 10)))
  && (match t.secondSlot with
      | none => t.dwpts.all (dwptsLimit < ·)
      | some second => !(t.dwpts.isSome && (t.specialConfig ∈ [0, 5] ||
          (second && t.specialConfig ∈ [1, 2, 6, 7]))))
  && !(t.specialConfig == 10 && t.crsLessDwpts && t.dwpts.isSome)
  && !t.inMeasurementGap
  && !(t.laaUnoccupied || t.laaExcluded || (t.laaCsiRsMissing && (mode == 9 || mode == 10)))

/-- A valid time is configured downlink, outside measurement gaps, and in MBSFN subframes
only for non-BL/CE UEs in modes 9 and 10. -/
@[req "REQ-36213-7.2.3-023" "REQ-36213-7.2.3-024" "REQ-36213-7.2.3-025"
  "REQ-36213-7.2.3-031"]
theorem validDlTime_basic (b : Bool) (m l : Nat) (t : DlTime) (h : validDlTime b m l t = true) :
    t.configuredDl = true ∧ t.inMeasurementGap = false ∧
      (t.mbsfn = true → b = false ∧ (m = 9 ∨ m = 10)) := by
  simp only [validDlTime, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨hc, hm⟩, _⟩, _⟩, hg⟩, _⟩ := h
  refine ⟨hc, hg, fun hb => ?_⟩
  simpa [hb] using hm

/-- With subframe based transmissions, a special subframe with a short DwPTS is not valid. -/
@[req "REQ-36213-7.2.3-026"]
theorem validDlTime_shortDwpts (b : Bool) (m l n : Nat) (t : DlTime) (hs : t.secondSlot = none)
    (hd : t.dwpts = some n) (hn : n ≤ l) : validDlTime b m l t = false := by
  have : ¬ l < n := by omega
  simp [validDlTime, hs, hd, this]

/-- With slot based transmission, slots of a DwPTS are excluded in special subframe
configurations 0 and 5, and second slots in 1, 2, 6 and 7. -/
@[req "REQ-36213-7.2.3-027" "REQ-36213-7.2.3-028" "REQ-36213-7.2.3-029"]
theorem validDlTime_slots (b second : Bool) (m l n c : Nat) (t : DlTime)
    (hs : t.secondSlot = some second) (hd : t.dwpts = some n) (hc : t.specialConfig = c)
    (h : c = 0 ∨ c = 5 ∨ (second = true ∧ (c = 1 ∨ c = 2 ∨ c = 6 ∨ c = 7))) :
    validDlTime b m l t = false := by
  rcases h with h | h | ⟨h2, h | h | h | h⟩ <;> subst c <;> simp [validDlTime, *]

/-- Special subframe configuration 10 without CRS in DwPTS is not valid. -/
@[req "REQ-36213-7.2.3-030"]
theorem validDlTime_crsLess (b : Bool) (m l n : Nat) (t : DlTime) (hd : t.dwpts = some n)
    (hc : t.specialConfig = 10) (hl : t.crsLessDwpts = true) : validDlTime b m l t = false := by
  simp [validDlTime, hd, hc, hl]

/-- On an LAA cell the three occupancy and resource conditions exclude a subframe. -/
@[req "REQ-36213-7.2.3-032" "REQ-36213-7.2.3-033" "REQ-36213-7.2.3-034"]
theorem validDlTime_laa (b : Bool) (l : Nat) (t : DlTime)
    (h : t.laaUnoccupied = true ∨ t.laaExcluded = true ∨ t.laaCsiRsMissing = true) :
    validDlTime b 10 l t = false := by
  rcases h with h | h | h <;> simp [validDlTime, h]

/-! ### The CSI reference resource -/

/-- The assumptions about the CSI reference resource for CQI, PMI and RI. -/
structure ReferenceAssumptions where
  controlSymbols : Nat := 3
  /-- No resource elements for PSS, SSS, PBCH or EPDCCH. -/
  noSyncPbchEpdcch : Bool := true
  redundancyVersion : Nat := 0
  /-- Cyclic prefix length of non-MBSFN subframes. -/
  nonMbsfnCyclicPrefix : Bool := true
  /-- CRS resource elements as in non-MBSFN subframes. -/
  nonMbsfnCrs : Bool := true

/-- The assumptions when the report was not triggered by DCI format 7-0A or 7-0B. -/
@[req "REQ-36213-7.2.3-035" "REQ-36213-7.2.3-036" "REQ-36213-7.2.3-037"
  "REQ-36213-7.2.3-039"]
def referenceAssumptions : ReferenceAssumptions := {}

/-- Cyclic prefix and CRS as in non-MBSFN subframes. -/
@[req "REQ-36213-7.2.3-038" "REQ-36213-7.2.3-040"]
theorem referenceAssumptions_nonMbsfn : referenceAssumptions.nonMbsfnCyclicPrefix = true ∧
    referenceAssumptions.nonMbsfnCrs = true := ⟨rfl, rfl⟩

/-- PDSCH transmission schemes of the reference resource (Table 7.2.3-0). -/
inductive RefScheme where
  | port0
  | port7
  | transmitDiversity
  | largeDelayCdd
  | closedLoop
  | closedLoopRank1
  | multiUser
  | uniformLayers
deriving DecidableEq, Repr

/-- Configuration that Table 7.2.3-0 depends on. -/
structure RefConfig where
  mode : Nat
  pbchPorts : Nat := 1
  csiRsPorts : Nat := 1
  rank : Nat := 1
  pmiRi : Bool := false
  /-- Configured without PMI reporting (but with RI). -/
  noPmi : Bool := false
  blce : Bool := false
  ceMode11 : Bool := false
  dormant : Bool := false

/-- Single antenna port 0 with one PBCH port, else transmit diversity. -/
def fallbackScheme (c : RefConfig) : RefScheme :=
  if c.pbchPorts = 1 then .port0 else .transmitDiversity

/-- Table 7.2.3-0: the PDSCH transmission scheme assumed for the reference resource. -/
@[req "REQ-36213-7.2.3-041"]
def referenceScheme (c : RefConfig) : RefScheme :=
  match c.mode with
  | 1 => .port0
  | 2 => .transmitDiversity
  | 3 => if c.rank = 1 then .transmitDiversity else .largeDelayCdd
  | 4 => .closedLoop
  | 5 => .multiUser
  | 6 => .closedLoopRank1
  | 7 => fallbackScheme c
  | 8 => if c.pmiRi then .closedLoop else fallbackScheme c
  | _ =>
    if c.dormant then fallbackScheme c
    else if c.mode = 9 ∧ c.blce then
      (if c.ceMode11 then (if c.pbchPorts = 1 then .port0 else .closedLoopRank1)
       else fallbackScheme c)
    else if c.pmiRi || c.noPmi then (if c.csiRsPorts = 1 then .port7 else .uniformLayers)
    else if c.mode = 9 then fallbackScheme c
    else (if c.csiRsPorts = 1 then .port7 else .transmitDiversity)

/-- Dormant cells in modes 9 and 10 fall back to port 0 or transmit diversity. -/
theorem referenceScheme_dormant (c : RefConfig) (h : c.mode = 9 ∨ c.mode = 10)
    (d : c.dormant = true) : referenceScheme c = fallbackScheme c := by
  rcases h with h | h <;> simp [referenceScheme, h, d]

/-- `ρ_A` of the reference resource when CRS measures the channel, in dB: `P_A + Δ_offset`,
plus `10 log10 2` when `threeDb`. -/
structure RhoA where
  paPlusOffset : Int
  threeDb : Bool
deriving DecidableEq, Repr

/-- The 3 dB term applies in mode 2 with 4 CRS ports, and in mode 3 with 4 CRS ports and
rank 1. -/
@[req "REQ-36213-7.2.3-042"]
def referenceRhoA (pa offset : Int) (mode crsPorts rank : Nat) : RhoA :=
  { paPlusOffset := pa + offset
    threeDb := crsPorts == 4 && (mode == 2 || (mode == 3 && rank == 1)) }

/-- The share of resource elements assumed for a report triggered by DCI format 7-0A or 7-0B,
relative to the other triggers: a half for slot based and a sixth for subslot based uplink. -/
def referenceReShare (subslot : Bool) : Nat := if subslot then 6 else 2

/-- The number of resource elements of the reference resource. -/
@[req "REQ-36213-7.2.3-043" "REQ-36213-7.2.3-044" "REQ-36213-7.2.3-045"]
def referenceRe (shortTrigger : Option Bool) (res : Nat) : Nat :=
  match shortTrigger with
  | none => res
  | some subslot => res / referenceReShare subslot

/-- A short TTI trigger never assumes more resource elements. -/
theorem referenceRe_le (s : Option Bool) (res : Nat) : referenceRe s res ≤ res := by
  cases s with
  | none => simp [referenceRe]
  | some b => exact Nat.div_le_self _ _

end FiveGLean.TS36213.Csi
