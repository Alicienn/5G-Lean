/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38214.CsiTables

/-!
# TS 38.214 clauses 5.2.2.1, 5.2.2.5, 5.2.2.6 and 5.2.2.7: CSI measurements

* The measurement occasions used with and without time restriction.
* The transport block behind a CQI index: the closest code rate, ties by smallest size.
* When the first report after a (re)configuration may be sent.
* SRS-RSRP and CLI-RSSI measurement resources.
-/

namespace FiveGLean.TS38214.CsiMeasurement

/-! ### Time restriction -/

/-- The measurement occasions (first symbols) used for a report with CSI reference resource at
`ref`: every occasion no later than it without time restriction, only the most recent one with
`timeRestrictionFor… = 'Configured'`. -/
@[req "REQ-38214-5.2.2.1-008" "REQ-38214-5.2.2.1-010"]
def usedOccasions (restricted : Bool) (occasions : List Int) (ref : Int) : List Int :=
  let past := occasions.filter (fun t => decide (t ≤ ref))
  if restricted then past.max?.toList else past

/-- The occasion used with `timeRestrictionFor… = 'Configured'`: the most recent one no later than
the CSI reference resource, among those in the cell DTX active period when cell DTX is activated
(`cellDtxActive` is then the test for that period). -/
@[req "REQ-38214-5.2.2.1-009" "REQ-38214-5.2.2.1-011"]
def latestOccasion (cellDtxActive : Option (Int → Bool)) (occasions : List Int) (ref : Int) :
    List Int :=
  usedOccasions true (match cellDtxActive with
    | some active => occasions.filter active
    | none => occasions) ref

theorem usedOccasions_le (r : Bool) (o : List Int) (ref t : Int)
    (h : t ∈ usedOccasions r o ref) : t ≤ ref := by
  unfold usedOccasions at h
  split at h
  · simp only [Option.mem_toList] at h
    have := List.max?_mem h
    simpa using (List.mem_filter.mp this).2
  · simpa using (List.mem_filter.mp h).2

/-- With time restriction at most one occasion is used. -/
theorem length_usedOccasions_restricted (o : List Int) (ref : Int) :
    (usedOccasions true o ref).length ≤ 1 := by
  unfold usedOccasions
  simp only [ite_true]
  cases (o.filter (fun t => decide (t ≤ ref))).max? <;> simp

/-! ### CQI index and transport block -/

/-- A transport block size with its effective code rate (in units of 1/1024). -/
structure Combination where
  tbs : Nat
  rate : Nat
  deriving DecidableEq, Repr

def rateDistance (target : Nat) (c : Combination) : Nat :=
  if c.rate ≤ target then target - c.rate else c.rate - target

/-- `a` is preferred to `b` for the target rate: closer, or equally close and smaller. -/
def preferred (target : Nat) (a b : Combination) : Bool :=
  decide (rateDistance target a < rateDistance target b ∨
    (rateDistance target a = rateDistance target b ∧ a.tbs ≤ b.tbs))

/-- The combination relevant for a CQI index: among those with the indicated modulation that the
PDSCH could signal, the code rate closest to the CQI's, the smallest transport block on ties. -/
@[req "REQ-38214-5.2.2.1-023" "REQ-38214-5.2.2.1-026" "REQ-38214-5.2.2.1-027"]
def cqiCombination (target : Nat) (signalable : List Combination) : Option Combination :=
  signalable.foldl (fun best c =>
    match best with
    | some b => if preferred target b c then some b else some c
    | none => some c) none

/-- The transport block for a CQI entry: only combinations with the modulation order indicated by
the CQI index count, among which the closest code rate is taken. Each signalable combination comes
with its modulation order. -/
@[req "REQ-38214-5.2.2.1-025"]
def cqiTransportBlock (entry : CqiEntry) (signalable : List (Nat × Combination)) :
    Option Combination :=
  cqiCombination entry.rate1024 ((signalable.filter (·.1 == entry.qm)).map (·.2))

theorem preferred_refl (t : Nat) (a : Combination) : preferred t a a = true := by
  simp [preferred]

theorem preferred_trans (t : Nat) (a b c : Combination) (h1 : preferred t a b = true)
    (h2 : preferred t b c = true) : preferred t a c = true := by
  simp only [preferred, decide_eq_true_eq] at h1 h2 ⊢
  omega

theorem preferred_total (t : Nat) (a b : Combination) (h : preferred t a b = false) :
    preferred t b a = true := by
  simp only [preferred, decide_eq_false_iff_not, decide_eq_true_eq] at h ⊢
  omega

private theorem fold_best (t : Nat) (l : List Combination) (b : Combination) :
    ∃ r, l.foldl (fun best c =>
        match best with
        | some b => if preferred t b c then some b else some c
        | none => some c) (some b) = some r ∧ preferred t r b = true ∧
      (∀ c ∈ l, preferred t r c = true) ∧ r ∈ b :: l := by
  induction l generalizing b with
  | nil => exact ⟨b, rfl, preferred_refl t b, by simp, by simp⟩
  | cons x xs ih =>
    simp only [List.foldl_cons]
    by_cases h : preferred t b x = true
    · rw [ite_eq_left h]
      obtain ⟨r, e, hb, hall, hm⟩ := ih b
      refine ⟨r, e, hb, ?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact preferred_trans t r b c hb h
        · exact hall c hc
      · rcases List.mem_cons.mp hm with rfl | hm
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)
    · rw [ite_eq_right h]
      obtain ⟨r, e, hx, hall, hm⟩ := ih x
      have hxb : preferred t x b = true := preferred_total t b x (by simpa using h)
      refine ⟨r, e, preferred_trans t r x b hx hxb, ?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact hx
        · exact hall c hc
      · rcases List.mem_cons.mp hm with rfl | hm
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)

/-- The chosen combination is one of the signalable ones and no other is preferred to it. -/
@[req "REQ-38214-5.2.2.1-024" "REQ-38214-5.2.2.1-027"]
theorem cqiCombination_spec (t : Nat) (l : List Combination) (r : Combination)
    (h : cqiCombination t l = some r) : r ∈ l ∧ ∀ c ∈ l, preferred t r c = true := by
  cases l with
  | nil => simp [cqiCombination] at h
  | cons x xs =>
    obtain ⟨r', e, hx, hall, hm⟩ := fold_best t xs x
    unfold cqiCombination at h
    simp only [List.foldl_cons] at h
    rw [e] at h
    cases h
    refine ⟨hm, fun c hc => ?_⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hx
    · exact hall c hc

/-! ### First report after a (re)configuration (clause 5.2.2.5) -/

/-- The report kinds with their number of required CSI-RS (or SSB) occasions per resource. -/
inductive FirstReportKind where
  /-- Sub-configurations, resource pairs, CJT, `valueOfM`, Release 19 codebooks, calibration and
  TDCP reports: one occasion of each resource. -/
  | oneOccasion
  /-- Release 18 and 19 Doppler codebooks: one aperiodic or `K_p` periodic or semi-persistent
  consecutive occasions, `K_p ∈ {1, 2, 4}`. -/
  | doppler (aperiodic : Bool) (kp : Nat)
  /-- Beam prediction with `nrofTimeInstance`: `K_BM` latest consecutive occasions. -/
  | prediction (kbm : Nat)
  /-- `rs-PAI-r19`: `nroftransmissionOccasion` latest occasions. -/
  | rsPai (n : Nat)
  deriving DecidableEq, Repr

/-- Number of occasions of every resource needed before the first report. -/
@[req "REQ-38214-5.2.2.5-020" "REQ-38214-5.2.2.5-021" "REQ-38214-5.2.2.5-024"
  "REQ-38214-5.2.2.5-025"]
def requiredOccasions : FirstReportKind → Nat
  | .oneOccasion => 1
  | .doppler aperiodic kp => if aperiodic then 1 else kp
  | .prediction kbm => kbm
  | .rsPai n => n

/-- The UE reports only after every resource had enough occasions no later than the CSI reference
resource; with DRX (or a cell DTX cell for reports with RI) only occasions in the active time
count. `occasions` lists for each resource its occasions that count. -/
@[req "REQ-38214-5.2.2.5-017" "REQ-38214-5.2.2.5-018" "REQ-38214-5.2.2.5-019"
  "REQ-38214-5.2.2.5-022"]
def firstReportAllowed (k : FirstReportKind) (ref : Int) (occasions : List (List Int)) : Bool :=
  occasions.all fun r =>
    decide (requiredOccasions k ≤ (r.filter (fun t => decide (t ≤ ref))).length)

@[req "REQ-38214-5.2.2.5-023" "REQ-38214-5.2.2.5-026" "REQ-38214-5.2.2.5-028"
  "REQ-38214-5.2.2.5-029"]
theorem firstReportAllowed_each (k : FirstReportKind) (ref : Int) (o : List (List Int))
    (h : firstReportAllowed k ref o = true) (r : List Int) (hr : r ∈ o) :
    requiredOccasions k ≤ (r.filter (fun t => decide (t ≤ ref))).length := by
  unfold firstReportAllowed at h
  rw [List.all_eq_true] at h
  exact of_decide_eq_true (h r hr)

/-- With DRX or cell DTX only occasions in active time count. -/
@[req "REQ-38214-5.2.2.5-030" "REQ-38214-5.2.2.5-031" "REQ-38214-5.2.2.5-033"
  "REQ-38214-5.2.2.5-038"]
def countedOccasions (activeTimeOnly : Bool) (active : Int → Bool) (occasions : List Int) :
    List Int :=
  if activeTimeOnly then occasions.filter active else occasions

/-- While `drx-onDurationTimer` is not started (DCI format 2_6 or a wake-up signal monitored),
periodic CSI or L1-RSRP is still reported when the corresponding transmit-other-periodic-CSI or
transmit-periodic-L1-RSRP parameter is configured. -/
@[req "REQ-38214-5.2.2.5-034" "REQ-38214-5.2.2.5-035" "REQ-38214-5.2.2.5-036"
  "REQ-38214-5.2.2.5-037"]
def reportsOutsideOnDuration (isL1Rsrp transmitOtherCsi transmitL1Rsrp : Bool) : Bool :=
  if isL1Rsrp then transmitL1Rsrp else transmitOtherCsi

/-- Occasions whose last symbol is received up to `Z'` symbols before the first symbol of an
aperiodic report are not measured. -/
@[req "REQ-38214-5.2.2.5-011"]
def measurableBeforeReport (zPrime occasionLast reportFirst : Nat) : Bool :=
  decide (occasionLast + zPrime < reportFirst)

/-- A channel measurement NZP CSI-RS may not overlap an interference measurement resource. -/
@[req "REQ-38214-5.2.2.5-039"]
def noChannelInterferenceOverlap (channel interference : List Nat) : Bool :=
  channel.all fun re => !interference.contains re

/-! ### SRS-RSRP and CLI-RSSI measurement resources -/

/-- The two kinds of CLI measurement resource sets. -/
inductive CliKind where
  | srsRsrp
  | cliRssi
  deriving DecidableEq, Repr

/-- `K` resources per set: at most 32 for SRS-RSRP, 64 for CLI-RSSI. -/
@[req "REQ-38214-5.2.2.6-002" "REQ-38214-5.2.2.7-002"]
def setSizeValid : CliKind → Nat → Bool
  | .srsRsrp, k => decide (1 ≤ k ∧ k ≤ 32)
  | .cliRssi, k => decide (1 ≤ k ∧ k ≤ 64)

/-- The SRS-RSRP triggering offset is at least one slot. -/
@[req "REQ-38214-5.2.2.6-006" "REQ-38214-5.2.2.6-007"]
def srsRsrpOffsetValid (offset : Nat) : Bool := decide (1 ≤ offset)

/-- The SRS resource of an SRS-RSRP measurement has one antenna port. -/
@[req "REQ-38214-5.2.2.6-013"]
def srsRsrpPorts : Nat := 1

/-- With SBFD symbols, SRS-RSRP (in an UL subband) and CLI-RSSI resources do not share a
symbol. -/
@[req "REQ-38214-5.2.2.6-008" "REQ-38214-5.2.2.7-014"]
def cliSymbolsDisjoint (srsSymbols rssiSymbols : List Nat) : Bool :=
  srsSymbols.all fun s => !rssiSymbols.contains s

/-- CLI-RSSI bandwidths are multiples of 4 PRBs. -/
@[req "REQ-38214-5.2.2.7-008" "REQ-38214-5.2.2.7-012"]
def cliBandwidthValid (nrofPrbs : Nat) : Bool := nrofPrbs % 4 == 0

/-- With SBFD symbols a CLI-RSSI allocation lies within a DL subband, within an UL subband or
across two DL subbands. -/
inductive SubbandPlacement where
  | withinDl
  | withinUl
  | acrossTwoDl
  | acrossDlUl
  deriving DecidableEq, Repr

@[req "REQ-38214-5.2.2.7-013"]
def placementAllowed : SubbandPlacement → Bool
  | .acrossDlUl => false
  | _ => true

/-- The source of the QCL assumption of a periodic SRS-RSRP or CLI-RSSI resource. -/
inductive CliQcl where
  /-- The TCI state of `qcl-InfoPeriodic…`. -/
  | configured
  /-- QCL `typeD` with one of the latest PDSCH and the latest monitored CORESET. -/
  | latestReception
  /-- The indicated DL or joint TCI state. -/
  | indicated
  /-- Not a valid configuration. -/
  | invalid
  deriving DecidableEq, Repr

@[req "REQ-38214-5.2.2.6-010" "REQ-38214-5.2.2.6-011" "REQ-38214-5.2.2.6-012"
  "REQ-38214-5.2.2.7-016"]
def periodicCliQcl (qclConfigured unifiedTci : Bool) : CliQcl :=
  match qclConfigured, unifiedTci with
  | true, true => .configured
  | true, false => .invalid
  | false, false => .latestReception
  | false, true => .indicated

/-- A configured `qcl-Info` requires the unified TCI framework. -/
@[req "REQ-38214-5.2.2.7-016" "REQ-38214-5.2.2.7-017" "REQ-38214-5.2.2.7-018"]
theorem periodicCliQcl_valid (u : Bool) : periodicCliQcl false u ≠ .invalid ∧
    (periodicCliQcl true u ≠ .invalid ↔ u = true) := by
  cases u <;> simp [periodicCliQcl]

/-- All periodic resources of a set have `qcl-Info` configured, or none. -/
@[req "REQ-38214-5.2.2.6-009" "REQ-38214-5.2.2.7-015"]
def uniformQcl (configured : List Bool) : Bool :=
  configured.all id || configured.all (!·)

/-- At most the reported number of active measurement resources per component carrier. -/
@[req "REQ-38214-5.2.2.6-014" "REQ-38214-5.2.2.7-019"]
def activeCliWithinCapability (active reported : Nat) : Bool := decide (active ≤ reported)

/-- The duration in which an SRS-RSRP or CLI-RSSI resource is active: aperiodic from the end of
the (later) PDCCH to the end of the PUSCH with the report; semi-persistent between the applied
activation and deactivation; periodic between configuration and release. -/
inductive CliActivity where
  | aperiodic (pdcchEnd : Nat) (linkedEnd : Option Nat) (puschEnd : Nat)
  | semiPersistent (activationApplied deactivationApplied : Nat)
  | periodic (configured released : Nat)

@[req "REQ-38214-5.2.2.6-016" "REQ-38214-5.2.2.6-017" "REQ-38214-5.2.2.6-018"
  "REQ-38214-5.2.2.6-019"]
def CliActivity.window : CliActivity → Nat × Nat
  | .aperiodic e l p => (max e (l.getD 0), p)
  | .semiPersistent a d => (a, d)
  | .periodic c r => (c, r)

@[req "REQ-38214-5.2.2.7-020" "REQ-38214-5.2.2.7-021" "REQ-38214-5.2.2.7-022"
  "REQ-38214-5.2.2.7-024"]
def CliActivity.active (a : CliActivity) (t : Nat) : Bool :=
  decide (a.window.1 ≤ t ∧ t ≤ a.window.2)

/-! ### Tests -/

example : cqiCombination 100 [⟨50, 90⟩, ⟨40, 110⟩, ⟨60, 100⟩] = some ⟨60, 100⟩ := by decide
example : cqiCombination 100 [⟨50, 90⟩, ⟨40, 110⟩] = some ⟨40, 110⟩ := by decide
example : usedOccasions true [1, 5, 9, 13] 10 = [9] := by decide
example : firstReportAllowed (.doppler false 2) 10 [[1, 5], [3, 20]] = false := by decide

end FiveGLean.TS38214.CsiMeasurement
