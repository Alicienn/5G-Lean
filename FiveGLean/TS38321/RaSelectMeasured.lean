/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38321.RaProcedure

/-!
# TS 38.321 clauses 5.1.2, 5.1.2a and 5.1.3: resource selection from the measurements

`RaSelFacts` takes the outcome of the RSRP threshold tests as inputs. This module computes those
inputs from the measured SS-RSRP and CSI-RSRP, the thresholds and the configured resources, so
that "above the threshold" and "associated with the selected SSB" are stated. Where the
specification leaves the choice among several reference signals to the implementation, a `draw`
picks one of them.
-/

namespace FiveGLean.TS38321

open FiveGLean.Core

/-- Measured SS-RSRP of the SSBs and CSI-RSRP of the CSI-RSs, by index. -/
structure RaMeas where
  ssb : List (Nat × Int) := []
  csiRs : List (Nat × Int) := []
  deriving Repr, Inhabited

/-- The reference signals of a list whose measured RSRP is above `thr`. -/
def rsAbove (l : List (Nat × Int)) (thr : Int) : List Nat :=
  (l.filter fun p => decide (thr < p.2)).map (·.1)

/-- One element of a list, chosen by the implementation with `draw`; none for an empty list. -/
def chooseOne {α : Type} (l : List α) (draw : Nat) : Option α := l[draw % l.length]?

theorem chooseOne_of_ne_nil {α : Type} (l : List α) (draw : Nat) (h : l ≠ []) :
    ∃ a ∈ l, chooseOne l draw = some a := by
  have hl : draw % l.length < l.length := Nat.mod_lt _ (List.length_pos_iff.mpr h)
  exact ⟨l[draw % l.length], List.getElem_mem hl, List.getElem?_eq_getElem hl⟩

/-! ## Beam failure recovery (4-step) -/

/-- What the beam failure recovery case of clause 5.1.2 depends on. -/
structure BfrRecovery where
  /-- `beamFailureRecoveryTimer` is running. -/
  timerRunning : Bool := false
  /-- `beamFailureRecoveryTimer` is configured. -/
  timerConfigured : Bool := false
  /-- Contention-free resources for the beam failure recovery request are provided by RRC. -/
  cfraProvided : Bool := false
  /-- `candidateBeamRSList`. -/
  candidates : List BeamRs := []
  /-- `rsrp-ThresholdSSB` and `rsrp-ThresholdCSI-RS`. -/
  thrSsb : Int := 0
  thrCsiRs : Int := 0
  /-- For a CSI-RS of `candidateBeamRSList`, the SSB of the list quasi-colocated with it
  (TS 38.214). -/
  qcl : List (Nat × Nat) := []
  deriving Repr, Inhabited

/-- The SSBs of `candidateBeamRSList` with SS-RSRP above `rsrp-ThresholdSSB` and its CSI-RSs
with CSI-RSRP above `rsrp-ThresholdCSI-RS`. -/
def bfrCandidates (b : BfrRecovery) (m : RaMeas) : List BeamRs :=
  b.candidates.filter fun
    | .ssb i => decide (i ∈ rsAbove m.ssb b.thrSsb)
    | .csiRs j => decide (j ∈ rsAbove m.csiRs b.thrCsiRs)

/-- The selection facts of the beam failure recovery case: the timer is running or not
configured and the resources are provided; the candidate is one above its threshold, and for a
CSI-RS the quasi-colocated SSB is that of the selected CSI-RS. -/
def bfrFacts (b : BfrRecovery) (m : RaMeas) (draw : Nat) (f : RaSelFacts) : RaSelFacts :=
  { f with
    bfrCfraAvailable := (b.timerRunning || !b.timerConfigured) && b.cfraProvided
    bfrCandidate := chooseOne (bfrCandidates b m) draw
    qclSsb :=
      match chooseOne (bfrCandidates b m) draw with
      | some (.csiRs j) => (b.qcl.lookup j).getD f.qclSsb
      | _ => f.qclSsb }

theorem select4_bfrFacts (cfg : RaConfig) (v : RaVars) (b : BfrRecovery) (m : RaMeas)
    (draw : Nat) (f : RaSelFacts) (rs : BeamRs)
    (ht : b.timerRunning = true ∨ b.timerConfigured = false) (hp : b.cfraProvided = true)
    (hc : chooseOne (bfrCandidates b m) draw = some rs) :
    select4 cfg v .spCellBfr (bfrFacts b m draw f) = select4Bfr rs (bfrFacts b m draw f) := by
  have hav : (bfrFacts b m draw f).bfrCfraAvailable = true := by
    rcases ht with h | h <;> simp [bfrFacts, h, hp]
  have hcand : (bfrFacts b m draw f).bfrCandidate = some rs := hc
  simp [select4, hav, hcand]

/-- Beam failure recovery: with the timer running or not configured, contention-free resources
provided and a candidate above its threshold, such an SSB or CSI-RS is selected (clause
5.1.2). -/
@[req "REQ-38321-5.1.2-002"]
theorem select4_bfr_selects (cfg : RaConfig) (v : RaVars) (b : BfrRecovery) (m : RaMeas)
    (draw : Nat) (f : RaSelFacts)
    (ht : b.timerRunning = true ∨ b.timerConfigured = false) (hp : b.cfraProvided = true)
    (ha : bfrCandidates b m ≠ []) :
    ∃ rs ∈ bfrCandidates b m,
      match rs with
      | .ssb i => (select4 cfg v .spCellBfr (bfrFacts b m draw f)).ssb = some i
      | .csiRs j => (select4 cfg v .spCellBfr (bfrFacts b m draw f)).csiRs = some j := by
  obtain ⟨rs, hm, hc⟩ := chooseOne_of_ne_nil _ draw ha
  refine ⟨rs, hm, ?_⟩
  cases rs with
  | ssb i =>
    show (select4 cfg v .spCellBfr (bfrFacts b m draw f)).ssb = some i
    rw [select4_bfrFacts cfg v b m draw f _ ht hp hc]; rfl
  | csiRs j =>
    show (select4 cfg v .spCellBfr (bfrFacts b m draw f)).csiRs = some j
    rw [select4_bfrFacts cfg v b m draw f _ ht hp hc]
    simp only [select4Bfr]
    split <;> rfl

/-- Beam failure recovery with a selected CSI-RS that has no `ra-PreambleIndex`: the preamble is
the one of the SSB of `candidateBeamRSList` quasi-colocated with it (clause 5.1.2). -/
@[req "REQ-38321-5.1.2-003"]
theorem select4_bfr_qcl (cfg : RaConfig) (v : RaVars) (b : BfrRecovery) (m : RaMeas)
    (draw : Nat) (f : RaSelFacts) (j s : Nat)
    (ht : b.timerRunning = true ∨ b.timerConfigured = false) (hp : b.cfraProvided = true)
    (hc : chooseOne (bfrCandidates b m) draw = some (.csiRs j))
    (hn : f.bfrPreambles.lookup (.csiRs j) = none) (hq : b.qcl.lookup j = some s) :
    (select4 cfg v .spCellBfr (bfrFacts b m draw f)).preamble =
      preambleOf f.bfrPreambles (.ssb s) := by
  rw [select4_bfrFacts cfg v b m draw f _ ht hp hc]
  simp [select4Bfr, bfrFacts, hc, hn, hq]

/-- Otherwise beam failure recovery takes the `ra-PreambleIndex` of the selected SSB or CSI-RS
(clause 5.1.2). -/
@[req "REQ-38321-5.1.2-004"]
theorem select4_bfr_preamble (cfg : RaConfig) (v : RaVars) (b : BfrRecovery) (m : RaMeas)
    (draw : Nat) (f : RaSelFacts) (rs : BeamRs) (p : Nat)
    (ht : b.timerRunning = true ∨ b.timerConfigured = false) (hp : b.cfraProvided = true)
    (hc : chooseOne (bfrCandidates b m) draw = some rs)
    (hl : f.bfrPreambles.lookup rs = some p) :
    (select4 cfg v .spCellBfr (bfrFacts b m draw f)).preamble = p := by
  rw [select4_bfrFacts cfg v b m draw f _ ht hp hc]
  cases rs <;> simp [select4Bfr, bfrFacts, preambleOf, hl]

/-! ## LTM Cell Switch Command and dedicated resources (4-step) -/

/-- The facts on contention-free resources: those of an (Enhanced) LTM Cell Switch Command MAC
CE `ce = (preamble, SSB)` count when the SS-RSRP of the signalled SSB is above
`rsrp-ThresholdSSB`; the dedicated ones are excluded when such a CE provided resources or the
procedure recovers with an LTM candidate configuration; a dedicated SSB or CSI-RS is one of the
associated ones above its threshold. -/
def cfraFacts (ce : Option (Nat × Nat)) (ltmRecovery : Bool) (ssbs csiRss : List Nat)
    (m : RaMeas) (thrSsb thrCsiRs : Int) (draw : Nat) (f : RaSelFacts) : RaSelFacts :=
  { f with
    ltmCfra := ce.filter fun r => decide (r.2 ∈ rsAbove m.ssb thrSsb)
    ltmExcludesDedicated := ce.isSome || ltmRecovery
    dedicatedSsb := chooseOne (ssbs.filter fun s => decide (s ∈ rsAbove m.ssb thrSsb)) draw
    dedicatedCsi := chooseOne (csiRss.filter fun c => decide (c ∈ rsAbove m.csiRs thrCsiRs)) draw }

/-- Contention-free resources of an (Enhanced) LTM Cell Switch Command MAC CE whose SSB has an
SS-RSRP above `rsrp-ThresholdSSB` give the preamble and the SSB (clause 5.1.2). -/
@[req "REQ-38321-5.1.2-007" "REQ-38321-5.1.2-008"]
theorem select4_ltmCe_measured (cfg : RaConfig) (v : RaVars) (trig : RaTrigger)
    (ltmRecovery : Bool) (ssbs csiRss : List Nat) (m : RaMeas) (thrSsb thrCsiRs : Int)
    (draw : Nat) (f : RaSelFacts)
    (hb : trig = .spCellBfr → f.bfrCandidate = none ∨ f.bfrCfraAvailable = false)
    (hp : ∀ i, trig = .pdcchOrder i ∨ (∃ b, trig = .ltmCandidatePdcchOrder b i) → i = 0)
    (p s : Nat) (hs : s ∈ rsAbove m.ssb thrSsb) :
    let w := select4 cfg v trig
      (cfraFacts (some (p, s)) ltmRecovery ssbs csiRss m thrSsb thrCsiRs draw f)
    w.preamble = p ∧ w.ssb = some s :=
  select4_ltmCfra cfg v trig
    (cfraFacts (some (p, s)) ltmRecovery ssbs csiRss m thrSsb thrCsiRs draw f) hb hp p s
    (by simp [cfraFacts, Option.filter, hs])

/-- Without LTM Cell Switch Command resources nor LTM recovery, with associated SSBs of
`rach-ConfigDedicated` above `rsrp-ThresholdSSB`, one of them is selected with its
`ra-PreambleIndex` (clause 5.1.2). -/
@[req "REQ-38321-5.1.2-009" "REQ-38321-5.1.2-010"]
theorem select4_dedicatedSsb_measured (cfg : RaConfig) (v : RaVars) (trig : RaTrigger)
    (ssbs csiRss : List Nat) (m : RaMeas) (thrSsb thrCsiRs : Int) (draw : Nat) (f : RaSelFacts)
    (hb : trig = .spCellBfr → f.bfrCandidate = none ∨ f.bfrCfraAvailable = false)
    (hp : ∀ i, trig = .pdcchOrder i ∨ (∃ b, trig = .ltmCandidatePdcchOrder b i) → i = 0)
    (ha : ssbs.filter (fun s => decide (s ∈ rsAbove m.ssb thrSsb)) ≠ []) :
    let w := select4 cfg v trig (cfraFacts none false ssbs csiRss m thrSsb thrCsiRs draw f)
    ∃ s ∈ ssbs, s ∈ rsAbove m.ssb thrSsb ∧ w.ssb = some s ∧
      w.preamble = preambleOf f.dedicatedPreambles (.ssb s) := by
  intro w
  obtain ⟨s, hm, hc⟩ := chooseOne_of_ne_nil _ draw ha
  have h := select4_dedicatedSsb cfg v trig
    (cfraFacts none false ssbs csiRss m thrSsb thrCsiRs draw f) hb hp s rfl rfl hc
  rw [List.mem_filter, decide_eq_true_eq] at hm
  exact ⟨s, hm.1, hm.2, h.2, h.1⟩

/-- Else, with no dedicated SSB above the threshold and associated CSI-RSs above
`rsrp-ThresholdCSI-RS`, one of them is selected with its `ra-PreambleIndex` (clause 5.1.2). -/
@[req "REQ-38321-5.1.2-011" "REQ-38321-5.1.2-012"]
theorem select4_dedicatedCsi_measured (cfg : RaConfig) (v : RaVars) (trig : RaTrigger)
    (ssbs csiRss : List Nat) (m : RaMeas) (thrSsb thrCsiRs : Int) (draw : Nat) (f : RaSelFacts)
    (hb : trig = .spCellBfr → f.bfrCandidate = none ∨ f.bfrCfraAvailable = false)
    (hp : ∀ i, trig = .pdcchOrder i ∨ (∃ b, trig = .ltmCandidatePdcchOrder b i) → i = 0)
    (hs : ssbs.filter (fun s => decide (s ∈ rsAbove m.ssb thrSsb)) = [])
    (ha : csiRss.filter (fun c => decide (c ∈ rsAbove m.csiRs thrCsiRs)) ≠ []) :
    let w := select4 cfg v trig (cfraFacts none false ssbs csiRss m thrSsb thrCsiRs draw f)
    ∃ c ∈ csiRss, c ∈ rsAbove m.csiRs thrCsiRs ∧ w.csiRs = some c ∧
      w.preamble = preambleOf f.dedicatedPreambles (.csiRs c) := by
  intro w
  obtain ⟨c, hm, hc⟩ := chooseOne_of_ne_nil _ draw ha
  have hnone : (cfraFacts none false ssbs csiRss m thrSsb thrCsiRs draw f).dedicatedSsb = none := by
    simp [cfraFacts, hs, chooseOne]
  have h := select4_dedicatedCsi cfg v trig
    (cfraFacts none false ssbs csiRss m thrSsb thrCsiRs draw f) hb hp c rfl rfl hnone hc
  rw [List.mem_filter, decide_eq_true_eq] at hm
  exact ⟨c, hm.1, hm.2, h.2, h.1⟩

/-! ## The SSB and its preambles: SI request, SIB1 request and contention-based selection -/

/-- The SSB taken: one above the threshold, else any SSB. -/
def takenSsb (m : RaMeas) (thr : Int) (draw : Nat) : Nat :=
  (chooseOne (rsAbove m.ssb thr) draw).getD ((chooseOne (m.ssb.map (·.1)) draw).getD 0)

/-- With an SSB above the threshold the SSB taken is one of those. -/
theorem takenSsb_above (m : RaMeas) (thr : Int) (draw : Nat) (h : rsAbove m.ssb thr ≠ []) :
    takenSsb m thr draw ∈ rsAbove m.ssb thr := by
  obtain ⟨s, hm, hc⟩ := chooseOne_of_ne_nil _ draw h
  simpa [takenSsb, hc] using hm

/-- With no SSB above the threshold the SSB taken is any of the SSBs. -/
theorem takenSsb_any (m : RaMeas) (thr : Int) (draw : Nat) (h : rsAbove m.ssb thr = [])
    (hs : m.ssb ≠ []) : takenSsb m thr draw ∈ m.ssb.map (·.1) := by
  obtain ⟨s, hm, hc⟩ := chooseOne_of_ne_nil (m.ssb.map (·.1)) draw (by simpa using hs)
  have h0 : chooseOne (rsAbove m.ssb thr) draw = none := by simp [h, chooseOne]
  simpa [takenSsb, h0, hc] using hm

/-- The facts of an SI or SIB1 request: the SSB against the threshold of the request, and the
preamble partition `(start index, preambles per SSB)` ranked by the SSB taken among `ssbs`. -/
def requestFacts (m : RaMeas) (thr : Int) (ssbs : List Nat) (partition : Nat × Nat) (draw : Nat)
    (f : RaSelFacts) : RaSelFacts :=
  { f with
    ssbAbove := chooseOne (rsAbove m.ssb thr) draw
    anySsb := (chooseOne (m.ssb.map (·.1)) draw).getD 0
    siPartition := some (partition.1, partition.2, ssbs.idxOf (takenSsb m thr draw)) }

/-- SI request with resources provided: the SSB above `rsrp-ThresholdSSB`, else any SSB, is
selected, with a preamble of the range that `ra-PreambleStartIndex` gives that SSB (clause
5.1.2). -/
@[req "REQ-38321-5.1.2-013" "REQ-38321-5.1.2-014" "REQ-38321-5.1.2-015"]
theorem select4_siRequest_measured (cfg : RaConfig) (v : RaVars) (m : RaMeas) (thr : Int)
    (ssbs : List Nat) (start perSsb draw : Nat) (f : RaSelFacts) (hl : f.ltmCfra = none)
    (hd : f.ltmExcludesDedicated = true ∨ (f.dedicatedSsb = none ∧ f.dedicatedCsi = none))
    (hs : f.siResources = true) :
    let w := select4 cfg v .siRequest (requestFacts m thr ssbs (start, perSsb) draw f)
    w.ssb = some (takenSsb m thr draw) ∧
      w.preamble =
        siPreamble start perSsb (ssbs.idxOf (takenSsb m thr draw)) f.preamble := by
  have h := select4_siRequest cfg v (requestFacts m thr ssbs (start, perSsb) draw f) hl hd hs
  exact ⟨h.2.1, h.2.2 _ _ _ rfl⟩

/-- SIB1 request with resources provided: the SSB above `sib1-RSRP-ThresholdSSB`, else any SSB,
is selected, with a preamble of the range that `sib1-RA-PreambleStartIndex` gives that SSB
(clause 5.1.2). -/
@[req "REQ-38321-5.1.2-017" "REQ-38321-5.1.2-018" "REQ-38321-5.1.2-019"]
theorem select4_sib1Request_measured (cfg : RaConfig) (v : RaVars) (m : RaMeas) (thr : Int)
    (ssbs : List Nat) (start perSsb draw : Nat) (f : RaSelFacts) (hl : f.ltmCfra = none)
    (hd : f.ltmExcludesDedicated = true ∨ (f.dedicatedSsb = none ∧ f.dedicatedCsi = none))
    (hs : f.sib1Resources = true) :
    let w := select4 cfg v .sib1Request (requestFacts m thr ssbs (start, perSsb) draw f)
    w.ssb = some (takenSsb m thr draw) ∧
      w.preamble =
        siPreamble start perSsb (ssbs.idxOf (takenSsb m thr draw)) f.preamble := by
  have h := select4_sib1Request cfg v (requestFacts m thr ssbs (start, perSsb) draw f) hl hd hs
  exact ⟨h.2.1, h.2.2 _ _ _ rfl⟩

/-- The contention-based facts: the SSB against the threshold, and the group A and group B
preambles associated with the SSB taken (`pools` lists them by SSB). -/
def cbFacts (m : RaMeas) (thr : Int) (pools : List (Nat × List Nat × List Nat)) (draw : Nat)
    (f : RaSelFacts) : RaSelFacts :=
  { f with
    ssbAbove := chooseOne (rsAbove m.ssb thr) draw
    anySsb := (chooseOne (m.ssb.map (·.1)) draw).getD 0
    groupAPreambles := ((pools.lookup (takenSsb m thr draw)).getD ([], [])).1
    groupBPreambles := ((pools.lookup (takenSsb m thr draw)).getD ([], [])).2 }

/-- The preambles associated with an SSB and a group. -/
def poolOf (pools : List (Nat × List Nat × List Nat)) (ssb : Nat) (g : RaGroup) : List Nat :=
  match g with
  | .a => ((pools.lookup ssb).getD ([], [])).1
  | .b => ((pools.lookup ssb).getD ([], [])).2

theorem drawCbPreamble_cbFacts (m : RaMeas) (thr : Int)
    (pools : List (Nat × List Nat × List Nat)) (draw : Nat) (f : RaSelFacts) (g : RaGroup) :
    drawCbPreamble g (cbFacts m thr pools draw f) =
      (poolOf pools (takenSsb m thr draw) g).getD
        (f.preambleDraw % (poolOf pools (takenSsb m thr draw) g).length) 0 := by
  cases g <;> rfl

/-- 4-step contention-based selection: the SSB above `rsrp-ThresholdSSB`, else any SSB, and a
preamble drawn uniformly among those of that SSB and of the selected group (clause 5.1.2). -/
@[req "REQ-38321-5.1.2-021" "REQ-38321-5.1.2-022" "REQ-38321-5.1.2-030"]
theorem select4_cb_measured (cfg : RaConfig) (v : RaVars) (trig : RaTrigger) (m : RaMeas)
    (thr : Int) (pools : List (Nat × List Nat × List Nat)) (draw : Nat) (f : RaSelFacts)
    (hb : trig = .spCellBfr → f.bfrCandidate = none ∨ f.bfrCfraAvailable = false)
    (hp : ∀ i, trig = .pdcchOrder i ∨ (∃ b, trig = .ltmCandidatePdcchOrder b i) → i = 0)
    (hl : f.ltmCfra = none)
    (hd : f.ltmExcludesDedicated = true ∨ (f.dedicatedSsb = none ∧ f.dedicatedCsi = none))
    (hsi : trig = .siRequest → f.siResources = false)
    (hsib : trig = .sib1Request → f.sib1Resources = false) :
    let f' := cbFacts m thr pools draw f
    let pool := poolOf pools (takenSsb m thr draw) (group4 cfg v f')
    (select4 cfg v trig f').ssb = some (takenSsb m thr draw) ∧
      (select4 cfg v trig f').preamble = pool.getD (f.preambleDraw % pool.length) 0 := by
  have h := select4_contentionBased cfg v trig (cbFacts m thr pools draw f) hb hp hl hd hsi hsib
  exact ⟨h.1, h.2.trans (drawCbPreamble_cbFacts m thr pools draw f _)⟩

/-- 2-step contention-based selection: the SSB above `msgA-RSRP-ThresholdSSB`, else any SSB, and
a preamble drawn uniformly among the 2-step ones of that SSB and of the selected group (clause
5.1.2a). -/
@[req "REQ-38321-5.1.2-042" "REQ-38321-5.1.2-043" "REQ-38321-5.1.2-050"]
theorem select2_cb_measured (cfg : RaConfig) (v : RaVars) (m : RaMeas) (thr : Int)
    (pools : List (Nat × List Nat × List Nat)) (draw : Nat) (f : RaSelFacts)
    (hd : f.ltmExcludesDedicated = true ∨ f.dedicatedSsb = none) :
    let f' := cbFacts m thr pools draw f
    let pool := poolOf pools (takenSsb m thr draw) (group2 cfg v f')
    (select2 cfg v f').ssb = some (takenSsb m thr draw) ∧
      (select2 cfg v f').preamble = pool.getD (f.preambleDraw % pool.length) 0 := by
  have h := select2_contentionBased cfg v (cbFacts m thr pools draw f) hd
  exact ⟨h.1, h.2.trans (drawCbPreamble_cbFacts m thr pools draw f _)⟩

/-! ## The PUSCH occasion of a contention-free MSGA -/

/-- A contention-free MSGA uses the occasion of `msgA-CFRA-PUSCH` of the PRACH slot whose index
is the `msgA-PUSCH-Resource-Index` of the selected SSB (`indexOfSsb` lists them by SSB; clause
5.1.2a). -/
@[req "REQ-38321-5.1.2-053"]
theorem msgAGrant_cfra_ofSsb (f : MsgAPuschFacts) (indexOfSsb : List (Nat × Nat))
    (ssb i preamble prachSlot : Nat) (g : RaGroup) (hi : indexOfSsb.lookup ssb = some i) :
    msgAGrant { f with cfraResourceIndex := indexOfSsb.lookup ssb } false g preamble prachSlot =
      (f.cfraOccasions.find? fun o => o.prachSlot == prachSlot && o.index == i).map fun o =>
        { occasion := o, puschConfig := none } := by
  simp [msgAGrant, cfraPuschOccasion, hi]

/-! ## The PRACH occasion of a selected CSI-RS -/

/-- The next available PRACH occasion for a selected CSI-RS with contention-free resources:
among the occasions not before `now` of the selected RO type for that CSI-RS that the MAC entity
accepts (measurement and MUSIM gaps), one of those occurring at the earliest time, hence
simultaneously on different subcarriers, drawn with equal probability (clause 5.1.2). -/
@[req "REQ-38321-5.1.2-037"]
def chooseCsiOccasion (trig : RaTrigger) (ro : RoType) (rep : Msg1Rep) (csiRs : Nat)
    (o : OccFacts) : Option PrachOcc :=
  let c := occasionConstraint trig ro none (some csiRs) o
  let cands := (o.occasions.filter (o.usable trig rep)).filter fun p =>
    decide (o.now ≤ p.time) && c.permits p && !(o.gapBlocked.contains p.time)
  (cands.map (·.time)).min?.bind fun t => chooseOne (cands.filter fun p => p.time == t) o.draw

/-! ## LBT failure (clause 5.1.3) -/

/-- An LBT failure for a 4-step preamble without `lbt-FailureRecoveryConfig` increments
`PREAMBLE_TRANSMISSION_COUNTER` by 1; the procedure then ends or goes on from that state, and a
Random Access problem is indicated on the SpCell at `preambleTransMax + 1` (clause 5.1.3). -/
@[req "REQ-38321-5.1.3-012"]
theorem raHandle_lbtFailure_counter (cfg : RaConfig) (ctx : TCtx RaTimer) (s : RaState)
    (hp : s.phase = .preambleTx) (ht : s.v.raType = .fourStep)
    (hr : cfg.lbtFailureRecovery = false) :
    raHandle cfg ctx s (.input .lbtFailure) =
      let n := s.v.preambleTransmissionCounter + 1
      let s1 : RaState :=
        { s with lastLbtFailure := true, v := { s.v with preambleTransmissionCounter := n } }
      let next :=
        if n = s.v.transMax + 1 ∧ (s.trig == .siRequest || !s.onSpCell) = true then complete s1 false
        else afterFailure cfg s1 false
      (next.1, next.2.1,
        (if s.onSpCell && decide (n = s.v.transMax + 1) then [.raProblem] else []) ++ next.2.2) := by
  rw [raHandle_lbtFailure_fourStep cfg ctx s hp ht hr]
  unfold onFailure ctrIncrement
  by_cases h1 : s.v.preambleTransmissionCounter = s.v.transMax <;>
    by_cases h2 : s.trig = .siRequest <;> cases h3 : s.onSpCell <;> simp [h1, h2]

end FiveGLean.TS38321
