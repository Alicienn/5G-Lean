/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 5.5.3: performing measurements

Which serving cell quantities are derived, when `s-MeasureConfig` lets the UE
skip neighbour measurements, how cell results are built from beams, the layer 3
filter, and the sidelink channel busy ratio measurements.

Measurement values are integers in one unit. The physical layer definitions are
those of TS 38.215.
-/

namespace FiveGLean.TS38331.MeasPerf

open FiveGLean.Spec

/-! ## Serving cells (5.5.3.1) -/

/-- The reference signal of a derivation. -/
inductive Rs where
  | ssb
  | csiRs
  deriving Repr, DecidableEq

/-- RSRP with RSRQ, or SINR. -/
inductive Family where
  | rsrpRsrq
  | sinr
  deriving Repr, DecidableEq

/-- The SSB situation of a serving cell. -/
structure SsbCtx where
  /-- `absoluteFrequencySSB` is configured. -/
  ssbConfigured : Bool
  /-- `od-ssb` has its own `od-SSB-AbsoluteFrequency`. -/
  odOwnFrequency : Bool := false
  odActivated : Bool := false
  deriving Repr

/-- Which case of 5.5.3.1 applies. -/
inductive Case where
  /-- The always-on SSB and CSI-RS of `servingCellMO`. -/
  | alwaysOn
  /-- No SSB at all: CSI-RS only. -/
  | csiOnly
  /-- On demand SSB, with `servingCellMO-OD`. -/
  | onDemand
  deriving Repr, DecidableEq

def ssbCase (c : SsbCtx) : Case :=
  if c.ssbConfigured then
    if c.odOwnFrequency && c.odActivated then .onDemand else .alwaysOn
  else if c.odActivated then .onDemand else .csiOnly

/-- What the reporting configurations of the configured identities ask for on a
serving cell. -/
structure Wants where
  ssb : Bool := false
  csiRs : Bool := false
  /-- `reportQuantityRS-Indexes` with `maxNrofRS-IndexesToReport`. -/
  beams : Bool := false
  deriving Repr

/-- One derivation: per beam (filtered at layer 3) or per cell. -/
structure Derivation where
  family : Family
  rs : Rs
  perBeam : Bool
  /-- Measured on `servingCellMO-OD` rather than `servingCellMO`. -/
  onDemandObject : Bool := false
  deriving Repr, DecidableEq

private def derive (f : Family) (rs : Rs) (beams : Bool) : List Derivation :=
  (if beams then [⟨f, rs, true, false⟩] else []) ++ [⟨f, rs, false, false⟩]

private def both (f : Family) (w : Wants) : List Derivation :=
  (if w.ssb then derive f .ssb w.beams else []) ++
    (if w.csiRs then derive f .csiRs w.beams else [])

private def csi (f : Family) (w : Wants) : List Derivation :=
  if w.csiRs then derive f .csiRs w.beams else []

@[req "REQ-38331-5.5.3.1-004" "REQ-38331-5.5.3.1-005" "REQ-38331-5.5.3.1-006"
  "REQ-38331-5.5.3.1-007"]
def rsrpAlwaysOn (w : Wants) : List Derivation := both .rsrpRsrq w

@[req "REQ-38331-5.5.3.1-008" "REQ-38331-5.5.3.1-009"]
def rsrpCsiOnly (w : Wants) : List Derivation := csi .rsrpRsrq w

@[req "REQ-38331-5.5.3.1-010" "REQ-38331-5.5.3.1-011" "REQ-38331-5.5.3.1-012"
  "REQ-38331-5.5.3.1-013"]
def rsrpOnDemand (w : Wants) : List Derivation :=
  (both .rsrpRsrq w).map fun d => { d with onDemandObject := true }

@[req "REQ-38331-5.5.3.1-014" "REQ-38331-5.5.3.1-015" "REQ-38331-5.5.3.1-016"
  "REQ-38331-5.5.3.1-017"]
def sinrAlwaysOn (w : Wants) : List Derivation := both .sinr w

@[req "REQ-38331-5.5.3.1-018" "REQ-38331-5.5.3.1-019"]
def sinrCsiOnly (w : Wants) : List Derivation := csi .sinr w

@[req "REQ-38331-5.5.3.1-020" "REQ-38331-5.5.3.1-021" "REQ-38331-5.5.3.1-022"
  "REQ-38331-5.5.3.1-023"]
def sinrOnDemand (w : Wants) : List Derivation :=
  (both .sinr w).map fun d => { d with onDemandObject := true }

/-- All derivations of a serving cell; SINR only if some reporting uses it. -/
@[req "REQ-38331-5.5.3.1-001"]
def servingDerivations (c : SsbCtx) (w : Wants) (sinrWanted : Bool) : List Derivation :=
  match ssbCase c with
  | .alwaysOn => rsrpAlwaysOn w ++ if sinrWanted then sinrAlwaysOn w else []
  | .csiOnly => rsrpCsiOnly w ++ if sinrWanted then sinrCsiOnly w else []
  | .onDemand => rsrpOnDemand w ++ if sinrWanted then sinrOnDemand w else []

/-- A serving cell without SSB is measured on CSI-RS only. -/
theorem no_ssb_no_ssb_derivation (c : SsbCtx) (w : Wants) (s : Bool) (h : c.ssbConfigured = false)
    (ha : c.odActivated = false) : ∀ d ∈ servingDerivations c w s, d.rs = .csiRs := by
  have hc : ssbCase c = .csiOnly := by simp [ssbCase, h, ha]
  intro d hd
  simp only [servingDerivations, hc, List.mem_append] at hd
  have key : ∀ f, ∀ d ∈ csi f w, d.rs = .csiRs := by
    intro f d hd
    unfold csi derive at hd
    split at hd
    · rcases List.mem_append.mp hd with hd | hd
      · split at hd <;> simp at hd
        rw [hd]
      · rw [List.mem_singleton.mp hd]
    · simp at hd
  rcases hd with hd | hd
  · exact key _ d hd
  · split at hd
    · exact key _ d hd
    · simp at hd

/-! ## Measurement identities (5.5.3.1) -/

/-- CGI measurements while T321 runs. -/
inductive CgiStep where
  | measureWithAutonomousGaps
  | measureInIdlePeriods
  | acquireNrSib1
  | acquireEutraSib1
  deriving Repr, DecidableEq

@[req "REQ-38331-5.5.3.1-024" "REQ-38331-5.5.3.1-025" "REQ-38331-5.5.3.1-026"
  "REQ-38331-5.5.3.1-027"]
def cgiSteps (autonomousGaps nrCellWithSib1 eutraCell : Bool) : List CgiStep :=
  (if autonomousGaps then .measureWithAutonomousGaps else .measureInIdlePeriods) ::
    ((if nrCellWithSib1 then [.acquireNrSib1] else []) ++
      (if eutraCell then [.acquireEutraSib1] else []))

/-- Uplink PDCP delay configurations measure per DRB and ignore the
measurement object. -/
@[req "REQ-38331-5.5.3.1-028" "REQ-38331-5.5.3.1-029"]
def ignoresMeasObject (delayValueConfig excessDelayConfig : Bool) : Bool :=
  delayValueConfig || excessDelayConfig

/-- `s-MeasureConfig`: a threshold on the SpCell RSRP of one reference
signal. -/
inductive SMeasure where
  | absent
  | ssbRsrp (threshold : Int)
  | csiRsrp (threshold : Int)
  deriving Repr, DecidableEq

/-- Neighbour measurements are needed when there is no threshold or the SpCell
is below it. -/
def sMeasureAllows (s : SMeasure) (spSsb spCsi : Int) : Bool :=
  match s with
  | .absent => true
  | .ssbRsrp t => decide (spSsb < t)
  | .csiRsrp t => decide (spCsi < t)

/-- What is derived for a neighbour measurement object. -/
inductive ObjectKind where
  | nrCsiRs
  | nrSsb
  | eutra
  | utraFdd
  | relayUe
  deriving Repr, DecidableEq

inductive NeighbourStep where
  | beamResults (rs : Rs)
  | cellResults (rs : Rs)
  | interRatCells
  | candidateRelays
  | rssiAndOccupancy
  deriving Repr, DecidableEq

@[req "REQ-38331-5.5.3.1-030" "REQ-38331-5.5.3.1-031"]
def nrCsiRsSteps (beams : Bool) : List NeighbourStep :=
  (if beams then [.beamResults .csiRs] else []) ++ [.cellResults .csiRs]

@[req "REQ-38331-5.5.3.1-032" "REQ-38331-5.5.3.1-033"]
def nrSsbSteps (beams : Bool) : List NeighbourStep :=
  (if beams then [.beamResults .ssb] else []) ++ [.cellResults .ssb]

@[req "REQ-38331-5.5.3.1-034" "REQ-38331-5.5.3.1-035" "REQ-38331-5.5.3.1-036"]
def neighbourSteps (k : ObjectKind) (beams : Bool) : List NeighbourStep :=
  match k with
  | .nrCsiRs => nrCsiRsSteps beams
  | .nrSsb => nrSsbSteps beams
  | .eutra => [.interRatCells]
  | .utraFdd => [.interRatCells]
  | .relayUe => [.candidateRelays]

/-- Neighbour measurements of an identity. With gaps set up or not needed, the
cells are measured when `s-MeasureConfig` allows it, and RSSI and channel
occupancy whenever `measRSSI-ReportConfig` is configured. -/
@[req "REQ-38331-5.5.3.1-037"]
def identitySteps (gapOk : Bool) (s : SMeasure) (spSsb spCsi : Int) (k : ObjectKind)
    (beams rssi : Bool) : List NeighbourStep :=
  if gapOk then
    (if sMeasureAllows s spSsb spCsi then neighbourSteps k beams else [])
      ++ if rssi then [.rssiAndOccupancy] else []
  else []

/-- A strong SpCell switches the neighbour cell measurements off, not those of
RSSI. -/
theorem strong_spcell_skips (gap b r : Bool) (t spSsb spCsi : Int) (k : ObjectKind)
    (h : t ≤ spSsb) : ∀ x ∈ identitySteps gap (.ssbRsrp t) spSsb spCsi k b r,
      x = .rssiAndOccupancy := by
  have hn : ¬spSsb < t := Int.not_lt.mpr h
  cases gap <;> cases r <;> simp [identitySteps, sMeasureAllows, hn]

/-! ## Relay, Rx-Tx and channel busy ratio measurements (5.5.3.1) -/

@[req "REQ-38331-5.5.3.1-038" "REQ-38331-5.5.3.1-039"]
def measuresServingRelay (remoteUe hasMeasConfig : Bool) : Bool := remoteUe && hasMeasConfig

@[req "REQ-38331-5.5.3.1-040" "REQ-38331-5.5.3.1-041"]
def measuresRxTxDiff (capable configured : Bool) : Bool := capable && configured

/-- The sidelink services the UE is configured for. -/
structure SlServices where
  communication : Bool := false
  discovery : Bool := false
  positioning : Bool := false
  deriving Repr

/-- The pools that a SIB12 or SIB23, a preconfiguration or dedicated signalling
gives for the concerned frequency. -/
structure Pools where
  normal : List Nat := []
  exceptional : List Nat := []
  discovery : List Nat := []
  positioning : List Nat := []
  deriving Repr

/-- The pools measured from system information, in idle or inactive or without
dedicated pools. Discovery uses its own pools when they are given, else the
communication pools. -/
@[req "REQ-38331-5.5.3.1-042" "REQ-38331-5.5.3.1-043" "REQ-38331-5.5.3.1-044"
  "REQ-38331-5.5.3.1-045"]
def broadcastPools (s : SlServices) (p : Pools) : List Nat :=
  (if s.communication || (s.discovery && p.discovery.isEmpty) then p.normal ++ p.exceptional
   else [])
    ++ (if s.discovery && !p.discovery.isEmpty then p.discovery ++ p.exceptional else [])
    ++ (if s.positioning then p.positioning ++ p.normal ++ p.exceptional else [])

/-- Connected: the pools of `sl-ConfigDedicatedNR`, else those of system
information. -/
@[req "REQ-38331-5.5.3.1-047" "REQ-38331-5.5.3.1-048" "REQ-38331-5.5.3.1-049"
  "REQ-38331-5.5.3.1-050"]
def dedicatedOrBroadcast (s : SlServices) (dedicated : List Nat) (broadcast : Pools) : List Nat :=
  if dedicated.isEmpty then broadcastPools s broadcast else dedicated

/-- Connected: the pools of `tx-PoolMeas`, and the dedicated or broadcast
ones. -/
@[req "REQ-38331-5.5.3.1-046"]
def cbrConnected (s : SlServices) (poolMeas dedicated : List Nat) (broadcast : Pools) : List Nat :=
  poolMeas ++ dedicatedOrBroadcast s dedicated broadcast

/-- Out of coverage: the preconfigured pools. -/
@[req "REQ-38331-5.5.3.1-051" "REQ-38331-5.5.3.1-052" "REQ-38331-5.5.3.1-053"]
def cbrPreconfigured (s : SlServices) (p : Pools) : List Nat :=
  (if s.communication || (s.discovery && p.discovery.isEmpty) then p.normal else [])
    ++ (if s.discovery then p.discovery else [])
    ++ (if s.positioning then p.normal ++ p.positioning else [])

/-- Without a sidelink service no pool is measured. -/
theorem no_service_no_cbr (p : Pools) : broadcastPools {} p = [] ∧ cbrPreconfigured {} p = [] := by
  simp [broadcastPools, cbrPreconfigured]

/-! ## Layer 3 filtering (5.5.3.2) -/

/-- `F_n = (1 - a) F_{n-1} + a M_n` with `a = num / den`; the first
measurement initialises the filter. -/
def l3Filter (num den : Nat) (previous : Option Int) (m : Int) : Int :=
  match previous with
  | none => m
  | some f => (((den - num : Nat) : Int) * f + (num : Int) * m) / (den : Int)

/-- A filtered value lies between the previous value and the new
measurement. -/
theorem l3Filter_between (num den : Nat) (f m lo hi : Int) (hd : 0 < den) (hn : num ≤ den)
    (hf : lo ≤ f) (hf' : f ≤ hi) (hm : lo ≤ m) (hm' : m ≤ hi) :
    lo ≤ l3Filter num den (some f) m ∧ l3Filter num den (some f) m ≤ hi := by
  have hden : (0 : Int) < (den : Int) := by omega
  have hsum : ((den - num : Nat) : Int) + (num : Int) = (den : Int) := by omega
  have ha : (0 : Int) ≤ ((den - num : Nat) : Int) := Int.natCast_nonneg _
  have hb : (0 : Int) ≤ (num : Int) := Int.natCast_nonneg _
  have low : lo * (den : Int) ≤ ((den - num : Nat) : Int) * f + (num : Int) * m := by
    have h1 := Int.mul_le_mul_of_nonneg_left hf ha
    have h2 := Int.mul_le_mul_of_nonneg_left hm hb
    have : lo * (den : Int) = ((den - num : Nat) : Int) * lo + (num : Int) * lo := by
      rw [← Int.add_mul, hsum, Int.mul_comm]
    omega
  have high : ((den - num : Nat) : Int) * f + (num : Int) * m ≤ hi * (den : Int) := by
    have h1 := Int.mul_le_mul_of_nonneg_left hf' ha
    have h2 := Int.mul_le_mul_of_nonneg_left hm' hb
    have : hi * (den : Int) = ((den - num : Nat) : Int) * hi + (num : Int) * hi := by
      rw [← Int.add_mul, hsum, Int.mul_comm]
    omega
  exact ⟨Int.le_ediv_of_mul_le hden low, Int.ediv_le_of_le_mul hden high⟩

/-! ## Cell and beam results (5.5.3.3) -/

/-- The consolidation parameters of a measurement object. -/
structure Consolidation where
  /-- `nrofSS-BlocksToAverage` or `nrofCSI-RS-ResourcesToAverage`. -/
  count : Option Nat := none
  /-- `absThresh…-Consolidation`. -/
  threshold : Option Int := none
  deriving Repr

/-- The highest of the beam values. -/
def highest (beams : List Int) : Option Int := beams.max?

/-- The beams averaged: the highest ones above the threshold, at most `n`;
`beams` is in decreasing order. -/
def averagedBeams (n : Nat) (t : Int) (beams : List Int) : List Int :=
  (beams.filter (t < ·)).take n

/-- A cell value from beam values in decreasing order. `avg` is the average in
linear power. -/
@[req "REQ-38331-5.5.3.3-004" "REQ-38331-5.5.3.3-005" "REQ-38331-5.5.3.3-007"
  "REQ-38331-5.5.3.3-008"]
def cellValue (c : Consolidation) (avg : List Int → Int) (beams : List Int) : Option Int :=
  match beams, c.count, c.threshold with
  | [], _, _ => none
  | best :: _, none, _ => some best
  | best :: _, _, none => some best
  | best :: _, some n, some t =>
    if best ≤ t then some best else some (avg (averagedBeams n t beams))

/-- CSI-RS resources count when listed in `csi-rs-CellMobility` of the cell. -/
@[req "REQ-38331-5.5.3.3-006"]
def applicableCsiRs (configured measured : List Nat) : List Nat := measured.filter configured.contains

/-- A connected UE filters the cell value at layer 3. -/
@[req "REQ-38331-5.5.3.3-009"]
def filteredCellValue (c : Consolidation) (avg : List Int → Int) (num den : Nat)
    (previous : Option Int) (beams : List Int) : Option Int :=
  (cellValue c avg beams).map (l3Filter num den previous)

/-- Without a threshold or a count, the cell value is the best beam. -/
theorem cellValue_best (avg : List Int → Int) (b : Int) (l : List Int) (t : Option Int) :
    cellValue { count := none, threshold := t } avg (b :: l) = some b := by
  simp [cellValue]

/-- A best beam at or below the threshold is the cell value. -/
theorem cellValue_low (avg : List Int → Int) (b t : Int) (n : Nat) (l : List Int) (h : b ≤ t) :
    cellValue { count := some n, threshold := some t } avg (b :: l) = some b := by
  simp [cellValue, h]

/-- Idle and inactive UEs derive cell values with the same rule, from
`measIdleCarrierListNR`. -/
def idleCellValue := cellValue

private def filterEach (num den : Nat) (previous : Nat → Option Int)
    (measured : List (Nat × Int)) : List (Nat × Int) :=
  measured.map fun m => (m.1, l3Filter num den (previous m.1) m.2)

/-- Each configured beam has its own filtered value. -/
@[req "REQ-38331-5.5.3.3-011" "REQ-38331-5.5.3.3-012"]
def beamValues (configured : List Nat) (num den : Nat) (previous : Nat → Option Int)
    (measured : List (Nat × Int)) : List (Nat × Int) :=
  filterEach num den previous (measured.filter fun m => configured.contains m.1)

/-! ## L2 U2N Relay measurements (5.5.3.4) -/

/-- The value of each relay UE from DM-RS measurements, filtered at layer 3. -/
@[req "REQ-38331-5.5.3.4-003" "REQ-38331-5.5.3.4-004"]
def relayValues (num den : Nat) (previous : Nat → Option Int) (dmrs : List (Nat × Int)) :
    List (Nat × Int) :=
  filterEach num den previous dmrs

/-! ## Examples -/

#guard l3Filter 1 4 (some (-100)) (-80) = -95
#guard cellValue { count := some 2, threshold := some (-110) } (fun l => l.sum / l.length)
  [-80, -90, -100] = some (-85)
#guard (servingDerivations { ssbConfigured := true } { ssb := true } false).length = 1

end FiveGLean.TS38331.MeasPerf
