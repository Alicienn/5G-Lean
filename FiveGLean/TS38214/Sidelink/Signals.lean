/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38214.Sidelink.Tbs

/-!
# TS 38.214 clauses 8.2, 8.4, 8.5 and 8.6: sidelink reference signals, CSI and timing

* Sidelink CSI-RS, DM-RS, PT-RS and SL PRS transmission (clause 8.2) and their
  reception (clause 8.4).
* Sidelink CSI reporting: CQI and RI, the CSI reference resource, triggering and
  the report latency (clause 8.5).
* The PSSCH preparation time (clause 8.6).
-/

namespace FiveGLean.TS38214.Sidelink

open FiveGLean.TS38214

/-! ### CSI-RS transmission (clause 8.2.1) -/

/-- A sidelink CSI-RS is sent within a unicast PSSCH when `sl-CSI-Acquisition`
enables CSI reporting and the `CSI request` field of the SCI 2-A, 2-C or 2-D is
1. -/
@[req "REQ-38214-8.2.1-001" "REQ-38214-8.2.1-002" "REQ-38214-8.2.1-003"]
def csiRsSent (unicast csiAcquisition csiRequest : Bool) : Bool :=
  unicast && csiAcquisition && csiRequest

/-- The configuration of a sidelink CSI-RS. -/
structure SlCsiRsConfig where
  /-- `sl-CSI-RS-FirstSymbol`: first OFDM symbol in a PRB. -/
  firstSymbol : Nat
  /-- `sl-CSI-RS-FreqAllocation`: number of ports and frequency allocation. -/
  ports : Nat
  freqAllocation : Nat
  deriving DecidableEq, Repr

/-- Only one or two CSI-RS ports exist in sidelink. -/
@[req "REQ-38214-8.2.1-004" "REQ-38214-8.2.1-005" "REQ-38214-8.2.1-006" "REQ-38214-8.5.2.2-001"]
def slCsiRsConfigOk (c : SlCsiRsConfig) : Bool := c.ports == 1 || c.ports == 2

/-- The square of the CSI-RS scaling factor relative to the PSSCH DM-RS factor:
`(β_CSIRS / β_DMRS)² = n_layer / Q_p`, as a pair `(n_layer, Q_p)`. -/
@[req "REQ-38214-8.2.1-007" "REQ-38214-8.2.1-008"]
def slCsiRsScaleSq (layers qp : Nat) : Nat × Nat := (layers, qp)

/-! ### DM-RS and PT-RS transmission (clauses 8.2.2 and 8.2.3) -/

/-- The DM-RS time domain pattern is one of `sl-PSSCH-DMRS-TimePatternList`,
given by the `DMRS pattern` field of SCI 1-A when several are configured. -/
@[req "REQ-38214-8.2.2-001" "REQ-38214-8.2.2-002"]
def slDmrsPattern (configured : List (List Nat)) (field : Nat) : Option (List Nat) :=
  match configured with
  | [p] => some p
  | l => l[field]?

/-- DM-RS and PSCCH may share an OFDM symbol in one sub-channel only if the
sub-channel has at least 20 PRBs; with a smaller sub-channel and a PSCCH smaller
than it, the UE does not choose such a pattern. -/
@[req "REQ-38214-8.2.2-003" "REQ-38214-8.2.2-004"]
def dmrsMayShareSymbol (subchSize : Nat) : Bool := decide (20 ≤ subchSize)

/-- PT-RS is only transmitted or received in frequency range 2. -/
@[req "REQ-38214-8.2.3-001" "REQ-38214-8.4.3-001"]
def slPtrsSupported (fr2 : Bool) : Bool := fr2

/-- The PT-RS parameters of sidelink: the densities of `SL-PTRS-Config`, per
resource pool, replace those of the uplink or downlink configuration, and the
PT-RS ports are tied one to one to the PSSCH DM-RS ports. -/
@[req "REQ-38214-8.2.3-003" "REQ-38214-8.4.3-003"]
structure SlPtrsConfig where
  timeDensity : List Nat
  freqDensity : List Nat
  deriving Repr

/-- Number of PT-RS ports: that of the PSSCH DM-RS ports. -/
@[req "REQ-38214-8.2.3-004"]
def slPtrsPorts (dmrsPorts : List Nat) : Nat := dmrsPorts.length

@[req "REQ-38214-8.4.3-004"]
theorem slPtrsPorts_fixed (f : Bool) : slPtrsPorts (psschPorts f) = psschLayers f :=
  psschPorts_length f

/-- In a shared SL PRS resource pool PT-RS is cancelled in the OFDM symbols of SL
PRS. -/
@[req "REQ-38214-8.2.3-005"]
def ptrsSymbols (ptrs slPrs : List Nat) : List Nat := ptrs.filter fun s => !slPrs.contains s

/-! ### SL PRS resources (clause 8.2.4) -/

/-- The parameters of an SL PRS resource. Comb size and offset come from
`sl-CombSize` and `sl-PRS-comb-offset` in a dedicated pool, and
`sl-PRS-CombSizeN-AndReOffset` in a shared one; starting symbol and number of
symbols of a dedicated pool from `sl-PRS-starting-symbol` and
`sl-NumberOfSymbols`, the number of symbols of a shared pool from
`mNumberOfSymbols`. -/
@[req "REQ-38214-8.2.4-005" "REQ-38214-8.2.4-006"]
structure SlPrsResource where
  /-- `sl-PRS-ResourceID`. -/
  id : Nat
  combSize : Nat
  combOffset : Nat
  startSymbol : Nat
  numSymbols : Nat
  deriving DecidableEq, Repr

/-- Identity of an SL PRS resource within a slot: the resource ID in a dedicated
pool; in a shared pool the ID together with the frequency allocation of SCI 1-A
and the starting symbol. -/
@[req "REQ-38214-8.2.4-001" "REQ-38214-8.2.4-002" "REQ-38214-8.2.4-003" "REQ-38214-8.2.4-004"]
def slPrsKey (dedicated : Bool) (r : SlPrsResource) (freqAlloc : Nat) : Nat × Nat × Nat :=
  if dedicated then (r.id, 0, 0) else (r.id, freqAlloc, r.startSymbol)

/-- The comb offset is below the comb size. -/
def combValid (r : SlPrsResource) : Bool := decide (r.combOffset < r.combSize)

/-- A set of consecutive symbols `(first, length, comb size, number of symbols)`
holding SL PRS resources of one `{L_SL-PRS, K_comb}` combination. -/
structure PrsSymbolSet where
  first : Nat
  len : Nat
  lPrs : Nat
  kComb : Nat
  deriving DecidableEq, Repr

/-- Two sets of symbols share no symbol. -/
def PrsSymbolSet.disjoint (a b : PrsSymbolSet) : Bool :=
  decide (a.first + a.len ≤ b.first ∨ b.first + b.len ≤ a.first)

/-- The sets of consecutive symbols of a slot of a dedicated pool: pairwise
disjoint (for equal and different combinations alike), at most four of them, and
four only with comb size 2 everywhere. -/
@[req "REQ-38214-8.2.4-007" "REQ-38214-8.2.4-008" "REQ-38214-8.2.4-009"]
def prsSlotMapOk (sets : List PrsSymbolSet) : Bool :=
  sets.length ≤ 4 && (sets.length < 4 || sets.all (·.kComb == 2)) &&
    (sets.zipIdx.all fun a => sets.zipIdx.all fun b => a.2 == b.2 || a.1.disjoint b.1)

/-- In a dedicated pool the PSCCH carries the SCI 1-B of the SL PRS. -/
@[req "REQ-38214-8.2.4-010"]
def dedicatedPscchFormat : String := "1-B"

/-- The association information of an SL PRS transmission reported with the UE Tx
antenna reference point. -/
structure PrsArpAssociation where
  arpIds : List Nat
  timestamps : List Nat
  resourceIds : Option (List Nat) := none
  deriving Repr

/-- The report holds the ARP IDs, the transmission timestamps, and optionally the
resource IDs. -/
@[req "REQ-38214-8.2.4-011" "REQ-38214-8.2.4-012"]
def arpAssociationOk (a : PrsArpAssociation) : Bool :=
  !a.arpIds.isEmpty && !a.timestamps.isEmpty

/-! ### SL PRS allocation (clause 8.2.4.1) -/

/-- Grant types of SL PRS in mode 1, the same as for PSSCH. -/
@[req "REQ-38214-8.2.4.1-001" "REQ-38214-8.2.4.1-002"]
def prsMode1GrantKinds : List SlGrantKind := mode1GrantKinds

/-- At most 8 sidelink configured grants (types 1 and 2) across all pools. -/
@[req "REQ-38214-8.2.4.1-006"]
def configuredGrantsOk (grantsPerPool : List Nat) : Bool := decide (grantsPerPool.sum ≤ 8)

/-- A SL PRS transmission of a slot. -/
structure PrsTx where
  dedicated : Bool
  slot : Nat
  pscchSlot : Nat
  symbols : List Nat
  pscchSymbols : List Nat
  psschDmrsSymbols : List Nat := []
  csiRsSymbols : List Nat := []
  lastSci2Symbol : Option Nat := none
  resourcesInSlot : Nat := 1
  deriving Repr

/-- The symbols of a transmission are consecutive. -/
def consecutive : List Nat → Bool
  | a :: b :: l => b == a + 1 && consecutive (b :: l)
  | _ => true

/-- Common rules: the SL PRS is in the slot of its PSCCH, in consecutive symbols,
and a UE sends at most one SL PRS resource per slot. -/
@[req "REQ-38214-8.2.4.1.1-001" "REQ-38214-8.2.4.1.1-003" "REQ-38214-8.2.4.1.1-004"]
def prsSlotRules (t : PrsTx) : Bool :=
  t.slot == t.pscchSlot && consecutive t.symbols && decide (t.resourcesInSlot ≤ 1)

/-- Symbols excluded in both kinds of pool: those of the PSCCH. -/
@[req "REQ-38214-8.2.4.1.1-007" "REQ-38214-8.2.4.1.1-013" "REQ-38214-8.2.4.1.1-014"]
def prsAvoidsPscch (t : PrsTx) : Bool := t.symbols.all fun s => !t.pscchSymbols.contains s

/-- A shared pool: no SL PRS in a symbol of PSSCH DM-RS or SL CSI-RS. -/
@[req "REQ-38214-8.2.4.1.1-008" "REQ-38214-8.2.4.1.1-009"]
def prsAvoidsRs (t : PrsTx) : Bool :=
  t.symbols.all fun s => !t.psschDmrsSymbols.contains s && !t.csiRsSymbols.contains s

/-- A shared pool: SL PRS only after the last symbol of the second stage SCI. -/
@[req "REQ-38214-8.2.4.1.1-011"]
def prsAfterSci2 (t : PrsTx) : Bool :=
  match t.lastSci2Symbol with
  | some l => t.symbols.all fun s => decide (l < s)
  | none => true

/-- A shared pool: SL PRS symbols lie between or after the PSSCH DM-RS symbols,
never before the first one. -/
@[req "REQ-38214-8.2.4.1.1-010"]
def prsAfterDmrs (t : PrsTx) : Bool :=
  t.symbols.all fun s => t.psschDmrsSymbols.isEmpty || t.psschDmrsSymbols.any (decide <| · < s)

/-- The restrictions of a shared pool, in the PSSCH symbols of clause 8.1.2.1. -/
@[req "REQ-38214-8.2.4.1.1-005" "REQ-38214-8.2.4.1.1-016"]
def sharedPrsOk (pssch : List Nat) (t : PrsTx) : Bool :=
  prsSlotRules t && t.symbols.all pssch.contains && prsAvoidsPscch t && prsAvoidsRs t &&
    prsAfterSci2 t && prsAfterDmrs t

/-- The number of symbols of an SL PRS (and, in a dedicated pool, its starting
symbol) is that of a configured resource. -/
@[req "REQ-38214-8.2.4.1.1-006" "REQ-38214-8.2.4.1.1-015"]
def prsResourceMatches (configured : List SlPrsResource) (dedicated : Bool) (t : PrsTx) : Bool :=
  configured.any fun r =>
    r.numSymbols == t.symbols.length && (!dedicated || t.symbols.head? == some r.startSymbol)

/-- The SL PRS of a shared pool takes the last `L` admissible symbols of the slot. -/
@[req "REQ-38214-8.2.4.1.1-012"]
def lastAdmissible (l : Nat) (admissible : List Nat) : List Nat :=
  admissible.drop (admissible.length - l)

theorem lastAdmissible_length (l : Nat) (a : List Nat) (h : l ≤ a.length) :
    (lastAdmissible l a).length = l := by
  simp only [lastAdmissible, List.length_drop]; omega

theorem lastAdmissible_subset (l : Nat) (a : List Nat) : ∀ s ∈ lastAdmissible l a, s ∈ a :=
  fun _ h => List.mem_of_mem_drop h

/-- A dedicated pool in mode 1 uses DCI format 3_2 instead of 3_0, with `PSSCH`
replaced by `SL PRS`. -/
@[req "REQ-38214-8.2.4.1.1-017" "REQ-38214-8.2.4.1.1-018" "REQ-38214-8.2.4.1.1-019"]
def mode1DciFormat (dedicatedPrsPool : Bool) : String := if dedicatedPrsPool then "3_2" else "3_0"

/-- The frequency allocation of an SL PRS: that of the PSSCH in a shared pool,
the resource blocks `sl-RB-Number` of the whole pool in a dedicated one. -/
@[req "REQ-38214-8.2.4.1.2-001" "REQ-38214-8.2.4.1.2-002"]
def prsFreqAllocation (dedicated : Bool) (psschRbs : List Nat) (poolRbNumber : Nat) : List Nat :=
  if dedicated then List.range poolRbNumber else psschRbs

/-! ### Sidelink reference signal reception (clause 8.4) -/

/-- RSRP used in mode 2: PSSCH-RSRP over the PSSCH DM-RS or PSCCH-RSRP over the
PSCCH DM-RS, as `sl-RS-ForSensing` selects. -/
inductive RsForSensing where
  | pssch
  | pscch
  deriving DecidableEq, Repr

/-- The measurement of the sensing RSRP. -/
@[req "REQ-38214-8.4.2-002" "REQ-38214-8.4.2-003" "REQ-38214-8.4.2-004" "REQ-38214-8.1.4-020"]
def sensingRsrp (s : RsForSensing) (psschRsrp pscchRsrp : Int) : Int :=
  match s with
  | .pssch => psschRsrp
  | .pscch => pscchRsrp

/-! ### SL positioning measurements (clause 8.4.4) -/

/-- Kinds of SL PRS measurement. -/
inductive PrsMeasurementKind where
  | rstd
  | rxTxTimeDiff
  | rtoa
  | aoa
  | prsRsrp
  | prsRsrpp
  deriving DecidableEq, Repr

/-- Maximum number of additional paths reported with a measurement: 8 for timing
measurements, 2 for AoA. -/
@[req "REQ-38214-8.4.4-001" "REQ-38214-8.4.4-002"]
def maxAdditionalPaths : PrsMeasurementKind → Nat
  | .aoa => 2
  | _ => 8

/-- An SL PRS measurement report with its optional information elements. -/
structure PrsReport where
  kind : PrsMeasurementKind
  value : Int
  additionalPaths : List Int := []
  arpId : Option Nat := none
  arpLocation : Option Nat := none
  resourceIds : List Nat := []
  rxTimestamp : Option Nat := none
  txTimestamp : Option Nat := none
  losIndicator : Option Bool := none
  syncSource : Option Nat := none
  cellIdentity : Option Nat := none
  timingQuality : Option Nat := none
  angleQuality : Option Nat := none
  deriving Repr

/-- Every measurement report carries an SL PRS reception timestamp, and at most
the allowed number of paths. -/
@[req "REQ-38214-8.4.4-007"]
def prsReportOk (r : PrsReport) : Bool :=
  r.rxTimestamp.isSome && decide (r.additionalPaths.length ≤ maxAdditionalPaths r.kind)

/-- The timestamp is made of the SFN or DFN and the slot number; with an SFN it
may name the cell, with a DFN the synchronisation source. -/
@[req "REQ-38214-8.4.4-009"]
structure PrsTimestamp where
  directFrame : Bool
  frame : Nat
  slot : Nat
  cellInfo : Option Nat := none
  deriving Repr

/-- A frame number (SFN or DFN) is below 1024. -/
def timestampOk (t : PrsTimestamp) : Bool := decide (t.frame < 1024)

/-- The quality metrics: timing quality for RSTD, RTOA and Rx-Tx time difference,
angle quality for AoA. -/
@[req "REQ-38214-8.4.4-021" "REQ-38214-8.4.4-022"]
def qualityFields (k : PrsMeasurementKind) : Bool × Bool :=
  match k with
  | .rstd | .rtoa | .rxTxTimeDiff => (true, false)
  | .aoa => (false, true)
  | _ => (false, false)

/-- A SL PRS request of the SCI associated with a received SL PRS is passed to
higher layers. -/
@[req "REQ-38214-8.4.4-023"]
def reportPrsRequest (requestField : Bool) : Bool := requestField

/-- With gNB or eNB synchronisation the report may carry the cell identity. -/
@[req "REQ-38214-8.4.4-014"]
def mayReportCellId (syncIsBaseStation : Bool) : Bool := syncIsBaseStation

/-- The UE uses the same antenna reference point to transmit and to receive SL PRS
during an SL Rx-Tx time difference measurement. -/
@[req "REQ-38214-8.4.4-005"]
def sameArp (txArp rxArp : Nat) : Bool := txArp == rxArp

/-- Up to `N` Rx-Tx time difference measurements for one transmission and `N`
receptions, or for one reception and `N` transmissions. -/
@[req "REQ-38214-8.4.4-010" "REQ-38214-8.4.4-011"]
def rxTxReportCountOk (n : Nat) (pairs : List (Nat × Nat)) : Bool :=
  pairs.all fun p => decide ((pairs.filter fun q => q.1 == p.1).length ≤ n ∧
    (pairs.filter fun q => q.2 == p.2).length ≤ n)

/-! ### Sidelink CSI (clause 8.5) -/

/-- A sidelink CSI report: CQI and RI, always together. -/
structure SlCsiReport where
  cqi : Fin 16
  /-- Rank indicator: 1 or 2 layers. -/
  ri : Fin 2
  deriving DecidableEq, Repr

/-- A CSI report holds both a CQI and an RI, the CQI being computed for the
reported RI; one wideband CQI is reported for one codeword over the CSI
reporting band. -/
@[req "REQ-38214-8.5.1-001" "REQ-38214-8.5.1-002" "REQ-38214-8.5.1.1-002" "REQ-38214-8.5.1.1-010"]
def slCsiReportOf (ri : Fin 2) (cqiFor : Fin 2 → Fin 16) : SlCsiReport := ⟨cqiFor ri, ri⟩

@[req "REQ-38214-8.5.1.1-001"]
theorem slCsiReportOf_conditioned (ri : Fin 2) (f : Fin 2 → Fin 16) :
    (slCsiReportOf ri f).cqi = f (slCsiReportOf ri f).ri := rfl

/-- Only wideband CQI is supported, triggered by SCI with aperiodic CSI-RS;
reporting is aperiodic. -/
@[req "REQ-38214-8.5.1.1-003" "REQ-38214-8.5.1.1-008" "REQ-38214-8.5.1.1-009"
  "REQ-38214-8.5.3-002"]
def slCsiReportingSupported (aperiodic wideband : Bool) : Bool := aperiodic && wideband

/-- An aperiodic report is triggered by an SCI 2-A, 2-C or 2-D with `CSI request`
set to 1. -/
@[req "REQ-38214-8.5.1.2-002" "REQ-38214-8.5.1.1-008"]
def csiTriggered (f : Sci2Format) (csiRequest : Bool) : Bool :=
  (f == .f2a || f == .f2c || f == .f2d) && csiRequest

theorem csiTriggered_not_2b (r : Bool) : csiTriggered .f2b r = false := rfl

/-- The CSI triggering UE may not trigger another report for the same UE and
carrier before the last slot of the ongoing one. -/
@[req "REQ-38214-8.5.1.2-001"]
def mayTriggerCsi (ongoingLastSlot : Option Nat) (slot : Nat) : Bool :=
  match ongoingLastSlot with
  | some l => decide (l ≤ slot)
  | none => true

/-- A UE is not expected to send a CSI-RS and a PT-RS that overlap. -/
@[req "REQ-38214-8.5.1.2-003"]
def csiRsPtrsOk (csiRsRes ptrsRes : List (Nat × Nat)) : Bool :=
  csiRsRes.all fun re => !ptrsRes.contains re

/-- The CQI table: the table of the PSSCH MCS table (clause 8.1.3.1) with the same
number. -/
@[req "REQ-38214-8.5.2.1.1-009" "REQ-38214-8.5.2.1.1-010" "REQ-38214-8.5.2.1.1-011"
  "REQ-38214-8.5.2.1.1-012"]
def slCqiTable : PdschMcsTable → Option Nat
  | .qam64 => some 1
  | .qam256 => some 2
  | .qam64LowSE => some 3
  | .qam1024 => none

/-- A UE is not configured with CSI-RS and the corresponding PSCCH on the same
resource element. -/
@[req "REQ-38214-8.5.2.2-003"]
def csiRsPscchOk (csiRsRes pscchRes : List (Nat × Nat)) : Bool :=
  csiRsRes.all fun re => !pscchRes.contains re

/-- CSI-RS is not received on a symbol of PSSCH DM-RS or of the second stage SCI. -/
@[req "REQ-38214-8.5.2.2-004"]
def csiRsSymbolOk (csiRsSymbols dmrsSymbols sci2Symbols : List Nat) : Bool :=
  csiRsSymbols.all fun s => !dmrsSymbols.contains s && !sci2Symbols.contains s

/-- CSI-RS is transmitted in the resource blocks of the PSSCH of the SCI that
triggers the report. -/
@[req "REQ-38214-8.5.2.2-005"]
def csiRsRbs (psschRbs : List Nat) : List Nat := psschRbs

/-- The CSI reference resource: the sidelink resource blocks that hold the CSI-RS
of the report, in the single sidelink slot of the CSI request. -/
structure SlCsiReference where
  prbs : List Nat
  slot : Nat
  pscchSymbols : Nat
  psschSymbols : Nat
  dmrsPattern : Nat
  redundancyVersion : Nat
  csiRsRe : Nat
  sci2Re : Nat
  ptrsRe : Nat
  deriving Repr

/-- The CSI reference resource of a request in slot `n`: PSCCH on 2 symbols,
PSSCH and DM-RS on `sl-LengthSymbols − 2` symbols, redundancy version 0, no REs
for CSI-RS, second stage SCI or PT-RS, and the smallest configured DM-RS symbol
count. -/
@[req "REQ-38214-8.5.2.3-002" "REQ-38214-8.5.2.3-003" "REQ-38214-8.5.2.3-006"
  "REQ-38214-8.5.2.3-007"]
def slCsiReference (csiRsPrbs : List Nat) (n lengthSymbols : Nat) (dmrsCounts : List Nat) :
    SlCsiReference :=
  { prbs := csiRsPrbs, slot := n, pscchSymbols := 2, psschSymbols := lengthSymbols - 2,
    dmrsPattern := (dmrsCounts.min?).getD 0, redundancyVersion := 0, csiRsRe := 0, sci2Re := 0,
    ptrsRe := 0 }

@[req "REQ-38214-8.5.2.3-008" "REQ-38214-8.5.2.3-009" "REQ-38214-8.5.2.3-010"
  "REQ-38214-8.5.2.3-012"]
theorem slCsiReference_assumptions (p : List Nat) (n l : Nat) (d : List Nat) :
    (slCsiReference p n l d).psschSymbols = l - 2 ∧ (slCsiReference p n l d).csiRsRe = 0 ∧
      (slCsiReference p n l d).sci2Re = 0 ∧ (slCsiReference p n l d).ptrsRe = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The reference resource assumes the smallest DM-RS symbol count of the
configured patterns. -/
@[req "REQ-38214-8.5.2.3-011"]
theorem slCsiReference_dmrs_le (p : List Nat) (n l : Nat) (d : List Nat) (x : Nat) (h : x ∈ d) :
    (slCsiReference p n l d).dmrsPattern ≤ x := by
  simp only [slCsiReference]
  cases hm : d.min? with
  | none => exact absurd (List.min?_eq_none_iff.mp hm) (by rintro rfl; cases h)
  | some m => exact (List.min?_eq_some_iff.mp hm).2 x h

/-- The precoder `W(i)` of the CQI computation maps `ν` layers to CSI-RS ports:
1 with one port, the identity with two ports. -/
@[req "REQ-38214-8.5.2.3-015" "REQ-38214-8.5.2.3-026" "REQ-38214-8.5.2.3-027"
  "REQ-38214-8.5.2.3-025"]
def slCqiPrecoder (ports : Nat) (row col : Nat) : Nat :=
  if ports = 1 then 1 else if row = col then 1 else 0

/-- One latency bound `sl-LatencyBoundCSI-Report` is configured. -/
@[req "REQ-38214-8.5.3-001"]
def csiReportInTime (latencyBound requestSlot reportSlot : Nat) : Bool :=
  decide (reportSlot ≤ requestSlot + latencyBound)

/-! ### PSSCH preparation time (clause 8.6) -/

/-- Table 8.6-1: PSSCH preparation time `N_2` in symbols. -/
@[req "REQ-38214-8.6-013" "REQ-38214-8.6-014" "REQ-38214-8.6-015" "REQ-38214-8.6-016"]
def slN2 : Fin 4 → Nat
  | 0 => 10
  | 1 => 12
  | 2 => 23
  | 3 => 36

/-- `T_proc = (N_2 + d_2,1)(2048 + 144) κ 2^−μ T_c + T_ext` with `d_2,1 = 1`,
in units of `T_c` (`κ = 64`). -/
@[req "REQ-38214-8.6-002" "REQ-38214-8.6-005" "REQ-38214-8.6-007"]
def slTproc (mu : Fin 4) (tExt : Nat) : Nat := (slN2 mu + 1) * 2192 * 64 / 2 ^ mu.val + tExt

/-- `μ` of `N_2` is the one of `(μ_DL, μ_SL)` giving the largest `T_proc`. -/
@[req "REQ-38214-8.6-002"]
def slTprocWorst (muDl muSl : Fin 4) (tExt : Nat) : Nat := max (slTproc muDl tExt) (slTproc muSl tExt)

/-- With shared spectrum in FR1 the CPE index of `T_ext` is 1 for `μ_SL = 0`, 3 for
`μ_SL = 1` and 2 for `μ_SL = 2`; otherwise `T_ext = 0`. -/
@[req "REQ-38214-8.6-003" "REQ-38214-8.6-004"]
def slTextIndex (sharedFr1 : Bool) (muSl : Fin 4) : Option Nat :=
  if !sharedFr1 then none else
    match muSl with
    | 0 => some 1
    | 1 => some 3
    | 2 => some 2
    | 3 => none

/-- The UE transmits when the first sidelink symbol of the allocation is no earlier
than the symbol `L` whose CP starts `T_proc` after the end of the scheduling
DCI; otherwise it may ignore the DCI. -/
@[req "REQ-38214-8.6-001" "REQ-38214-8.6-006" "REQ-38214-8.2.4.1-003" "REQ-38214-8.2.4.1-004"]
def mustTransmit (dciEnd tproc firstSymbolStart : Nat) : Bool :=
  decide (dciEnd + tproc ≤ firstSymbolStart)

/-- A retransmission is not scheduled earlier than `T_prep + δ` (δ = 0.5 ms) after
the last PSFCH occasion of the previous transmission (the last candidate one with
`sl-NumPSFCH-Occasions`); if it is, the UE may skip it. All times in µs. -/
@[req "REQ-38214-8.6-017" "REQ-38214-8.6-018"]
def retxUeMaySkip (psfchEnd tprep firstSymbolStart : Nat) : Bool :=
  decide (firstSymbolStart < psfchEnd + tprep + 500)

/-! ### Checks -/

#guard slTproc 0 0 = 1543168
#guard prsSlotMapOk [⟨0, 2, 2, 2⟩, ⟨2, 2, 2, 2⟩, ⟨4, 2, 2, 2⟩, ⟨6, 2, 2, 2⟩]
#guard !prsSlotMapOk [⟨0, 4, 4, 4⟩, ⟨2, 4, 4, 4⟩]
#guard lastAdmissible 2 [3, 4, 8, 9] = [8, 9]
#guard (slCsiReference [1, 2] 5 14 [3, 2]).dmrsPattern = 2

end FiveGLean.TS38214.Sidelink
