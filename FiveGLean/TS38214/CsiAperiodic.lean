/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38214.CsiQclSignals

/-!
# TS 38.214 clause 5.2.1.5.1: aperiodic CSI triggering

* The CSI request field and its mapping to trigger states.
* The restrictions on CSI requests and on triggering offsets.
* The beam switching threshold of aperiodic CSI-RS and the default QCL source below it,
  including the case of different numerologies of PDCCH and CSI-RS.
-/

namespace FiveGLean.TS38214.CsiAperiodic

/-! ### The CSI request field -/

/-- Codepoints other than zero of a CSI request field of `N_TS ≤ 6` bits. -/
def usableCodepoints (nTs : Nat) : Nat := 2 ^ nTs - 1

/-- The trigger state (index into the configured list) a codepoint requests. With more states
than codepoints the MAC CE subselection gives the mapping. -/
@[req "REQ-38214-5.2.1.5.1-016" "REQ-38214-5.2.1.5.1-017" "REQ-38214-5.2.1.5.1-020"
  "REQ-38214-5.2.1.5.1-054"]
def requestedState (nTs configured : Nat) (subselection : List Nat) (codepoint : Nat) :
    Option Nat :=
  if codepoint = 0 then none
  else if configured ≤ usableCodepoints nTs then
    if codepoint - 1 < configured then some (codepoint - 1) else none
  else subselection[codepoint - 1]?

/-- With all bits zero no CSI is requested. -/
@[req "REQ-38214-5.2.1.5.1-017"]
theorem requestedState_zero (n c : Nat) (s : List Nat) : requestedState n c s 0 = none := rfl

/-- When every configured state has a codepoint, codepoint 1 requests the first state and
different codepoints request different states. -/
@[req "REQ-38214-5.2.1.5.1-054"]
theorem requestedState_direct (n c k : Nat) (s : List Nat) (h : c ≤ usableCodepoints n)
    (hk : k < c) : requestedState n c s (k + 1) = some k := by
  unfold requestedState
  rw [ite_eq_right (Nat.succ_ne_zero k), ite_eq_left h]
  simp [hk]

/-- More than `2^{N_TS} - 1` configured states need the subselection indication. -/
@[req "REQ-38214-5.2.1.5.1-018"]
def needsSubselection (nTs configured : Nat) : Bool := decide (usableCodepoints nTs < configured)

/-- The subselection applies from the first slot after
`n + 3 N_slot^{subframe,μ} + (2^μ / 2^{μ_Kmac}) · k_mac`, with `k_mac` zero without `K-Mac`. -/
@[req "REQ-38214-5.2.1.5.1-019"]
def firstSlotOfSubselection (n mu muKmac : Nat) (kMac : Option Nat) : Nat :=
  n + 3 * 2 ^ mu + 2 ^ mu * kMac.getD 0 / 2 ^ muKmac + 1

/-! ### Restrictions on requests -/

/-- A DCI with a non-zero CSI request field and the report it triggers. Slots are time spans
`(start, end)`. -/
structure ApCsiTrigger where
  cell : Nat
  dciSlot : Nat × Nat
  reportSlot : Nat × Nat
  deriving DecidableEq, Repr

/-- At most one DCI with a non-zero CSI request field per slot per cell. -/
@[req "REQ-38214-5.2.1.5.1-004"]
def oneDciPerSlot (triggers : List ApCsiTrigger) : Prop :=
  triggers.Pairwise fun a b => ¬(a.cell = b.cell ∧ a.dciSlot = b.dciSlot)

/-- At most one aperiodic CSI report request for transmission in a slot per cell. -/
@[req "REQ-38214-5.2.1.5.1-007"]
def oneReportPerSlot (triggers : List ApCsiTrigger) : Prop :=
  triggers.Pairwise fun a b => ¬(a.cell = b.cell ∧ a.reportSlot = b.reportSlot)

/-- Two time spans do not overlap. -/
def Apart (a b : Nat × Nat) : Prop := a.2 ≤ b.1 ∨ b.2 ≤ a.1

/-- Within a cell group, no two such DCIs are received in overlapping slots. -/
@[req "REQ-38214-5.2.1.5.1-005"]
def dciSlotsApart (cellGroup : List ApCsiTrigger) : Prop :=
  cellGroup.Pairwise fun a b => Apart a.dciSlot b.dciSlot

/-- Within a cell group, no report is requested in a slot overlapping the slot of another
aperiodic CSI report. -/
@[req "REQ-38214-5.2.1.5.1-008"]
def reportSlotsApart (cellGroup : List ApCsiTrigger) : Prop :=
  cellGroup.Pairwise fun a b => Apart a.reportSlot b.reportSlot

/-- The reference subcarrier spacing across numerologies: the minimum of the PDCCH, PUSCH and
triggered CSI-RS spacings (as SCS configurations `μ`). -/
def referenceMu (pdcch pusch : Nat) (csiRs : List Nat) : Nat :=
  csiRs.foldl min (min pdcch pusch)

theorem referenceMu_le (pdcch pusch : Nat) (l : List Nat) :
    referenceMu pdcch pusch l ≤ pdcch ∧ referenceMu pdcch pusch l ≤ pusch := by
  have h : ∀ (l : List Nat) (a : Nat), l.foldl min a ≤ a := by
    intro l
    induction l with
    | nil => intro a; exact Nat.le_refl a
    | cons x xs ih =>
      intro a
      exact Nat.le_trans (ih _) (Nat.min_le_left a x)
  exact ⟨Nat.le_trans (h l _) (Nat.min_le_left _ _), Nat.le_trans (h l _) (Nat.min_le_right _ _)⟩

/-- At most one request per reference slot across the cell group: `times` are instants in units
of 1/64 ms from a slot boundary of the cell defining the reference slot. -/
def onePerReferenceSlot (mu : Nat) (times : List Nat) : Bool :=
  decide (times.map (· / 2 ^ (6 - mu))).Nodup

/-- At most one CSI request (DCI) per reference slot, whose beginning follows the PDCCH cell. -/
@[req "REQ-38214-5.2.1.5.1-131"]
def dciPerReferenceSlot (pdcch pusch : Nat) (csiRs : List Nat) (dciTimesInPdcchCell : List Nat) :
    Bool :=
  onePerReferenceSlot (referenceMu pdcch pusch csiRs) dciTimesInPdcchCell

/-- At most one CSI request for transmission per reference slot, whose beginning follows the
PUSCH cell. -/
@[req "REQ-38214-5.2.1.5.1-134"]
def reportPerReferenceSlot (pdcch pusch : Nat) (csiRs : List Nat)
    (reportTimesInPuschCell : List Nat) : Bool :=
  onePerReferenceSlot (referenceMu pdcch pusch csiRs) reportTimesInPuschCell

/-! ### Triggering offset -/

/-- The triggering offset is fixed to zero when PDCCH and CSI-RS have the same numerology, no
minimum scheduling offset is configured and no associated trigger state has
`qcl-Type = 'typeD'`; otherwise it is the configured one, including with different numerologies. -/
@[req "REQ-38214-5.2.1.5.1-058" "REQ-38214-5.2.1.5.1-112"]
def triggeringOffset (differentNumerology minOffsetConfigured typeD : Bool)
    (configured : Nat) : Nat :=
  if !differentNumerology && !minOffsetConfigured && !typeD then 0 else configured

/-- With a minimum scheduling offset restriction, the offset may not be smaller than it. -/
@[req "REQ-38214-5.2.1.5.1-066"]
def offsetAllowed (k0Min : Option Nat) (offset : Nat) : Bool :=
  match k0Min with
  | some k => decide (k ≤ offset)
  | none => true

/-- The interference NZP CSI-RS has the triggering offset of the channel measurement one. -/
@[req "REQ-38214-5.2.1.5.1-067"]
def interferenceOffsetsAllowed (channel interference : List Nat) : Bool :=
  channel == interference

/-- The codebooks that determine which NZP CSI-RS resource a CSI-IM follows. -/
inductive ImFollows where
  /-- `typeI-SinglePanel-r19`, `typeI-MultiPanel-r19`, `eTypeII-r19`, `valueOfN-r19` or
  `typeII-Doppler-r19`. -/
  | release19
  /-- `typeII-Doppler-r18` or `typeII-Doppler-PortSelection-r18`. -/
  | dopplerR18
  deriving DecidableEq, Repr

/-- An aperiodic NZP CSI-RS resource for channel measurement. `additionalSlot` stands for
`additionalOneSlotOffset`, or for a resource group with `additionalOneSlotOffsetDoppler`. -/
structure CmResource where
  resourceId : Nat
  offset : Nat
  additionalSlot : Bool
  deriving DecidableEq, Repr

/-- The triggering offset of an aperiodic CSI-IM resource: for the Release 19 codebooks that of
the resources without the additional slot, for Release 18 Doppler that of the resource with the
lowest ID. -/
@[req "REQ-38214-5.2.1.5.1-060" "REQ-38214-5.2.1.5.1-061"]
def csiImOffset (codebook : ImFollows) (resources : List CmResource) : Option Nat :=
  match codebook with
  | .release19 => (resources.find? (fun r => !r.additionalSlot)).map (·.offset)
  | .dopplerR18 =>
    (resources.find? fun r => resources.all fun s => decide (r.resourceId ≤ s.resourceId)).map
      (·.offset)

/-- One of the PDCCH candidates carrying the triggering DCI, by its first and last symbol. -/
structure PdcchCandidate where
  firstSymbol : Nat
  lastSymbol : Nat
  deriving DecidableEq, Repr

/-- The scheduling offset from the last symbol of the triggering PDCCH to the first symbol of the
aperiodic CSI-RS, from the candidate that ends later; `none` when the CSI-RS starts before a
candidate does, which the UE does not expect. -/
@[req "REQ-38214-5.2.1.5.1-065" "REQ-38214-5.2.1.5.1-069"]
def schedulingOffset (candidates : List PdcchCandidate) (csiRsFirstSymbol : Nat) : Option Nat :=
  if candidates.all (fun p => decide (p.firstSymbol ≤ csiRsFirstSymbol)) then
    (candidates.map (·.lastSymbol)).max?.map (csiRsFirstSymbol - ·)
  else none

/-! ### Beam switching threshold -/

/-- The QCL rule that applies to the aperiodic CSI-RS. -/
inductive ApQclRule where
  /-- The indicated TCI states of the CSI triggering state. -/
  | indicatedStates
  /-- The default assumptions below the threshold. -/
  | defaultRules
  deriving DecidableEq, Repr

/-- At or above its beam switching threshold (with `d` for different numerologies) the indicated
TCI states apply; below it the default rules, for a resource set without `trs-Info`. -/
@[req "REQ-38214-5.2.1.5.1-023" "REQ-38214-5.2.1.5.1-045" "REQ-38214-5.2.1.5.1-089"
  "REQ-38214-5.2.1.5.1-096"]
def apQclRule (c : CsiQclSignals.Capability) (scale : Nat) (set : CsiQclSignals.SetKind)
    (offset d muPdcch muCsiRs : Nat) : Option ApQclRule :=
  if CsiQclSignals.reachesThreshold c scale set offset d muPdcch muCsiRs then
    some .indicatedStates
  else if set = .trs then none
  else some .defaultRules

/-- A larger scheduling offset keeps the indicated TCI states. -/
theorem apQclRule_mono (c : CsiQclSignals.Capability) (scale : Nat)
    (set : CsiQclSignals.SetKind) (o1 o2 d a b : Nat) (h : o1 ≤ o2)
    (h1 : apQclRule c scale set o1 d a b = some .indicatedStates) :
    apQclRule c scale set o2 d a b = some .indicatedStates := by
  have mono : CsiQclSignals.reachesThreshold c scale set o1 d a b = true →
      CsiQclSignals.reachesThreshold c scale set o2 d a b = true := by
    simp only [CsiQclSignals.reachesThreshold, decide_eq_true_eq]
    exact fun k => Nat.le_trans k (Nat.mul_le_mul_right _ h)
  unfold apQclRule at h1 ⊢
  by_cases hr : CsiQclSignals.reachesThreshold c scale set o1 d a b = true
  · rw [ite_eq_left (mono hr)]
  · rw [ite_eq_right hr] at h1
    split at h1 <;> simp at h1

/-- Table 5.2.1.5.1a-1: the additional beam switching delay `d` in PDCCH symbols; for `μ = 5`
the UE reports 56 or 112. -/
@[req "REQ-38214-5.2.1.5.1-097" "REQ-38214-5.2.1.5.1-106" "REQ-38214-5.2.1.5.1-108"
  "REQ-38214-5.2.1.5.1-110"]
def additionalDelay (muPdcch : Nat) (reported : Nat) : Option Nat :=
  match muPdcch with
  | 0 | 1 => some 8
  | 2 => some 14
  | 3 => some 28
  | 5 => if reported = 56 ∨ reported = 112 then some reported else none
  | _ => none

/-- Table 5.2.1.5.1a: the minimum number `N_csirs` of PDCCH symbols before a cross-carrier
aperiodic CSI-RS can be measured. -/
@[req "REQ-38214-5.2.1.5.1-123" "REQ-38214-5.2.1.5.1-124" "REQ-38214-5.2.1.5.1-126"
  "REQ-38214-5.2.1.5.1-127"]
def nCsiRs : Nat → Option Nat
  | 0 => some 4
  | 1 => some 5
  | 2 => some 10
  | 3 => some 14
  | 5 => some 56
  | 6 => some 112
  | _ => none

/-- The CSI-RS can be measured if it starts no earlier than `N_csirs` PDCCH symbols after the end
of the PDCCH, of two candidates the one ending later; when the CSI-RS carrier has the larger
subcarrier spacing, no earlier than the first symbol of the first CSI-RS carrier slot starting
that late. Times are in a common unit; `slot` is the CSI-RS carrier slot length. -/
@[req "REQ-38214-5.2.1.5.1-118" "REQ-38214-5.2.1.5.1-119" "REQ-38214-5.2.1.5.1-120"]
def measurable (csiRsLarger : Bool) (candidateEnds : List Nat)
    (nSymbols symbolLength slot csiRsStart : Nat) : Bool :=
  let ready := candidateEnds.foldl max 0 + nSymbols * symbolLength
  if csiRsLarger && slot ≠ 0 then decide ((ready + slot - 1) / slot * slot ≤ csiRsStart)
  else decide (ready ≤ csiRsStart)

/-! ### Default QCL below the threshold -/

/-- A CORESET with a monitored search space in a slot, with its activated TCI states. -/
structure MonitoredCoreset where
  slot : Nat
  coresetId : Nat
  pool : Nat
  tciStates : List Nat
  deriving DecidableEq, Repr

/-- The CORESET with the lowest `controlResourceSetId` in the latest slot. -/
def lowestInLatestSlot (coresets : List MonitoredCoreset) : Option MonitoredCoreset :=
  let latest := coresets.filter fun c => coresets.all fun d => decide (d.slot ≤ c.slot)
  latest.find? fun c => latest.all fun d => decide (c.coresetId ≤ d.coresetId)

/-- What determines the default QCL assumption of an aperiodic CSI-RS. -/
structure QclContext where
  /-- `enableDefaultTCI-StatePerCoresetPoolIndex`. -/
  perPoolDefault : Bool
  /-- The `coresetPoolIndex` values of the CORESETs of `PDCCH-Config`. -/
  coresetPools : List Nat
  /-- `coresetPoolIndex` of the triggering PDCCH. -/
  triggerPool : Nat
  /-- `enableTwoDefaultTCI-States`. -/
  twoDefaultTci : Bool
  /-- The TCI states of the codepoints applicable to PDSCH in the active BWP, by codepoint. -/
  codepoints : List (List Nat)
  /-- `sfnSchemePdcch` set to `'sfnSchemeA'` or `'sfnSchemeB'`. -/
  sfnPdcch : Bool
  /-- The monitored CORESETs of the active BWP. -/
  coresets : List MonitoredCoreset
  /-- The TCI states of another DL signal with an indicated TCI state in the same symbols. -/
  otherSignal : Option (List Nat)
  /-- `dl-OrJointTCI-StateList` is provided. -/
  unifiedTci : Bool
  indicatedState : Nat
  /-- The indicated TCI state has a PCI other than the serving cell's. -/
  indicatedOtherPci : Bool
  /-- `enableDefaultBeamForCCS` or `enabledDefaultBeamForMultiCellScheduling`. -/
  defaultBeamForCcs : Bool
  /-- The activated TCI states applicable to PDSCH in the active BWP. -/
  activatedPdschStates : List Nat
  deriving DecidableEq, Repr

/-- With a default per `coresetPoolIndex`: another DL signal, else the lowest CORESET of the pool
of the triggering PDCCH in the latest slot that has one. -/
@[req "REQ-38214-5.2.1.5.1-025" "REQ-38214-5.2.1.5.1-027"]
def samePoolDefault (c : QclContext) : Option Nat :=
  match c.otherSignal with
  | some states => states.head?
  | none => (lowestInLatestSlot (c.coresets.filter fun s => s.pool == c.triggerPool)).bind
      (·.tciStates.head?)

/-- With two default TCI states: another DL signal (the first state of a PDSCH with two), else the
first state of the lowest codepoint with two states. -/
@[req "REQ-38214-5.2.1.5.1-029" "REQ-38214-5.2.1.5.1-031" "REQ-38214-5.2.1.5.1-032"]
def twoStatesDefault (c : QclContext) : Option Nat :=
  match c.otherSignal with
  | some states => states.head?
  | none => (c.codepoints.find? fun s => s.length == 2).bind List.head?

/-- With an SFN PDCCH scheme: another DL signal, else the first TCI state (the single one if only
one is activated) of the lowest CORESET of the latest slot. -/
@[req "REQ-38214-5.2.1.5.1-034" "REQ-38214-5.2.1.5.1-036" "REQ-38214-5.2.1.5.1-037"]
def sfnDefault (c : QclContext) : Option Nat :=
  match c.otherSignal with
  | some states => states.head?
  | none => (lowestInLatestSlot c.coresets).bind (·.tciStates.head?)

/-- With `enableDefaultBeamForCCS`, the lowest-ID activated TCI state applicable to PDSCH. -/
@[req "REQ-38214-5.2.1.5.1-044"]
def beamFallback (c : QclContext) : Option Nat :=
  if c.defaultBeamForCcs then c.activatedPdschStates.min? else none

/-- The remaining cases: another DL signal; without a unified TCI state or with one of another
PCI, the lowest CORESET of the latest slot; with one of the serving cell's PCI, that state. -/
@[req "REQ-38214-5.2.1.5.1-038" "REQ-38214-5.2.1.5.1-040" "REQ-38214-5.2.1.5.1-041"
  "REQ-38214-5.2.1.5.1-043"]
def generalDefault (c : QclContext) : Option Nat :=
  match c.otherSignal with
  | some states => states.head?
  | none =>
    if c.unifiedTci && !c.indicatedOtherPci then some c.indicatedState
    else match lowestInLatestSlot c.coresets with
      | some coreset => coreset.tciStates.head?
      | none => beamFallback c

/-- The default QCL rules of clause 5.2.1.5.1 in their order of priority. -/
@[req "REQ-38214-5.2.1.5.1-024" "REQ-38214-5.2.1.5.1-028" "REQ-38214-5.2.1.5.1-033"]
def defaultApTci (c : QclContext) : Option Nat :=
  if c.perPoolDefault && decide (c.coresetPools.eraseDups.length = 2) then samePoolDefault c
  else if c.twoDefaultTci && c.codepoints.any (fun s => s.length == 2) then twoStatesDefault c
  else if c.sfnPdcch && !c.twoDefaultTci &&
      (lowestInLatestSlot c.coresets).any (fun s => s.tciStates.length == 2) then sfnDefault c
  else generalDefault c

/-- Another DL signal in the same symbols decides in every case. -/
theorem defaultApTci_other (c : QclContext) (states : List Nat)
    (h : c.otherSignal = some states) : defaultApTci c = states.head? := by
  simp [defaultApTci, samePoolDefault, twoStatesDefault, sfnDefault, generalDefault, h]

/-- In a band with several carriers whose aperiodic CSI-RSs differ in `QCL-TypeD`, the one of the
lowest carrier index applies to all. -/
@[req "REQ-38214-5.2.1.5.1-042"]
def bandTypeD (carriers : List (Nat × Nat)) : Option Nat :=
  match (carriers.map Prod.fst).min? with
  | some lowest => (carriers.find? (fun c => c.1 == lowest)).map Prod.snd
  | Option.none => Option.none

/-! ### Two indicated TCI states -/

/-- Which of the two indicated TCI states, or other QCL, applies to the CSI-RS. -/
inductive Indicated where
  | first
  | second
  | fromOtherSignal
  deriving DecidableEq, Repr

/-- With two `coresetPoolIndex` values the first and second indicated states are those of pool 0
and pool 1. -/
@[req "REQ-38214-5.2.1.5.1-071"]
def indicatedPool (twoPoolValues : Bool) : Indicated → Option Nat
  | .first => if twoPoolValues then some 0 else none
  | .second => if twoPoolValues then some 1 else none
  | .fromOtherSignal => none

/-- Without another DL signal: the configured state in FR1 or with `defaultQCL-TwoTCI` in FR2,
else the first. -/
@[req "REQ-38214-5.2.1.5.1-073" "REQ-38214-5.2.1.5.1-074" "REQ-38214-5.2.1.5.1-075"]
def twoTciNoSignal (fr1OrDefaultQclTwoTci : Bool) (configured : Indicated) : Indicated :=
  if fr1OrDefaultQclTwoTci then configured else .first

/-- With another DL signal: the configured state if a PDSCH applies both indicated states in the
same symbols, else the QCL of the other signal. -/
@[req "REQ-38214-5.2.1.5.1-076" "REQ-38214-5.2.1.5.1-078"]
def twoTciWithSignal (pdschAppliesBoth : Bool) (configured : Indicated) : Indicated :=
  if pdschAppliesBoth then configured else .fromOtherSignal

/-- Per `coresetPoolIndex`, without another DL signal: the configured state in FR1 or with
`defaultQCL-PerCORESETPoolIndex` in FR2, else that of pool 0. -/
@[req "REQ-38214-5.2.1.5.1-081" "REQ-38214-5.2.1.5.1-082"]
def perPoolNoSignal (fr1OrDefaultQclPerPool : Bool) (configured : Indicated) : Indicated :=
  if fr1OrDefaultQclPerPool then configured else .first

/-- Per `coresetPoolIndex`, with other DL signals: the configured state if two of them apply the
first and the second indicated states (FR1 or with the capability), else their QCL. -/
@[req "REQ-38214-5.2.1.5.1-084" "REQ-38214-5.2.1.5.1-085"]
def perPoolWithSignal (fr1OrDefaultQclPerPool : Bool) (appliedByOthers : List Indicated)
    (configured : Indicated) : Indicated :=
  if fr1OrDefaultQclPerPool && appliedByOthers.contains .first &&
      appliedByOthers.contains .second then configured
  else .fromOtherSignal

/-! ### Tests -/

example : requestedState 2 3 [] 1 = some 0 := by decide
example : requestedState 2 8 [5, 6, 7] 2 = some 6 := by decide
example : apQclRule ⟨28, some 224, true⟩ 1 .repetitionOff 48 0 1 1 = some .indicatedStates := by
  decide
example : apQclRule ⟨28, none, false⟩ 1 .plain 35 8 2 3 = some .defaultRules := by decide
example : schedulingOffset [⟨0, 1⟩, ⟨4, 5⟩] 20 = some 15 := by decide
example : measurable true [60, 100] 5 2 14 112 = true := by decide
example : bandTypeD [(3, 7), (1, 9)] = some 9 := by decide
example : (lowestInLatestSlot [⟨1, 0, 0, [1]⟩, ⟨2, 5, 0, [2]⟩, ⟨2, 3, 0, [3]⟩]).map (·.tciStates)
    = some [3] := by decide

end FiveGLean.TS38214.CsiAperiodic
