/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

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

/-- The subselection applies from the first slot after `n + 3 N_slot^{subframe,μ}` plus the
`k_mac` offset. -/
@[req "REQ-38214-5.2.1.5.1-019"]
def firstSlotOfSubselection (n mu kmacSlots : Nat) : Nat := n + 3 * 2 ^ mu + kmacSlots + 1

/-! ### Restrictions on requests -/

/-- At most one DCI with a non-zero CSI request per slot per cell, and at most one aperiodic
report request per slot per cell: the slots of the requests are distinct. -/
@[req "REQ-38214-5.2.1.5.1-004" "REQ-38214-5.2.1.5.1-007"]
def onePerSlot (requests : List (Nat × Nat)) : Prop := requests.Nodup

/-- The reference subcarrier spacing across numerologies: the minimum of the PDCCH, PUSCH and
triggered CSI-RS spacings (as SCS configurations `μ`). -/
@[req "REQ-38214-5.2.1.5.1-129" "REQ-38214-5.2.1.5.1-130" "REQ-38214-5.2.1.5.1-131"
  "REQ-38214-5.2.1.5.1-134"]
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

/-! ### Triggering offset -/

/-- The triggering offset is fixed to zero when no minimum scheduling offset is configured and no
associated trigger state has `qcl-Type = 'typeD'`; otherwise it is the configured
`aperiodicTriggeringOffset`. -/
@[req "REQ-38214-5.2.1.5.1-056" "REQ-38214-5.2.1.5.1-058" "REQ-38214-5.2.1.5.1-112"]
def triggeringOffset (minOffsetConfigured typeD : Bool) (configured : Nat) : Nat :=
  if !minOffsetConfigured && !typeD then 0 else configured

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

/-- The CSI-IM offset follows the channel measurement resources: for Release 18 Doppler the
resource with the lowest ID, for the Release 19 codebooks those without
`additionalOneSlotOffset`. -/
@[req "REQ-38214-5.2.1.5.1-060" "REQ-38214-5.2.1.5.1-061"]
def csiImOffset (rel19 : Bool) (resources : List (Nat × Nat × Bool)) : Option Nat :=
  if rel19 then (resources.find? (fun r => !r.2.2)).map (fun r => r.2.1)
  else
    (resources.foldl (fun (best : Option (Nat × Nat × Bool)) r =>
      match best with
      | some b => if r.1 < b.1 then some r else some b
      | none => some r) none).map (fun r => r.2.1)

/-- The aperiodic CSI-RS is not transmitted before the symbols of its triggering DCI; with two
linked PDCCH candidates not before the start of the later starting one. -/
@[req "REQ-38214-5.2.1.5.1-065" "REQ-38214-5.2.1.5.1-069"]
def notBeforeDci (dciStarts : List Nat) (csiRsFirstSymbol : Nat) : Bool :=
  dciStarts.all (fun s => decide (s ≤ csiRsFirstSymbol))

/-! ### Beam switching threshold -/

/-- `2^{max(0, μ - 3)}`. -/
def fr2Scale (muCsiRs : Nat) : Nat := 2 ^ (muCsiRs - 3)

/-- The capability values that determine the threshold. -/
structure BeamCapability where
  /-- `beamSwitchTiming`, one of `{14, 28, 48} · 2^{max(0, μ - 3)}` or larger. -/
  timing : Nat
  /-- `beamSwitchTiming-r16`, if reported. -/
  timingR16 : Option Nat
  enableBeamSwitchTiming : Bool
  deriving DecidableEq, Repr

/-- The threshold for a CSI-RS resource set without `trs-Info`: the reported value without
`enableBeamSwitchTiming`, `48 · 2^{max(0, μ - 3)}` or `beamSwitchTiming-r16` with it, the latter
when the set has `repetition = 'on'`. -/
@[req "REQ-38214-5.2.1.5.1-023" "REQ-38214-5.2.1.5.1-045"]
def threshold (c : BeamCapability) (repetitionOn : Bool) (muCsiRs : Nat) : Nat :=
  match c.timingR16, c.enableBeamSwitchTiming with
  | some t, true => if repetitionOn then t else 48 * fr2Scale muCsiRs
  | _, _ => c.timing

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

/-- The offset is below the threshold (both in CSI-RS symbols); with different numerologies the
threshold grows by `d · 2^{μ_CSIRS} / 2^{μ_PDCCH}`, compared without rounding. -/
@[req "REQ-38214-5.2.1.5.1-087" "REQ-38214-5.2.1.5.1-088" "REQ-38214-5.2.1.5.1-089"
  "REQ-38214-5.2.1.5.1-096"]
def belowThreshold (offset thr d muPdcch muCsiRs : Nat) : Bool :=
  if muPdcch = muCsiRs then decide (offset < thr)
  else decide (offset * 2 ^ muPdcch < thr * 2 ^ muPdcch + d * 2 ^ muCsiRs)

theorem belowThreshold_mono (o1 o2 thr d a b : Nat) (h : o1 ≤ o2)
    (hb : belowThreshold o2 thr d a b = true) : belowThreshold o1 thr d a b = true := by
  unfold belowThreshold at hb ⊢
  split at hb
  · rename_i e
    rw [ite_eq_left e]
    simp only [decide_eq_true_eq] at hb ⊢
    omega
  · rename_i e
    rw [ite_eq_right e]
    simp only [decide_eq_true_eq] at hb ⊢
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ h) hb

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
of the PDCCH; when the CSI-RS carrier has the larger subcarrier spacing, no earlier than the first
symbol of the first CSI-RS carrier slot starting that late. Times are in a common unit; `slot` is
the CSI-RS carrier slot length. -/
@[req "REQ-38214-5.2.1.5.1-118" "REQ-38214-5.2.1.5.1-119" "REQ-38214-5.2.1.5.1-120"]
def measurable (csiRsLarger : Bool) (pdcchEnd nSymbols symbolLength slot csiRsStart : Nat) : Bool :=
  let ready := pdcchEnd + nSymbols * symbolLength
  if csiRsLarger && slot ≠ 0 then decide ((ready + slot - 1) / slot * slot ≤ csiRsStart)
  else decide (ready ≤ csiRsStart)

/-! ### Default QCL below the threshold -/

/-- Configuration that selects the default QCL source. -/
structure QclContext where
  perCoresetPoolIndex : Bool
  twoDefaultTci : Bool
  /-- `sfnSchemePdcch` with two TCI states activated for the CORESET. -/
  sfnTwoTci : Bool
  /-- Another DL signal with an indicated TCI state in the same symbols. -/
  otherSignal : Bool
  unifiedTci : Bool
  coresetConfigured : Bool
  /-- The indicated TCI state has a PCI other than the serving cell's. -/
  indicatedOtherPci : Bool
  defaultBeamForCcs : Bool
  deriving DecidableEq, Repr

/-- The source of the QCL assumption of the aperiodic CSI-RS. -/
inductive QclSource where
  /-- The other DL signal in the same symbols. -/
  | otherSignal
  /-- The lowest-ID CORESET of the same `coresetPoolIndex` in the latest monitored slot. -/
  | coresetSamePool
  /-- First TCI state of the lowest codepoint with two TCI states. -/
  | lowestTwoTciCodepoint
  /-- The first (or single) TCI state of the lowest CORESET of the latest slot. -/
  | coresetFirstTci
  /-- The lowest-ID CORESET in the latest monitored slot. -/
  | lowestCoreset
  /-- The indicated unified TCI state. -/
  | indicatedTci
  /-- The lowest-ID activated TCI state applicable to PDSCH. -/
  | lowestPdschTci
  | none
  deriving DecidableEq, Repr

/-- The priority of the default QCL rules of clause 5.2.1.5.1. -/
@[req "REQ-38214-5.2.1.5.1-024" "REQ-38214-5.2.1.5.1-027" "REQ-38214-5.2.1.5.1-028"
  "REQ-38214-5.2.1.5.1-032"]
def defaultSource (c : QclContext) : QclSource :=
  if c.perCoresetPoolIndex then
    if c.otherSignal then .otherSignal else .coresetSamePool
  else if c.twoDefaultTci then
    if c.otherSignal then .otherSignal else .lowestTwoTciCodepoint
  else if c.sfnTwoTci then
    if c.otherSignal then .otherSignal else .coresetFirstTci
  else if c.otherSignal then .otherSignal
  else if !c.unifiedTci then
    if c.coresetConfigured then .lowestCoreset
    else if c.defaultBeamForCcs then .lowestPdschTci else .none
  else if c.indicatedOtherPci then
    if c.coresetConfigured then .lowestCoreset
    else if c.defaultBeamForCcs then .lowestPdschTci else .none
  else .indicatedTci

/-- Another DL signal in the same symbols always decides the QCL assumption. -/
@[req "REQ-38214-5.2.1.5.1-025" "REQ-38214-5.2.1.5.1-029" "REQ-38214-5.2.1.5.1-034"
  "REQ-38214-5.2.1.5.1-038"]
theorem defaultSource_other (c : QclContext) (h : c.otherSignal = true) :
    defaultSource c = .otherSignal := by
  unfold defaultSource
  simp [h]

@[req "REQ-38214-5.2.1.5.1-033" "REQ-38214-5.2.1.5.1-036" "REQ-38214-5.2.1.5.1-037"
  "REQ-38214-5.2.1.5.1-040"]
theorem defaultSource_coreset (c : QclContext) (h1 : c.perCoresetPoolIndex = false)
    (h2 : c.twoDefaultTci = false) (h3 : c.otherSignal = false) (hc : c.coresetConfigured = true)
    (hu : c.unifiedTci = false) :
    defaultSource c = if c.sfnTwoTci then .coresetFirstTci else .lowestCoreset := by
  unfold defaultSource
  simp [h1, h2, h3, hc, hu]

/-- With a unified TCI framework: a serving-cell PCI gives the indicated state, another PCI the
CORESET. -/
@[req "REQ-38214-5.2.1.5.1-041" "REQ-38214-5.2.1.5.1-043" "REQ-38214-5.2.1.5.1-044"]
theorem defaultSource_unified (c : QclContext) (h1 : c.perCoresetPoolIndex = false)
    (h2 : c.twoDefaultTci = false) (h3 : c.otherSignal = false) (h4 : c.sfnTwoTci = false)
    (hu : c.unifiedTci = true) (hc : c.coresetConfigured = true) :
    defaultSource c = if c.indicatedOtherPci then .lowestCoreset else .indicatedTci := by
  unfold defaultSource
  simp [h1, h2, h3, h4, hu, hc]

/-- In a band with several carriers whose aperiodic CSI-RSs differ in `QCL-TypeD`, the one of the
lowest carrier index applies to all. -/
@[req "REQ-38214-5.2.1.5.1-042"]
def bandTypeD (carriers : List (Nat × Nat)) : Option Nat :=
  match (carriers.map Prod.fst).min? with
  | some lowest => (carriers.find? (fun c => c.1 == lowest)).map Prod.snd
  | Option.none => Option.none

/-! ### Two indicated TCI states -/

/-- Which of the two indicated TCI states applies to the CSI-RS. -/
inductive Indicated where
  | first
  | second
  | fromOtherSignal
  deriving DecidableEq, Repr

/-- With two indicated TCI states and an offset below the threshold: without another DL signal,
the configured one in FR1 or with the capability, else the first; with another DL signal, the
configured one if two such signals apply both states, else the other signal's assumption. -/
@[req "REQ-38214-5.2.1.5.1-073" "REQ-38214-5.2.1.5.1-074" "REQ-38214-5.2.1.5.1-075"
  "REQ-38214-5.2.1.5.1-078"]
def twoIndicated (configuredSecond fr1OrCapability otherSignal twoSignals : Bool) : Indicated :=
  let configured := if configuredSecond then Indicated.second else Indicated.first
  if !otherSignal then
    if fr1OrCapability then configured else .first
  else if fr1OrCapability && twoSignals then configured
  else .fromOtherSignal

/-- With `coresetPoolIndex` values, the indicated states of pool 0 and 1 are the first and the
second; without the capability in FR2 the pool 0 state applies. -/
@[req "REQ-38214-5.2.1.5.1-071" "REQ-38214-5.2.1.5.1-081" "REQ-38214-5.2.1.5.1-082"
  "REQ-38214-5.2.1.5.1-084"]
def poolIndexState (configuredSecond fr1OrCapability : Bool) : Nat :=
  if fr1OrCapability && configuredSecond then 1 else 0

/-! ### Tests -/

example : requestedState 2 3 [] 1 = some 0 := by decide
example : requestedState 2 8 [5, 6, 7] 2 = some 6 := by decide
example : threshold ⟨28, some 40, true⟩ false 3 = 48 := by decide
example : belowThreshold 35 28 8 2 3 = true := by decide
example : measurable true 100 5 2 14 112 = true := by decide
example : bandTypeD [(3, 7), (1, 9)] = some 9 := by decide

end FiveGLean.TS38214.CsiAperiodic
