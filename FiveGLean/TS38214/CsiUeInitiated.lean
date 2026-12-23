/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.214 clause 5.2.1.5.4.1: UE-initiated beam reporting

Event instances for `event1`, `event2` and `event7`, the event instance counter with its
detection time window, the UEIRI transmission and the content of the CSI report that follows.

L1-RSRP values and thresholds are integers in one common unit (for example dBm steps). "An
eventThreshold greater than" is read as "greater by at least the threshold".
-/

namespace FiveGLean.TS38214.CsiUeInitiated

/-! ### Event instances -/

inductive EventType where
  | event1 | event2 | event7
  deriving DecidableEq, Repr

/-- `event2`: the candidate is at least a threshold above the beam of the indicated TCI state. -/
@[req "REQ-38214-5.2.1.5.4.1-018"]
def event2Instance (candidate current threshold : Int) : Bool :=
  decide (current + threshold ≤ candidate)

/-- `event1`: the beam of the indicated TCI state is below `event1Threshold`. -/
@[req "REQ-38214-5.2.1.5.4.1-030" "REQ-38214-5.2.1.5.4.1-033"]
def event1Instance (current threshold : Int) : Bool := decide (current < threshold)

/-- The `q`-th highest value (`q ≥ 1`) of the activated TCI state reference signals. -/
def nthHighest (q : Nat) (values : List Int) : Option Int :=
  (values.mergeSort fun a b => decide (b ≤ a))[q - 1]?

/-- `event7`: the candidate is at least a threshold above the `valueOfQ`-th highest activated
beam. -/
@[req "REQ-38214-5.2.1.5.4.1-043"]
def event7Instance (candidate : Int) (q : Nat) (activated : List Int) (threshold : Int) : Bool :=
  match nthHighest q activated with
  | some v => decide (v + threshold ≤ candidate)
  | none => false

/-- The kind of `resourcesForChannelMeasurement`. -/
inductive ResourceKind where
  /-- An `NZP-CSI-RS-ResourceSet` configured with `repetition`. -/
  | nzpRepetition
  /-- A `CSI-SSB-ResourceSet`. -/
  | csiSsb
  deriving DecidableEq, Repr

/-- The L1-RSRP that `event1` and `event2` compare with: of the reference signal in the indicated
TCI state, or of the SS/PBCH block QCLed with it, on the CC of `tci-ServCellIndex` if configured
and of the report configuration otherwise. `rs` and `ssb` give the values per CC. -/
@[req "REQ-38214-5.2.1.5.4.1-019" "REQ-38214-5.2.1.5.4.1-020" "REQ-38214-5.2.1.5.4.1-031"
  "REQ-38214-5.2.1.5.4.1-032"]
def indicatedReference (kind : ResourceKind) (configCc : Nat) (tciServCellIndex : Option Nat)
    (rs ssb : Nat → Int) : Int :=
  match kind with
  | .nzpRepetition => rs (tciServCellIndex.getD configCc)
  | .csiSsb => ssb (tciServCellIndex.getD configCc)

/-- The L1-RSRP that `event7` compares with: the `valueOfQ`-th highest of the reference signals of
the activated TCI states, or of the SS/PBCH blocks QCLed with them, on the same CC rule. -/
@[req "REQ-38214-5.2.1.5.4.1-044" "REQ-38214-5.2.1.5.4.1-045"]
def activatedReference (kind : ResourceKind) (configCc : Nat) (tciServCellIndex : Option Nat)
    (rs ssb : Nat → List Int) (q : Nat) : Option Int :=
  match kind with
  | .nzpRepetition => nthHighest q (rs (tciServCellIndex.getD configCc))
  | .csiSsb => nthHighest q (ssb (tciServCellIndex.getD configCc))

/-- A stronger candidate still satisfies `event2`. -/
theorem event2Instance_mono (c c' cur th : Int) (h : c ≤ c')
    (e : event2Instance c cur th = true) : event2Instance c' cur th = true := by
  simp only [event2Instance, decide_eq_true_eq] at e ⊢
  omega

/-- A stronger current beam never creates an `event1` instance. -/
theorem event1Instance_mono (c c' th : Int) (h : c ≤ c') (e : event1Instance c' th = true) :
    event1Instance c th = true := by
  simp only [event1Instance, decide_eq_true_eq] at e ⊢
  omega

/-! ### The event instance counter -/

/-- The counter of one reference signal; `timerEnd` is the expiry of the detection window. -/
structure Counter where
  timerEnd : Option Nat := none
  count : Nat := 0
  deriving DecidableEq, Repr

def Counter.running (c : Counter) (now : Nat) : Bool :=
  match c.timerEnd with
  | some e => decide (now < e)
  | none => false

/-- An event instance at time `now`: a stopped timer is started with the window length and the
counter set to 1, a running one increments the counter. -/
@[req "REQ-38214-5.2.1.5.4.1-008" "REQ-38214-5.2.1.5.4.1-009" "REQ-38214-5.2.1.5.4.1-010"]
def Counter.instanceAt (c : Counter) (window now : Nat) : Counter :=
  if c.running now then { c with count := c.count + 1 }
  else { timerEnd := some (now + window), count := 1 }

/-- Whether the instance at `now` makes the UE send UEIRI. Without a detection window every
instance does; with one, the counter must reach `eventInstanceCount`. -/
@[req "REQ-38214-5.2.1.5.4.1-001" "REQ-38214-5.2.1.5.4.1-005"]
def sendsUeiri (window : Option Nat) (instanceCount : Nat) (c : Counter) (now : Nat) : Bool :=
  match window with
  | none => true
  | some w => decide (instanceCount ≤ (c.instanceAt w now).count)

/-- The PUCCH format of the UEIRI. -/
inductive UeiriFormat where
  | format0 | format1
  deriving DecidableEq, Repr

/-- The PUCCH resource configured by `UE-InitiatedResource`. -/
structure UeiriResource where
  id : Nat
  format : UeiriFormat
  deriving DecidableEq, Repr

/-- The UEIRI transmission at an event instance: on the resource of `UE-InitiatedResource`, in the
CC of `pucch-Cell` if configured and of the report configuration otherwise. -/
@[req "REQ-38214-5.2.1.5.4.1-004" "REQ-38214-5.2.1.5.4.1-011"]
def ueiriTransmission (window : Option Nat) (instanceCount : Nat) (c : Counter) (now : Nat)
    (configCc : Nat) (pucchCell : Option Nat) (resource : UeiriResource) :
    Option (Nat × UeiriResource) :=
  if sendsUeiri window instanceCount c now then some (pucchCell.getD configCc, resource)
  else none

/-- The changes that reset the counter. -/
structure Changes where
  indicatedTciUpdated : Bool := false
  qthBeamUpdated : Bool := false
  parametersReconfigured : Bool := false
  deriving DecidableEq, Repr

@[req "REQ-38214-5.2.1.5.4.1-012" "REQ-38214-5.2.1.5.4.1-013" "REQ-38214-5.2.1.5.4.1-014"
  "REQ-38214-5.2.1.5.4.1-015"]
def Counter.apply (c : Counter) (t : EventType) (ch : Changes) : Counter :=
  let reset := ch.parametersReconfigured ||
    match t with
    | .event1 | .event2 => ch.indicatedTciUpdated
    | .event7 => ch.qthBeamUpdated
  if reset then {} else c

theorem count_instanceAt_pos (c : Counter) (w now : Nat) : 1 ≤ (c.instanceAt w now).count := by
  unfold Counter.instanceAt
  split <;> simp

theorem count_instanceAt_le (c : Counter) (w now : Nat) :
    (c.instanceAt w now).count ≤ c.count + 1 := by
  unfold Counter.instanceAt
  split <;> simp

/-- With `eventInstanceCount ≤ 1` the first instance already triggers. -/
theorem sendsUeiri_one (w : Option Nat) (k now : Nat) (c : Counter) (h : k ≤ 1) :
    sendsUeiri w k c now = true := by
  cases w with
  | none => rfl
  | some w =>
    simp only [sendsUeiri, decide_eq_true_eq]
    exact Nat.le_trans h (count_instanceAt_pos c w now)

/-- After the window has expired the count starts again at 1. -/
theorem count_after_expiry (c : Counter) (w now : Nat) (h : c.running now = false) :
    (c.instanceAt w now).count = 1 := by
  simp [Counter.instanceAt, h]

/-- After a reset, more than one instance is needed again. -/
theorem no_ueiri_after_reset (w k now : Nat) (h : 1 < k) :
    sendsUeiri (some w) k {} now = false := by
  simp only [sendsUeiri, Counter.instanceAt, Counter.running, Bool.false_eq_true, ite_false,
    decide_eq_false_iff_not]
  omega

/-! ### Configuration restrictions -/

/-- A configuration of a CSI report setting, as far as these restrictions look at it. -/
structure ReportConfig where
  eventTriggered : Bool
  cc : Nat
  triggerState : Nat
  puschResourceList : Nat
  deriving DecidableEq, Repr

/-- A trigger state of event triggered reports holds no other report configuration. -/
@[req "REQ-38214-5.2.1.5.4.1-016"]
def triggerStateValid (configs : List ReportConfig) : Bool :=
  configs.all (·.eventTriggered) || configs.all (!·.eventTriggered)

inductive TransmissionMode where
  | modeA | modeB
  deriving DecidableEq, Repr

/-- Configurations sharing one `UE-InitiatedResource`: same CC, and the same trigger state
(`modeA`) or the same `pusch-ResourceListOfModeB` (`modeB`). -/
@[req "REQ-38214-5.2.1.5.4.1-055" "REQ-38214-5.2.1.5.4.1-056" "REQ-38214-5.2.1.5.4.1-057"
  "REQ-38214-5.2.1.5.4.1-058"]
def sharedResourceValid (mode : TransmissionMode) (a b : ReportConfig) : Bool :=
  a.cc == b.cc &&
    match mode with
    | .modeA => a.triggerState == b.triggerState
    | .modeB => a.puschResourceList == b.puschResourceList

/-- With two QCL reference signals in a TCI state, the `typeD` one is meant. -/
@[req "REQ-38214-5.2.1.5.4.1-027" "REQ-38214-5.2.1.5.4.1-028" "REQ-38214-5.2.1.5.4.1-040"
  "REQ-38214-5.2.1.5.4.1-041"]
def tciReferenceSignal (first : Nat) (typeD : Option Nat) : Nat := typeD.getD first

/-- The reference signal of the indicated or activated TCI state is in the CC of the measured
resources. -/
@[req "REQ-38214-5.2.1.5.4.1-029" "REQ-38214-5.2.1.5.4.1-042" "REQ-38214-5.2.1.5.4.1-054"]
def sameCc (tciCc : Nat) (resourceCcs : List Nat) : Bool := resourceCcs.all (· == tciCc)

/-! ### The report after UEIRI -/

/-- Differential L1-RSRP values are taken from the largest measured value of the reported
reference signals. -/
@[req "REQ-38214-5.2.1.5.4.1-023" "REQ-38214-5.2.1.5.4.1-036" "REQ-38214-5.2.1.5.4.1-048"]
def differences (reported : List Int) : List Int :=
  reported.map (reported.max?.getD 0 - ·)

theorem differences_nonneg (reported : List Int) : ∀ d ∈ differences reported, 0 ≤ d := by
  intro d hd
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hd
  cases h : reported.max? with
  | none => simp [List.max?_eq_none_iff.mp h] at hv
  | some m =>
    have := (List.max?_eq_some_iff.mp h).2 v hv
    simp only [Option.getD_some]
    omega

/-- One L1-RSRP value of the report: absolute or differential. -/
inductive Rsrp where
  | absolute (value : Int)
  | differential (value : Int)
  deriving DecidableEq, Repr

/-- One reported CRI or SSBRI. -/
structure BeamEntry where
  resource : Nat
  rsrp : Rsrp
  conditionMet : Option Bool
  deriving DecidableEq, Repr

/-- The CSI report after a UEIRI. -/
structure BeamReport where
  entries : List BeamEntry
  currentBeam : Option Rsrp
  deriving DecidableEq, Repr

/-- The report after UEIRI: `nrofReportedRS-UE-Initiated` resources of the configuration that
satisfies the event, the largest with its absolute and the others with a differential L1-RSRP.
For `event2` and `event7` one of them caused the UEIRI, the condition indicator is added when
`conditionFulfillmentIndicator` is configured, and `currentBeamReport` adds the differential
value of the current beam (indicated, or `valueOfQ`-th activated); for `event1` it adds the
absolute one. `reported` are `(resource, L1-RSRP)` pairs. -/
@[req "REQ-38214-5.2.1.5.4.1-021" "REQ-38214-5.2.1.5.4.1-034" "REQ-38214-5.2.1.5.4.1-046"
  "REQ-38214-5.2.1.5.4.1-059"]
def eventReport (t : EventType) (nrofReported : Nat) (conditionIndicator currentBeamReport : Bool)
    (resources triggering : List Nat) (reported : List (Nat × Int)) (currentRsrp : Int) :
    Option BeamReport :=
  let ids := reported.map Prod.fst
  if reported.length == nrofReported && ids.all resources.contains &&
      (t == .event1 || ids.any triggering.contains) then
    let largest := (reported.map Prod.snd).max?.getD 0
    some
      { entries := reported.map fun r =>
          { resource := r.1
            rsrp := if r.2 == largest then .absolute r.2 else .differential (largest - r.2)
            conditionMet :=
              if conditionIndicator && t != .event1 then some (triggering.contains r.1) else none }
        currentBeam :=
          if currentBeamReport then
            some (if t == .event1 then .absolute currentRsrp
              else .differential (largest - currentRsrp))
          else none }
  else none

/-- Reports of configurations sharing the resource are zero padded to the largest payload. -/
def paddedSize (payloads : List Nat) : Nat := payloads.foldl max 0

theorem le_foldl_max (l : List Nat) (a x : Nat) (h : x ∈ l ∨ x ≤ a) : x ≤ l.foldl max a := by
  induction l generalizing a with
  | nil =>
    cases h with
    | inl h => cases h
    | inr h => exact h
  | cons y ys ih =>
    rw [List.foldl_cons]
    apply ih
    cases h with
    | inl h =>
      cases List.mem_cons.mp h with
      | inl e => right; omega
      | inr m => left; exact m
    | inr h => right; omega

/-- Every payload fits in the padded size. -/
theorem le_paddedSize (payloads : List Nat) (p : Nat) (h : p ∈ payloads) :
    p ≤ paddedSize payloads := le_foldl_max payloads 0 p (.inl h)

/-- The report of configuration `index` among those sharing the resource: the report
configuration indicator and the payload, zero padded to the largest payload size. -/
@[req "REQ-38214-5.2.1.5.4.1-060"]
def paddedReport (indicator : List Bool) (payloads : List (List Bool)) (index : Nat) :
    Option (List Bool) :=
  payloads[index]?.map fun payload =>
    indicator ++ payload ++
      List.replicate (paddedSize (payloads.map List.length) - payload.length) false

/-- A type 1 CG-PUSCH occasion; `available` is false when the limitations of TS 38.213 for
PUSCH transmissions rule it out. -/
structure CgOccasion where
  cc : Nat
  start : Nat
  available : Bool
  deriving DecidableEq, Repr

/-- The PUSCH that carries the report in `modeB`. -/
structure ModeBPusch where
  occasion : CgOccasion
  ulSch : Bool
  deriving DecidableEq, Repr

/-- `modeB`: the report is sent without UL-SCH on the first available CG-PUSCH occasion in the CC
of the configuration that starts at least `minimumPucch-PuschOffset` symbols of the PUCCH
numerology after the end of the PUCCH; PUCCH and CG-PUSCH have the same periodicity.
`occasions` are listed in time order. -/
@[req "REQ-38214-5.2.1.5.4.1-026" "REQ-38214-5.2.1.5.4.1-039" "REQ-38214-5.2.1.5.4.1-051"]
def modeBPusch (configCc pucchEnd minimumOffset pucchSymbol pucchPeriod cgPeriod : Nat)
    (occasions : List CgOccasion) : Option ModeBPusch :=
  if pucchPeriod = cgPeriod then
    (occasions.find? fun o => o.cc == configCc && o.available &&
      decide (pucchEnd + minimumOffset * pucchSymbol ≤ o.start)).map fun o => ⟨o, false⟩
  else none

theorem modeBPusch_after (cc e off sym p q : Nat) (l : List CgOccasion) (r : ModeBPusch)
    (h : modeBPusch cc e off sym p q l = some r) :
    e + off * sym ≤ r.occasion.start ∧ r.ulSch = false := by
  unfold modeBPusch at h
  split at h
  · obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.1 h
    have := List.find?_some ho
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨this.2, rfl⟩
  · simp at h

/-! ### Tests -/

example : event2Instance (-80) (-90) 6 = true := by decide
example : event1Instance (-80) (-85) = false := by decide
example : sendsUeiri (some 10) 2 (({} : Counter).instanceAt 10 0) 5 = true := by decide
example : sendsUeiri (some 10) 2 (({} : Counter).instanceAt 10 0) 10 = false := by decide
example : modeBPusch 0 20 4 1 5 5 [⟨0, 22, true⟩, ⟨0, 26, true⟩] =
    some ⟨⟨0, 26, true⟩, false⟩ := by decide

end FiveGLean.TS38214.CsiUeInitiated
