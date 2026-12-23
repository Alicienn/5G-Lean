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
@[req "REQ-38214-5.2.1.5.4.1-018" "REQ-38214-5.2.1.5.4.1-019" "REQ-38214-5.2.1.5.4.1-020"]
def event2Instance (candidate current threshold : Int) : Bool :=
  decide (current + threshold ≤ candidate)

/-- `event1`: the beam of the indicated TCI state is below `event1Threshold`. -/
@[req "REQ-38214-5.2.1.5.4.1-030" "REQ-38214-5.2.1.5.4.1-031" "REQ-38214-5.2.1.5.4.1-032"
  "REQ-38214-5.2.1.5.4.1-033"]
def event1Instance (current threshold : Int) : Bool := decide (current < threshold)

/-- The `q`-th highest value (`q ≥ 1`) of the activated TCI state reference signals. -/
def nthHighest (q : Nat) (values : List Int) : Option Int :=
  (values.mergeSort fun a b => decide (b ≤ a))[q - 1]?

/-- `event7`: the candidate is at least a threshold above the `valueOfQ`-th highest activated
beam. -/
@[req "REQ-38214-5.2.1.5.4.1-043" "REQ-38214-5.2.1.5.4.1-044" "REQ-38214-5.2.1.5.4.1-045"]
def event7Instance (candidate : Int) (q : Nat) (activated : List Int) (threshold : Int) : Bool :=
  match nthHighest q activated with
  | some v => decide (v + threshold ≤ candidate)
  | none => false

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
@[req "REQ-38214-5.2.1.5.4.1-001" "REQ-38214-5.2.1.5.4.1-004" "REQ-38214-5.2.1.5.4.1-005"
  "REQ-38214-5.2.1.5.4.1-011"]
def sendsUeiri (window : Option Nat) (instanceCount : Nat) (c : Counter) (now : Nat) : Bool :=
  match window with
  | none => true
  | some w => decide (instanceCount ≤ (c.instanceAt w now).count)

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

/-- The reported resources: `nrofReportedRS-UE-Initiated` of them, at least one of which caused
the UEIRI. -/
@[req "REQ-38214-5.2.1.5.4.1-021" "REQ-38214-5.2.1.5.4.1-034" "REQ-38214-5.2.1.5.4.1-046"
  "REQ-38214-5.2.1.5.4.1-059"]
def reportValid (nrofReported : Nat) (triggering reported : List Nat) : Bool :=
  reported.length == nrofReported && reported.any triggering.contains

/-- Differential L1-RSRP values are taken from the largest measured value of the report. -/
@[req "REQ-38214-5.2.1.5.4.1-023" "REQ-38214-5.2.1.5.4.1-036" "REQ-38214-5.2.1.5.4.1-048"]
def differences (largest : Int) (values : List Int) : List Int := values.map (largest - ·)

theorem differences_nonneg (largest : Int) (values : List Int) (h : ∀ v ∈ values, v ≤ largest) :
    ∀ d ∈ differences largest values, 0 ≤ d := by
  intro d hd
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hd
  have := h v hv
  omega

/-- Reports of configurations sharing the resource are zero padded to the largest payload. -/
@[req "REQ-38214-5.2.1.5.4.1-060"]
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

/-- `modeB`: the CG-PUSCH occasion is the first one starting at least
`minimumPucch-PuschOffset` symbols after the PUCCH. -/
@[req "REQ-38214-5.2.1.5.4.1-026" "REQ-38214-5.2.1.5.4.1-039" "REQ-38214-5.2.1.5.4.1-051"]
def modeBOccasion (pucchEnd minimumOffset : Nat) (occasionStarts : List Nat) : Option Nat :=
  occasionStarts.find? fun s => decide (pucchEnd + minimumOffset ≤ s)

theorem modeBOccasion_after (e off s : Nat) (l : List Nat) (h : modeBOccasion e off l = some s) :
    e + off ≤ s := by
  have := List.find?_some h
  exact of_decide_eq_true this

/-! ### Tests -/

example : event2Instance (-80) (-90) 6 = true := by decide
example : event1Instance (-80) (-85) = false := by decide
example : sendsUeiri (some 10) 2 (({} : Counter).instanceAt 10 0) 5 = true := by decide
example : sendsUeiri (some 10) 2 (({} : Counter).instanceAt 10 0) 10 = false := by decide
example : modeBOccasion 20 4 [22, 26, 40] = some 26 := by decide

end FiveGLean.TS38214.CsiUeInitiated
