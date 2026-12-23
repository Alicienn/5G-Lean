/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 5.7.4.3: contents of the preference indications

Each indication includes its IE whenever the message is sent for it, and fills
the fields only when the UE has a preference. An empty IE therefore withdraws an
earlier preference. Values the clause leaves to the UE are natural numbers.
-/

namespace FiveGLean.TS38331.UaiPrefs

open FiveGLean.Spec

/-! ## Inclusion of a preference

An information element is present when the report is initiated for it; its
fields are present only while the UE has a preference. An element present and
empty tells the network that the preference is withdrawn. -/

/-- The element, when the message is initiated to provide it. -/
def preferenceIe {α : Type} (initiated : Bool) (content : α) : Option α :=
  if initiated then some content else none

/-! ## DRX, bandwidth, carriers and layers -/

structure Drx where
  longCycle : Option Nat := none
  inactivityTimer : Option Nat := none
  shortCycle : Option Nat := none
  shortCycleTimer : Option Nat := none
  deriving Repr, DecidableEq

@[req "REQ-38331-5.7.4.3-066" "REQ-38331-5.7.4.3-067" "REQ-38331-5.7.4.3-068"
  "REQ-38331-5.7.4.3-069"]
def drxPreference (initiated : Bool) (preferred : Option Drx) : Option Drx :=
  preferenceIe initiated (preferred.getD {})

@[req "REQ-38331-5.7.4.3-070"]
theorem drx_preference_kept (d : Drx) : drxPreference true (some d) = some d := rfl

@[req "REQ-38331-5.7.4.3-071"]
theorem no_drx_preference_empty : drxPreference true none = some {} := rfl

/-- A downlink and uplink pair. -/
abbrev Pair := Nat × Nat

structure MaxBw where
  fr1 : Option Pair := none
  fr2 : Option Pair := none
  deriving Repr, DecidableEq

@[req "REQ-38331-5.7.4.3-072" "REQ-38331-5.7.4.3-073" "REQ-38331-5.7.4.3-074"
  "REQ-38331-5.7.4.3-075"]
def maxBwFr1 (initiated : Bool) (fr1 : Option Pair) : Option MaxBw :=
  preferenceIe initiated { fr1 }

@[req "REQ-38331-5.7.4.3-076" "REQ-38331-5.7.4.3-077" "REQ-38331-5.7.4.3-078"]
def maxBw (initiated : Bool) (fr1 fr2 : Option Pair) : Option MaxBw :=
  (maxBwFr1 initiated fr1).map fun m => { m with fr2 }

@[req "REQ-38331-5.7.4.3-079"]
theorem no_bandwidth_preference_empty : maxBw true none none = some {} := rfl

@[req "REQ-38331-5.7.4.3-080" "REQ-38331-5.7.4.3-081" "REQ-38331-5.7.4.3-082"
  "REQ-38331-5.7.4.3-083"]
def maxBwFr22 (initiated : Bool) (fr22 : Option Pair) : Option (Option Pair) :=
  preferenceIe initiated fr22

@[req "REQ-38331-5.7.4.3-084"]
theorem no_fr22_bandwidth_empty : maxBwFr22 true none = some none := rfl

@[req "REQ-38331-5.7.4.3-085" "REQ-38331-5.7.4.3-086" "REQ-38331-5.7.4.3-087"
  "REQ-38331-5.7.4.3-088"]
def maxCc (initiated : Bool) (sCells : Option Pair) : Option (Option Pair) :=
  preferenceIe initiated sCells

@[req "REQ-38331-5.7.4.3-089"]
theorem no_cc_preference_empty : maxCc true none = some none := rfl

/-- The implicit request to release the SCG: zero bandwidth and zero carriers
in every configured preference. -/
def impliesScgRelease (bw : MaxBw) (cc : Option Pair) : Bool :=
  bw.fr1 == some (0, 0) && bw.fr2 == some (0, 0) && cc == some (0, 0)

structure Mimo where
  fr1 : Option Pair := none
  fr2 : Option Pair := none
  deriving Repr, DecidableEq

@[req "REQ-38331-5.7.4.3-090" "REQ-38331-5.7.4.3-091" "REQ-38331-5.7.4.3-092"
  "REQ-38331-5.7.4.3-093"]
def mimoFr1 (initiated : Bool) (fr1 : Option Pair) : Option Mimo :=
  preferenceIe initiated { fr1 }

@[req "REQ-38331-5.7.4.3-094" "REQ-38331-5.7.4.3-095" "REQ-38331-5.7.4.3-096"]
def mimo (initiated : Bool) (fr1 fr2 : Option Pair) : Option Mimo :=
  (mimoFr1 initiated fr1).map fun m => { m with fr2 }

@[req "REQ-38331-5.7.4.3-097"]
theorem no_mimo_preference_empty : mimo true none none = some {} := rfl

@[req "REQ-38331-5.7.4.3-098" "REQ-38331-5.7.4.3-099" "REQ-38331-5.7.4.3-100"
  "REQ-38331-5.7.4.3-101"]
def mimoFr22 (initiated : Bool) (fr22 : Option Pair) : Option (Option Pair) :=
  preferenceIe initiated fr22

@[req "REQ-38331-5.7.4.3-102"]
theorem no_fr22_mimo_empty : mimoFr22 true none = some none := rfl

/-! ## Minimum scheduling offset -/

inductive Scs where
  | k15
  | k30
  | k60
  | k120
  | k480
  | k960
  deriving Repr, DecidableEq

inductive Offset where
  | k0
  | k2
  deriving Repr, DecidableEq

structure OffsetPref where
  offset : Offset
  scs : Scs
  value : Nat
  deriving Repr, DecidableEq

def Scs.extended : Scs → Bool
  | .k480 | .k960 => true
  | _ => false

/-- The base IE carries 15 to 120 kHz, the extension IE 480 and 960 kHz. -/
@[req "REQ-38331-5.7.4.3-103" "REQ-38331-5.7.4.3-104" "REQ-38331-5.7.4.3-105"
  "REQ-38331-5.7.4.3-106"]
def minOffset (preferences : List OffsetPref) : List OffsetPref :=
  preferences.filter (!·.scs.extended)

@[req "REQ-38331-5.7.4.3-107" "REQ-38331-5.7.4.3-108" "REQ-38331-5.7.4.3-109"
  "REQ-38331-5.7.4.3-110"]
theorem base_offsets_kept (ps : List OffsetPref) (p : OffsetPref) (h : p ∈ ps)
    (k : p.scs.extended = false) : p ∈ minOffset ps := by
  simp [minOffset, h, k]

@[req "REQ-38331-5.7.4.3-111"]
theorem k120_preference_in_base_ie (ps : List OffsetPref) (p : OffsetPref) (h : p ∈ ps)
    (k : p.scs = .k120) : p ∈ minOffset ps :=
  base_offsets_kept ps p h (by rw [k]; rfl)

@[req "REQ-38331-5.7.4.3-112"]
theorem no_offset_preference_empty : minOffset [] = [] := rfl

@[req "REQ-38331-5.7.4.3-113" "REQ-38331-5.7.4.3-114" "REQ-38331-5.7.4.3-115"
  "REQ-38331-5.7.4.3-116"]
def minOffsetExt (preferences : List OffsetPref) : List OffsetPref :=
  preferences.filter (·.scs.extended)

@[req "REQ-38331-5.7.4.3-119"]
theorem no_ext_offset_preference_empty : minOffsetExt [] = [] := rfl

@[req "REQ-38331-5.7.4.3-117" "REQ-38331-5.7.4.3-118"]
theorem offsets_split (ps : List OffsetPref) (p : OffsetPref) (h : p ∈ ps) :
    p ∈ minOffset ps ∨ p ∈ minOffsetExt ps := by
  cases k : p.scs.extended
  · exact .inl (by simp [minOffset, h, k])
  · exact .inr (by simp [minOffsetExt, h, k])

/-! ## Release, reference time and UL gap -/

inductive RrcState where
  | idle
  | inactive
  | connected
  | outOfConnected
  deriving Repr, DecidableEq

@[req "REQ-38331-5.7.4.3-120" "REQ-38331-5.7.4.3-121"]
def releasePreference (initiated : Bool) (desired : RrcState) : Option RrcState :=
  preferenceIe initiated desired

@[req "REQ-38331-5.7.4.3-122" "REQ-38331-5.7.4.3-123"]
def referenceTimeInfoPreference (initiated wanted : Bool) : Option Bool :=
  preferenceIe initiated wanted

@[req "REQ-38331-5.7.4.3-124" "REQ-38331-5.7.4.3-125"]
def ulGapPreference (initiated : Bool) (pattern : Option Nat) : Option (Option Nat) :=
  preferenceIe initiated pattern

/-! ## MUSIM gaps -/

structure PeriodicGap where
  length : Nat
  repetitionAndOffset : Nat
  priority : Option Nat := none
  deriving Repr, DecidableEq

structure AperiodicGap where
  length : Nat
  start : Option (Nat × Nat) := none
  deriving Repr, DecidableEq

structure MusimWish where
  periodic : List PeriodicGap := []
  aperiodic : Option AperiodicGap := none
  keepColliding : Bool := false
  leaveTo : Option RrcState := none
  deriving Repr, DecidableEq

structure MusimAssistance where
  gaps : List (Nat × Option Nat × Option (Nat × Nat)) := []
  priorities : List Nat := []
  keep : Bool := false
  preferredState : Option RrcState := none
  deriving Repr, DecidableEq

/-- Periodic entries carry a repetition and offset, the aperiodic one at most a
starting point. -/
@[req "REQ-38331-5.7.4.3-126" "REQ-38331-5.7.4.3-127" "REQ-38331-5.7.4.3-129"
  "REQ-38331-5.7.4.3-130"]
def gapList (w : MusimWish) : List (Nat × Option Nat × Option (Nat × Nat)) :=
  w.periodic.map (fun g => (g.length, some g.repetitionAndOffset, none))
    ++ (w.aperiodic.map fun a => (a.length, none, a.start)).toList

@[req "REQ-38331-5.7.4.3-128" "REQ-38331-5.7.4.3-131" "REQ-38331-5.7.4.3-132"
  "REQ-38331-5.7.4.3-134"]
def musimAssistance (w : MusimWish) : MusimAssistance :=
  { gaps := gapList w, priorities := w.periodic.filterMap (·.priority),
    keep := w.keepColliding, preferredState := w.leaveTo }

@[req "REQ-38331-5.7.4.3-133"]
theorem no_gap_preference_empty (s : Option RrcState) :
    musimAssistance { leaveTo := s } = { preferredState := s } := rfl

theorem one_entry_per_periodic_gap (ps : List PeriodicGap) :
    (gapList { periodic := ps }).length = ps.length := by
  simp [gapList]

/-! ## MUSIM capability restriction -/

structure Restriction where
  releaseCells : List Nat := []
  releaseScg : Bool := false
  affectCells : List (Nat × String) := []
  maxCc : List (String × Nat) := []
  affectedBands : List (List Nat × String) := []
  avoidedBands : List (List Nat) := []
  deriving Repr, DecidableEq

/-- The PCell, index 0, is never proposed for release. -/
@[req "REQ-38331-5.7.4.3-135" "REQ-38331-5.7.4.3-136" "REQ-38331-5.7.4.3-137"]
def releaseProposal (r : Restriction) : Restriction :=
  { releaseCells := r.releaseCells.filter (· != 0), releaseScg := r.releaseScg }

theorem pcell_not_released (r : Restriction) : 0 ∉ (releaseProposal r).releaseCells := by
  simp [releaseProposal]

/-- Band restrictions concern combinations with a candidate band only. -/
@[req "REQ-38331-5.7.4.3-142" "REQ-38331-5.7.4.3-143" "REQ-38331-5.7.4.3-144"]
def affectedBands (candidates : List Nat) (wanted : List (List Nat × String)) :
    List (List Nat × String) :=
  wanted.filter fun c => c.1.any candidates.contains

@[req "REQ-38331-5.7.4.3-145" "REQ-38331-5.7.4.3-146"]
def avoidedBands (candidates : List Nat) (wanted : List (List Nat)) : List (List Nat) :=
  wanted.filter fun c => c.any candidates.contains

/-- Only the preferences the UE still has are included. -/
@[req "REQ-38331-5.7.4.3-138" "REQ-38331-5.7.4.3-139" "REQ-38331-5.7.4.3-140"
  "REQ-38331-5.7.4.3-141"]
def capabilityRestriction (candidates : List Nat) (r : Restriction) : Restriction :=
  { releaseProposal r with
    affectCells := r.affectCells, maxCc := r.maxCc,
    affectedBands := affectedBands candidates r.affectedBands,
    avoidedBands := avoidedBands candidates r.avoidedBands }

@[req "REQ-38331-5.7.4.3-147"]
theorem withdrawn_restriction_empty (c : List Nat) : capabilityRestriction c {} = {} := rfl

/-! ## Gaps for measurements and relaxation states -/

@[req "REQ-38331-5.7.4.3-148" "REQ-38331-5.7.4.3-149"]
def needForGaps (servingCells supportedBands : List Nat) (gapNeeded : Nat → Bool) :
    List (Nat × Bool) × List (Nat × Bool) :=
  (servingCells.map fun c => (c, gapNeeded c), supportedBands.map fun b => (b, gapNeeded b))

@[req "REQ-38331-5.7.4.3-150" "REQ-38331-5.7.4.3-151"]
def rlmRelaxationState (initiated relaxing : Bool) : Option Bool :=
  preferenceIe initiated relaxing

/-- Bit `servCellIndex + 1`, counting from one, stands for the serving cell, so
bit `servCellIndex` counting from zero. -/
@[req "REQ-38331-5.7.4.3-152" "REQ-38331-5.7.4.3-153"]
def bfdRelaxationState (relaxing : List Nat) : Nat :=
  relaxing.foldr (fun i acc => acc ||| 2 ^ i) 0

theorem bfd_bit_iff (cells : List Nat) (i : Nat) :
    (bfdRelaxationState cells).testBit i = true ↔ i ∈ cells := by
  induction cells with
  | nil => simp [bfdRelaxationState]
  | cons c cs ih =>
    have h : bfdRelaxationState (c :: cs) = bfdRelaxationState cs ||| 2 ^ c := rfl
    rw [h, Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow, decide_eq_true_eq,
      List.mem_cons, or_comm, eq_comm]

/-! ## SDT, SCG deactivation, RRM relaxation and neighbours -/

structure NonSdtData where
  resumeCause : Option String := none
  deriving Repr, DecidableEq

@[req "REQ-38331-5.7.4.3-154" "REQ-38331-5.7.4.3-155"]
def nonSdtDataIndication (causeFromUpperLayers : Option String) : NonSdtData :=
  { resumeCause := causeFromUpperLayers }

inductive ScgPreference where
  | deactivationPreferred
  | noPreference
  deriving Repr, DecidableEq

@[req "REQ-38331-5.7.4.3-156" "REQ-38331-5.7.4.3-157"]
def scgDeactivationPreference (prefersDeactivated : Bool) : ScgPreference :=
  if prefersDeactivated then .deactivationPreferred else .noPreference

@[req "REQ-38331-5.7.4.3-159" "REQ-38331-5.7.4.3-160"]
def rrmRelaxationFulfilment (initiated fulfilled : Bool) : Option Bool :=
  preferenceIe initiated fulfilled

@[req "REQ-38331-5.7.4.3-161"]
def propagationDelayDifferences (neighbours : List Nat) (difference : Nat → Int) : List Int :=
  neighbours.map difference

theorem one_difference_per_neighbour (ns : List Nat) (d : Nat → Int) :
    (propagationDelayDifferences ns d).length = ns.length := by
  simp [propagationDelayDifferences]

inductive MultiRx where
  | single
  | multiple
  deriving Repr, DecidableEq

@[req "REQ-38331-5.7.4.3-162" "REQ-38331-5.7.4.3-163"]
def multiRxPreference (simultaneous : Bool) : MultiRx :=
  if simultaneous then .multiple else .single

/-! ## UL traffic information -/

structure Traffic where
  jitter : Option Nat := none
  burstArrival : Option Nat := none
  periodicity : Option Nat := none
  pduSets : Option Bool := none
  psi : Option Bool := none
  deriving Repr, DecidableEq

structure Flow where
  qfi : Nat
  t346l : Bool := false
  /-- What the network has been told since configuration. -/
  sent : Traffic := {}
  measured : Traffic := {}
  deriving Repr, DecidableEq

/-- A value goes in the message when it is known and differs from the one
last provided. -/
def news {α : Type} [BEq α] (measured sent : Option α) : Option α :=
  if measured != sent then measured else none

@[req "REQ-38331-5.7.4.3-169" "REQ-38331-5.7.4.3-170" "REQ-38331-5.7.4.3-171"]
def changedValues (f : Flow) : Traffic :=
  { jitter := news f.measured.jitter f.sent.jitter,
    burstArrival := news f.measured.burstArrival f.sent.burstArrival,
    periodicity := news f.measured.periodicity f.sent.periodicity,
    pduSets := news f.measured.pduSets f.sent.pduSets,
    psi := news f.measured.psi f.sent.psi }

/-- A new or changed PDU set and PSI identification is reported with the value
measured. -/
@[req "REQ-38331-5.7.4.3-172" "REQ-38331-5.7.4.3-173" "REQ-38331-5.7.4.3-174"
  "REQ-38331-5.7.4.3-175"]
theorem changed_identification_carried (f : Flow) (sets psi : Bool)
    (a : f.measured.pduSets = some sets) (b : f.sent.pduSets ≠ some sets)
    (c : f.measured.psi = some psi) (d : f.sent.psi ≠ some psi) :
    (changedValues f).pduSets = some sets ∧ (changedValues f).psi = some psi := by
  simp [changedValues, news, a, c, Ne.symm b, Ne.symm d]

theorem unchanged_identification_omitted (f : Flow) (h : f.measured = f.sent) :
    changedValues f = {} := by
  simp [changedValues, news, h]

/-- The flows that go in the message. A reconfiguration first stops the
prohibit timers, so every intended flow goes. -/
@[req "REQ-38331-5.7.4.3-166"]
def sentFlows (reconfiguration : Bool) (intended : List Flow) : List Flow :=
  intended.filter fun f => reconfiguration || !f.t346l

def reportedFlows (reconfiguration : Bool) (intended : List Flow) : List (Nat × Traffic) :=
  (sentFlows reconfiguration intended).map fun f => (f.qfi, changedValues f)

/-- The entry of one PDU session: its identity and the QFI of each flow. -/
@[req "REQ-38331-5.7.4.3-165" "REQ-38331-5.7.4.3-168"]
def sessionReport (pduSessionId : Nat) (reconfiguration : Bool) (intended : List Flow) :
    Nat × List (Nat × Traffic) :=
  (pduSessionId, reportedFlows reconfiguration intended)

/-- Each flow that goes in the message starts its prohibit timer. -/
@[req "REQ-38331-5.7.4.3-167"]
def afterReport (reconfiguration : Bool) (intended : List Flow) : List Flow :=
  intended.map fun f => if reconfiguration || !f.t346l then { f with t346l := true } else f

theorem prohibited_after_report (r : Bool) (fs : List Flow) :
    ∀ f ∈ afterReport r fs, f.t346l = true := by
  intro f h
  obtain ⟨g, _, e⟩ := List.mem_map.mp h
  split at e
  · rw [← e]
  · next c =>
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at c
    rw [← e]
    exact c.2

theorem reconfiguration_reports_all (fs : List Flow) :
    (reportedFlows true fs).map (·.1) = fs.map (·.qfi) := by
  have h : fs.filter (fun f => true || !f.t346l) = fs := by simp
  simp only [reportedFlows, sentFlows, h, List.map_map]
  rfl

theorem prohibited_flow_waits (fs : List Flow) (h : ∀ f ∈ fs, f.t346l = true) :
    reportedFlows false fs = [] := by
  have k : fs.filter (fun f => false || !f.t346l) = [] := by
    simpa [List.filter_eq_nil_iff] using h
  simp only [reportedFlows, sentFlows, k, List.map_nil]

/-- A second message without reconfiguration repeats no flow. -/
theorem no_repeat_while_prohibited (r : Bool) (fs : List Flow) :
    reportedFlows false (afterReport r fs) = [] :=
  prohibited_flow_waits _ (prohibited_after_report r fs)

/-! ## Relay, gap occasion cancellation and LP-WUS -/

@[req "REQ-38331-5.7.4.3-176"]
def n3cRelayList (initiated : Bool) (relays : List Nat) : Option (List Nat) :=
  preferenceIe initiated relays

structure GapConfig where
  perUe : Bool := false
  fr1 : Bool := false
  fr2 : Bool := false
  listIds : List Nat := []
  deriving Repr, DecidableEq

structure Cancellation where
  perUe : Option Nat := none
  fr1 : Option Nat := none
  fr2 : Option Nat := none
  perGap : List (Nat × Nat) := []
  deriving Repr, DecidableEq

/-- A ratio is given only for a gap configuration that exists. -/
@[req "REQ-38331-5.7.4.3-177" "REQ-38331-5.7.4.3-178" "REQ-38331-5.7.4.3-179"
  "REQ-38331-5.7.4.3-180"]
def cancellation (c : GapConfig) (wish : Cancellation) : Cancellation :=
  { perUe := if c.perUe then wish.perUe else none,
    fr1 := if c.fr1 || c.fr2 then wish.fr1 else none,
    fr2 := if c.fr1 || c.fr2 then wish.fr2 else none,
    perGap := wish.perGap.filter fun g => c.listIds.contains g.1 }

theorem no_gaps_no_ratio (w : Cancellation) : cancellation {} w = {} := by
  simp [cancellation]

@[req "REQ-38331-5.7.4.3-181" "REQ-38331-5.7.4.3-182" "REQ-38331-5.7.4.3-183"]
def lpwusOffsetPreference (initiated : Bool) (offset : Option Nat) : Option (Option Nat) :=
  preferenceIe initiated offset

/-! ## Applicability report -/

inductive ConfigId where
  | report (id : Nat)
  | set (id : Nat)
  deriving Repr, DecidableEq

structure Config where
  id : ConfigId
  applicable : Bool
  changed : Bool
  preferRelease : Bool := false
  deriving Repr, DecidableEq

structure Status where
  id : ConfigId
  applicable : Bool
  release : Bool
  deriving Repr, DecidableEq

@[req "REQ-38331-5.7.4.3-186" "REQ-38331-5.7.4.3-187" "REQ-38331-5.7.4.3-188"
  "REQ-38331-5.7.4.3-189"]
def statuses (configs : List Config) : List Status :=
  (configs.filter (·.changed)).map fun c =>
    { id := c.id, applicable := c.applicable, release := !c.applicable && c.preferRelease }

/-- One entry for each serving cell with a change, identified by its index. -/
@[req "REQ-38331-5.7.4.3-184" "REQ-38331-5.7.4.3-185"]
def applicabilityReport (cells : List (Nat × List Config)) : List (Nat × List Status) :=
  (cells.filter fun c => c.2.any (·.changed)).map fun c => (c.1, statuses c.2)

theorem release_only_of_inapplicable (cs : List Config) (s : Status) (h : s ∈ statuses cs)
    (k : s.release = true) : s.applicable = false := by
  simp only [statuses, List.mem_map] at h
  obtain ⟨c, _, rfl⟩ := h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at k
  exact k.1

/-! ## Data collection -/

structure Cell where
  index : Nat
  candidates : List Nat := []
  preferred : List Nat := []
  stop : List Nat := []
  deriving Repr, DecidableEq

structure DataCollection where
  request : Bool := false
  preferred : List (Nat × List Nat) := []
  stop : List (Nat × List Nat) := []
  deriving Repr, DecidableEq

/-- Without stored candidates the UE only asks; with them it names the ones it
prefers. -/
@[req "REQ-38331-5.7.4.3-190" "REQ-38331-5.7.4.3-191" "REQ-38331-5.7.4.3-192"
  "REQ-38331-5.7.4.3-193"]
def startDataCollection (cells : List Cell) : DataCollection :=
  if cells.all (·.candidates.isEmpty) then { request := true }
  else
    { preferred := (cells.filter fun c => !c.candidates.isEmpty && !c.preferred.isEmpty).map
        fun c => (c.index, c.preferred.filter c.candidates.contains) }

@[req "REQ-38331-5.7.4.3-194" "REQ-38331-5.7.4.3-195"]
def stopDataCollection (cells : List Cell) : DataCollection :=
  { stop := (cells.filter fun c => !c.stop.isEmpty).map fun c => (c.index, c.stop) }

/-! ## Logged data, reference locations and beam sweeping -/

inductive Memory where
  | full
  | aboveThreshold
  deriving Repr, DecidableEq

@[req "REQ-38331-5.7.4.3-196"]
def lowPowerState (entered : Bool) : Option Bool := if entered then some true else none

@[req "REQ-38331-5.7.4.3-197" "REQ-38331-5.7.4.3-198"]
def memoryStatus (full : Bool) (amount : Nat) (threshold : Option Nat) : Option Memory :=
  if full then some .full
  else if threshold.any (· ≤ amount) then some .aboveThreshold else none

theorem full_takes_precedence (a : Nat) (t : Option Nat) :
    memoryStatus true a t = some .full := rfl

@[req "REQ-38331-5.7.4.3-199"]
def closestReferenceLocations (distance : Nat → Nat) (locations : List Nat) (count : Nat) :
    List Nat :=
  (locations.mergeSort fun a b => distance a ≤ distance b).take count

theorem closest_bounded (d : Nat → Nat) (ls : List Nat) (n : Nat) :
    (closestReferenceLocations d ls n).length ≤ n := by
  simp only [closestReferenceLocations, List.length_take]
  exact Nat.min_le_left _ _

inductive Fbs where
  | notPreferred
  | preferred
  deriving Repr, DecidableEq

@[req "REQ-38331-5.7.4.3-200" "REQ-38331-5.7.4.3-201"]
def fbsPreference (wantsSweeping : Bool) : Fbs :=
  if wantsSweeping then .preferred else .notPreferred

/-! ## Examples -/

#guard bfdRelaxationState [0, 2] = 5
#guard (capabilityRestriction [78] { avoidedBands := [[78, 1], [3]] }).avoidedBands = [[78, 1]]
#guard memoryStatus false 10 (some 8) = some .aboveThreshold
#guard (startDataCollection [{ index := 1 }]).request = true
#guard closestReferenceLocations id [7, 2, 5] 2 = [2, 5]
#guard reportedFlows false [{ qfi := 1, t346l := true }, { qfi := 2 }] = [(2, {})]

end FiveGLean.TS38331.UaiPrefs
