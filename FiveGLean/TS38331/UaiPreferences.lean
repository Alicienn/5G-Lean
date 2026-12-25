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

/-- The downlink and the uplink value of a preference, such as `reducedBW-DL`
and `reducedBW-UL`, or `reducedCCsDL` and `reducedCCsUL`. -/
structure Pair where
  downlink : Nat
  uplink : Nat
  deriving Repr, DecidableEq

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
  bw.fr1 == some ⟨0, 0⟩ && bw.fr2 == some ⟨0, 0⟩ && cc == some ⟨0, 0⟩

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

/-- The base IE, in the message when it is initiated for it, carries 15 to
120 kHz. -/
@[req "REQ-38331-5.7.4.3-103" "REQ-38331-5.7.4.3-104" "REQ-38331-5.7.4.3-105"
  "REQ-38331-5.7.4.3-106"]
def minOffset (initiated : Bool) (preferences : List OffsetPref) : Option (List OffsetPref) :=
  preferenceIe initiated (preferences.filter (!·.scs.extended))

@[req "REQ-38331-5.7.4.3-107" "REQ-38331-5.7.4.3-108" "REQ-38331-5.7.4.3-109"
  "REQ-38331-5.7.4.3-110"]
theorem base_offsets_kept (ps : List OffsetPref) (p : OffsetPref) (h : p ∈ ps)
    (k : p.scs.extended = false) : ∃ l, minOffset true ps = some l ∧ p ∈ l :=
  ⟨_, rfl, by simp [h, k]⟩

@[req "REQ-38331-5.7.4.3-111"]
theorem k120_preference_in_base_ie (ps : List OffsetPref) (p : OffsetPref) (h : p ∈ ps)
    (k : p.scs = .k120) : ∃ l, minOffset true ps = some l ∧ p ∈ l :=
  base_offsets_kept ps p h (by rw [k]; rfl)

@[req "REQ-38331-5.7.4.3-112"]
theorem no_offset_preference_empty : minOffset true [] = some [] := rfl

/-- The extension IE carries 480 and 960 kHz. -/
@[req "REQ-38331-5.7.4.3-113" "REQ-38331-5.7.4.3-114" "REQ-38331-5.7.4.3-115"
  "REQ-38331-5.7.4.3-116"]
def minOffsetExt (initiated : Bool) (preferences : List OffsetPref) : Option (List OffsetPref) :=
  preferenceIe initiated (preferences.filter (·.scs.extended))

@[req "REQ-38331-5.7.4.3-119"]
theorem no_ext_offset_preference_empty : minOffsetExt true [] = some [] := rfl

@[req "REQ-38331-5.7.4.3-117" "REQ-38331-5.7.4.3-118"]
theorem extended_offsets_kept (ps : List OffsetPref) (p : OffsetPref) (h : p ∈ ps)
    (k : p.scs.extended = true) : ∃ l, minOffsetExt true ps = some l ∧ p ∈ l :=
  ⟨_, rfl, by simp [h, k]⟩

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
def gapList (initiated : Bool) (w : MusimWish) :
    List (Nat × Option Nat × Option (Nat × Nat)) :=
  if initiated then
    w.periodic.map (fun g => (g.length, some g.repetitionAndOffset, none))
      ++ (w.aperiodic.map fun a => (a.length, none, a.start)).toList
  else []

/-- The priority list has one entry for each periodic gap, in the order of the
gap list, so the UE gives it only when it has a priority for every one. -/
@[req "REQ-38331-5.7.4.3-128"]
def gapPriorities (periodic : List PeriodicGap) : List Nat :=
  if periodic.all (·.priority.isSome) then periodic.filterMap (·.priority) else []

#guard gapPriorities [⟨3, 0, some 1⟩, ⟨4, 1, some 2⟩] = [1, 2]
#guard gapPriorities [⟨3, 0, none⟩, ⟨4, 1, some 2⟩] = []

@[req "REQ-38331-5.7.4.3-131" "REQ-38331-5.7.4.3-132" "REQ-38331-5.7.4.3-134"]
def musimAssistance (initiated : Bool) (w : MusimWish) : Option MusimAssistance :=
  preferenceIe initiated
    { gaps := gapList initiated w, priorities := gapPriorities w.periodic,
      keep := w.keepColliding, preferredState := w.leaveTo }

@[req "REQ-38331-5.7.4.3-133"]
theorem no_gap_preference_empty (s : Option RrcState) :
    musimAssistance true { leaveTo := s } = some { preferredState := s } := rfl

theorem one_entry_per_periodic_gap (ps : List PeriodicGap) :
    (gapList true { periodic := ps }).length = ps.length := by
  simp [gapList]

/-! ## MUSIM capability restriction -/

/-- The values a restricted cell or band keeps. -/
structure Restricted where
  mimoDl : Option Nat := none
  mimoUl : Option Nat := none
  bandwidthDl : Option Nat := none
  bandwidthUl : Option Nat := none
  deriving Repr, DecidableEq

/-- The maximum numbers of carriers of `musim-MaxCC`. -/
structure MusimMaxCc where
  totalDl : Option Nat := none
  totalUl : Option Nat := none
  fr1Dl : Option Nat := none
  fr1Ul : Option Nat := none
  fr21Dl : Option Nat := none
  fr21Ul : Option Nat := none
  fr22Dl : Option Nat := none
  fr22Ul : Option Nat := none
  deriving Repr, DecidableEq

/-- What the UE currently prefers. Bands are given by their number. -/
structure RestrictionWish where
  /-- Serving cell indices to release. -/
  releaseCells : List Nat := []
  releaseScg : Bool := false
  /-- Serving cell index and the restricted values. -/
  affectCells : List (Nat × Restricted) := []
  maxCc : Option MusimMaxCc := none
  affectedBands : List (List (Nat × Restricted)) := []
  avoidedBands : List (List Nat) := []
  deriving Repr, DecidableEq

structure ReleaseProposal where
  cells : List Nat
  scgPreferred : Bool
  deriving Repr, DecidableEq

/-- The PCell, index 0, is never proposed for release. -/
@[req "REQ-38331-5.7.4.3-135" "REQ-38331-5.7.4.3-136" "REQ-38331-5.7.4.3-137"]
def releaseProposal (initiated : Bool) (w : RestrictionWish) : Option ReleaseProposal :=
  let cells := w.releaseCells.filter (· != 0)
  if initiated && (!cells.isEmpty || w.releaseScg) then some ⟨cells, w.releaseScg⟩ else none

theorem pcell_not_released (i : Bool) (w : RestrictionWish) (p : ReleaseProposal)
    (h : releaseProposal i w = some p) : 0 ∉ p.cells := by
  simp only [releaseProposal] at h
  split at h
  · cases h; simp
  · cases h

/-- Affected band combinations made of candidate bands only, each band given
with its restriction by `musim-bandEntryIndex`: its position in
`musim-CandidateBandList`, counted from one. -/
@[req "REQ-38331-5.7.4.3-142" "REQ-38331-5.7.4.3-143" "REQ-38331-5.7.4.3-144"]
def affectedBands (initiated : Bool) (candidates : List Nat) (w : RestrictionWish) :
    List (List (Nat × Restricted)) :=
  if initiated then
    (w.affectedBands.filter fun c => c.all fun b => candidates.contains b.1).map
      fun c => c.map fun b => (candidates.idxOf b.1 + 1, b.2)
  else []

@[req "REQ-38331-5.7.4.3-145" "REQ-38331-5.7.4.3-146"]
def avoidedBands (initiated : Bool) (candidates : List Nat) (w : RestrictionWish) :
    List (List Nat) :=
  if initiated then
    (w.avoidedBands.filter fun c => c.all candidates.contains).map
      fun c => c.map (candidates.idxOf · + 1)
  else []

structure CapabilityRestriction where
  release : Option ReleaseProposal := none
  affectCells : List (Nat × Restricted) := []
  maxCc : Option MusimMaxCc := none
  affectedBands : List (List (Nat × Restricted)) := []
  avoidedBands : List (List Nat) := []
  deriving Repr, DecidableEq

/-- `musim-CapRestriction`: only the preferences the UE still has. -/
@[req "REQ-38331-5.7.4.3-138" "REQ-38331-5.7.4.3-139" "REQ-38331-5.7.4.3-140"
  "REQ-38331-5.7.4.3-141"]
def capabilityRestriction (initiated : Bool) (candidates : List Nat) (w : RestrictionWish) :
    Option CapabilityRestriction :=
  preferenceIe initiated
    { release := releaseProposal initiated w,
      affectCells := w.affectCells, maxCc := w.maxCc,
      affectedBands := affectedBands initiated candidates w,
      avoidedBands := avoidedBands initiated candidates w }

/-- Each preference the UE no longer has is left out on its own, whatever it
still prefers. -/
@[req "REQ-38331-5.7.4.3-147"]
theorem withdrawn_restriction_omitted (c : List Nat) (w : RestrictionWish)
    (r : CapabilityRestriction) (h : capabilityRestriction true c w = some r) :
    (w.releaseCells = [] → w.releaseScg = false → r.release = none) ∧
    (w.affectCells = [] → r.affectCells = []) ∧ (w.maxCc = none → r.maxCc = none) ∧
    (w.affectedBands = [] → r.affectedBands = []) ∧
    (w.avoidedBands = [] → r.avoidedBands = []) := by
  simp only [capabilityRestriction, preferenceIe, ite_true, Option.some.injEq] at h
  subst h
  refine ⟨fun a b => ?_, id, id, fun a => ?_, fun a => ?_⟩
  · simp [releaseProposal, a, b]
  · simp [affectedBands, a]
  · simp [avoidedBands, a]

/-! ## Gaps for measurements and relaxation states -/

structure NeedForGaps where
  /-- Serving cell and whether intra-frequency measurement needs a gap. -/
  intra : List (Nat × Bool)
  /-- Band and whether measuring it needs a gap. -/
  inter : List (Nat × Bool)
  deriving Repr, DecidableEq

/-- `requested` is `requestedTargetBandFilterNR-r16` of the gap requirement
configuration: without it every supported band gets an entry. -/
@[req "REQ-38331-5.7.4.3-148" "REQ-38331-5.7.4.3-149"]
def needForGaps (initiated : Bool) (servingCells supportedBands : List Nat)
    (requested : Option (List Nat)) (intraGapNeeded interGapNeeded : Nat → Bool) :
    Option NeedForGaps :=
  let bands := match requested with
    | some f => supportedBands.filter f.contains
    | none => supportedBands
  preferenceIe initiated
    ⟨servingCells.map fun c => (c, intraGapNeeded c),
      bands.map fun b => (b, interGapNeeded b)⟩

@[req "REQ-38331-5.7.4.3-150" "REQ-38331-5.7.4.3-151"]
def rlmRelaxationState (initiated relaxing : Bool) : Option Bool :=
  preferenceIe initiated relaxing

/-- The bit string with one bit set for each listed serving cell index. -/
def cellBits (cells : List Nat) : Nat := cells.foldr (fun i acc => acc ||| 2 ^ i) 0

/-- Bit `servCellIndex + 1`, counting from one, stands for the serving cell, so
bit `servCellIndex` counting from zero. -/
@[req "REQ-38331-5.7.4.3-152" "REQ-38331-5.7.4.3-153"]
def bfdRelaxationState (initiated : Bool) (relaxing : List Nat) : Option Nat :=
  preferenceIe initiated (cellBits relaxing)

theorem bfd_bit_iff (cells : List Nat) (i : Nat) :
    (cellBits cells).testBit i = true ↔ i ∈ cells := by
  induction cells with
  | nil => simp [cellBits]
  | cons c cs ih =>
    have h : cellBits (c :: cs) = cellBits cs ||| 2 ^ c := rfl
    rw [h, Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow, decide_eq_true_eq,
      List.mem_cons, or_comm, eq_comm]

/-! ## SDT, SCG deactivation, RRM relaxation and neighbours -/

structure NonSdtData where
  resumeCause : Option String := none
  deriving Repr, DecidableEq

@[req "REQ-38331-5.7.4.3-154" "REQ-38331-5.7.4.3-155"]
def nonSdtDataIndication (initiated : Bool) (causeFromUpperLayers : Option String) :
    Option NonSdtData :=
  preferenceIe initiated { resumeCause := causeFromUpperLayers }

inductive ScgPreference where
  | deactivationPreferred
  | noPreference
  deriving Repr, DecidableEq

@[req "REQ-38331-5.7.4.3-156" "REQ-38331-5.7.4.3-157"]
def scgDeactivationPreference (initiated prefersDeactivated : Bool) : Option ScgPreference :=
  preferenceIe initiated (if prefersDeactivated then .deactivationPreferred else .noPreference)

@[req "REQ-38331-5.7.4.3-159" "REQ-38331-5.7.4.3-160"]
def rrmRelaxationFulfilment (initiated fulfilled : Bool) : Option Bool :=
  preferenceIe initiated fulfilled

@[req "REQ-38331-5.7.4.3-161"]
def propagationDelayDifferences (initiated : Bool) (neighbours : List Nat) (difference : Nat → Int) :
    Option (List Int) :=
  preferenceIe initiated (neighbours.map difference)

theorem one_difference_per_neighbour (ns : List Nat) (d : Nat → Int) (l : List Int)
    (h : propagationDelayDifferences true ns d = some l) : l.length = ns.length := by
  simp [propagationDelayDifferences, preferenceIe] at h
  simp [← h]

inductive MultiRx where
  | single
  | multiple
  deriving Repr, DecidableEq

@[req "REQ-38331-5.7.4.3-162" "REQ-38331-5.7.4.3-163"]
def multiRxPreference (initiated simultaneous : Bool) : Option MultiRx :=
  preferenceIe initiated (if simultaneous then .multiple else .single)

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
  /-- The UE can identify PDU Sets, and PSIs, for the flow. -/
  identifiesPduSets : Bool := false
  identifiesPsi : Bool := false
  deriving Repr, DecidableEq

/-- A value goes in the message when it is known and differs from the one
last provided. -/
def news {α : Type} [BEq α] (measured sent : Option α) : Option α :=
  if measured != sent then measured else none

/-- `pdu-SetIdentification`: whether the UE can identify PDU Sets, when not
yet provided or changed. -/
@[req "REQ-38331-5.7.4.3-172" "REQ-38331-5.7.4.3-173"]
def pduSetIdentification (initiated : Bool) (f : Flow) : Option Bool :=
  if initiated then news (some f.identifiesPduSets) f.sent.pduSets else none

@[req "REQ-38331-5.7.4.3-174" "REQ-38331-5.7.4.3-175"]
def psiIdentification (initiated : Bool) (f : Flow) : Option Bool :=
  if initiated then news (some f.identifiesPsi) f.sent.psi else none

@[req "REQ-38331-5.7.4.3-169" "REQ-38331-5.7.4.3-170" "REQ-38331-5.7.4.3-171"]
def changedValues (initiated : Bool) (f : Flow) : Traffic :=
  if initiated then
    { jitter := news f.measured.jitter f.sent.jitter,
      burstArrival := news f.measured.burstArrival f.sent.burstArrival,
      periodicity := news f.measured.periodicity f.sent.periodicity,
      pduSets := pduSetIdentification initiated f,
      psi := psiIdentification initiated f }
  else {}

/-- A message sent on a reconfiguration first stops the prohibit timer of the
flows it is meant to report. -/
@[req "REQ-38331-5.7.4.3-166"]
def stopForReconfiguration (reconfiguration : Bool) (intended : List Flow) : List Flow :=
  if reconfiguration then intended.map fun f => { f with t346l := false } else intended

/-- The flows that go in the message. -/
def sentFlows (reconfiguration : Bool) (intended : List Flow) : List Flow :=
  (stopForReconfiguration reconfiguration intended).filter fun f => !f.t346l

def reportedFlows (reconfiguration : Bool) (intended : List Flow) : List (Nat × Traffic) :=
  (sentFlows reconfiguration intended).map fun f => (f.qfi, changedValues true f)

/-- The entry of one PDU session: its identity and the QFI of each flow. -/
@[req "REQ-38331-5.7.4.3-165" "REQ-38331-5.7.4.3-168"]
def sessionReport (initiated : Bool) (pduSessionId : Nat) (reconfiguration : Bool)
    (intended : List Flow) : Option (Nat × List (Nat × Traffic)) :=
  preferenceIe initiated (pduSessionId, reportedFlows reconfiguration intended)

/-- Each flow that goes in the message starts its prohibit timer. -/
def afterReport (initiated reconfiguration : Bool) (intended : List Flow) : List Flow :=
  if initiated then
    (stopForReconfiguration reconfiguration intended).map fun f =>
      if f.t346l then f else { f with t346l := true }
  else intended

/-- The timer started for each flow that goes in the message, by QFI, with the
value it starts with. -/
@[req "REQ-38331-5.7.4.3-167"]
def startedTimers (initiated reconfiguration : Bool) (ulTrafficInfoProhibitTimer : Nat)
    (intended : List Flow) : List (Nat × Nat) :=
  if initiated then
    (sentFlows reconfiguration intended).map fun f => (f.qfi, ulTrafficInfoProhibitTimer)
  else []

#guard startedTimers true false 100 [{ qfi := 1, t346l := true }, { qfi := 2 }] = [(2, 100)]

theorem prohibited_after_report (r : Bool) (fs : List Flow) :
    ∀ f ∈ afterReport true r fs, f.t346l = true := by
  intro f h
  simp only [afterReport, ite_true] at h
  obtain ⟨g, _, e⟩ := List.mem_map.mp h
  split at e
  · next c => rw [← e]; exact c
  · rw [← e]

theorem prohibited_flow_waits (fs : List Flow) (h : ∀ f ∈ fs, f.t346l = true) :
    reportedFlows false fs = [] := by
  have k : fs.filter (fun f => !f.t346l) = [] := by
    simpa [List.filter_eq_nil_iff] using h
  simp [reportedFlows, sentFlows, stopForReconfiguration, k]

/-- A second message without reconfiguration repeats no flow. -/
theorem no_repeat_while_prohibited (r : Bool) (fs : List Flow) :
    reportedFlows false (afterReport true r fs) = [] :=
  prohibited_flow_waits _ (prohibited_after_report r fs)

theorem reconfiguration_reports_all (fs : List Flow) :
    (reportedFlows true fs).map (·.1) = fs.map (·.qfi) := by
  have h : (stopForReconfiguration true fs).filter (fun f => !f.t346l)
      = stopForReconfiguration true fs := by
    rw [List.filter_eq_self]
    intro f hf
    simp only [stopForReconfiguration, ite_true, List.mem_map] at hf
    obtain ⟨g, _, rfl⟩ := hf
    rfl
  simp only [reportedFlows, sentFlows, h, List.map_map]
  simp [stopForReconfiguration, Function.comp_def]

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
def cancellation (initiated : Bool) (c : GapConfig) (wish : Cancellation) : Option Cancellation :=
  preferenceIe initiated
    { perUe := if c.perUe then wish.perUe else none,
      fr1 := if c.fr1 || c.fr2 then wish.fr1 else none,
      fr2 := if c.fr1 || c.fr2 then wish.fr2 else none,
      perGap := wish.perGap.filter fun g => c.listIds.contains g.1 }

theorem no_gaps_no_ratio (w : Cancellation) : cancellation true {} w = some {} := by
  simp [cancellation, preferenceIe]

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
def statuses (initiated : Bool) (configs : List Config) : List Status :=
  if initiated then
    (configs.filter (·.changed)).map fun c =>
      { id := c.id, applicable := c.applicable, release := !c.applicable && c.preferRelease }
  else []

/-- An entry of `applicabilityReportList`. -/
structure CellStatuses where
  applicabilityCellId : Nat
  applicabilityInfoReportList : List Status
  deriving Repr, DecidableEq

/-- One entry for each serving cell with a change, given by its serving cell
index. -/
@[req "REQ-38331-5.7.4.3-184" "REQ-38331-5.7.4.3-185"]
def applicabilityReport (initiated : Bool) (cells : List (Nat × List Config)) :
    Option (List CellStatuses) :=
  preferenceIe initiated
    ((cells.filter fun c => c.2.any (·.changed)).map fun c =>
      { applicabilityCellId := c.1, applicabilityInfoReportList := statuses initiated c.2 })

theorem release_only_of_inapplicable (cs : List Config) (s : Status) (h : s ∈ statuses true cs)
    (k : s.release = true) : s.applicable = false := by
  simp only [statuses, ite_true, List.mem_map] at h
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
def startDataCollection (initiated prefersToStart : Bool) (cells : List Cell) :
    Option DataCollection :=
  preferenceIe initiated
    (if !prefersToStart then {}
    else if cells.all (·.candidates.isEmpty) then { request := true }
    else
      { preferred := (cells.filter fun c => !c.candidates.isEmpty && !c.preferred.isEmpty).map
          fun c => (c.index, c.preferred.filter c.candidates.contains) })

/-- `stop` lists, for each cell, the configurations the UE no longer wants. -/
@[req "REQ-38331-5.7.4.3-194" "REQ-38331-5.7.4.3-195"]
def stopDataCollection (initiated : Bool) (cells : List Cell) : Option DataCollection :=
  preferenceIe initiated
    { stop := (cells.filter fun c => !c.stop.isEmpty).map fun c => (c.index, c.stop) }

/-! ## Logged data, reference locations and beam sweeping -/

inductive Memory where
  | full
  | aboveThreshold
  deriving Repr, DecidableEq

@[req "REQ-38331-5.7.4.3-196"]
def lowPowerState (initiated entered : Bool) : Option Bool :=
  if initiated && entered then some true else none

@[req "REQ-38331-5.7.4.3-197" "REQ-38331-5.7.4.3-198"]
def memoryStatus (initiated full : Bool) (amount : Nat) (threshold : Option Nat) :
    Option Memory :=
  if !initiated then none
  else if full then some .full
  else if threshold.any (· ≤ amount) then some .aboveThreshold else none

theorem full_takes_precedence (a : Nat) (t : Option Nat) :
    memoryStatus true true a t = some .full := rfl

@[req "REQ-38331-5.7.4.3-199"]
def closestReferenceLocations (initiated : Bool) (distance : Nat → Nat) (locations : List Nat)
    (count : Nat) : Option (List Nat) :=
  preferenceIe initiated ((locations.mergeSort fun a b => distance a ≤ distance b).take count)

theorem closest_bounded (d : Nat → Nat) (ls : List Nat) (n : Nat) (l : List Nat)
    (h : closestReferenceLocations true d ls n = some l) : l.length ≤ n := by
  simp [closestReferenceLocations, preferenceIe] at h
  rw [← h, List.length_take]
  exact Nat.min_le_left _ _

inductive Fbs where
  | notPreferred
  | preferred
  deriving Repr, DecidableEq

@[req "REQ-38331-5.7.4.3-200" "REQ-38331-5.7.4.3-201"]
def fbsPreference (initiated wantsSweeping : Bool) : Option Fbs :=
  preferenceIe initiated (if wantsSweeping then .preferred else .notPreferred)

/-! ## Examples -/

#guard bfdRelaxationState true [0, 2] = some 5
#guard avoidedBands true [78, 1] { avoidedBands := [[78, 1], [3]] } = [[1, 2]]
#guard memoryStatus true false 10 (some 8) = some .aboveThreshold
#guard (startDataCollection true true [{ index := 1 }]).map (·.request) = some true
#guard closestReferenceLocations true id [7, 2, 5] 2 = some [2, 5]
#guard (reportedFlows false [{ qfi := 1, t346l := true }, { qfi := 2 }]).map (·.1) = [2]

end FiveGLean.TS38331.UaiPrefs
