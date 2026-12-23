/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clause 5.3.10.9: the other configuration

Each `setup` turns a reporting capability on, each `release` turns it off and
stops its timer. The whole configuration is a set of switches.
-/

namespace FiveGLean.TS36331.OtherConfiguration

/-- The features configured by `otherConfig`. -/
inductive Feature
  | proximityEutra
  | proximityUtra
  | location
  | idc
  | idcUlCa
  | idcHardwareSharing
  | idcMrdc
  | autonomousDenial
  | powerPreference
  | spsAssistance
  | bandwidthPreference
  | delayBudget
  | overheating
  | overheatingScg
  | rlmEvents
  | rlmMpdcch
  | appLayer
  | localCache
  deriving Repr, DecidableEq

/-- The timers stopped on release. -/
inductive Timer
  | t342
  | t343
  | t345
  deriving Repr, DecidableEq

structure State where
  on : List Feature
  running : List Timer
  deriving Repr, DecidableEq

/-- `setup` adds the feature. -/
@[req "REQ-36331-5.3.10.9-002" "REQ-36331-5.3.10.9-004" "REQ-36331-5.3.10.9-007"
  "REQ-36331-5.3.10.9-008"]
def setup (s : State) (f : Feature) : State :=
  if s.on.contains f then s else { s with on := s.on ++ [f] }

/-- The timer of a feature. -/
def timerOf : Feature → Option Timer
  | .delayBudget => some .t342
  | .rlmEvents => some .t343
  | .overheating => some .t345
  | .overheatingScg => some .t345
  | _ => none

/-- `release` removes the feature and stops its timer. -/
@[req "REQ-36331-5.3.10.9-003" "REQ-36331-5.3.10.9-005" "REQ-36331-5.3.10.9-011"
  "REQ-36331-5.3.10.9-013"]
def release (s : State) (f : Feature) : State :=
  ⟨s.on.filter (· ≠ f), s.running.filter fun t => timerOf f ≠ some t⟩

@[req "REQ-36331-5.3.10.9-015" "REQ-36331-5.3.10.9-017" "REQ-36331-5.3.10.9-019"]
theorem released (s : State) (f : Feature) : f ∉ (release s f).on := by
  simp [release]

@[req "REQ-36331-5.3.10.9-009" "REQ-36331-5.3.10.9-010" "REQ-36331-5.3.10.9-012"
  "REQ-36331-5.3.10.9-014"]
theorem setup_on (s : State) (f : Feature) : f ∈ (setup s f).on := by
  unfold setup
  split
  · next h => simpa using h
  · simp

@[req "REQ-36331-5.3.10.9-016" "REQ-36331-5.3.10.9-018" "REQ-36331-5.3.10.9-020"
  "REQ-36331-5.3.10.9-022"]
theorem setup_idempotent (s : State) (f : Feature) : setup (setup s f) f = setup s f := by
  have h : (setup s f).on.contains f = true := by simpa using setup_on s f
  have id : ∀ t : State, t.on.contains f = true → setup t f = t := fun t ht => by
    simp only [setup, ht, ite_true]
  exact id _ h

@[req "REQ-36331-5.3.10.9-023" "REQ-36331-5.3.10.9-026" "REQ-36331-5.3.10.9-027"]
theorem setup_keeps (s : State) (f g : Feature) (hg : g ∈ s.on) : g ∈ (setup s f).on := by
  unfold setup
  split
  · exact hg
  · simp [hg]

theorem release_keeps_others (s : State) (f g : Feature) (h : g ≠ f) (hg : g ∈ s.on) :
    g ∈ (release s f).on := by
  simp [release, List.mem_filter, hg, h]

/-- The timers are stopped by the releases of the features that own them. -/
@[req "REQ-36331-5.3.10.9-021" "REQ-36331-5.3.10.9-024" "REQ-36331-5.3.10.9-025"
  "REQ-36331-5.3.10.9-028"]
theorem timer_stopped (s : State) (f : Feature) (t : Timer) (h : timerOf f = some t) :
    t ∉ (release s f).running := by
  simp [release, List.mem_filter, h]

theorem release_no_timer (s : State) (f : Feature) (h : timerOf f = none) :
    (release s f).running = s.running := by
  simp [release, h]

/-! ## Application layer measurements and location -/

inductive AppLayer
  | forwardContainer
  | reportEnabled
  | clearUpperLayers
  | discardReports
  | reportDisabled
  deriving Repr, DecidableEq

@[req "REQ-36331-5.3.10.9-029" "REQ-36331-5.3.10.9-030" "REQ-36331-5.3.10.9-031"
  "REQ-36331-5.3.10.9-032"]
def appLayer (configured : Bool) : List AppLayer :=
  if configured then [.forwardContainer, .reportEnabled]
  else [.clearUpperLayers, .discardReports, .reportDisabled]

@[req "REQ-36331-5.3.10.9-033"]
theorem app_release_disables : .reportDisabled ∈ appLayer false := by decide

/-- Location is attempted for the following reports, and the local cache bit
follows its configuration. -/
@[req "REQ-36331-5.3.10.9-006" "REQ-36331-5.3.10.9-034" "REQ-36331-5.3.10.9-035"]
def cacheAndLocation (location cache : Bool) : List Feature :=
  (if location then [.location] else []) ++ (if cache then [.localCache] else [])

end FiveGLean.TS36331.OtherConfiguration
