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

/-- The timer of a feature. -/
def timerOf : Feature → Option Timer
  | .delayBudget => some .t342
  | .rlmEvents => some .t343
  | .overheating => some .t345
  | .overheatingScg => some .t345
  | _ => none

/-- `release` removes the feature and stops its timer. -/
@[req "REQ-36331-5.3.10.9-021" "REQ-36331-5.3.10.9-024" "REQ-36331-5.3.10.9-025"]
def release (s : State) (f : Feature) : State :=
  ⟨s.on.filter (· ≠ f), s.running.filter fun t => timerOf f ≠ some t⟩

theorem release_keeps_others (s : State) (f g : Feature) (h : g ≠ f) (hg : g ∈ s.on) :
    g ∈ (release s f).on := by
  simp [release, List.mem_filter, hg, h]

/-- The timers are stopped by the releases of the features that own them. -/
theorem timer_stopped (s : State) (f : Feature) (t : Timer) (h : timerOf f = some t) :
    t ∉ (release s f).running := by
  simp [release, List.mem_filter, h]

theorem release_no_timer (s : State) (f : Feature) (h : timerOf f = none) :
    (release s f).running = s.running := by
  simp [release, h]

/-! ## Application layer measurements and location -/

inductive AppLayer
  /-- Forward `measConfigAppLayerContainer` to upper layers considering the
  service type. -/
  | forwardContainer (serviceType : Nat)
  /-- Configured to send application layer measurement reports. -/
  | reportEnabled
  | clearUpperLayers
  | discardReports
  | reportDisabled
  deriving Repr, DecidableEq

@[req "REQ-36331-5.3.10.9-029" "REQ-36331-5.3.10.9-030" "REQ-36331-5.3.10.9-031"
  "REQ-36331-5.3.10.9-032"]
def appLayer : Option Nat → List AppLayer
  | some serviceType => [.forwardContainer serviceType, .reportEnabled]
  | none => [.clearUpperLayers, .discardReports, .reportDisabled]

/-- Location is attempted for the following reports, and the local cache bit
follows its configuration. -/
@[req "REQ-36331-5.3.10.9-006" "REQ-36331-5.3.10.9-034"]
def cacheAndLocation (location cache : Bool) : List Feature :=
  (if location then [.location] else []) ++ (if cache then [.localCache] else [])

end FiveGLean.TS36331.OtherConfiguration
