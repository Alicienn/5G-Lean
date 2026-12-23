/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clause 5.3.3.2: clean up when a connection is (re)established

On initiating connection establishment or resume the UE releases the dedicated
features of the previous connection and stops their timers, then applies the
default lower layer configuration and starts T300.

Not modelled: MR-DC release, LWA and LWIP release (see the WLAN clauses) and
NB-IoT.
-/

namespace FiveGLean.TS36331.Establishment

/-- Dedicated features released on initiation. -/
inductive Feature
  | pMaxEutra | pMaxUeFr1 | tdmPattern | otherConfigScg
  | powerPrefIndication | reportProximity | obtainLocation | btNameList
  | wlanNameList | measUncomBarPre | idcConfig | spsAssistanceInfoReport
  | scgDeactivationPreference | measSubframePatternPCell | scgConfiguration | naicsPCell
  | bwPreference | delayBudgetReporting | ailcBit | uplinkDataCompression
  | overheatingAssistance
  /-- Anything that stays. -/
  | other (n : Nat)
  deriving Repr, DecidableEq

/-- Whether the clause releases a feature. -/
def released : Feature → Bool
  | .other _ => false
  | _ => true

/-- The prohibit timer that goes with a released feature. -/
def timerOf : Feature → Option Nat
  | .powerPrefIndication => some 340
  | .scgDeactivationPreference => some 346
  | .bwPreference => some 341
  | .delayBudgetReporting => some 342
  | .overheatingAssistance => some 345
  | _ => none

/-- The configured features and the running timers. -/
structure State where
  configured : List Feature := []
  timers : List Nat := []
  deriving Repr, DecidableEq

/-- Release of p-Max values, the TDM pattern and the SCG `otherConfig`. -/
@[req "REQ-36331-5.3.3.2-034" "REQ-36331-5.3.3.2-035" "REQ-36331-5.3.3.2-036"
  "REQ-36331-5.3.3.2-037"]
def releasesPower : List Feature := [.pMaxEutra, .pMaxUeFr1, .tdmPattern, .otherConfigScg]

/-- Power preference, proximity, location and Bluetooth reporting. -/
@[req "REQ-36331-5.3.3.2-040" "REQ-36331-5.3.3.2-041" "REQ-36331-5.3.3.2-042"
  "REQ-36331-5.3.3.2-043"]
def releasesReporting : List Feature :=
  [.powerPrefIndication, .reportProximity, .obtainLocation, .btNameList]

/-- WLAN names, barring measurements, IDC and SPS assistance. -/
@[req "REQ-36331-5.3.3.2-044" "REQ-36331-5.3.3.2-045" "REQ-36331-5.3.3.2-046"
  "REQ-36331-5.3.3.2-047"]
def releasesAssistance : List Feature :=
  [.wlanNameList, .measUncomBarPre, .idcConfig, .spsAssistanceInfoReport]

/-- SCG deactivation preference, the PCell subframe pattern, the SCG and NAICS. -/
@[req "REQ-36331-5.3.3.2-048" "REQ-36331-5.3.3.2-049" "REQ-36331-5.3.3.2-050"
  "REQ-36331-5.3.3.2-051"]
def releasesScg : List Feature :=
  [.scgDeactivationPreference, .measSubframePatternPCell, .scgConfiguration, .naicsPCell]

/-- Bandwidth preference, delay budget, AILC and UDC. -/
@[req "REQ-36331-5.3.3.2-054" "REQ-36331-5.3.3.2-055" "REQ-36331-5.3.3.2-056"
  "REQ-36331-5.3.3.2-057"]
def releasesOthers : List Feature :=
  [.bwPreference, .delayBudgetReporting, .ailcBit, .uplinkDataCompression]

/-- The whole clean up, including the overheating assistance. -/
@[req "REQ-36331-5.3.3.2-058"]
def cleanUp (s : State) : State :=
  let gone := s.configured.filter released
  { configured := s.configured.filter fun f => !released f,
    timers := s.timers.filter fun t => !(gone.filterMap timerOf).contains t }

/-- Every listed feature is one that the clean up releases. -/
theorem listed_released :
    ∀ f ∈ releasesPower ++ releasesReporting ++ releasesAssistance ++ releasesScg ++
      releasesOthers, released f = true := by decide

/-- After the clean up only features outside the list remain. -/
theorem only_others (s : State) : ∀ f ∈ (cleanUp s).configured, released f = false := by
  intro f hf
  simpa [cleanUp] using (List.mem_filter.mp hf).2

/-- The timer of a released, configured feature is stopped. -/
theorem timer_stopped (s : State) (f : Feature) (t : Nat) (hf : f ∈ s.configured)
    (hr : released f = true) (ht : timerOf f = some t) : t ∉ (cleanUp s).timers := by
  intro h
  have h2 := (List.mem_filter.mp h).2
  have : t ∈ (s.configured.filter released).filterMap timerOf :=
    List.mem_filterMap.mpr ⟨f, List.mem_filter.mpr ⟨hf, hr⟩, ht⟩
  simp [this] at h2

/-- The defaults applied before the request is sent, and T300. -/
structure Setup where
  physical : Bool := false
  sps : Bool := false
  mac : Bool := false
  ccch : Bool := false
  taCommon : Bool := false
  taReporting : Bool := false
  t300 : Bool := false
  deriving Repr, DecidableEq

/-- Default physical, SPS, MAC and CCCH configurations. -/
@[req "REQ-36331-5.3.3.2-099" "REQ-36331-5.3.3.2-100" "REQ-36331-5.3.3.2-101"
  "REQ-36331-5.3.3.2-102"]
def applyDefaults (s : Setup) : Setup :=
  { s with physical := true, sps := true, mac := true, ccch := true }

/-- Time alignment and T300. -/
@[req "REQ-36331-5.3.3.2-103" "REQ-36331-5.3.3.2-104" "REQ-36331-5.3.3.2-105"]
def startRequest (s : Setup) : Setup :=
  { applyDefaults s with taCommon := true, taReporting := true, t300 := true }

end FiveGLean.TS36331.Establishment
