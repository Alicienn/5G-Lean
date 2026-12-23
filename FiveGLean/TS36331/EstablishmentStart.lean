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
  /-- A proximity status reporting timer of `reportProximityConfig` runs. -/
  proximityTimer : Bool := false
  deriving Repr, DecidableEq

/-- The connection the UE resumes, if it resumes one. -/
structure Resume where
  /-- Resumption from a suspended connection or from RRC_INACTIVE. -/
  resuming : Bool := false
  wasEnDc : Bool := false
  /-- The UE supports maintaining the SCG configuration upon resumption. -/
  keepsScg : Bool := false
  wasDc : Bool := false

/-- Resuming after (NG)EN-DC: the p-Max values and the TDM pattern go unless
the UE keeps the SCG configuration, the `otherConfig` of the SCG goes always. -/
@[req "REQ-36331-5.3.3.2-034" "REQ-36331-5.3.3.2-035" "REQ-36331-5.3.3.2-036"
  "REQ-36331-5.3.3.2-037"]
def releasesPower (r : Resume) : List Feature :=
  if r.resuming && r.wasEnDc then
    (if r.keepsScg then [] else [.pMaxEutra, .pMaxUeFr1, .tdmPattern]) ++ [.otherConfigScg]
  else []

/-- Power preference, proximity, location and Bluetooth reporting. -/
@[req "REQ-36331-5.3.3.2-042"
  "REQ-36331-5.3.3.2-043"]
def releasesReporting (r : Resume) : List Feature :=
  if r.resuming then [.powerPrefIndication, .reportProximity, .obtainLocation, .btNameList]
  else []

/-- WLAN names, barring measurements, IDC and SPS assistance. -/
@[req "REQ-36331-5.3.3.2-044" "REQ-36331-5.3.3.2-045" "REQ-36331-5.3.3.2-046"
  "REQ-36331-5.3.3.2-047"]
def releasesAssistance (r : Resume) : List Feature :=
  if r.resuming then [.wlanNameList, .measUncomBarPre, .idcConfig, .spsAssistanceInfoReport]
  else []

/-- SCG deactivation preference, the PCell subframe pattern, the SCG of a UE
that was in DC, and NAICS. -/
@[req "REQ-36331-5.3.3.2-049" "REQ-36331-5.3.3.2-050"
  "REQ-36331-5.3.3.2-051"]
def releasesScg (r : Resume) : List Feature :=
  if r.resuming then
    [.scgDeactivationPreference, .measSubframePatternPCell] ++
      (if r.wasDc then [.scgConfiguration] else []) ++ [.naicsPCell]
  else []

/-- Bandwidth preference, delay budget, AILC and UDC. -/
@[req "REQ-36331-5.3.3.2-056" "REQ-36331-5.3.3.2-057"]
def releasesOthers (r : Resume) : List Feature :=
  if r.resuming then [.bwPreference, .delayBudgetReporting, .ailcBit, .uplinkDataCompression]
  else []

/-- Everything released on initiation, including the overheating assistance. -/
def releases (r : Resume) : List Feature :=
  releasesPower r ++ releasesReporting r ++ releasesAssistance r ++ releasesScg r ++
    releasesOthers r ++ (if r.resuming then [.overheatingAssistance] else [])

/-- Release the features of `released` and stop the timers that go with the
configured ones. -/
def releaseSome (released : List Feature) (s : State) : State :=
  let gone := s.configured.filter released.contains
  { configured := s.configured.filter fun f => !released.contains f,
    timers := s.timers.filter fun t => !(gone.filterMap timerOf).contains t,
    proximityTimer := s.proximityTimer && !gone.contains .reportProximity }

/-- The features of this clause that are released together with a timer. -/
def timedFeatures : List Feature :=
  [.powerPrefIndication, .reportProximity, .scgDeactivationPreference, .bwPreference,
    .delayBudgetReporting]

/-- On resumption the features that have a timer are released and T340, T341,
T342, T346 and the proximity status reporting timer stop. -/
@[req "REQ-36331-5.3.3.2-040" "REQ-36331-5.3.3.2-041" "REQ-36331-5.3.3.2-048"
  "REQ-36331-5.3.3.2-054"]
def releaseTimed (r : Resume) (s : State) : State :=
  releaseSome (if r.resuming then timedFeatures else []) s

/-- Delay budget reporting is released on resumption and T342 stops. -/
@[req "REQ-36331-5.3.3.2-055"]
def releaseDelayBudget (r : Resume) (s : State) : State :=
  releaseSome (if r.resuming then [.delayBudgetReporting] else []) s

/-- The whole clean up, with the timers of the released, configured features
stopped. -/
@[req "REQ-36331-5.3.3.2-058"]
def cleanUp (r : Resume) (s : State) : State := releaseSome (releases r) s

/-- A new connection, which is no resumption, releases none of these. -/
theorem establishment_keeps (s : State) : (cleanUp {} s).configured = s.configured := by
  have h : releases {} = [] := rfl
  simp [cleanUp, releaseSome, h]

/-- The timer of a released, configured feature is stopped. -/
theorem timer_stopped (r : Resume) (s : State) (f : Feature) (t : Nat) (hf : f ∈ s.configured)
    (hr : f ∈ releases r) (ht : timerOf f = some t) : t ∉ (cleanUp r s).timers := by
  intro h
  have h2 := (List.mem_filter.mp h).2
  have : t ∈ (s.configured.filter (releases r).contains).filterMap timerOf :=
    List.mem_filterMap.mpr ⟨f, List.mem_filter.mpr ⟨hf, by simpa using hr⟩, ht⟩
  simp [this] at h2

/-- The defaults applied before the request is sent, and T300. -/
structure Setup where
  physical : Bool := false
  sps : Bool := false
  mac : Bool := false
  ccch : Bool := false
  deriving Repr, DecidableEq

/-- Default physical, SPS, MAC and CCCH configurations. -/
@[req "REQ-36331-5.3.3.2-099" "REQ-36331-5.3.3.2-100" "REQ-36331-5.3.3.2-101"
  "REQ-36331-5.3.3.2-102"]
def applyDefaults (s : Setup) : Setup :=
  { s with physical := true, sps := true, mac := true, ccch := true }

end FiveGLean.TS36331.Establishment
