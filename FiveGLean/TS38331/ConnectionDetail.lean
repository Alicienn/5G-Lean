/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS33501.StateTransitions

/-!
# TS 38.331 clauses 5.3.3 and 5.3.13: detail of establishment and resume

`UE.lean` models the state changes. This module covers what goes in the
messages, what a fallback releases, and cell changes while a request is pending.
What a resume releases, restores and configures is in `Resume`; the record of a
failed request is in `ConnEstFailReport`.
-/

namespace FiveGLean.TS38331.ConnDetail

open FiveGLean.Spec

/-! ## `RRCSetupRequest` (5.3.3.3) -/

inductive UeIdentity where
  | ng5gSTmsiPart1 (v : Nat)
  | randomValue (v : Nat)
  deriving Repr, DecidableEq

/-- The 39-bit part of the 5G-S-TMSI if upper layers give one, else a random
39-bit value. -/
@[req "REQ-38331-5.3.3.3-002" "REQ-38331-5.3.3.3-003"]
def ueIdentity (sTmsi : Option Nat) (random : Nat) : UeIdentity :=
  match sTmsi with
  | some t => .ng5gSTmsiPart1 (t % 2 ^ 39)
  | none => .randomValue (random % 2 ^ 39)

theorem identity_fits_39_bits (t : Option Nat) (r : Nat) :
    match ueIdentity t r with
    | .ng5gSTmsiPart1 v => v < 2 ^ 39
    | .randomValue v => v < 2 ^ 39 := by
  cases t <;> exact Nat.mod_lt _ (by decide)

/-- While the answer is pending the UE keeps measuring for cell re-selection
and reselects when the conditions hold. An (e)RedCap UE whose RedCap-specific
initial downlink BWP has no CD-SSB is free to stop. -/
@[req "REQ-38331-5.3.3.3-005" "REQ-38331-5.3.13.3-016"]
def mustKeepMeasuring (redCap initialBwpHasCdSsb : Bool) : Bool := !redCap || initialBwpHasCdSsb

/-- The slice group of highest priority among those that `SIB1` includes (as
pairs of identity and priority) and that are associated with the slices that
trigger the access. A lower priority value is a higher priority, 0 the highest
(TS 24.501 clause 9.11.3.87). -/
@[req "REQ-38331-5.3.3.2-004" "REQ-38331-5.3.13.2-006"]
def nsagToApply (sib1Nsags : List (Nat × Nat)) (associated : List Nat) : Option (Nat × Nat) :=
  (sib1Nsags.filter fun c => associated.contains c.1).foldl (fun best c =>
    match best with
    | none => some c
    | some b => if c.2 < b.2 then some c else some b) none

#guard nsagToApply [(1, 5), (2, 0), (3, 7)] [1, 2, 3] = some (2, 0)

/-! ## Receiving `RRCSetup` (5.3.3.4) -/

/-- What the release of the RRC configuration on a fallback leaves. -/
inductive Kept where
  | defaultL1
  | defaultMacCellGroup
  | ccch
  | broadcastMrbs
  deriving Repr, DecidableEq

inductive Step where
  | ceaseForwarding
  | stopCgSdtTat
  | startPtagTat
  | stopPosSrsTat
  | stopPosSrsValidityTat
  | resetMac
  /-- Release the RRC configuration, all but `kept`. -/
  | releaseConfiguration (kept : List Kept)
  | stopT319a
  | sdtNotOngoing
  | stopT390
  | barringAlleviation
  | stopT320
  | stopT331
  | measurementsStopped
  | stopRelayReselection
  deriving Repr, DecidableEq

structure Fallback where
  ncrMt : Bool := false
  cgSdt : Bool := false
  posSrs : Bool := false
  posValidityArea : Bool := false
  multicastInactive : Bool := false
  /-- The `timeAlignmentTimer` of the PTAG of `tag-Id` is running. -/
  ptagTatRunning : Bool := false
  deriving Repr, DecidableEq

/-- What a fallback from resume or re-establishment undoes first. -/
def timingSteps (f : Fallback) : List Step :=
  (if f.ncrMt then [.ceaseForwarding] else [])
    ++ (if f.cgSdt then .stopCgSdtTat :: (if f.ptagTatRunning then [] else [.startPtagTat])
      else [])
    ++ (if f.posSrs then [.stopPosSrsTat] else [])

def fallbackSteps (f : Fallback) : List Step :=
  timingSteps f ++ (if f.posValidityArea then [.stopPosSrsValidityTat] else [])
    ++ (if f.multicastInactive then [.resetMac] else [])
    ++ [.releaseConfiguration [.defaultL1, .defaultMacCellGroup, .ccch, .broadcastMrbs]]

theorem fallback_releases (f : Fallback) : .releaseConfiguration
    [.defaultL1, .defaultMacCellGroup, .ccch, .broadcastMrbs] ∈ fallbackSteps f := by
  simp [fallbackSteps]

/-- The message that an `RRCSetup` answers. -/
inductive SetupAnswers where
  | setupRequest
  | reestablishmentRequest
  /-- `RRCResumeRequest` or `RRCResumeRequest1`. -/
  | resumeRequest
  deriving Repr, DecidableEq

/-- What an `RRCSetup` undoes: only one that answers a re-establishment or a
resume request has something to fall back from. -/
def onSetupFallback (answers : SetupAnswers) (f : Fallback) : List Step :=
  if answers = .setupRequest then [] else fallbackSteps f

/-- An NCR-MT tells NCR-Fwd to stop, and the time alignment timers of CG-SDT and
of positioning SRS are handled. -/
@[req "REQ-38331-5.3.3.4-002" "REQ-38331-5.3.3.4-003" "REQ-38331-5.3.3.4-004"
  "REQ-38331-5.3.3.4-005"]
theorem fallback_stops_timers (answers : SetupAnswers) (h : answers ≠ .setupRequest)
    (f : Fallback) :
    (f.ncrMt = true → .ceaseForwarding ∈ onSetupFallback answers f) ∧
      (f.cgSdt = true → .stopCgSdtTat ∈ onSetupFallback answers f ∧
        (f.ptagTatRunning = false → .startPtagTat ∈ onSetupFallback answers f)) ∧
      (f.posSrs = true → .stopPosSrsTat ∈ onSetupFallback answers f) := by
  simp only [onSetupFallback, h, ↓reduceIte, fallbackSteps, timingSteps]
  refine ⟨fun a => by simp [a], fun a => ⟨by simp [a], fun b => by simp [a, b]⟩,
    fun a => by simp [a]⟩

/-- The validity area timer of positioning SRS stops, and a UE that receives
multicast in inactive resets MAC. -/
@[req "REQ-38331-5.3.3.4-006" "REQ-38331-5.3.3.4-007"]
theorem fallback_resets (answers : SetupAnswers) (h : answers ≠ .setupRequest) (f : Fallback) :
    (f.posValidityArea = true → .stopPosSrsValidityTat ∈ onSetupFallback answers f) ∧
      (f.multicastInactive = true → .resetMac ∈ onSetupFallback answers f) := by
  simp only [onSetupFallback, h, ↓reduceIte, fallbackSteps]
  exact ⟨fun a => by simp [a], fun a => by simp [a]⟩

/-- The RRC configuration is released except for the default L1 values, the
default MAC Cell Group and CCCH configurations and the broadcast MRBs. -/
@[req "REQ-38331-5.3.3.4-011"]
theorem fallback_releases_configuration (answers : SetupAnswers) (h : answers ≠ .setupRequest)
    (f : Fallback) :
    .releaseConfiguration [.defaultL1, .defaultMacCellGroup, .ccch, .broadcastMrbs] ∈
      onSetupFallback answers f := by
  simp only [onSetupFallback, h, ↓reduceIte, fallbackSteps]
  simp

#guard onSetupFallback .setupRequest { ncrMt := true } = []

@[req "REQ-38331-5.3.3.4-021" "REQ-38331-5.3.3.4-022"]
def onSetupTimers (t319a : Bool) : List Step :=
  if t319a then [.stopT319a, .sdtNotOngoing] else []

/-- `RRCReject` with T319a running stops it and ends the SDT procedure. -/
@[req "REQ-38331-5.3.15.2-004"]
def onRejectT319a (t319aRunning : Bool) : List Step :=
  if t319aRunning then [.stopT319a, .sdtNotOngoing] else []

@[req "REQ-38331-5.3.3.4-023" "REQ-38331-5.3.3.4-027"]
def onSetupBarring (t390 : Bool) : List Step :=
  (if t390 then [.stopT390, .barringAlleviation] else []) ++ [.stopT320]

/-- On a setup that answers a resume or setup request, the idle measurements
of T331 end and an L2 U2N Remote or Intermediate Relay UE stops relay
(re)selection. -/
@[req "REQ-38331-5.3.3.4-028" "REQ-38331-5.3.3.4-032"]
def onSetupConnect (answersResumeOrSetup t331 relayedUe : Bool) : List Step :=
  if answersResumeOrSetup then
    (if t331 then [.stopT331, .measurementsStopped] else [])
      ++ if relayedUe then [.stopRelayReselection] else []
  else []

/-- The sidelink parts of the message, applied as in a reconfiguration. -/
inductive SidelinkStep where
  /-- 5.3.5.16. -/
  | remoteUeConfiguration
  /-- 5.3.5.14. -/
  | dedicatedConfiguration
  deriving Repr, DecidableEq

@[req "REQ-38331-5.3.3.4-035"]
def sidelinkParts (remoteUeConfig dedicatedConfig : Bool) : List SidelinkStep :=
  (if remoteUeConfig then [.remoteUeConfiguration] else [])
    ++ (if dedicatedConfig then [.dedicatedConfiguration] else [])

/-! ### The failure report of the connection lost before this one -/

/-- The parts of `VarRLF-Report` that a reconnection fills in. -/
structure RlfReport where
  plmns : List Nat
  snpns : List Nat := []
  reconnectCell : Option (Nat × Nat) := none
  /-- The last radio link failure or reconfiguration with sync failure. -/
  lastFailure : Nat
  /-- The first one in `failedPCellId`. -/
  firstFailure : Nat
  choCell : Option Nat := none
  ltmRecoveryCell : Option Nat := none
  timeUntilReconnection : Option Nat := none
  deriving Repr, DecidableEq

/-- What is known when the setup arrives. -/
structure Reconnection where
  now : Nat
  rplmn : Nat
  snpn : Option Nat := none
  /-- The first `RRCSetup` since the failure was declared. -/
  firstSetup : Bool := true
  choReporting : Bool := false
  ltmReporting : Bool := false
  /-- Global identity and tracking area code of the PCell. -/
  pCell : Nat × Nat
  deriving Repr, DecidableEq

/-- The report is filled in once, under a network that may read it. For a
conditional handover or LTM recovery the time runs from the first failure. -/
@[req "REQ-38331-5.3.3.4-036" "REQ-38331-5.3.3.4-037" "REQ-38331-5.3.3.4-038"]
def reconnected (c : Reconnection) (r : RlfReport) : RlfReport :=
  if (r.plmns.contains c.rplmn || c.snpn.any r.snpns.contains) && r.reconnectCell.isNone
      && c.firstSetup then
    let since := if (c.choReporting && r.choCell.isSome) ||
        (c.ltmReporting && r.ltmRecoveryCell.isSome) then r.firstFailure else r.lastFailure
    { r with timeUntilReconnection := some (c.now - since), reconnectCell := some c.pCell }
  else r

/-- A report already completed by a re-establishment or an earlier setup is left
as it is. -/
theorem completed_report_kept (c : Reconnection) (r : RlfReport) (x : Nat × Nat)
    (h : r.reconnectCell = some x) : reconnected c r = r := by
  simp [reconnected, h]

/-- The same for the report of TS 36.331 after an LTE failure. -/
@[req "REQ-38331-5.3.3.4-039" "REQ-38331-5.3.3.4-040"]
def reconnectedAfterLte (interRatReporting : Bool) (c : Reconnection) (r : RlfReport) :
    RlfReport :=
  if interRatReporting && r.plmns.contains c.rplmn && r.reconnectCell.isNone && c.firstSetup then
    { r with timeUntilReconnection := some (c.now - r.lastFailure),
             reconnectCell := some c.pCell }
  else r

/-! ### Application layer measurement configurations -/

structure AppConfig where
  id : Nat
  /-- `appLayerIdleInactiveConfig` is configured. -/
  keptInIdle : Bool
  /-- `plmn-IdentityList` in `VarAppLayerPLMN-ListConfig`. -/
  plmns : List Nat := []
  deriving Repr, DecidableEq

inductive AppAction where
  | informRelease (id : Nat)
  | release (id : Nat)
  | discardReports (id : Nat)
  | notConfiguredToReport (id : Nat)
  deriving Repr, DecidableEq

def releaseApp (c : AppConfig) : List AppAction :=
  [.informRelease c.id, .release c.id, .discardReports c.id, .notConfiguredToReport c.id]

/-- On fallback, the configurations not kept for idle or inactive states are
released with their reports. -/
def releasedOnFallback (configs : List AppConfig) : List AppAction :=
  (configs.filter fun c => !c.keptInIdle).flatMap releaseApp

/-- The application layer measurement configurations released on an `RRCSetup`:
those of a fallback from a resume or re-establishment request. -/
def appOnSetup (answers : SetupAnswers) (configs : List AppConfig) : List AppAction :=
  if answers = .setupRequest then [] else releasedOnFallback configs

/-- Each configuration without `appLayerIdleInactiveConfig` is forwarded as
released, released, its reports are discarded and the UE is no longer configured
to report it. -/
@[req "REQ-38331-5.3.3.4-013" "REQ-38331-5.3.3.4-014" "REQ-38331-5.3.3.4-015"
  "REQ-38331-5.3.3.4-016"]
theorem fallback_releases_app_config (answers : SetupAnswers) (h : answers ≠ .setupRequest)
    (configs : List AppConfig) (c : AppConfig) (hc : c ∈ configs) (k : c.keptInIdle = false) :
    .informRelease c.id ∈ appOnSetup answers configs ∧
      .release c.id ∈ appOnSetup answers configs ∧
      .discardReports c.id ∈ appOnSetup answers configs ∧
      .notConfiguredToReport c.id ∈ appOnSetup answers configs := by
  have m : ∀ a ∈ releaseApp c, a ∈ appOnSetup answers configs := by
    intro a ha
    simp only [appOnSetup, h, ↓reduceIte, releasedOnFallback]
    exact List.mem_flatMap.mpr ⟨c, List.mem_filter.mpr ⟨hc, by simp [k]⟩, ha⟩
  exact ⟨m _ (by simp [releaseApp]), m _ (by simp [releaseApp]), m _ (by simp [releaseApp]),
    m _ (by simp [releaseApp])⟩

/-- On every setup, the kept configurations are released outside their PLMN
list. -/
@[req "REQ-38331-5.3.3.4-041" "REQ-38331-5.3.3.4-042" "REQ-38331-5.3.3.4-043"
  "REQ-38331-5.3.3.4-044"]
def releasedOutsidePlmn (rplmn : Nat) (configs : List AppConfig) : List AppAction :=
  (configs.filter fun c => c.keptInIdle && !c.plmns.contains rplmn).flatMap releaseApp

theorem released_are_outside (p i : Nat) (configs : List AppConfig)
    (h : .release i ∈ releasedOutsidePlmn p configs) :
    ∃ c ∈ configs, c.id = i ∧ p ∉ c.plmns := by
  obtain ⟨c, hc, ha⟩ := List.mem_flatMap.mp h
  obtain ⟨hm, hp⟩ := List.mem_filter.mp hc
  simp only [releaseApp, List.mem_cons, reduceCtorEq, AppAction.release.injEq,
    List.not_mem_nil, or_false, false_or] at ha
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not] at hp
  exact ⟨c, hm, ha.symm, hp.2⟩

/-! ### The content of `RRCSetupComplete` -/

/-- The networks under which a stored report may be announced. -/
structure Scope where
  plmns : List Nat := []
  snpns : List Nat := []
  deriving Repr, DecidableEq

def Scope.covers (s : Scope) (rplmn : Nat) (snpn : Option Nat) : Bool :=
  s.plmns.contains rplmn || snpn.any s.snpns.contains

/-- The logged measurements the UE has for NR. -/
structure Logged where
  scope : Scope
  bluetooth : Bool := false
  wlan : Bool := false
  deriving Repr, DecidableEq

/-- What the UE knows when it fills in `RRCSetupComplete`. -/
structure CompleteCtx where
  answersSetupRequest : Bool := true
  answersResumeOrSetup : Bool := true
  sTmsi : Option Nat := none
  /-- An SNPN, or a PLMN reached through a CAG cell, was selected. -/
  viaNpn : Bool := false
  selectedPlmn : Nat := 0
  /-- PLMN and AMF identifier of the registered AMF. -/
  registeredAmf : Option (Nat × Nat) := none
  guamiType : Nat := 0
  sNssais : List Nat := []
  onboarding : Bool := false
  iabNode : Bool := false
  mobileIabNode : Bool := false
  ncrNode : Bool := false
  sib1IdleNr : Bool := false
  idleNrResults : Bool := false
  sib1IdleEutra : Bool := false
  idleEutraResults : Bool := false
  sib1Reselection : Bool := false
  reselectionCarriers : Option (List Nat) := none
  /-- The frequencies with NR reselection results. -/
  reselectionResults : List Nat := []
  rplmn : Nat := 0
  snpn : Option Nat := none
  logged : Option Logged := none
  /-- `sigLoggedMeasType` is included, in the NR report or, with override
  protection, in the LTE one. -/
  signallingLogged : Bool := false
  t330Running : Bool := false
  anyLoggedResults : Bool := false
  connEstFail : Option Scope := none
  rlf : Option Scope := none
  successHo : Option Scope := none
  successPsCell : Option Scope := none
  /-- The report of TS 36.331 and the capability for cross-RAT RLF reporting. -/
  rlfLte : Option Scope := none
  crossRatRlf : Bool := false
  mobilityHistorySupported : Bool := false
  mobilityHistory : Bool := false
  appConfigs : List AppConfig := []
  /-- Uplink segmentation of `UECapabilityInformation` is supported, and allowed
  by `rrc-MaxCapaSegAllowed`. -/
  maxCapaSegSupported : Bool := false
  maxCapaSegAllowed : Bool := false
  /-- `speedStateReselectionPars` in SIB2, and the mobility state before
  connecting. -/
  speedStatePars : Bool := false
  mobilityState : Nat := 0
  flightPath : Bool := false

inductive TmsiValue where
  | part2 (v : Nat)
  | whole (v : Nat)
  deriving Repr, DecidableEq

inductive IdentityList where
  | plmn
  | npn
  deriving Repr, DecidableEq

structure RegisteredAmf where
  plmn : Option Nat
  amfId : Nat
  guamiType : Nat
  deriving Repr, DecidableEq

structure NodeIndications where
  iab : Bool
  mobileIab : Bool
  ncr : Bool
  deriving Repr, DecidableEq

structure LogFlags where
  logMeas : Bool
  bluetooth : Bool
  wlan : Bool
  deriving Repr, DecidableEq

structure ReportFlags where
  connEstFail : Bool
  rlf : Bool
  successHo : Bool
  successPsCell : Bool
  deriving Repr, DecidableEq

/-- The whole 5G-S-TMSI, or only its leftmost part when the rest went in the
`RRCSetupRequest`. -/
@[req "REQ-38331-5.3.3.4-045" "REQ-38331-5.3.3.4-046"]
def sTmsiValue (c : CompleteCtx) : Option TmsiValue :=
  c.sTmsi.map fun t => if c.answersSetupRequest then .part2 (t / 2 ^ 39) else .whole t

/-- The two parts give the identity back. -/
theorem s_tmsi_reassembles (t : Nat) : t / 2 ^ 39 * 2 ^ 39 + t % 2 ^ 39 = t := by
  omega

@[req "REQ-38331-5.3.3.4-047" "REQ-38331-5.3.3.4-048"]
def identityList (c : CompleteCtx) : IdentityList × Nat :=
  (if c.viaNpn then .npn else .plmn, c.selectedPlmn)

/-- `registeredAMF` with `guami-Type`; its PLMN identity only when it differs
from the selected PLMN. -/
@[req "REQ-38331-5.3.3.4-049" "REQ-38331-5.3.3.4-050" "REQ-38331-5.3.3.4-051"]
def registeredAmf (c : CompleteCtx) : Option RegisteredAmf :=
  c.registeredAmf.map fun a =>
    ⟨if a.1 != c.selectedPlmn then some a.1 else none, a.2, c.guamiType⟩

/-- `s-NSSAI-List` and `onboardingRequest`, as upper layers provide them. -/
@[req "REQ-38331-5.3.3.4-052" "REQ-38331-5.3.3.4-053"]
def upperLists (c : CompleteCtx) : Option (List Nat) × Bool :=
  (if c.sNssais.isEmpty then none else some c.sNssais, c.onboarding)

@[req "REQ-38331-5.3.3.4-055" "REQ-38331-5.3.3.4-056" "REQ-38331-5.3.3.4-057"]
def nodeIndications (c : CompleteCtx) : NodeIndications :=
  ⟨c.iabNode && !c.mobileIabNode, c.mobileIabNode, c.ncrNode⟩

/-- A node is either an IAB node or a mobile one. -/
theorem one_iab_indication (c : CompleteCtx) :
    ¬((nodeIndications c).iab = true ∧ (nodeIndications c).mobileIab = true) := by
  cases h : c.mobileIabNode <;> simp [nodeIndications, h]

/-- `idleMeasAvailable` and `reselectionMeasAvailable`, for the measurements
that SIB1 asks about. -/
@[req "REQ-38331-5.3.3.4-058" "REQ-38331-5.3.3.4-059"]
def measAvailability (c : CompleteCtx) : Bool × Bool :=
  ((c.sib1IdleNr && c.idleNrResults) || (c.sib1IdleEutra && c.idleEutraResults),
    c.sib1Reselection &&
      match c.reselectionCarriers with
      | some l => c.reselectionResults.any l.contains
      | none => !c.reselectionResults.isEmpty)

@[req "REQ-38331-5.3.3.4-060" "REQ-38331-5.3.3.4-061" "REQ-38331-5.3.3.4-062"]
def logFlags (c : CompleteCtx) : LogFlags :=
  match c.logged.filter fun l => l.scope.covers c.rplmn c.snpn with
  | some l => ⟨true, l.bluetooth, l.wlan⟩
  | none => ⟨false, false, false⟩

/-- `sigLogMeasConfigAvailable`: true while T330 runs, false when only results
are left. -/
@[req "REQ-38331-5.3.3.4-063" "REQ-38331-5.3.3.4-064"]
def sigLogAvailability (c : CompleteCtx) : Option Bool :=
  if c.signallingLogged then
    if c.t330Running then some true else if c.anyLoggedResults then some false else none
  else none

@[req "REQ-38331-5.3.3.4-065" "REQ-38331-5.3.3.4-066" "REQ-38331-5.3.3.4-067"
  "REQ-38331-5.3.3.4-068"]
def reportFlags (c : CompleteCtx) : ReportFlags :=
  let has := fun (s : Option Scope) => s.any fun s => s.covers c.rplmn c.snpn
  ⟨has c.connEstFail,
    has c.rlf || (c.crossRatRlf && c.rlfLte.any (·.plmns.contains c.rplmn)),
    has c.successHo, has c.successPsCell⟩

/-- `mobilityHistoryAvail`, `measConfigReportAppLayerAvailable` and
`ul-RRC-MaxCapaSegments`. -/
@[req "REQ-38331-5.3.3.4-069" "REQ-38331-5.3.3.4-070" "REQ-38331-5.3.3.4-072"]
def capabilityFlags (c : CompleteCtx) : Bool × Bool × Bool :=
  (c.mobilityHistorySupported && c.mobilityHistory, c.appConfigs.any (·.keptInIdle),
    c.maxCapaSegSupported && c.maxCapaSegAllowed)

/-- `mobilityState` and `flightPathInfoAvailable`. -/
@[req "REQ-38331-5.3.3.4-073" "REQ-38331-5.3.3.4-074"]
def closingFields (c : CompleteCtx) : Option Nat × Bool :=
  (if c.answersResumeOrSetup && c.speedStatePars then some c.mobilityState else none,
    c.flightPath)

structure SetupComplete where
  sTmsi : Option TmsiValue
  identityList : IdentityList
  selectedPlmn : Nat
  registeredAmf : Option RegisteredAmf
  upperLists : Option (List Nat) × Bool
  nodes : NodeIndications
  measAvailable : Bool × Bool
  log : LogFlags
  sigLog : Option Bool
  reports : ReportFlags
  capability : Bool × Bool × Bool
  closing : Option Nat × Bool
  deriving Repr, DecidableEq

/-- The message that goes to lower layers, which ends the procedure. -/
@[req "REQ-38331-5.3.3.4-075"]
def submitSetupComplete (c : CompleteCtx) : List SetupComplete :=
  [{ sTmsi := sTmsiValue c, identityList := (identityList c).1, selectedPlmn := (identityList c).2,
     registeredAmf := registeredAmf c, upperLists := upperLists c, nodes := nodeIndications c,
     measAvailable := measAvailability c, log := logFlags c, sigLog := sigLogAvailability c,
     reports := reportFlags c, capability := capabilityFlags c, closing := closingFields c }]

/-- Without a registered AMF no `guami-Type` is sent. -/
theorem no_guami_without_amf (c : CompleteCtx) (h : c.registeredAmf = none) :
    registeredAmf c = none := by
  simp [registeredAmf, h]

/-! ## A cell change while a request is pending (5.3.3.6, 5.3.13.6) -/

inductive ReleaseCause where
  | connectionFailure
  | resumeFailure
  deriving Repr, DecidableEq

inductive CellChangeOutcome where
  | goIdle (cause : ReleaseCause)
  /-- Stop T390 for all access categories, then the actions of 5.3.14.4. -/
  | stopT390AndAlleviate
  | nothing
  deriving Repr, DecidableEq

@[req "REQ-38331-5.3.3.6-002" "REQ-38331-5.3.3.6-003" "REQ-38331-5.3.3.6-004"]
def cellChangeInSetup (t300OrT302 t390 : Bool) : CellChangeOutcome :=
  if t300OrT302 then .goIdle .connectionFailure
  else if t390 then .stopT390AndAlleviate else .nothing

@[req "REQ-38331-5.3.13.6-002" "REQ-38331-5.3.13.6-003" "REQ-38331-5.3.13.6-004"]
def cellChangeInResume (t319OrT302OrSdt t390 : Bool) : CellChangeOutcome :=
  if t319OrT302OrSdt then .goIdle .resumeFailure
  else if t390 then .stopT390AndAlleviate else .nothing

/-- A pending request never survives a cell change. -/
theorem pending_request_abandoned (t390 : Bool) :
    cellChangeInSetup true t390 = .goIdle .connectionFailure ∧
      cellChangeInResume true t390 = .goIdle .resumeFailure := by
  simp [cellChangeInSetup, cellChangeInResume]

inductive PosStep where
  | stopTat
  | stopValidityTat
  | releaseConfig
  | releaseHopping
  | releaseAggregatedBandwidth
  | releaseAdditionalCarriers
  | resume
  | updateTa
  | continueSrs
  deriving Repr, DecidableEq

/-- With a validity area for positioning SRS: leaving it stops and resumes,
moving inside one area keeps transmitting, changing area resumes. -/
@[req "REQ-38331-5.3.13.6-007" "REQ-38331-5.3.13.6-008" "REQ-38331-5.3.13.6-009"
  "REQ-38331-5.3.13.6-010"]
def validityArea (inside sameArea autonomousTa : Bool) (taValid133 taValid321 : Bool) :
    List PosStep :=
  if !inside then [.stopValidityTat, .resume]
  else if sameArea then
    (if autonomousTa && taValid133 then [.updateTa] else [])
      ++ (if taValid321 then [.continueSrs] else [])
  else [.resume, .stopValidityTat]

@[req "REQ-38331-5.3.13.6-011" "REQ-38331-5.3.13.6-012"]
theorem resume_when_area_changes (inside same ta v w : Bool)
    (h : inside = false ∨ same = false) :
    .resume ∈ validityArea inside same ta v w ∧
      .stopValidityTat ∈ validityArea inside same ta v w := by
  cases inside <;> cases same <;> simp_all [validityArea]

/-- The `srs-PosRRC-InactiveEnhanced` configuration. -/
structure EnhancedPosSrs where
  hopping : Bool := false
  aggregatedBandwidth : Bool := false
  additionalCarriers : Bool := false
  tatRunning : Bool := false
  deriving Repr, DecidableEq

@[req "REQ-38331-5.3.13.6-013" "REQ-38331-5.3.13.6-014" "REQ-38331-5.3.13.6-015"
  "REQ-38331-5.3.13.6-016"]
def enhancedPosReselection (c : EnhancedPosSrs) : List PosStep :=
  if c.hopping || c.aggregatedBandwidth || c.additionalCarriers then
    (if c.tatRunning then [.stopTat] else [])
    ++ (if c.hopping then [.releaseHopping] else [])
    ++ (if c.aggregatedBandwidth then [.releaseAggregatedBandwidth] else [])
    ++ (if c.additionalCarriers then [.releaseAdditionalCarriers] else [])
  else []

/-- What the cell change rules of the resume procedure look at. -/
structure ResumeCellChange where
  /-- T319 or T302 runs, or an SDT procedure is ongoing. -/
  pending : Bool := false
  t390 : Bool := false
  srsInactive : Bool := false
  validityArea : Bool := false
  srsOngoing : Bool := false
  inside : Bool := true
  sameArea : Bool := true
  autonomousTa : Bool := false
  /-- The Timing Advance validation of TS 38.133 clause 5.6.6.3 is met. -/
  taValid133 : Bool := false
  /-- The Timing Advance validation condition of TS 38.321 is satisfied. -/
  taValid321 : Bool := false
  enhanced : EnhancedPosSrs := {}
  deriving Repr, DecidableEq

/-- The `if` / `else if` chain of clause 5.3.13.6, then the separate rule for the
enhanced positioning configuration. -/
def onCellChange (c : ResumeCellChange) : CellChangeOutcome × List PosStep :=
  let chain : CellChangeOutcome × List PosStep :=
    if c.pending then (cellChangeInResume true c.t390, [])
    else if c.t390 then (cellChangeInResume false true, [])
    else if c.srsInactive then (.nothing, [.stopTat, .releaseConfig])
    else if c.validityArea && c.srsOngoing then
      (.nothing, validityArea c.inside c.sameArea c.autonomousTa c.taValid133 c.taValid321)
    else (.nothing, [])
  (chain.1, chain.2 ++ enhancedPosReselection c.enhanced)

theorem pending_takes_precedence (c : ResumeCellChange) (h : c.pending = true) :
    (onCellChange c).1 = .goIdle .resumeFailure := by
  simp [onCellChange, cellChangeInResume, h]

/-- With `srs-PosRRC-Inactive` and no pending request or barring, a reselection
stops the alignment timer and releases the configuration. -/
@[req "REQ-38331-5.3.13.6-005" "REQ-38331-5.3.13.6-006"]
theorem reselection_releases_pos_srs (c : ResumeCellChange) (p : c.pending = false)
    (b : c.t390 = false) (h : c.srsInactive = true) :
    .stopTat ∈ (onCellChange c).2 ∧ .releaseConfig ∈ (onCellChange c).2 := by
  simp [onCellChange, p, b, h]

/-! ## The record of a failed request (5.3.3.7, 5.3.13.5) -/

/-- `connEstFailureControl`. -/
structure ConnEstFailureControl where
  connEstFailCount : Nat
  /-- `connEstFailOffsetValidity`. -/
  validity : Nat
  /-- `connEstFailOffset`. -/
  offset : Nat
  deriving Repr, DecidableEq

/-- The `Qoffsettemp` of a cell whose `SIB1` includes `control`: after
`connEstFailCount` consecutive T300 expiries on it, `connEstFailOffset` for the
validity period. -/
@[req "REQ-38331-5.3.3.7-003"]
def qOffsetTemp (supported : Bool) (control : Option ConnEstFailureControl)
    (consecutive elapsed : Nat) : Option Nat :=
  control.bind fun c =>
    if supported && c.connEstFailCount ≤ consecutive && elapsed < c.validity then some c.offset
    else none

@[req "REQ-38331-5.3.3.7-004" "REQ-38331-5.3.13.5-009"]
def mayDiscardRecord (hours : Nat) : Bool := 48 ≤ hours

/-! ## Initiating a resume (5.3.13.1d) -/

@[req "REQ-38331-5.3.13.1-002" "REQ-38331-5.3.13.1-003" "REQ-38331-5.3.13.1-004"
  "REQ-38331-5.3.13.1-005"]
def multicastCause (accessIdentities : List Nat) : String :=
  if accessIdentities.contains 1 then "mps-PriorityAccess"
  else if accessIdentities.contains 2 then "mcs-PriorityAccess"
  else if accessIdentities.any (fun i => 11 ≤ i && i ≤ 15) then "highPriorityAccess"
  else "mt-Access"

/-! ## `RRCResumeRequest` (5.3.13.3) -/

structure ResumeRequest where
  message : String
  identity : Nat
  deriving Repr, DecidableEq

@[req "REQ-38331-5.3.13.3-002" "REQ-38331-5.3.13.3-003" "REQ-38331-5.3.13.3-004"
  "REQ-38331-5.3.13.3-005"]
def resumeRequest (useFullResumeId : Bool) (fullIRnti shortIRnti : Nat) : ResumeRequest :=
  if useFullResumeId then ⟨"RRCResumeRequest1", fullIRnti⟩
  else ⟨"RRCResumeRequest", shortIRnti⟩

/-- `resumeMAC-I`: the 16 least significant bits of the MAC-I over
`VarResumeMAC-Input` with `K_RRCint`, COUNT, BEARER and DIRECTION all ones. -/
@[req "REQ-38331-5.3.13.3-009" "REQ-38331-5.3.13.3-010" "REQ-38331-5.3.13.3-011"]
def resumeMacI (mac : TS33501.ResumeMacInput → BitVec 32)
    (krrcInt varResumeMacInput : List UInt8) : BitVec 16 :=
  (mac (TS33501.resumeMacInput krrcInt varResumeMacInput)).truncate 16

/-! ## Examples -/

#guard ueIdentity none (2 ^ 39 + 5) = .randomValue 5
#guard multicastCause [12] = "highPriorityAccess"
#guard (onCellChange { validityArea := true, srsOngoing := true, inside := false }).2
  = [.stopValidityTat, .resume]

end FiveGLean.TS38331.ConnDetail
