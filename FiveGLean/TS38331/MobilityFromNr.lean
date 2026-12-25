/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 5.4.3: mobility from NR

The `MobilityFromNRCommand` towards E-UTRA or UTRA-FDD: what the UE does on
reception, on success and on failure.
-/

namespace FiveGLean.TS38331.MobNr

open FiveGLean.Spec

inductive Target where
  | eutra
  | utraFdd
  deriving Repr, DecidableEq

structure Command where
  target : Target
  /-- `nas-SecurityParamFromNR`. -/
  nasSecurityParam : Option Nat := none
  voiceFallback : Bool := false
  emergencyFallback : Bool := false
  deriving Repr, DecidableEq

/-- The global cell identity of the PSCell, or else its physical identity and
carrier frequency. -/
inductive PsCellId where
  | global (cgi : Nat)
  | physical (pci frequency : Nat)
  deriving Repr, DecidableEq

def psCellId (cgi : Option Nat) (pci frequency : Nat) : PsCellId :=
  match cgi with
  | some g => .global g
  | none => .physical pci frequency

structure RlfReport where
  elapsedT316 : Option Nat := none
  pscell : Option PsCellId := none
  other : List Nat := []
  deriving Repr, DecidableEq

/-- The UE state the reception of the command reads and changes. -/
structure State where
  t310 : Bool := false
  t312 : Bool := false
  /-- The elapsed time of T316, while it runs. -/
  t316 : Option Nat := none
  t390 : Bool := false
  supportsFastMcgReport : Bool := false
  /-- The global cell identity of the PSCell, if available. -/
  pscellCgi : Option Nat := none
  pscellPci : Nat := 0
  pscellFrequency : Nat := 0
  rlfReport : Option RlfReport := none
  deriving Repr, DecidableEq

/-! ## Reception (5.4.3.3) -/

@[req "REQ-38331-5.4.3.3-002" "REQ-38331-5.4.3.3-003" "REQ-38331-5.4.3.3-008"]
def stopTimers (s : State) : State := { s with t310 := false, t312 := false, t390 := false }

/-- A running T316 stops. With fast MCG recovery reporting, its elapsed time
and the PSCell go into the RLF report; without it, the report is cleared. -/
@[req "REQ-38331-5.4.3.3-004" "REQ-38331-5.4.3.3-005" "REQ-38331-5.4.3.3-006"
  "REQ-38331-5.4.3.3-007"]
def stopT316 (s : State) : State :=
  match s.t316 with
  | none => s
  | some elapsed =>
    if s.supportsFastMcgReport then
      { s with t316 := none,
               rlfReport := some { s.rlfReport.getD {} with
                 elapsedT316 := some elapsed,
                 pscell := some (psCellId s.pscellCgi s.pscellPci s.pscellFrequency) } }
    else { s with t316 := none, rlfReport := none }

inductive Out where
  /-- The actions of clause 5.3.14.4, when barring by T390 ends. -/
  | barringAlleviation
  | mobilityInitiated (towards : Target)
  | forwardNasSecurityParam (value : Nat)
  | accessTarget (rat : Target)
  deriving Repr, DecidableEq

/-- The upper layers learn of the mobility and get the NAS security parameter,
if included. -/
@[req "REQ-38331-5.4.3.3-010" "REQ-38331-5.4.3.3-011" "REQ-38331-5.4.3.3-012"
  "REQ-38331-5.4.3.3-013"]
def toUpperLayers (c : Command) : List Out :=
  .mobilityInitiated c.target :: c.nasSecurityParam.toList.map .forwardNasSecurityParam

@[req "REQ-38331-5.4.3.3-014"]
def onCommand (s : State) (c : Command) : State × List Out :=
  (stopTimers (stopT316 s),
    (if s.t390 then [.barringAlleviation] else []) ++ toUpperLayers c ++ [.accessTarget c.target])

theorem no_radio_timer_after_command (s : State) (c : Command) :
    (onCommand s c).1.t310 = false ∧ (onCommand s c).1.t312 = false ∧
      (onCommand s c).1.t316 = none := by
  unfold onCommand stopTimers stopT316
  refine ⟨rfl, rfl, ?_⟩
  cases h : s.t316 <;> simp [h]
  split <;> rfl

/-! ## Success (5.4.3.4) -/

/-- What the source side holds. -/
structure Source where
  /-- Numbers of the running timers. -/
  timers : List Nat := []
  ranNotificationArea : Option Nat := none
  /-- The AS security keys. -/
  keys : List Nat := []
  rlc : List Nat := []
  macConfigured : Bool := false
  /-- Radio bearers with a PDCP and SDAP entity. -/
  bearers : List Nat := []
  appLayerConfigs : List Nat := []
  /-- `VarAppLayerIdleConfig` and `VarAppLayerPLMN-ListConfig`. -/
  appLayerVariables : List Nat := []
  appLayerReports : List Nat := []
  appLayerReporting : Bool := false
  csiLog : List Nat := []
  successHoConfigured : Bool := false
  deriving Repr, DecidableEq

inductive SourceOut where
  | determineSuccessHoReport
  | resetMac
  | appLayerReleased (configs : List Nat)
  | connectionReleased (cause : String)
  deriving Repr, DecidableEq

/-- The successful handover report is determined for E-UTRA when T316 was not
running and `successHO-Config` was configured. -/
def successReportDue (s : Source) (t : Target) (t316WasRunning : Bool) : Bool :=
  !t316WasRunning && s.successHoConfigured && t == .eutra

/-- All timers stop but the ones that outlive the RAT change. -/
@[req "REQ-38331-5.4.3.4-004"]
def survivingTimers (running : List Nat) : List Nat :=
  running.filter fun t => t == 325 || t == 330 || t == 400

theorem only_three_survive (l : List Nat) : ∀ t ∈ survivingTimers l, t = 325 ∨ t = 330 ∨ t = 400 := by
  intro t ht
  simp [survivingTimers, List.mem_filter] at ht
  omega

/-- The notification area, the security context and the radio resources go. -/
@[req "REQ-38331-5.4.3.4-003" "REQ-38331-5.4.3.4-005" "REQ-38331-5.4.3.4-006"
  "REQ-38331-5.4.3.4-007"]
def releaseRadio (s : Source) : Source × List SourceOut :=
  ({ s with ranNotificationArea := none, keys := [], rlc := [], macConfigured := false },
    [.resetMac])

@[req "REQ-38331-5.4.3.4-008"]
def releaseBearers (s : Source) : Source := { s with bearers := [] }

/-- With an application layer measurement configuration: upper layers are told,
the configurations and unsent reports go. -/
@[req "REQ-38331-5.4.3.4-009" "REQ-38331-5.4.3.4-010" "REQ-38331-5.4.3.4-011"
  "REQ-38331-5.4.3.4-012"]
def releaseAppLayer (s : Source) : Source × List SourceOut :=
  if s.appLayerConfigs.isEmpty then (s, [])
  else ({ s with appLayerConfigs := [], appLayerVariables := [], appLayerReports := [],
                 appLayerReporting := false }, [.appLayerReleased s.appLayerConfigs])

@[req "REQ-38331-5.4.3.4-013"]
def discardCsiLog (s : Source) : Source := { s with csiLog := [] }

/-- The connection release is indicated with cause `other` to E-UTRA with a NAS
security parameter and to UTRA. -/
@[req "REQ-38331-5.4.3.4-014"]
def releaseCause (c : Command) : Option String :=
  match c.target with
  | .eutra => c.nasSecurityParam.map fun _ => "other"
  | .utraFdd => some "other"

/-- The actions of the source side after a successful handover. -/
def onSuccess (s : Source) (c : Command) (t316WasRunning : Bool) : Source × List SourceOut :=
  let radio := releaseRadio { s with timers := survivingTimers s.timers }
  let app := releaseAppLayer (releaseBearers radio.1)
  (discardCsiLog app.1,
    (if successReportDue s c.target t316WasRunning then [.determineSuccessHoReport] else [])
      ++ radio.2 ++ app.2 ++ (releaseCause c).toList.map .connectionReleased)

theorem report_only_without_t316 (s : Source) (t : Target) :
    successReportDue s t true = false := rfl

theorem releaseAppLayer_empties (s : Source) : (releaseAppLayer s).1.appLayerConfigs = [] := by
  unfold releaseAppLayer
  split
  · next h => exact List.isEmpty_iff.1 h
  · rfl

theorem no_app_layer_left (s : Source) (c : Command) (b : Bool) :
    (onSuccess s c b).1.appLayerConfigs = [] :=
  releaseAppLayer_empties (releaseBearers (releaseRadio
    { s with timers := survivingTimers s.timers }).1)

/-! ## Failure (5.4.3.5) -/

inductive Failure where
  | cannotConnect
  | cannotComply
  | protocolError
  deriving Repr, DecidableEq

inductive Recovery where
  /-- Actions upon going to `RRC_IDLE` with the given cause. -/
  | toIdle (cause : String)
  /-- Back to the source PCell configuration, then re-establishment. -/
  | revertAndReestablish (sourceConfig : Nat)
  deriving Repr, DecidableEq

structure CellSearch where
  suitableSelected : Bool
  /-- With no suitable cell, an acceptable one supporting emergency calls was
  selected. -/
  acceptableForEmergency : Bool := false
  ongoingEmergencyCall : Bool := false
  deriving Repr, DecidableEq

/-- Handover failure information is stored for E-UTRA when the UE supports the
inter-RAT report. -/
def storesHoFailure (c : Command) (supportsReport : Bool) : Bool :=
  c.target == .eutra && supportsReport

def backToSource (sourceConfig : Nat) : Recovery := .revertAndReestablish sourceConfig

/-- After a fallback that failed to connect, an E-UTRA cell found ends in
`RRC_IDLE`; none found goes back to the source. -/
@[req "REQ-38331-5.4.3.5-004" "REQ-38331-5.4.3.5-005"]
def afterFallbackSearch (search : CellSearch) (sourceConfig : Nat) : Recovery :=
  if search.suitableSelected || (search.acceptableForEmergency && search.ongoingEmergencyCall)
  then .toIdle "RRC connection failure"
  else .revertAndReestablish sourceConfig

/-- What a failed mobility from NR leads to. A voice or emergency fallback that
does not connect searches an E-UTRA cell. Every other case, whether the UE could
not connect, could not comply with the command or met a protocol error, goes
back to the source configuration and re-establishes. -/
@[req "REQ-38331-5.4.3.5-006" "REQ-38331-5.4.3.5-007" "REQ-38331-5.4.3.5-009"
  "REQ-38331-5.4.3.5-010"]
def recovery (f : Failure) (c : Command) (search : CellSearch) (sourceConfig : Nat) : Recovery :=
  if f = .cannotConnect ∧ (c.voiceFallback || c.emergencyFallback) = true then
    afterFallbackSearch search sourceConfig
  else backToSource sourceConfig

theorem ordinary_mobility_reestablishes (f : Failure) (c : Command) (s : CellSearch) (n : Nat)
    (h₁ : c.voiceFallback = false) (h₂ : c.emergencyFallback = false) :
    recovery f c s n = .revertAndReestablish n := by
  simp [recovery, backToSource, h₁, h₂]

theorem idle_only_after_connection_failure (f : Failure) (c : Command) (s : CellSearch)
    (n : Nat) (cause : String) (h : recovery f c s n = .toIdle cause) : f = .cannotConnect := by
  unfold recovery at h
  split at h
  · next hc => exact hc.1
  · simp [backToSource] at h

private def fastRecovery : State :=
  { t316 := some 3, supportsFastMcgReport := true, pscellPci := 7, pscellFrequency := 9 }

#guard (stopT316 fastRecovery).rlfReport.map (·.pscell) = some (some (.physical 7 9))

#guard recovery .cannotConnect { target := .eutra, voiceFallback := true }
  { suitableSelected := false, acceptableForEmergency := true } 4 = .revertAndReestablish 4

end FiveGLean.TS38331.MobNr
