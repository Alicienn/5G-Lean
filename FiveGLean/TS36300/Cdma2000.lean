/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36300.Access

/-!
# TS 36.300 clause 10.3.2: interworking with cdma2000 (HRPD and 1xRTT)

The two systems follow the same pattern: broadcast system information, measurements,
pre-registration through tunnelled messages, reselection and a handover in which the UE leaves
the E-UTRAN radio after the preparation message.
-/

namespace FiveGLean.TS36300

open FiveGLean.Spec

inductive Cdma where | hrpd | oneXrtt
  deriving DecidableEq, Repr

/-- Each eNB cell is associated with a cdma2000 reference cell identity for HRPD and/or 1xRTT. -/
structure CdmaReference where
  hrpdSectorId : Option Nat
  oneXrttSectorId : Option Nat
  deriving DecidableEq, Repr

@[req "REQ-36300-10.3.2.1-001"]
def CdmaReference.of (r : CdmaReference) : Cdma → Option Nat
  | .hrpd => r.hrpdSectorId
  | .oneXrtt => r.oneXrttSectorId

/-- The system information of the cdma2000 system is broadcast on the E-UTRAN BCCH, which the UE
monitors in idle and connected mode; it may also get it by dedicated signalling. -/
structure CdmaSystemInfo where
  system : Cdma
  onBcch : Bool := true
  deriving DecidableEq, Repr

@[req "REQ-36300-10.3.2.2.1.1-001" "REQ-36300-10.3.2.3.1.1-001"]
def cdmaSib (s : Cdma) : CdmaSystemInfo := { system := s }

/-- What the monitored broadcast prepares. -/
inductive CdmaPreparation where | reselection | handover
  deriving DecidableEq, Repr

/-- In idle and in connected mode the UE monitors the BCCH for the cdma2000 information: HRPD
prepares reselection or handover, 1xRTT prepares handover. -/
@[req "REQ-36300-10.3.2.2.1.1-002" "REQ-36300-10.3.2.3.1.1-002"]
def cdmaBcchPurpose (s : Cdma) (connected : Bool) : CdmaPreparation :=
  match s, connected with
  | .hrpd, false => .reselection
  | _, _ => .handover

theorem oneXrtt_prepares_handover (c : Bool) : cdmaBcchPurpose .oneXrtt c = .handover := by
  cases c <;> rfl

@[req "REQ-36300-10.3.2.2.1.1-003" "REQ-36300-10.3.2.3.1.1-003"]
def cdmaInfoSources : List ConfigSource := [.broadcast, .rrcDedicated]

theorem broadcast_and_dedicated : ConfigSource.rrcDedicated ∈ cdmaInfoSources := by decide

/-- Idle UEs measure cdma2000 cells for reselection, 1xRTT ones between paging occasions;
connected UEs measure when E-UTRAN directs them. -/
@[req "REQ-36300-10.3.2.2.1.2.1-001" "REQ-36300-10.3.2.3.1.2.1-001"
  "REQ-36300-10.3.2.3.1.2.1-002"]
def idleCdmaMeasurement (inDrxGap needsReselection : Bool) : Bool := inDrxGap && needsReselection

@[req "REQ-36300-10.3.2.2.1.2.2-001" "REQ-36300-10.3.2.3.1.2.2-001"]
def connectedCdmaMeasurement (directedByEutran : Bool) : Bool := directedByEutran

theorem measures_only_when_directed : connectedCdmaMeasurement false = false := rfl

/-- Pre-registration messages are tunnelled in RRC and S1AP between UE and MME, and in a generic
transfer message between the source MME and the target access network. -/
inductive TunnelLeg where | ueToEnb | enbToMme | mmeToTarget
  deriving DecidableEq, Repr

@[req "REQ-36300-10.3.2.2.1.3-001"]
def preRegistrationCarrier : TunnelLeg → String
  | .ueToEnb => "RRC"
  | .enbToMme => "S1AP"
  | .mmeToTarget => "transfer"

/-- Zone information held by the UE: the current pre-registration zone and the secondary ones. -/
structure PreRegZones where
  current : Option Nat
  secondary : List Nat
  deriving Repr

/-- The UE re-registers when the cell's zone is in none of its registered zones. -/
@[req "REQ-36300-10.3.2.2.1.3-002" "REQ-36300-10.3.2.3.3.1-002"]
def needReRegistration (z : PreRegZones) (cellZone : Nat) : Bool :=
  !(z.current == some cellZone || z.secondary.contains cellZone)

theorem same_zone_no_reregistration (z : PreRegZones) (c : Nat) (h : z.current = some c) :
    needReRegistration z c = false := by
  simp [needReRegistration, h]

/-- Measurement reports on cdma2000 cells should say whether the UE is pre-registered. -/
@[req "REQ-36300-10.3.2.2.1.3-003"]
def reportPreRegistered (registered : Bool) (result : Nat) : Nat × Bool := (result, registered)

/-- A 1xCSFB capable terminal may pre-register in the 1xRTT network through E-UTRAN to use CS
services there. -/
@[req "REQ-36300-10.3.2.3.3.1-001"]
def mayPreRegister1x (csfbCapable networkAdvertises : Bool) : Bool :=
  csfbCapable && networkAdvertises

/-- Reselection to cdma2000 follows the general inter-RAT mechanism. -/
@[req "REQ-36300-10.3.2.2.1.4-001" "REQ-36300-10.3.2.3.1.3-001"]
def cdmaReselect (cells : List IdleCell) : Option IdleCell := reselect cells

/-- The preparation request the eNB sends after measurement reports: it names the target RAT and
carries the parameters the UE needs to build the cdma2000 message. -/
structure PreparationRequest where
  target : Cdma
  parameters : List Nat
  deriving DecidableEq, Repr

@[req "REQ-36300-10.3.2.2.1.5-001" "REQ-36300-10.3.2.2.1.5-002" "REQ-36300-10.3.2.3.1.4-001"
  "REQ-36300-10.3.2.3.1.4-002"]
def handoverPreparation (reports : List Nat) (target : Cdma) (parameters : List Nat) :
    Option PreparationRequest :=
  if reports.isEmpty then none else some ⟨target, parameters⟩

theorem preparation_needs_report (t : Cdma) (p : List Nat) : handoverPreparation [] t p = none := rfl

/-- On that message the UE begins the signalling to the cdma2000 access, leaves the E-UTRAN radio
and acquires the traffic channel. -/
inductive CdmaUeState where
  | onEutran | signalling (target : Cdma) | acquiringTraffic (target : Cdma)
  deriving DecidableEq, Repr

@[req "REQ-36300-10.3.2.2.1.5-003" "REQ-36300-10.3.2.2.1.5-004"
  "REQ-36300-10.3.2.3.1.4-003"]
def CdmaUeState.onPreparation (s : CdmaUeState) (r : PreparationRequest) : CdmaUeState :=
  match s with
  | .onEutran => .signalling r.target
  | s => s

def CdmaUeState.leave : CdmaUeState → CdmaUeState
  | .signalling t => .acquiringTraffic t
  | s => s

theorem leaves_eutran (r : PreparationRequest) :
    (CdmaUeState.onEutran.onPreparation r).leave = .acquiringTraffic r.target := rfl

/-! ## 1xRTT CS fallback (10.3.2.3.3) -/

/-- A network with Rel-8 1xCSFB may also support the enhanced one, which the eNB chooses from the
UE capability, maybe with a concurrent move to HRPD. -/
inductive Csfb where | legacy | enhanced | enhancedWithHrpd
  deriving DecidableEq, Repr

@[req "REQ-36300-10.3.2.3.3-001" "REQ-36300-10.3.2.3.3-002"]
def csfbChoice (networkEnhanced ueEnhanced ueConcurrentHrpd : Bool) : Csfb :=
  if networkEnhanced && ueEnhanced then
    if ueConcurrentHrpd then .enhancedWithHrpd else .enhanced
  else .legacy

theorem legacy_network_legacy (a b : Bool) : csfbChoice false a b = .legacy := rfl

/-- For concurrent mobility the answers of the 1xRTT and HRPD networks are combined by the eNB in
one `MobilityFromEUTRACommand`. -/
@[req "REQ-36300-10.3.2.3.3-003"]
def combineCdmaResponses (oneX hrpd : Option (List Nat)) : Option (List (Cdma × List Nat)) :=
  match oneX, hrpd with
  | some a, some b => some [(.oneXrtt, a), (.hrpd, b)]
  | _, _ => none

theorem waits_for_both (a : List Nat) : combineCdmaResponses (some a) none = none := rfl

/-- A UE with dual receiver may start 1xCSFB even without the dual receiver support indicator,
and may then be released with redirection to 1xRTT; without advertised dual Rx/Tx enhanced
CSFB it may keep the 1xRTT side switched on. -/
@[req "REQ-36300-10.3.2.3.3-004"]
def dualRxOutcome (preRegistrationBroadcast dualRxIndicator : Bool) : Bool × Bool :=
  (preRegistrationBroadcast, preRegistrationBroadcast && !dualRxIndicator)

@[req "REQ-36300-10.3.2.3.3-005"]
def mayKeepOneXOn (ueDualRxTx networkAdvertisesDualEnhanced : Bool) : Bool :=
  ueDualRxTx && !networkAdvertisesDualEnhanced

end FiveGLean.TS36300
