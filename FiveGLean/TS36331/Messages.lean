/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36331.Timers
import FiveGLean.TS38331.Messages

/-!
# TS 36.331: abstract view of the RRC messages read by the state machine

Only the fields that the procedures of `FiveGLean.TS36331.UE` read are kept.
The NR containers that E-UTRA RRC carries for EN-DC (`nr-SecondaryCellGroupConfig`,
`nr-RadioBearerConfig1`, `nr-RadioBearerConfig2`) are seen through the NR views
of `FiveGLean.TS38331.Messages`.
-/

namespace FiveGLean.TS36331

open FiveGLean.TS38331 (DrbId RadioBearerConfig)

/-- `nr-Config-r15`: release the NR configuration, or set it up. -/
inductive NrConfigCmd where
  | release
  | setup
  deriving Repr, DecidableEq

/-- The part of `nr-SecondaryCellGroupConfig` (an NR `RRCReconfiguration`) that
E-UTRA RRC reads: whether it contains a reconfiguration with sync (PSCell
addition or change). -/
structure NrScgConfig where
  withSync : Bool := false
  deriving Repr, DecidableEq

/-- The fields of `RRCConnectionReconfiguration` read by the model. -/
structure Reconfig where
  srb2Add : Bool := false
  drbToAdd : List DrbId := []
  drbToRelease : List DrbId := []
  /-- `daps-HO` is configured for some DRB. -/
  daps : Bool := false
  /-- `t304` when the message includes `mobilityControlInfo`. -/
  mobility : Option (Fin 8) := none
  nrConfig : Option NrConfigCmd := none
  endcReleaseAndAdd : Bool := false
  /-- `sk-Counter-r15 ::= INTEGER (0..65535)`. -/
  skCounter : Option (Fin 65536) := none
  nrScg : Option NrScgConfig := none
  nrRadioBearerConfig1 : Option RadioBearerConfig := none
  nrRadioBearerConfig2 : Option RadioBearerConfig := none
  /-- `scg-State`: present means the SCG is to be deactivated. -/
  scgStateDeactivated : Bool := false
  /-- `t316-r16` of `rlf-TimersAndConstants`: present means configured. -/
  t316 : Option (Fin 10) := none
  deriving Repr, DecidableEq

/-- `ReleaseCause ::= ENUMERATED {loadBalancingTAUrequired, other,
cs-FallbackHighPriority-v1020, rrc-Suspend-v1320}`. -/
inductive ReleaseCauseIe where
  | loadBalancingTauRequired
  | other
  | csFallbackHighPriority
  | rrcSuspend
  deriving Repr, DecidableEq

/-- `ReestablishmentCause ::= ENUMERATED {reconfigurationFailure,
handoverFailure, otherFailure, spare1}`. -/
inductive ReestablishmentCause where
  | reconfigurationFailure
  | handoverFailure
  | otherFailure
  deriving Repr, DecidableEq

/-- `targetRAT-Type` of `MobilityFromEUTRACommand`; `eutra` is the handover to
E-UTRA connected to the other core network type. -/
inductive TargetRat where
  | utra
  | geran
  | nr
  | cdma2000OneXRtt
  | cdma2000Hrpd
  | eutra
  deriving Repr, DecidableEq

/-- The fields of `MobilityFromEUTRACommand` read by the model. -/
structure MobilityCmd where
  target : TargetRat
  /-- `csFallbackIndicator` is set, or `purpose` is `e-CSFB`. -/
  csFallback : Bool := false
  /-- T304, for a cell change order or an inter-system handover to E-UTRA. -/
  t304 : Option (Fin 8) := none
  /-- The target configuration when `target` is `eutra`. -/
  reconfig : Reconfig := {}
  deriving Repr, DecidableEq

/-- The kind of a handover into E-UTRA, which decides how the AS keys are
derived (`handoverType` of `securityConfigHO`). -/
inductive HandoverType where
  /-- From another RAT, with `nas-SecurityParamToEUTRA`. -/
  | fromOtherRat
  | fivegcToEpc
  | intra5gc (keyChange : Bool)
  | epcTo5gc
  deriving Repr, DecidableEq

/-- Downlink RRC messages read by the model. -/
inductive DlMsg where
  | connectionSetup
  /-- `suspendIndication` records `rrc-SuspendIndication`. -/
  | connectionReject (waitTime : Fin 16) (suspendIndication : Bool := false)
  /-- `RRCConnectionResume`: `restoreScg` records `restoreSCG`; `dedicated`
  is what the model reads of `radioResourceConfigDedicated` and the NR
  fields. -/
  | connectionResume (restoreScg : Bool) (dedicated : Reconfig := {})
  | securityModeCommand
  | reconfiguration (r : Reconfig)
  /-- `RRCConnectionRelease`; `inactive` records the presence of
  `rrc-InactiveConfig`. -/
  | release (cause : ReleaseCauseIe) (inactive : Bool) (waitTime : Option (Fin 16))
  | reestablishment
  | reestablishmentReject
  | mobilityFromEutra (c : MobilityCmd)
  deriving Repr, DecidableEq

/-- Uplink RRC messages sent by the model. -/
inductive UlMsg where
  | connectionRequest
  | connectionSetupComplete
  | resumeRequest
  | resumeComplete
  | securityModeComplete
  | securityModeFailure
  /-- `RRCConnectionReconfigurationComplete`; the flag records the presence of
  `scg-ConfigResponseNR`. -/
  | reconfigurationComplete (scgResponseNr : Bool)
  | reestablishmentRequest (cause : ReestablishmentCause)
  | reestablishmentComplete
  | mcgFailureInformation
  | scgFailureInformationNr
  deriving Repr, DecidableEq

end FiveGLean.TS36331
