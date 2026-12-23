/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331: abstract view of the RRC messages read by the state machine

The UE state machine of `FiveGLean.TS38331.UE` does not read whole ASN.1
values: it reads a handful of fields of each message (a wait time, the
presence of `suspendConfig`, the radio bearers to add or release, ...). This
module defines that view. Enumerated fields keep their ASN.1 index (`Fin n`),
so that the view is exactly what the generic UPER codec decodes from the
`Val` of the message (the typed bridge to `FiveGLean.Gen.ASN1.TS38331` comes
with the codec views, see `docs/ts38331/FS-38331-rrc-states.md`).

Fields that the procedures modelled here do not read (cell group
configuration, measurement configuration, ...) are deliberately absent; the
procedures that read them extend this view.
-/

namespace FiveGLean.TS38331

/-- `DRB-Identity ::= INTEGER (1..32)`, as an index `0..31` (value - 1). -/
abbrev DrbId := Fin 32

/-- The part of `RadioBearerConfig` (clause 6.3.2) used by the radio bearer
configuration procedure of clause 5.3.5.6: SRB2 addition (`srb-ToAddModList`
containing `srb-Identity` 2), DRBs to add (`drb-ToAddModList`) and to release
(`drb-ToReleaseList`). -/
structure RadioBearerConfig where
  srb2Add : Bool := false
  drbToAdd : List DrbId := []
  drbToRelease : List DrbId := []
  deriving Repr, DecidableEq

/-- The empty radio bearer configuration (no field present). -/
def RadioBearerConfig.none : RadioBearerConfig := {}

/-- The part of `SuspendConfig` read by clause 5.3.8.3: the periodic RNA update
timer `t380` (OPTIONAL, `PeriodicRNAU-TimerValue`) and the
`nextHopChainingCount` (`INTEGER (0..7)`). -/
structure SuspendConfig where
  t380 : Option (Fin 8)
  nextHopChainingCount : Fin 8
  deriving Repr, DecidableEq

/-- `ReestablishmentCause ::= ENUMERATED {reconfigurationFailure,
handoverFailure, otherFailure, spare1}`. -/
inductive ReestablishmentCause where
  | reconfigurationFailure
  | handoverFailure
  | otherFailure
  deriving Repr, DecidableEq

/-- `ResumeCause` index of `rna-Update` in `ResumeCause ::= ENUMERATED
{emergency, highPriorityAccess, mt-Access, mo-Signalling, mo-Data,
mo-VoiceCall, mo-VideoCall, mo-SMS, rna-Update, ...}`. -/
def resumeCauseRnaUpdate : Fin 16 := 8

/-- `ResumeCause` index of `mt-Access`. -/
def resumeCauseMtAccess : Fin 16 := 2

/-- Downlink RRC messages (DL-CCCH and DL-DCCH) read by the UE state machine. -/
inductive DlMsg where
  /-- `RRCSetup` with its `radioBearerConfig` (SRB1). -/
  | rrcSetup (rb : RadioBearerConfig)
  /-- `RRCReject` with `waitTime` (`RejectWaitTime ::= INTEGER (1..16)`, as an
  index `0..15`); absent `waitTime` is `none`. -/
  | rrcReject (waitTime : Option (Fin 16))
  /-- `SecurityModeCommand`. -/
  | securityModeCommand
  /-- `RRCReconfiguration` with its `radioBearerConfig` and, when the message
  contains `reconfigurationWithSync` for the MCG, the value of `t304`. -/
  | rrcReconfiguration (rb : RadioBearerConfig) (withSync : Option (Fin 8))
  /-- `RRCRelease`, with or without `suspendConfig`, with or without
  `waitTime`. -/
  | rrcRelease (suspend : Option SuspendConfig) (waitTime : Option (Fin 16))
  /-- `RRCResume` with its `radioBearerConfig`. -/
  | rrcResume (rb : RadioBearerConfig)
  /-- `RRCReestablishment` with its `nextHopChainingCount`. -/
  | rrcReestablishment (ncc : Fin 8)
  deriving Repr, DecidableEq

/-- A downlink RRC message as carried by the PDCP entity of its signalling
radio bearer: the message and whether the network applied AS security
(integrity protection and ciphering, clause 5.3.1.2) to it. The UE does not
read a flag: a message protected with keys the UE does not have cannot be
deciphered, and an unprotected message on a radio bearer where AS security is
active fails the integrity check. The flag models both outcomes (see
AMB-0124). -/
structure DlPdu where
  msg : DlMsg
  asProtected : Bool
  deriving Repr, DecidableEq

/-- Uplink RRC messages (UL-CCCH and UL-DCCH) sent by the UE state machine. -/
inductive UlMsg where
  /-- `RRCSetupRequest` with its `establishmentCause` index. -/
  | rrcSetupRequest (cause : Fin 16)
  | rrcSetupComplete
  | securityModeComplete
  | securityModeFailure
  | rrcReconfigurationComplete
  /-- `RRCResumeRequest` with its `resumeCause` index. -/
  | rrcResumeRequest (cause : Fin 16)
  | rrcResumeComplete
  | rrcReestablishmentRequest (cause : ReestablishmentCause)
  | rrcReestablishmentComplete
  /-- `MCGFailureInformation` (clause 5.7.3b). -/
  | mcgFailureInformation
  deriving Repr, DecidableEq

end FiveGLean.TS38331
