/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 5.3.7: what re-establishment releases, sends and applies

`UE.lean` models the state changes of re-establishment. This module gives the
detail: the assistance functions and dedicated configurations released when
the procedure starts, what happens on selecting a cell or a relay, the content
of the request and the handling of the answer.
-/

namespace FiveGLean.TS38331.Reest

open FiveGLean.Spec

/-! ## The dedicated functions that are released -/

/-- The assistance functions of `otherConfig` and the other dedicated
configurations that the procedure releases. -/
inductive Feature where
  | delayBudgetReporting
  | overheatingAssistance
  | idcAssistance
  | btNameList
  | wlanNameList
  | sensorNameList
  | drxPreference
  | maxBwPreference
  | maxCcPreference
  | maxMimoLayerPreference
  | minSchedulingOffsetPreference
  | rlmRelaxationReporting
  | bfdRelaxationReporting
  | releasePreference
  | onDemandSibRequest
  | referenceTimePreference
  | slAssistance
  | obtainCommonLocation
  | musimGapAssistance
  | musimGapPriority
  | musimLeaveAssistance
  | musimCapabilityRestriction
  | ulGapFr2Preference
  | scgDeactivationPreference
  | propDelayDiffReport
  | rrmMeasRelaxationReporting
  | maxBwPreferenceFr22
  | maxMimoLayerPreferenceFr22
  | minSchedulingOffsetExt
  | multiRxPreference
  | aerialFlightPathAvailability
  | ulTrafficInfoReporting
  | gapOccasionCancelRatio
  | lpwusOffsetPreference
  | loggedDataCollectionAssistance
  | applicabilityReport
  | dataCollectionPreference
  | assistedSsbMtcMg
  | fbsPreference
  /-- Logged entries of `VarCSI-LogMeasReport`, discarded rather than released. -/
  | csiLogMeasEntries
  deriving Repr, DecidableEq

/-- The prohibit or wait timer that runs for a function, if it has one. -/
def timerOf : Feature → Option String
  | .delayBudgetReporting => some "T342"
  | .overheatingAssistance => some "T345"
  | .drxPreference => some "T346a"
  | .maxBwPreference => some "T346b"
  | .maxCcPreference => some "T346c"
  | .maxMimoLayerPreference => some "T346d"
  | .minSchedulingOffsetPreference => some "T346e"
  | .releasePreference => some "T346f"
  | .musimGapAssistance => some "T346h"
  | .scgDeactivationPreference => some "T346i"
  | .rlmRelaxationReporting => some "T346j"
  | .bfdRelaxationReporting => some "T346k"
  | .ulTrafficInfoReporting => some "T346l"
  | .multiRxPreference => some "T346m"
  | .musimCapabilityRestriction => some "T346n"
  | .gapOccasionCancelRatio => some "T346o"
  | .lpwusOffsetPreference => some "T346p"
  | .fbsPreference => some "T346q"
  | .onDemandSibRequest => some "T350"
  | _ => none

structure Dedicated where
  configured : List Feature := []
  runningTimers : List String := []
  deriving Repr, DecidableEq

/-- Release the functions and stop their timers. -/
def releaseFeatures (d : Dedicated) (fs : List Feature) : Dedicated :=
  { configured := d.configured.filter fun f => !fs.contains f,
    runningTimers := d.runningTimers.filter fun t => !(fs.filterMap timerOf).contains t }

@[req "REQ-38331-5.3.7.2-014" "REQ-38331-5.3.7.2-015"
  "REQ-38331-5.3.7.2-016" "REQ-38331-5.3.7.2-017"]
def groupGeneral : List Feature :=
  [.delayBudgetReporting, .overheatingAssistance, .idcAssistance, .btNameList]

@[req "REQ-38331-5.3.7.2-018" "REQ-38331-5.3.7.2-019"
  "REQ-38331-5.3.7.2-020" "REQ-38331-5.3.7.2-021"]
def groupNames : List Feature :=
  [.wlanNameList, .sensorNameList, .drxPreference, .maxBwPreference]

@[req "REQ-38331-5.3.7.2-022" "REQ-38331-5.3.7.2-023"
  "REQ-38331-5.3.7.2-024" "REQ-38331-5.3.7.2-025"]
def groupPreferences : List Feature :=
  [.maxCcPreference, .maxMimoLayerPreference, .minSchedulingOffsetPreference, .rlmRelaxationReporting]

@[req "REQ-38331-5.3.7.2-026" "REQ-38331-5.3.7.2-027"
  "REQ-38331-5.3.7.2-028" "REQ-38331-5.3.7.2-029"]
def groupReporting : List Feature :=
  [.bfdRelaxationReporting, .releasePreference, .onDemandSibRequest, .referenceTimePreference]

@[req "REQ-38331-5.3.7.2-030" "REQ-38331-5.3.7.2-031"
  "REQ-38331-5.3.7.2-032" "REQ-38331-5.3.7.2-033"]
def groupSidelinkMusim : List Feature :=
  [.slAssistance, .obtainCommonLocation, .musimGapAssistance, .musimGapPriority]

@[req "REQ-38331-5.3.7.2-034" "REQ-38331-5.3.7.2-035"
  "REQ-38331-5.3.7.2-036" "REQ-38331-5.3.7.2-037"]
def groupGaps : List Feature :=
  [.musimLeaveAssistance, .musimCapabilityRestriction, .ulGapFr2Preference, .scgDeactivationPreference]

@[req "REQ-38331-5.3.7.2-038" "REQ-38331-5.3.7.2-039"
  "REQ-38331-5.3.7.2-040" "REQ-38331-5.3.7.2-041"]
def groupFr22 : List Feature :=
  [.propDelayDiffReport, .rrmMeasRelaxationReporting, .maxBwPreferenceFr22, .maxMimoLayerPreferenceFr22]

@[req "REQ-38331-5.3.7.2-042" "REQ-38331-5.3.7.2-043"
  "REQ-38331-5.3.7.2-044" "REQ-38331-5.3.7.2-045"]
def groupAerial : List Feature :=
  [.minSchedulingOffsetExt, .multiRxPreference, .aerialFlightPathAvailability, .ulTrafficInfoReporting]

@[req "REQ-38331-5.3.7.2-046" "REQ-38331-5.3.7.2-047"
  "REQ-38331-5.3.7.2-048" "REQ-38331-5.3.7.2-049"]
def groupLogging : List Feature :=
  [.gapOccasionCancelRatio, .lpwusOffsetPreference, .loggedDataCollectionAssistance,
    .csiLogMeasEntries]

@[req "REQ-38331-5.3.7.2-050" "REQ-38331-5.3.7.2-051"
  "REQ-38331-5.3.7.2-052" "REQ-38331-5.3.7.2-053"]
def groupAiAndFbs : List Feature :=
  [.applicabilityReport, .dataCollectionPreference, .assistedSsbMtcMg, .fbsPreference]

/-- Everything the procedure releases. -/
def releasedOnInitiation : List Feature :=
  groupGeneral ++ groupNames ++ groupPreferences ++ groupReporting ++ groupSidelinkMusim
    ++ groupGaps ++ groupFr22 ++ groupAerial ++ groupLogging ++ groupAiAndFbs

theorem every_feature_released (f : Feature) : f ∈ releasedOnInitiation := by cases f <;> decide

def releaseAll (d : Dedicated) : Dedicated := releaseFeatures d releasedOnInitiation

/-- After the release nothing dedicated remains and no timer of a released
function runs. -/
theorem release_all_is_complete (d : Dedicated) :
    (releaseAll d).configured = [] ∧
      ∀ t ∈ (releaseAll d).runningTimers, ∀ f, timerOf f ≠ some t := by
  constructor
  · refine List.filter_eq_nil_iff.mpr fun f _ => ?_
    simp [every_feature_released f]
  · intro t ht f hf
    have hmem : t ∈ releasedOnInitiation.filterMap timerOf :=
      List.mem_filterMap.mpr ⟨f, every_feature_released f, hf⟩
    have := (List.mem_filter.mp ht).2
    simp [hmem] at this

/-- Releasing keeps the timers that belong to no released function (here:
T311, started at the same time). -/
theorem keeps_other_timers (d : Dedicated) (h : "T311" ∈ d.runningTimers) :
    "T311" ∈ (releaseAll d).runningTimers := by
  refine List.mem_filter.mpr ⟨h, ?_⟩
  decide

/-! ## Initiation (5.3.7.2) -/

inductive Action where
  | stopTimer (name : String)
  | startTimer (name : String)
  | resetMac
  | releaseSpCell
  | suspendRadioBearers
  | releaseMcgSCells
  | releaseMrDc
  | releaseLtm
  | releaseDedicated
  | discardLogs
  deriving Repr, DecidableEq

structure InitCtx where
  /-- `attemptCondReconfig` or `attemptLTM-Switch` configured: the dedicated
  configuration is kept until a cell is selected. -/
  attemptRecovery : Bool
  mrdc : Bool := false
  dedicated : Dedicated := {}

@[req "REQ-38331-5.3.7.2-011" "REQ-38331-5.3.7.2-012"
  "REQ-38331-5.3.7.2-013"]
def cellGroupReleases (mrdc : Bool) : List Action :=
  .releaseMcgSCells :: (if mrdc then [.releaseMrDc] else []) ++ [.releaseLtm]

@[req "REQ-38331-5.3.7.2-003" "REQ-38331-5.3.7.2-006"
  "REQ-38331-5.3.7.2-007" "REQ-38331-5.3.7.2-009"]
def onInitiation (c : InitCtx) : List Action :=
  [.stopTimer "T310", .stopTimer "T312", .stopTimer "T304", .startTimer "T311",
    .stopTimer "T316", .stopTimer "T421"]
    ++ if c.attemptRecovery then [] else
      [.resetMac, .releaseSpCell, .suspendRadioBearers] ++ cellGroupReleases c.mrdc
        ++ [.releaseDedicated, .discardLogs]

/-- With a conditional reconfiguration or LTM recovery configured, the
dedicated configuration survives the initiation. -/
theorem recovery_keeps_configuration (c : InitCtx) (h : c.attemptRecovery = true) :
    .releaseSpCell ∉ onInitiation c ∧ .releaseDedicated ∉ onInitiation c ∧
      .startTimer "T311" ∈ onInitiation c := by
  simp [onInitiation, h]

/-- The state the release leads to. -/
def dedicatedAfterInitiation (c : InitCtx) : Dedicated :=
  if c.attemptRecovery then c.dedicated else releaseAll c.dedicated

/-- DAPS bearers, the source cell and the relay configurations. -/
inductive Extra where
  | successHoConfig
  | successPsCellConfig
  | sourceMac
  | sourceRlcAndLogicalChannels
  | daps
  | sourceSrbPdcp
  | sourceSrbRlc
  | sourcePhysicalChannels
  | sourceKeys
  | relayUeConfig
  | remoteUeConfig
  | srapEntity
  | ncrForwarding
  | ncrCeaseForwarding
  | indirectPathIdentity
  | indirectPathPc5Link
  | n3cPath
  | n3cRelayConfig
  | n3cUnused
  deriving Repr, DecidableEq

@[req "REQ-38331-5.3.7.2-054" "REQ-38331-5.3.7.2-055"]
def successReleases : List Extra := [.successHoConfig, .successPsCellConfig]

@[req "REQ-38331-5.3.7.2-056" "REQ-38331-5.3.7.2-057"
  "REQ-38331-5.3.7.2-058" "REQ-38331-5.3.7.2-059"]
def dapsReleases : List Extra :=
  [.sourceMac, .sourceRlcAndLogicalChannels, .daps, .sourceSrbPdcp]

@[req "REQ-38331-5.3.7.2-060" "REQ-38331-5.3.7.2-061"
  "REQ-38331-5.3.7.2-062"]
def dapsSourceCellReleases : List Extra := [.sourceSrbRlc, .sourcePhysicalChannels, .sourceKeys]

def sourceReleases (daps : Bool) : List Extra :=
  successReleases ++ if daps then dapsReleases ++ dapsSourceCellReleases else []

/-- The source cell of a DAPS handover is released exactly when a DAPS bearer
is configured. -/
theorem daps_releases_source (d : Bool) :
    (.sourceKeys ∈ sourceReleases d ↔ d = true) ∧ (.daps ∈ sourceReleases d ↔ d = true) := by
  cases d <;> decide

@[req "REQ-38331-5.3.7.2-063" "REQ-38331-5.3.7.2-064"
  "REQ-38331-5.3.7.2-065"]
def relayReleases (relayUe remoteUe srap : Bool) : List Extra :=
  (if relayUe then [.relayUeConfig] else []) ++ (if remoteUe then [.remoteUeConfig] else [])
    ++ (if srap then [.srapEntity] else [])

structure PathConfig where
  ncr : Bool := false
  ncrMt : Bool := false
  slIndirect : Bool := false
  n3cIndirect : Bool := false
  n3cRelay : Bool := false
  deriving Repr, DecidableEq

@[req "REQ-38331-5.3.7.2-066" "REQ-38331-5.3.7.2-067"
  "REQ-38331-5.3.7.2-068" "REQ-38331-5.3.7.2-069"]
def pathReleases (c : PathConfig) : List Extra :=
  (if c.ncr then [.ncrForwarding] else []) ++ (if c.ncrMt then [.ncrCeaseForwarding] else [])
    ++ (if c.slIndirect then [.indirectPathIdentity, .indirectPathPc5Link] else [])

@[req "REQ-38331-5.3.7.2-070" "REQ-38331-5.3.7.2-071"
  "REQ-38331-5.3.7.2-072" "REQ-38331-5.3.7.2-073"]
def n3cReleases (c : PathConfig) : List Extra :=
  (if c.n3cIndirect then [.n3cPath, .n3cUnused] else [])
    ++ (if c.n3cRelay then [.n3cRelayConfig, .n3cUnused] else [])

inductive Selection where
  | cell
  | cellOrRelay
  | releaseRelayLink
  | keepRelay
  deriving Repr, DecidableEq

/-- How a remote UE goes on: without a kept PC5 link it selects a cell or a
relay, else it keeps the relay. -/
@[req "REQ-38331-5.3.7.2-074" "REQ-38331-5.3.7.2-075" "REQ-38331-5.3.7.2-076"]
def nextSelection (remoteWithoutMp pc5Released capableRemote : Bool) : Selection :=
  if remoteWithoutMp then (if pc5Released then .releaseRelayLink else .keepRelay)
  else if capableRemote then .cellOrRelay else .cell

/-! ## On selecting a cell or a relay (5.3.7.3) -/

structure CellCtx where
  /-- The cell is a candidate of a conditional reconfiguration to apply. -/
  conditionalCandidate : Bool := false
  ltmCandidate : Bool := false
  attemptRecovery : Bool := false
  t390Running : Bool := false

inductive Step where
  | triggerPc5Establishment
  | ensureSystemInformation
  | stopT311
  | stopT390
  | barringAlleviation
  | stopRelaySelection
  | stopCellSelection
  | applyConditional
  | performLtmSwitch
  | releaseDedicatedConfiguration
  | startT301
  | sendRequest
  deriving Repr, DecidableEq

@[req "REQ-38331-5.3.7.3-002" "REQ-38331-5.3.7.3-003"
  "REQ-38331-5.3.7.3-004" "REQ-38331-5.3.7.3-005"]
def common (t390 : Bool) : List Step :=
  [.ensureSystemInformation, .stopT311] ++ (if t390 then [.stopT390, .barringAlleviation] else [])

@[req "REQ-38331-5.3.7.3-001" "REQ-38331-5.3.7.3-006"
  "REQ-38331-5.3.7.3-007"]
def onSelectedCell (c : CellCtx) : List Step :=
  common c.t390Running ++ .stopRelaySelection ::
    if c.conditionalCandidate then [.applyConditional]
    else if c.ltmCandidate then [.performLtmSwitch]
    else (if c.attemptRecovery then [.releaseDedicatedConfiguration] else [])
      ++ [.startT301, .sendRequest]

/-- Exactly one way of recovering: a conditional reconfiguration, an LTM
switch, or the request. -/
theorem one_recovery (c : CellCtx) :
    (.applyConditional ∈ onSelectedCell c → .sendRequest ∉ onSelectedCell c) ∧
      (.performLtmSwitch ∈ onSelectedCell c → .sendRequest ∉ onSelectedCell c) := by
  obtain ⟨a, b, r, t⟩ := c
  cases a <;> cases b <;> cases r <;> cases t <;> decide

@[req "REQ-38331-5.3.7.3-010" "REQ-38331-5.3.7.3-011"
  "REQ-38331-5.3.7.3-016" "REQ-38331-5.3.7.3-017"]
def onSelectedRelay (newRelay : Bool) (t390 : Bool) : List Step :=
  (if newRelay then [.triggerPc5Establishment] else []) ++ common t390
    ++ [.stopCellSelection, .startT301, .sendRequest]

/-- The remote UE prepares on a relay as on a cell. -/
@[req "REQ-38331-5.3.7.3-012" "REQ-38331-5.3.7.3-013"
  "REQ-38331-5.3.7.3-014" "REQ-38331-5.3.7.3-015"]
theorem relay_common_steps (n : Bool) :
    .ensureSystemInformation ∈ onSelectedRelay n true ∧ .stopT311 ∈ onSelectedRelay n true ∧
      .stopT390 ∈ onSelectedRelay n true ∧ .barringAlleviation ∈ onSelectedRelay n true := by
  cases n <;> decide

inductive RelaySetup where
  | releaseSrb0Rlc
  | srap
  | slRlc0
  | srb0Sdap
  deriving Repr, DecidableEq

@[req "REQ-38331-5.3.7.3-018" "REQ-38331-5.3.7.3-019"
  "REQ-38331-5.3.7.3-020" "REQ-38331-5.3.7.3-021"]
def relaySetup (srapExists : Bool) : List RelaySetup :=
  [.releaseSrb0Rlc] ++ (if srapExists then [] else [.srap]) ++ [.slRlc0, .srb0Sdap]

@[req "REQ-38331-5.3.7.3-022"]
theorem relay_request_after_t301 (n t : Bool) :
    ∃ pre, onSelectedRelay n t = pre ++ [.startT301, .sendRequest] :=
  ⟨(if n then [.triggerPc5Establishment] else []) ++ common t ++ [.stopCellSelection],
    by simp [onSelectedRelay]⟩

/-! ## The request (5.3.7.4) -/

inductive Trigger where
  | reconfigurationFailure
  | syncFailure
  | mobilityFromNrFailure
  | radioLinkFailure
  | other
  deriving Repr, DecidableEq

inductive Cause where
  | reconfigurationFailure
  | handoverFailure
  | otherFailure
  deriving Repr, DecidableEq

@[req "REQ-38331-5.3.7.4-008" "REQ-38331-5.3.7.4-009" "REQ-38331-5.3.7.4-010"]
def causeOf : Trigger → Cause
  | .reconfigurationFailure => .reconfigurationFailure
  | .syncFailure | .mobilityFromNrFailure => .handoverFailure
  | .radioLinkFailure | .other => .otherFailure

/-- Whether the selected cell is recorded in `VarRLF-Report`. -/
@[req "REQ-38331-5.3.7.4-002"]
def recordsCell (t : Trigger) (voiceFallbackIndicated : Bool) : Bool :=
  match t with
  | .radioLinkFailure | .syncFailure => true
  | .mobilityFromNrFailure => voiceFallbackIndicated
  | _ => false

structure Identity where
  cRnti : Nat
  physCellId : Nat
  /-- The 16 least significant bits of the MAC-I. -/
  shortMacI : Nat
  deriving Repr, DecidableEq

/-- The identity uses the source cell after reconfiguration with sync or
mobility from NR failure, and the keys of that cell. -/
@[req "REQ-38331-5.3.7.4-001" "REQ-38331-5.3.7.4-003" "REQ-38331-5.3.7.4-004"]
def ueIdentity (cRnti pci macI : Nat) : Identity := ⟨cRnti, pci, macI % 65536⟩

theorem short_mac_is_16_bits (r p m : Nat) : (ueIdentity r p m).shortMacI < 65536 :=
  Nat.mod_lt _ (by decide)

/-- `VarShortMAC-Input` is padded to a multiple of 8 bits. -/
@[req "REQ-38331-5.3.7.4-005"]
def shortMacInput (encoded : List Bool) : List Bool :=
  encoded ++ List.replicate ((8 - encoded.length % 8) % 8) false

theorem short_mac_input_octets (e : List Bool) : (shortMacInput e).length % 8 = 0 := by
  simp only [shortMacInput, List.length_append, List.length_replicate]
  omega

/-- The cell whose `KRRCint` and integrity algorithm protect the input. -/
inductive KeyCell where
  | sourcePCell
  | triggerPCell
  deriving Repr, DecidableEq

@[req "REQ-38331-5.3.7.4-006"]
def shortMacKeyCell (reconfigurationWithSyncOrMobility : Bool) : KeyCell :=
  if reconfigurationWithSyncOrMobility then .sourcePCell else .triggerPCell

/-- The MAC-I input uses all-ones COUNT, BEARER and DIRECTION. -/
@[req "REQ-38331-5.3.7.4-007"]
def macInput (countBits bearerBits directionBits : Nat) : Nat × Nat × Nat :=
  (2 ^ countBits - 1, 2 ^ bearerBits - 1, 2 ^ directionBits - 1)

inductive Srb1Step where
  | reestablishPdcp
  | slRlcSrb1
  | defaultSlRlc1
  | defaultPdcp
  | defaultSrap
  | reestablishRlc
  | defaultSrb1
  | suspendSecurity
  | resume
  | submit
  deriving Repr, DecidableEq

@[req "REQ-38331-5.3.7.4-011" "REQ-38331-5.3.7.4-012" "REQ-38331-5.3.7.4-013"
  "REQ-38331-5.3.7.4-014"]
def srb1Setup (remoteUe : Bool) : List Srb1Step :=
  .reestablishPdcp ::
    (if remoteUe then [.slRlcSrb1, .defaultSlRlc1, .defaultPdcp, .defaultSrap]
     else [.reestablishRlc, .defaultSrb1])
    ++ [.suspendSecurity, .resume, .submit]

/-- SRB1 is resumed and the request submitted only after security has been
suspended for it. -/
@[req "REQ-38331-5.3.7.4-015" "REQ-38331-5.3.7.4-016"
  "REQ-38331-5.3.7.4-017" "REQ-38331-5.3.7.4-018"]
theorem security_off_before_submit (r : Bool) :
    ∃ pre, srb1Setup r = pre ++ [.suspendSecurity, .resume, .submit] := by
  cases r
  · exact ⟨[.reestablishPdcp, .reestablishRlc, .defaultSrb1], rfl⟩
  · exact ⟨[.reestablishPdcp, .slRlcSrb1, .defaultSlRlc1, .defaultPdcp, .defaultSrap], rfl⟩

/-! ## The answer (5.3.7.5) -/

inductive AnswerStep where
  | stopT301
  | setPcell
  | updateKgnb
  | storeNcc
  | deriveKeys
  | verifyIntegrity
  | goIdle
  | resumeIntegrity
  | resumeCiphering
  | releaseMeasGaps
  | releaseMusimGaps
  | releaseUlGap
  | remoteUeConfiguration
  | sendComplete
  deriving Repr, DecidableEq

/-- Keys are derived before the check of the answer, and security resumes only
after it passes. -/
@[req "REQ-38331-5.3.7.5-012" "REQ-38331-5.3.7.5-013" "REQ-38331-5.3.7.5-014"
  "REQ-38331-5.3.7.5-015"]
def onAnswer (integrityOk : Bool) : List AnswerStep :=
  [.stopT301, .setPcell, .updateKgnb, .storeNcc, .deriveKeys, .verifyIntegrity] ++
    if integrityOk then
      [.resumeIntegrity, .resumeCiphering, .releaseMeasGaps, .releaseMusimGaps, .releaseUlGap,
        .remoteUeConfiguration, .sendComplete]
    else [.goIdle]

theorem failed_check_leaves_security_off :
    .resumeCiphering ∉ onAnswer false ∧ .sendComplete ∉ onAnswer false := by decide

/-- Application layer measurement configurations outside the new PLMN list are
released with their reports. -/
@[req "REQ-38331-5.3.7.5-016" "REQ-38331-5.3.7.5-017" "REQ-38331-5.3.7.5-018"
  "REQ-38331-5.3.7.5-019"]
def releaseAppLayer (rplmn : Nat) (configs : List (Nat × List Nat)) : List Nat :=
  (configs.filter fun c => !c.2.contains rplmn).map (·.1)

theorem kept_in_plmn (rplmn : Nat) (cfgs : List (Nat × List Nat)) :
    ∀ i ∈ releaseAppLayer rplmn cfgs, ∃ l, (i, l) ∈ cfgs ∧ rplmn ∉ l := by
  intro i hi
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hi
  obtain ⟨hm, hp⟩ := List.mem_filter.mp hc
  exact ⟨c.2, hm, by simpa using hp⟩

/-- The information the UE says it has, in `RRCReestablishmentComplete`. -/
structure Available where
  logMeas : Bool := false
  logMeasBt : Bool := false
  logMeasWlan : Bool := false
  sigLogMeasConfig : Option Bool := none
  connEstFail : Bool := false
  rlfInfo : Bool := false
  successHo : Bool := false
  successPsCell : Bool := false
  flightPath : Bool := false
  appLayerReports : Bool := false
  deriving Repr, DecidableEq

structure Stored where
  logMeasInPlmn : Bool := false
  bt : Bool := false
  wlan : Bool := false
  t330Running : Bool := false
  signallingLogged : Bool := false
  connEstFail : Bool := false
  rlfInPlmn : Bool := false
  successHoInPlmn : Bool := false
  successPsCellInPlmn : Bool := false
  flightPath : Bool := false
  appLayerReports : Bool := false
  deriving Repr, DecidableEq

@[req "REQ-38331-5.3.7.5-020" "REQ-38331-5.3.7.5-021"
  "REQ-38331-5.3.7.5-022"]
def logAvailability (s : Stored) : Bool × Bool × Bool :=
  (s.logMeasInPlmn, s.logMeasInPlmn && s.bt, s.logMeasInPlmn && s.wlan)

@[req "REQ-38331-5.3.7.5-023" "REQ-38331-5.3.7.5-024"]
def sigLogAvailability (s : Stored) : Option Bool :=
  if s.signallingLogged then
    if s.t330Running then some true else if s.logMeasInPlmn then some false else none
  else none

@[req "REQ-38331-5.3.7.5-025" "REQ-38331-5.3.7.5-026"
  "REQ-38331-5.3.7.5-027" "REQ-38331-5.3.7.5-028"]
def availability (s : Stored) : Available :=
  { logMeas := (logAvailability s).1,
    logMeasBt := (logAvailability s).2.1,
    logMeasWlan := (logAvailability s).2.2,
    sigLogMeasConfig := sigLogAvailability s,
    connEstFail := s.connEstFail, rlfInfo := s.rlfInPlmn, successHo := s.successHoInPlmn,
    successPsCell := s.successPsCellInPlmn, flightPath := s.flightPath,
    appLayerReports := s.appLayerReports }

theorem sub_indications_need_log (s : Stored) :
    ((availability s).logMeasBt = true → (availability s).logMeas = true) ∧
      ((availability s).logMeasWlan = true → (availability s).logMeas = true) := by
  constructor <;> intro h <;> simp_all [availability, logAvailability]

@[req "REQ-38331-5.3.7.5-029" "REQ-38331-5.3.7.5-030"]
def lateReports (s : Stored) : Bool × Bool :=
  ((availability s).flightPath, (availability s).appLayerReports)

/-- An MBS interest indication sent within the last second before the radio
link failure is repeated. -/
def mbsInterestAfter (sib21 nonServingMii : Bool) (secondsSinceLastIndication : Nat) : Bool :=
  (sib21 || nonServingMii) && secondsSinceLastIndication ≤ 1

/-! ## Failure of the procedure (5.3.7.6 to 5.3.7.8) -/

inductive Failure where
  | t311Expiry
  | t301Expiry
  | cellNoLongerSuitable
  | relayUnsuitable
  | relayNotification
  | pc5LinkRelease
  deriving Repr, DecidableEq

/-- Every failure ends the connection. -/
@[req "REQ-38331-5.3.7.6-001" "REQ-38331-5.3.7.6-003" "REQ-38331-5.3.7.7-001"
  "REQ-38331-5.3.7.7-002"]
def releaseCause (_f : Failure) : String := "RRC connection failure"

@[req "REQ-38331-5.3.7.6-002"]
def noSuitableCellFound (rlfOrHandover : Bool) : Bool := rlfOrHandover

/-! ## Examples -/

#guard (releaseAll { configured := [.idcAssistance], runningTimers := ["T311", "T342"] })
  = { configured := [], runningTimers := ["T311"] }
#guard causeOf .syncFailure = .handoverFailure
#guard releaseAppLayer 1 [(5, [1]), (6, [2])] = [6]

end FiveGLean.TS38331.Reest
