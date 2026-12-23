/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38413.UeContext.Views

/-!
# Retention and use of received information (clause 8.3)

Most sentences of clause 8.3 have the shape "if the X IE is included in the
message, the node shall (if supported) store it in the UE context and use it as
specified elsewhere". What the NG interface determines is *which received
information the node holds afterwards* and *which uses it triggers*; the use
itself (paging, MDT, QoE, V2X, ...) happens outside the interface.

A `Rule` says what a node does with the information at a `Key` of a message:

* `cond`: whether the sentence applies unconditionally, only if the node
  supports the IE ("if supported", the node parameter `supports`), or when the
  node chooses to ("may", the node parameter `mayUse`: never fixed here);
* `store`: the value replaces any previously held value (`as` is the key under
  which it is held);
* `use`: an effect `Eff.use key` is emitted for the environment of the node;
* `stop`: when the value contains a "not authorized" item, an effect
  `Eff.stop key` asks the environment to make sure the UE no longer accesses
  the service;
* `drops`: keys forgotten (deactivation).

The sub-IEs of the Core Network Assistance Information for RRC Inactive are
`use` rules only: the information is retained as a whole with the IE that
contains it, which is replaced as a whole by each new value.
-/

namespace FiveGLean.TS38413.UeContext

open FiveGLean.ASN1 FiveGLean.Spec

/-- When a rule applies. -/
inductive Cond where
  /-- The sentence has no qualifier. -/
  | always
  /-- "if supported". -/
  | supported
  /-- "may": the node chooses. -/
  | chosen
  deriving DecidableEq, Repr

/-- The parameters of a node that the rules read: IE support and the choice of
using an IE when the specification says "may". -/
structure Params where
  supports : Key → Bool
  mayUse : Key → Bool

/-- An effect of a retention rule, directed to the environment of the node. -/
inductive Eff where
  /-- The node uses the information as specified elsewhere. -/
  | use (k : Key)
  /-- The node ignores the information. -/
  | ignore (k : Key)
  /-- The node initiates actions so that the UE no longer accesses the service
  that the information has just revoked. -/
  | stop (k : Key)
  deriving DecidableEq, Repr

/-- One retention rule. -/
structure Rule where
  key : Key
  cond : Cond := .always
  store : Bool := false
  /-- Key under which the value is held. -/
  as : Key := key
  use : Bool := false
  stop : Bool := false
  drops : List Key := []
  /-- Keys of IEs that the node ignores when the rule fires and they are
  present in the message (`Eff.ignore`). -/
  ignores : List Key := []
  /-- Effects always emitted when the rule fires (`Eff.use` of a node level
  consequence of the information, for example the registration area). -/
  emits : List Eff := []

/-- A component of a supported IE is supported only if its IE is. -/
def Params.supportsKey (p : Params) : Key → Bool
  | .sub par s => p.supports (.top par) && p.supports (.sub par s)
  | k => p.supports k

/-- The rule is in force under the node parameters. -/
def Rule.fires (p : Params) (r : Rule) : Bool :=
  match r.cond with
  | .always => true
  | .supported => p.supportsKey r.key
  | .chosen => p.supportsKey r.key && p.mayUse r.key

/-- Apply one rule to a received message. -/
def applyRule (p : Params) (m : NgMsg) (r : Rule) (acc : Store × List Eff) : Store × List Eff :=
  match r.key.find? m with
  | none => acc
  | some v =>
    if r.fires p then
      let s1 := if r.store then acc.1.put r.as v else acc.1
      let s2 := r.drops.foldl Store.drop s1
      let e1 := if r.use then [Eff.use r.key] else []
      let e2 := if r.stop && v.anyEnum1 then [Eff.stop r.key] else []
      let e3 := (r.ignores.filter fun k => (k.find? m).isSome).map Eff.ignore
      (s2, acc.2 ++ e1 ++ e2 ++ e3 ++ r.emits)
    else acc

/-- Apply the rules, in order, to the information held. -/
def applyRules (p : Params) (rules : List Rule) (m : NgMsg) (s : Store) : Store × List Eff :=
  rules.foldl (fun acc r => applyRule p m r acc) (s, [])

/-- The effects of the rules. -/
def effectsOf (p : Params) (rules : List Rule) (m : NgMsg) : List Eff :=
  (applyRules p rules m []).2


/-! ## Rule tables -/

/-- Shorthand for the key of a top-level IE. -/
abbrev T (id : Nat) : Key := .top id

/-- A rule: "if supported, store it and use it". -/
def supStoreUse (k : Key) : Rule := { key := k, cond := .supported, store := true, use := true }
/-- A rule: "if supported, store it". -/
def supStore (k : Key) : Rule := { key := k, cond := .supported, store := true }
/-- A rule: "if supported, use it". -/
def supUse (k : Key) : Rule := { key := k, cond := .supported, use := true }
/-- A rule: "store it and use it" (no qualifier). -/
def storeUse (k : Key) : Rule := { key := k, store := true, use := true }
/-- A rule: "may use it". -/
def mayUseRule (k : Key) : Rule := { key := k, cond := .chosen, use := true }
/-- A rule: "if supported, store it, use it, and make sure the UE stops using a
service that is not authorized". -/
def authRule (k : Key) : Rule := { key := k, cond := .supported, store := true, use := true, stop := true }

/-- The key of the MICO All PLMN IE inside the Core Network Assistance Information. -/
def micoAllPlmnKey : Key := .sub idCoreNetworkAssistanceInformationForInactive (.ext idMicoAllPLMN)

/-- The key of the TAI List for RRC Inactive IE (root component 4 of the Core
Network Assistance Information for RRC Inactive). -/
def taiListForInactiveKey : Key := .sub idCoreNetworkAssistanceInformationForInactive (.root 4)

/-- The key of the UE Radio Capability for Paging IE inside the Core Network
Assistance Information for RRC Inactive. -/
def cnaiPagingCapKey : Key :=
  .sub idCoreNetworkAssistanceInformationForInactive (.ext idUERadioCapabilityForPaging)

/-- The node considers that the registration area of the UE is the full PLMN
(MICO All PLMN, clauses 8.3.1.2 and 8.3.4.2). -/
def fullPlmnRegistrationArea : Key := .node "registration-area-full-plmn"

/-- The sub-IEs of the Core Network Assistance Information for RRC Inactive
(each "if supported, use it ..."): UE Specific DRX, MICO Mode Indication,
Expected UE Behaviour, E-UTRA Paging eDRX Information, Extended UE Identity
Index Value, UE Radio Capability for Paging, MICO All PLMN, NR Paging eDRX
Information, Paging Cause Indication for Voice Service, PEIPS Assistance
Information, Hashed UE Identity Index Value, CN MT Communication Handling,
LP-WUSPS Assistance Information, Further Extended UE Identity Index Value,
LP-WUS Disable Indication. -/
@[req "REQ-38413-8.3.1.2-025" "REQ-38413-8.3.1.2-026" "REQ-38413-8.3.1.2-027"
  "REQ-38413-8.3.1.2-028" "REQ-38413-8.3.1.2-029" "REQ-38413-8.3.1.2-031"
  "REQ-38413-8.3.1.2-032" "REQ-38413-8.3.1.2-035" "REQ-38413-8.3.4.2-009"
  "REQ-38413-8.3.4.2-010" "REQ-38413-8.3.4.2-011" "REQ-38413-8.3.4.2-012"
  "REQ-38413-8.3.4.2-013" "REQ-38413-8.3.4.2-014" "REQ-38413-8.3.4.2-015"
  "REQ-38413-8.3.4.2-016" "REQ-38413-8.3.4.2-019"]
def cnaiRules : List Rule :=
  [ supUse (.sub idCoreNetworkAssistanceInformationForInactive (.root 1)),
    supUse (.sub idCoreNetworkAssistanceInformationForInactive (.root 3)),
    supUse (.sub idCoreNetworkAssistanceInformationForInactive (.root 5)),
    supUse (.sub idCoreNetworkAssistanceInformationForInactive (.ext idEUTRAPagingeDRXInformation)),
    supUse (.sub idCoreNetworkAssistanceInformationForInactive (.ext idExtendedUEIdentityIndexValue)),
    supUse (.sub idCoreNetworkAssistanceInformationForInactive (.ext idUERadioCapabilityForPaging)),
    { key := micoAllPlmnKey, cond := .supported, use := true,
      ignores := [taiListForInactiveKey], emits := [.use fullPlmnRegistrationArea] },
    supUse (.sub idCoreNetworkAssistanceInformationForInactive (.ext idNRPagingeDRXInformation)),
    supUse (.sub idCoreNetworkAssistanceInformationForInactive (.ext idPagingCauseIndicationForVoiceService)),
    supUse (.sub idCoreNetworkAssistanceInformationForInactive (.ext idPEIPSassistanceInformation)),
    supUse (.sub idCoreNetworkAssistanceInformationForInactive (.ext idHashedUEIdentityIndexValue)),
    supUse (.sub idCoreNetworkAssistanceInformationForInactive (.ext idCNMTCommunicationHandling)),
    supUse (.sub idCoreNetworkAssistanceInformationForInactive (.ext idLPWUSPSAssistanceInformation)),
    supUse (.sub idCoreNetworkAssistanceInformationForInactive (.ext idFurtherExtendedUEIdentityIndexValue)),
    supUse (.sub idCoreNetworkAssistanceInformationForInactive (.ext idLPWUSDisableIndication)) ]

/-- Retention rules of the INITIAL CONTEXT SETUP REQUEST (clause 8.3.1.2). The
Security Key, the NAS-PDU, the PDU session list, the Mobility Restriction List
conditions, the CE-mode-B Restricted conditions and the Trace Activation are
handled by explicit code in `Gnb.lean`. -/
@[req "REQ-38413-8.3.1.2-005" "REQ-38413-8.3.1.2-022" "REQ-38413-8.3.1.2-024"
  "REQ-38413-8.3.1.2-033" "REQ-38413-8.3.1.2-034" "REQ-38413-8.3.1.2-037"
  "REQ-38413-8.3.1.2-038" "REQ-38413-8.3.1.2-039" "REQ-38413-8.3.1.2-040"
  "REQ-38413-8.3.1.2-041" "REQ-38413-8.3.1.2-042" "REQ-38413-8.3.1.2-043"
  "REQ-38413-8.3.1.2-044" "REQ-38413-8.3.1.2-045" "REQ-38413-8.3.1.2-046"
  "REQ-38413-8.3.1.2-047" "REQ-38413-8.3.1.2-048" "REQ-38413-8.3.1.2-049"
  "REQ-38413-8.3.1.2-051" "REQ-38413-8.3.1.2-052" "REQ-38413-8.3.1.2-053"
  "REQ-38413-8.3.1.2-055" "REQ-38413-8.3.1.2-056" "REQ-38413-8.3.1.2-057"
  "REQ-38413-8.3.1.2-058" "REQ-38413-8.3.1.2-059" "REQ-38413-8.3.1.2-062"
  "REQ-38413-8.3.1.2-065"
  "REQ-38413-8.3.1.2-036"]
def icsRules : List Rule :=
  [ storeUse (T idUEAggregateMaximumBitRate),
    { key := T idMobilityRestrictionList, store := true, use := true },
    { key := T idUERadioCapability, store := true },
    storeUse (T idIndexToRFSP),
    { key := T idUESecurityCapabilities, store := true },
    supStoreUse (T idSRVCCOperationPossible),
    supStoreUse (T idNRV2XServicesAuthorized),
    supStoreUse (T idLTEV2XServicesAuthorized),
    supStoreUse (T idNRA2XServicesAuthorized),
    supStoreUse (T idLTEA2XServicesAuthorized),
    supStoreUse (T idNRUESidelinkAggregateMaximumBitrate),
    supStoreUse (T idLTEUESidelinkAggregateMaximumBitrate),
    supStoreUse (T idNRA2XUEPC5AggregateMaximumBitRate),
    supStoreUse (T idLTEA2XUEPC5AggregateMaximumBitRate),
    supStoreUse (T idPC5QoSParameters),
    supStoreUse (T idA2XPC5QoSParameters),
    supStoreUse (T idManagementBasedMDTPLMNList),
    supStoreUse (T idIABAuthorized),
    supStoreUse (T idFiveGProSeAuthorized),
    supStoreUse (T idFiveGProSeUEPC5AggregateMaximumBitRate),
    supStoreUse (T idFiveGProSePC5QoSParameters),
    supStoreUse (T idSLPositioningRangingServiceInfo),
    supStoreUse (T idNetworkControlledRepeaterAuthorized),
    supStoreUse (T idMobileIABAuthorized),
    supUse (T idMaskedIMEISV),
    supUse (T idQMCConfigInfo),
    mayUseRule (T idQMCConfigInfo),
    supStoreUse (T idCoreNetworkAssistanceInformationForInactive),
    mayUseRule (T idCNAssistedRANTuning),
    supStore (T idRRCInactiveTransitionReportRequest),
    mayUseRule (T idEmergencyFallbackIndicator),
    { key := T idOldAMF, store := true },
    supStore (T idExtendedOldAMF),
    supStoreUse (T idRedirectionVoiceFallback),
    { key := T idLocationReportingRequestType, use := true },
    supStoreUse (T idEnhancedCoverageRestriction),
    supUse (T idExtendedConnectedTime),
    supStore (T idUEDifferentiationInfo),
    supStore (T idUEUPCIoTSupport),
    supUse (T idUERadioCapabilityID),
    supStoreUse (T idTimeSyncAssistanceInfo),
    mayUseRule (T idTargetNSSAIInformation),
    supStoreUse (T idPartiallyAllowedNSSAI),
    supStoreUse (T idUESliceMaximumBitRateList),
    supStoreUse (T idAerialUEsubscriptionInformation),
    supUse (T idUERadioCapabilityForPaging),
    supStoreUse (T idAMFUENGAPID2) ] ++ cnaiRules

/-- Retention rules of the UE CONTEXT MODIFICATION REQUEST (clause 8.3.4.2): the
information of the request replaces what was held. The Security Key, UE Security
Capabilities, New AMF UE NGAP ID, RRC Inactive Transition Report Request and the
QMC Deactivation are handled with the rules `modExtra` and explicit code. -/
@[req "REQ-38413-8.3.4.2-002" "REQ-38413-8.3.4.2-003" "REQ-38413-8.3.4.2-004"
  "REQ-38413-8.3.4.2-005" "REQ-38413-8.3.4.2-006" "REQ-38413-8.3.4.2-007"
  "REQ-38413-8.3.4.2-008" "REQ-38413-8.3.4.2-017" "REQ-38413-8.3.4.2-018"
  "REQ-38413-8.3.4.2-021" "REQ-38413-8.3.4.2-022" "REQ-38413-8.3.4.2-023"
  "REQ-38413-8.3.4.2-024" "REQ-38413-8.3.4.2-028" "REQ-38413-8.3.4.2-030"
  "REQ-38413-8.3.4.2-031" "REQ-38413-8.3.4.2-032" "REQ-38413-8.3.4.2-033"
  "REQ-38413-8.3.4.2-034" "REQ-38413-8.3.4.2-035" "REQ-38413-8.3.4.2-036"
  "REQ-38413-8.3.4.2-037" "REQ-38413-8.3.4.2-038" "REQ-38413-8.3.4.2-039"
  "REQ-38413-8.3.4.2-041" "REQ-38413-8.3.4.2-042" "REQ-38413-8.3.4.2-044"
  "REQ-38413-8.3.4.2-045" "REQ-38413-8.3.4.2-047" "REQ-38413-8.3.4.2-048"
  "REQ-38413-8.3.4.2-050" "REQ-38413-8.3.4.2-051" "REQ-38413-8.3.4.2-052"
  "REQ-38413-8.3.4.2-053" "REQ-38413-8.3.4.2-054" "REQ-38413-8.3.4.2-055"
  "REQ-38413-8.3.4.2-056" "REQ-38413-8.3.4.2-060" "REQ-38413-8.3.4.2-061"
  "REQ-38413-8.3.4.2-062" "REQ-38413-8.3.4.2-063" "REQ-38413-8.3.4.2-064"
  "REQ-38413-8.3.4.2-066" "REQ-38413-8.3.4.2-067" "REQ-38413-8.3.4.2-068"
  "REQ-38413-8.3.4.2-069" "REQ-38413-8.3.4.2-070" "REQ-38413-8.3.4.2-071"
  "REQ-38413-8.3.4.2-072"
  "REQ-38413-8.3.4.2-020"]
def modRules : List Rule :=
  [ authRule (T idIABAuthorized),
    authRule (T idMobileIABAuthorized),
    { key := T idSecurityKey, store := true, use := true },
    { key := T idUESecurityCapabilities, store := true, use := true },
    supStoreUse (T idIndexToRFSP),
    mayUseRule (T idRANPagingPriority),
    storeUse (T idUEAggregateMaximumBitRate),
    supStoreUse (T idCoreNetworkAssistanceInformationForInactive),
    mayUseRule (T idCNAssistedRANTuning),
    { key := T idEmergencyFallbackIndicator, cond := .chosen, use := true },
    storeUse (T idNewGUAMI) |> fun r => { r with as := T idGUAMI },
    supStoreUse (T idSRVCCOperationPossible),
    authRule (T idNRV2XServicesAuthorized),
    authRule (T idLTEV2XServicesAuthorized),
    authRule (T idNRA2XServicesAuthorized),
    authRule (T idLTEA2XServicesAuthorized),
    supStoreUse (T idNRUESidelinkAggregateMaximumBitrate),
    supStoreUse (T idLTEUESidelinkAggregateMaximumBitrate),
    supStoreUse (T idNRA2XUEPC5AggregateMaximumBitRate),
    supStoreUse (T idLTEA2XUEPC5AggregateMaximumBitRate),
    supStoreUse (T idPC5QoSParameters),
    supStoreUse (T idA2XPC5QoSParameters),
    supUse (T idUERadioCapabilityID),
    supStoreUse (T idTimeSyncAssistanceInfo),
    supStoreUse (T idQMCConfigInfo),
    mayUseRule (T idQMCConfigInfo),
    { key := T idQMCDeactivation, cond := .supported, use := true },
    supStoreUse (T idUESliceMaximumBitRateList),
    { key := T idManagementBasedMDTPLMNModificationList, cond := .supported, store := true,
      as := T idManagementBasedMDTPLMNList, use := true },
    authRule (T idFiveGProSeAuthorized),
    supStoreUse (T idFiveGProSeUEPC5AggregateMaximumBitRate),
    supStoreUse (T idFiveGProSePC5QoSParameters),
    supStoreUse (T idNetworkControlledRepeaterAuthorized),
    supStoreUse (T idAerialUEsubscriptionInformation),
    supStoreUse (T idSLPositioningRangingServiceInfo),
    { key := .sub idSLPositioningRangingServiceInfo (.root 0), cond := .supported, stop := true } ]
    ++ cnaiRules

/-- The stored QMC Configuration Information `info` without the configurations
whose QoE Reference is listed in the QMC Deactivation IE `dea`; `none` when no
configuration remains. -/
def qmcRemaining (info dea : Val) : Option Val :=
  match info, dea.rootAt? 0 with
  | .seq (some (.seqOf items) :: rest) ext, some (.seqOf refs) =>
    let kept := items.filter fun it =>
      match (it.rootAt? 0).bind fun cfg => cfg.rootAt? 0 with
      | some ref => !refs.contains ref
      | none => true
    if kept.isEmpty then none else some (.seq (some (.seqOf kept) :: rest) ext)
  | _, _ => some info

/-- The QMC configurations listed in a supported QMC Deactivation IE are removed
from the information held (the node is told to stop them by `modRules`). -/
@[req "REQ-38413-8.3.4.2-058"]
def deactivateQmc (p : Params) (m : NgMsg) (s : Store) : Store :=
  match m.find? idQMCDeactivation, s.get? (.top idQMCConfigInfo) with
  | some dea, some info =>
    if p.supports (.top idQMCDeactivation) then
      match qmcRemaining info dea with
      | some v => s.put (.top idQMCConfigInfo) v
      | none => s.drop (.top idQMCConfigInfo)
    else s
  | _, _ => s

/-- Retention rules of the CONNECTION ESTABLISHMENT INDICATION (clause 8.3.6.2).
The End Indication, DL CP Security Information, CE-mode-B Restricted and the
UE Radio Capability requests are handled with explicit code. -/
@[req "REQ-38413-8.3.6.2-002" "REQ-38413-8.3.6.2-004" "REQ-38413-8.3.6.2-005"
  "REQ-38413-8.3.6.2-006" "REQ-38413-8.3.6.2-008" "REQ-38413-8.3.6.2-010"
  "REQ-38413-8.3.6.2-011" "REQ-38413-8.3.6.2-013" "REQ-38413-8.3.6.2-014"
  "REQ-38413-8.3.6.2-015" "REQ-38413-8.3.6.2-016"]
def connEstRules : List Rule :=
  [ storeUse (T idUERadioCapability),
    storeUse (T idSNSSAI),
    storeUse (T idAllowedNSSAI),
    supStore (T idPartiallyAllowedNSSAI) |> fun r => { r with use := true },
    supStore (T idUEDifferentiationInfo),
    supStoreUse (T idNBIoTUEPriority),
    supStoreUse (T idEnhancedCoverageRestriction),
    supUse (T idUERadioCapabilityID),
    supUse (T idMaskedIMEISV),
    { key := T idOldAMF, store := true },
    supStore (T idExtendedOldAMF) ]

/-- Reading of REQ-38413-8.3.6.2-007 (AMB-6403), which names the HANDOVER REQUEST message in the
clause of the CONNECTION ESTABLISHMENT INDICATION. -/
inductive RangingReading where
  /-- As written: the IE is of the HANDOVER REQUEST (handover group); a CONNECTION ESTABLISHMENT
  INDICATION carrying it does not make the node act on it. -/
  | asWritten
  /-- Editorial slip: the sentence is about the CONNECTION ESTABLISHMENT INDICATION; the node,
  if it supports the IE, stores and takes it into account. -/
  | ceiIe
  deriving DecidableEq, Repr

/-- The rules of the CONNECTION ESTABLISHMENT INDICATION for a reading of
REQ-38413-8.3.6.2-007 (AMB-6403): `ceiIe` adds the Ranging and Sidelink Positioning Service
Information IE, `asWritten` does not (the sentence is about the HANDOVER REQUEST). -/
def connEstRulesFor : RangingReading → List Rule
  | .asWritten => connEstRules
  | .ceiIe => connEstRules ++ [supStoreUse (T idSLPositioningRangingServiceInfo)]

/-- Retention rules of the AMF CP RELOCATION INDICATION (clause 8.3.7): the
slice information it may carry is retained like in the Connection Establishment
Indication. -/
def amfCpRelocRules : List Rule :=
  [ storeUse (T idSNSSAI), storeUse (T idAllowedNSSAI),
    supStore (T idPartiallyAllowedNSSAI) |> fun r => { r with use := true } ]

/-- Retention rules of the UE INFORMATION TRANSFER (clause 8.3.10.2). -/
@[req "REQ-38413-8.3.10.2-001" "REQ-38413-8.3.10.2-002" "REQ-38413-8.3.10.2-003"
  "REQ-38413-8.3.10.2-004" "REQ-38413-8.3.10.2-005" "REQ-38413-8.3.10.2-006"
  "REQ-38413-8.3.10.2-007"]
def ueInfoRules : List Rule :=
  [ storeUse (T idNBIoTUEPriority),
    storeUse (T idUERadioCapability),
    storeUse (T idSNSSAI),
    storeUse (T idAllowedNSSAI),
    supStoreUse (T idPartiallyAllowedNSSAI),
    supStore (T idUEDifferentiationInfo),
    supUse (T idMaskedIMEISV) ]

/-- Rules of the AMF for the information received in messages of the gNB:
stored "if supported". Used for the UE CONTEXT SUSPEND REQUEST, UE CONTEXT
RESUME REQUEST and UE CONTEXT RELEASE COMPLETE. -/
@[req "REQ-38413-8.3.3.2-005" "REQ-38413-8.3.3.2-007" "REQ-38413-8.3.11.2-003"
  "REQ-38413-8.3.11.2-004" "REQ-38413-8.3.11.2-007" "REQ-38413-8.3.12.2-010"
  "REQ-38413-8.3.12.2-011" "REQ-38413-8.3.12.2-013"]
def amfRetainRules : List Rule :=
  [ supStore (T idInfoOnRecommendedCellsAndRANNodesForPaging),
    mayUseRule (T idInfoOnRecommendedCellsAndRANNodesForPaging),
    supStoreUse (T idPagingAssisDataforCEcapabUE),
    { key := T idUserLocationInformation, cond := .supported, use := true } ]

end FiveGLean.TS38413.UeContext
