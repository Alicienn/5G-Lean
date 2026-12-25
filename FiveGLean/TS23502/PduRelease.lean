/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.Session
import FiveGLean.TS23501.RmCm

/-!
# TS 23.502 clauses 4.3.4 and 4.3.5: PDU Session Release and SSC mode 2/3 procedures

Computable per-NF models of the PDU Session Release procedures (clause 4.3.4) and the
Session and Service Continuity (SSC) mode 2/3 and UP-path management procedures
(clause 4.3.5), reusing `SscMode`, `PduType`, `Access`, and `CmState` from
`FiveGLean.TS23501`:

* clause 4.3.4.1: general release of IP addresses/prefixes (including multi-homing) and
  N19 termination for 5G VN groups;
* clause 4.3.4.2: UE or network requested PDU Session Release (non-roaming and LBO) with
  triggers, TSN/CUC/CN-TL/AN-TL stream deletion, UPF N4 session release, N1/N2 message
  construction, CIoT optimization, AMF/SMF/UDM/UDR cleanup, and slice usage control;
* clause 4.3.4.3: UE or network requested PDU Session Release for home-routed roaming
  (V-SMF, H-SMF, V-UPF, H-UPF);
* clause 4.3.5.1: SSC mode 2 anchor change (release before re-establishment);
* clause 4.3.5.2: SSC mode 3 anchor change with multiple PDU sessions (new session before
  old release, SMF reallocation, AF coordination, PSA2 buffering);
* clause 4.3.5.3: SSC mode 3 anchor change with IPv6 multi-homing (BP selection, prefix
  valid lifetime update, BSF tuple removal, optional BP release);
* clause 4.3.5.4: addition of an additional PDU Session Anchor and BP or UL CL;
* clause 4.3.5.5: removal of an additional PDU Session Anchor and BP or UL CL;
* clause 4.3.5.6: change of additional PDU Session Anchor for IPv6 multi-homing or UL CL;
* clause 4.3.5.7: simultaneous change of BP or UL CL and additional PSA;
* clause 4.3.5.8: Ethernet PDU Session Anchor relocation.

Waivers: `FiveGLean/TS23502/WaiversPduRelease.md`.
-/

namespace FiveGLean.TS23502

open FiveGLean.Spec FiveGLean.TS23501

/-! ## Common types -/

/-- Identifier of a PDU Session. -/
abbrev RelPduSessionId := Nat

/-- Identifier of a UPF instance. -/
abbrev RelUpfId := Nat

/-- Identifier of an N4 session. -/
abbrev RelN4SessionId := Nat

/-- Identifier of an SMF instance. -/
abbrev RelSmfId := Nat

/-- Identifier of a Data Network Access Identifier (DNAI). -/
abbrev RelDnai := Nat

/-- Identifier of an S-NSSAI. -/
abbrev RelSnssai := Nat

/-- Identifier of a DNN. -/
abbrev RelDnn := Nat

/-- Identifier of a SUPI. -/
abbrev RelSupi := Nat

/-- An IPv4 address or IPv6 prefix represented by a numeric tag. -/
abbrev RelIpPrefix := Nat

/-- Identifier of a Time-Sensitive Networking (TSN) transport network stream. -/
abbrev RelTnStreamId := Nat

/-- Identifier of an AMF event subscription held by an SMF. -/
abbrev RelEventSubId := Nat

/-- Identifier of a 5G VN group. -/
abbrev RelVnGroupId := Nat

/-- Tuple `(IPv6 prefix, PCF id)` stored in the BSF for a PDU Session. -/
structure RelBsfEntry where
  supi : RelSupi
  dnn : RelDnn
  snssai : RelSnssai
  ipv6Prefix : RelIpPrefix
  pcfId : Nat
  deriving DecidableEq, Repr

/-- Per-UPF N4 session state tracked during release. -/
structure RelUpfSession where
  upfId : RelUpfId
  n4SessionId : RelN4SessionId
  /-- Active tunnel resources (N3/N9/N19) held for the N4 session. -/
  tunnelIds : List Nat := []
  /-- Pending packets buffered or queued for the PDU Session. -/
  pendingPackets : Nat := 0
  /-- Whether N4 session context is active at this UPF. -/
  contextActive : Bool := true
  /-- Whether this UPF performs usage reporting (released first to avoid overcharging). -/
  usageReporting : Bool := false
  /-- Whether this UPF terminates N19 for a 5G VN group. -/
  n19Group : Option RelVnGroupId := none
  /-- Whether this UPF supports CN-TL for TSN transport network streams. -/
  supportsCnTl : Bool := false
  /-- Active TN stream configurations installed on CN-TL. -/
  cnTlStreams : List RelTnStreamId := []
  /-- Whether the UPF is buffering uplink data (for SSC mode 3 / anchor change). -/
  bufferingUl : Bool := false
  /-- Small Data Rate Control status reported on release, if applicable. -/
  smallDataRateStatus : Option Nat := none
  /-- APN Rate Control status reported on release, if applicable. -/
  apnRateStatus : Option Nat := none
  deriving DecidableEq, Repr

/-- A UPF session holds no user-plane resources or contexts. -/
def RelUpfSession.isCleared (u : RelUpfSession) : Bool :=
  u.tunnelIds.isEmpty && u.pendingPackets == 0 && !u.contextActive && u.cnTlStreams.isEmpty

/-- Status of TSN transport network (TN) stream deletion at UNI, CN-TL, and AN-TL. -/
structure RelTsnState where
  tsnSupported : Bool := false
  uniStreams : List RelTnStreamId := []
  cnTlSupported : Bool := false
  cnTlStreams : List RelTnStreamId := []
  cnTlConfirmed : Bool := false
  anTlSupported : Bool := false
  anTlStreams : List RelTnStreamId := []
  anTlConfirmed : Bool := false
  deriving DecidableEq, Repr

/-- Alternative S-NSSAI information for network slice replacement. -/
structure RelAltSnssai where
  hplmn : Option RelSnssai := none
  vplmn : Option RelSnssai := none
  deriving DecidableEq, Repr

/-- Release cause values modelled for PDU Session Release. -/
inductive RelCause where
  | normal
  | sscMode2Reestablish
  | sliceReplacement (alt : RelAltSnssai)
  | sliceCongestionOrUnavailable
  | sliceInactivity
  | ladnOutOfArea
  | dnAuthRevoked
  | other (code : Nat)
  deriving DecidableEq, Repr

/-- Full state of a single PDU Session across UE, (R)AN, AMF, SMF, UPF(s), PCF, and UDM. -/
structure RelSessionState where
  sessionId : RelPduSessionId
  supi : RelSupi := 0
  dnn : RelDnn := 0
  snssai : RelSnssai := 0
  access : Access := .threeGpp
  pduType : PduType := .ipv4
  sscMode : SscMode := .m1
  cmState : CmState := .connected
  nonRoaming : Bool := true
  /-- Whether the user-plane connection (N2/N3) is currently active. -/
  upActive : Bool := true
  /-- Whether Control Plane CIoT 5GS Optimisation is enabled for the session. -/
  cpCiotEnabled : Bool := false
  /-- Whether dynamic PCC applies to the session. -/
  dynamicPcc : Bool := false
  /-- Whether this session is the last session of `(SUPI, DNN, S-NSSAI)` at the SMF. -/
  lastForDnnSnssai : Bool := true
  /-- Allocated IP addresses / IPv6 prefixes (may have several for multi-homing). -/
  ipPrefixes : List RelIpPrefix := []
  /-- UPF N4 sessions associated with this PDU Session. -/
  upfs : List RelUpfSession := []
  /-- Active (R)AN access resource handles for this PDU Session. -/
  accessResources : List Nat := []
  /-- Whether the AMF retains the `(SMF ID, PDU Session ID, DNN, S-NSSAI)` association. -/
  amfContextPresent : Bool := true
  /-- Whether the SMF retains the SM context for this PDU Session. -/
  smfContextPresent : Bool := true
  /-- Whether the UE retains the session context. -/
  ueContextPresent : Bool := true
  /-- Active SMF-to-AMF event subscriptions solely for this PDU Session. -/
  smfEventSubs : List RelEventSubId := []
  /-- Whether an SM Policy Association is active at the PCF. -/
  pcfPolicyActive : Bool := false
  /-- Whether SMF is subscribed to SDM notifications at the UDM for `(DNN, S-NSSAI)`. -/
  udmSdmSubscribed : Bool := false
  /-- Whether UDM is subscribed to UDR notifications for `(DNN, S-NSSAI)`. -/
  udrSubscribed : Bool := false
  /-- Whether UDM holds the UE-context-in-SMF registration for `(DNN, PDU Session ID)`. -/
  udmUecmRegistered : Bool := false
  /-- Whether UDR holds the UE-context-in-SMF entry. -/
  udrContextPresent : Bool := false
  /-- Whether an SMF-NEF connection is active (unstructured CP CIoT session). -/
  nefConnectionActive : Bool := false
  /-- TSN stream deletion state. -/
  tsn : RelTsnState := {}
  /-- Whether the AMF context carries Paging Restriction Information blocking all paging. -/
  allPagingRestricted : Bool := false
  /-- Stored Small Data Rate Control status at the AMF. -/
  amfSmallDataRateStatus : Option Nat := none
  /-- Stored APN Rate Control status at the AMF. -/
  amfApnRateStatus : Option Nat := none
  /-- Whether the session's S-NSSAI is subject to network slice usage control. -/
  sliceUsageControl : Bool := false
  /-- Other PDU Sessions using the same S-NSSAI over the same Access Type. -/
  otherSessionsOnSnssai : Nat := 0
  /-- Whether the AMF previously provided a slice deregistration inactivity timer. -/
  deregTimerProvided : Bool := false
  /-- Whether the UE started its slice deregistration inactivity timer. -/
  ueSliceTimerRunning : Bool := false
  /-- Whether the AMF started its slice deregistration inactivity timer. -/
  amfSliceTimerRunning : Bool := false
  /-- Whether the AMF removed the S-NSSAI from the Allowed NSSAI. -/
  amfSnssaiRemoved : Bool := false
  deriving DecidableEq, Repr

/-- Predicate stating that a released PDU Session holds no IP, UPF, access, context, or
event-subscription resources. -/
def RelSessionState.holdsNoResources (s : RelSessionState) : Bool :=
  s.ipPrefixes.isEmpty &&
  s.upfs.all RelUpfSession.isCleared &&
  s.accessResources.isEmpty &&
  !s.upActive &&
  !s.amfContextPresent &&
  !s.smfContextPresent &&
  !s.ueContextPresent &&
  s.smfEventSubs.isEmpty &&
  !s.pcfPolicyActive &&
  !s.udmUecmRegistered &&
  !s.nefConnectionActive

/-! ## Clause 4.3.4.1: General PDU Session Release -/

/-- Release all IP addresses / IPv6 prefixes allocated to an IP-based PDU Session,
including multiple prefixes in the case of IPv6 multi-homing. -/
@[req "REQ-23502-4.3.4.1-001"]
def relReleasePrefixes (s : RelSessionState) : RelSessionState :=
  { s with ipPrefixes := [] }

/-- After `relReleasePrefixes`, no IP address or prefix remains allocated. -/
theorem relReleasePrefixes_empty (s : RelSessionState) :
    (relReleasePrefixes s).ipPrefixes = [] := rfl

/-- Decide whether N19 termination resources on a UPF for a 5G VN group may be released:
allowed when zero PDU Sessions remain associated with that 5G VN group. -/
@[req "REQ-23502-4.3.4.1-002"]
def relMayReleaseN19 (remainingGroupSessions : Nat) : Bool :=
  remainingGroupSessions == 0

/-- Clear N19 group termination on a UPF only when no PDU Sessions remain in the group. -/
def relReleaseN19IfLast (u : RelUpfSession) (remainingGroupSessions : Nat) : RelUpfSession :=
  if relMayReleaseN19 remainingGroupSessions then { u with n19Group := none } else u

/-- N19 termination is cleared when all PDU Sessions of the 5G VN group are released. -/
theorem relReleaseN19_when_last (u : RelUpfSession) :
    (relReleaseN19IfLast u 0).n19Group = none := by
  simp [relReleaseN19IfLast, relMayReleaseN19]

/-- N19 termination is retained while at least one PDU Session remains in the group. -/
theorem relReleaseN19_kept_if_active (u : RelUpfSession) (n : Nat) (h : n > 0) :
    (relReleaseN19IfLast u n).n19Group = u.n19Group := by
  have hne : (n == 0) = false := by cases n with | zero => omega | succ _ => rfl
  simp [relReleaseN19IfLast, relMayReleaseN19, hne]

/-! ## Clause 4.3.4.2: UE or network requested PDU Session Release (non-roaming & LBO) -/

/-- Reasons why the SMF may decide to initiate PDU Session Release (step 1e). -/
inductive RelSmfTrigger where
  | dnCancelAuth
  | udmSubscriptionChange
  | chfRequest
  | outOfLadnArea
  | localPolicySsc
  | ranMobilityEstFailure
  | emergencyInactivity
  | sliceUsageControlInactivity
  | sliceReplacementAltSnssai (alt : RelSnssai)
  deriving DecidableEq, Repr

/-- Reasons why the AMF may invoke `Nsmf_PDUSession_UpdateSMContext` with a release
indication (step 1f). -/
inductive RelAmfReleaseReason where
  | sliceInstanceUnavailable
  | nsReauthFailure
  | sliceAuthRevocation
  | cpOnlyNotApplicable
  | mbsrUnauthorized
  | mwabBhInvalid
  | sliceCongestedOrUnavailable
  | noLadnServiceArea
  | ladnServiceAreaRemoved
  deriving DecidableEq, Repr

/-- Triggers of the non-roaming / LBO PDU Session Release procedure (step 1). -/
inductive RelTrigger where
  | ueRequested
  | pcfPolicyTermination
  | amfReleaseSmContext
  | ranResourceReleased (smfDecidesRelease : Bool)
  | smfInitiated (reason : RelSmfTrigger)
  | amfUpdateRelease (reason : RelAmfReleaseReason)
  deriving DecidableEq, Repr

/-- Whether the AMF may use `Nsmf_PDUSession_ReleaseSMContext` (step 1c): in any case where
neither N1 nor N2 SM signalling is needed, a PDU Session status mismatch being one of them. -/
@[req "REQ-23502-4.3.4.2-002"]
def relAmfReleaseSmContextAllowed (needsN1 needsN2 : Bool) : Bool :=
  !needsN1 && !needsN2

/-- The (R)AN may decide to indicate to the SMF that the resources of a PDU Session are released,
for example when all its QoS Flows are released. -/
@[req "REQ-23502-4.3.4.2-003"]
def relRanReleaseIndication (sessionId : RelPduSessionId) (ranDecides : Bool) :
    Option RelPduSessionId :=
  if ranDecides then some sessionId else none

/-- External or local-policy SMF trigger scenarios (step 1e: DN authorization cancel,
UDM subscription change, CHF request, or locally configured policy such as SSC
mode 2 / mode 3 UPF re-allocation). -/
@[req "REQ-23502-4.3.4.2-005" "REQ-23502-4.3.4.2-006" "REQ-23502-4.3.4.2-007"]
def relSmfExternalOrPolicyTrigger : RelSmfTrigger → Bool
  | .dnCancelAuth => true
  | .udmSubscriptionChange => true
  | .chfRequest => true
  | .localPolicySsc => true
  | _ => false

/-- The request of the PCF to release a PDU Session: it invokes an SM Policy Association
Termination toward the SMF. -/
structure RelPcfPolicyTermination where
  sessionId : RelPduSessionId
  deriving DecidableEq, Repr

/-- The PCF may invoke an SM Policy Association Termination procedure to request the release of
the PDU Session. -/
@[req "REQ-23502-4.3.4.2-001"]
def relPcfRequestRelease (sessionId : RelPduSessionId) (wantsRelease : Bool) :
    Option RelPcfPolicyTermination :=
  if wantsRelease then some { sessionId := sessionId } else none

/-- Inactivity-report SMF trigger scenarios (step 1e: emergency PDU Session inactivity
or non-roaming S-NSSAI usage-control inactivity). -/
@[req "REQ-23502-4.3.4.2-008" "REQ-23502-4.3.4.2-009"]
def relSmfInactivityTrigger (nonRoaming emergencyInactivityReport sliceUsageControlReport : Bool) :
    RelSmfTrigger → Bool
  | .emergencyInactivity => emergencyInactivityReport
  | .sliceUsageControlInactivity => nonRoaming && sliceUsageControlReport
  | _ => false

/-- Slice usage-control inactivity only triggers SMF release for non-roaming subscribers. -/
theorem relSmfInactivityTrigger_requires_nonRoaming
    (emergencyInactivityReport sliceUsageControlReport : Bool) :
    relSmfInactivityTrigger false emergencyInactivityReport sliceUsageControlReport
      .sliceUsageControlInactivity = false := by
  simp [relSmfInactivityTrigger]

/-- Whether an SMF trigger scenario (step 1e) authorizes PDU Session Release. -/
@[req "REQ-23502-4.3.4.2-004"]
def relSmfTriggerDecide (nonRoaming emergencyInactivityReport sliceUsageControlReport : Bool) :
    RelSmfTrigger → Bool
  | .dnCancelAuth => relSmfExternalOrPolicyTrigger .dnCancelAuth
  | .udmSubscriptionChange => relSmfExternalOrPolicyTrigger .udmSubscriptionChange
  | .chfRequest => relSmfExternalOrPolicyTrigger .chfRequest
  | .localPolicySsc => relSmfExternalOrPolicyTrigger .localPolicySsc
  | .emergencyInactivity =>
      relSmfInactivityTrigger nonRoaming emergencyInactivityReport sliceUsageControlReport
        .emergencyInactivity
  | .sliceUsageControlInactivity =>
      relSmfInactivityTrigger nonRoaming emergencyInactivityReport sliceUsageControlReport
        .sliceUsageControlInactivity
  | .outOfLadnArea => true
  | .ranMobilityEstFailure => true
  | .sliceReplacementAltSnssai _ => true

/-- Slice- or AAA-triggered AMF `UpdateSMContext` release reasons (step 1f). -/
@[req "REQ-23502-4.3.4.2-011" "REQ-23502-4.3.4.2-012"
  "REQ-23502-4.3.4.2-013"]
def relAmfSliceOrAuthReleaseAllowed (needsN1 : Bool) : RelAmfReleaseReason → Bool
  | .sliceInstanceUnavailable => needsN1
  | .nsReauthFailure => needsN1
  | .sliceAuthRevocation => needsN1
  | .sliceCongestedOrUnavailable => needsN1
  | _ => false

/-- CIoT, MBSR, or MWAB-UE BH AMF `UpdateSMContext` release reasons (step 1f). -/
@[req "REQ-23502-4.3.4.2-014"]
def relAmfOptimizationOrAccessReleaseAllowed (needsN1 : Bool) : RelAmfReleaseReason → Bool
  | .cpOnlyNotApplicable => needsN1
  | .mbsrUnauthorized => needsN1
  | .mwabBhInvalid => needsN1
  | _ => false

/-- The AMF may invoke the release when the MBSR authorization state changes from "authorized" to
"not authorized". -/
@[req "REQ-23502-4.3.4.2-015"]
def relAmfMbsrReleaseAllowed (wasAuthorized isAuthorized : Bool) : Bool :=
  wasAuthorized && !isAuthorized

/-- LADN service-area AMF `UpdateSMContext` release reasons (step 1f). -/
def relAmfLadnReleaseAllowed (needsN1 : Bool) : RelAmfReleaseReason → Bool
  | .noLadnServiceArea => needsN1
  | .ladnServiceAreaRemoved => needsN1
  | _ => false

/-- Whether an AMF `UpdateSMContext` release indication (step 1f) is allowed when N1
signalling is needed before releasing the SM context. -/
def relAmfUpdateReleaseAllowed (needsN1 : Bool) (reason : RelAmfReleaseReason) : Bool :=
  relAmfSliceOrAuthReleaseAllowed needsN1 reason ||
  relAmfOptimizationOrAccessReleaseAllowed needsN1 reason ||
  relAmfLadnReleaseAllowed needsN1 reason

/-- The cases in which the AMF may invoke `UpdateSMContext` with a release indication. The first
four are examples of the case where N1 signalling is needed; the others are cases of their own,
among them the MWAB-UE BH release and the congested or unavailable slice instance. -/
@[req "REQ-23502-4.3.4.2-016" "REQ-23502-4.3.4.2-017"]
def relAmfReleaseIndicationCase (needsN1 : Bool) : RelAmfReleaseReason → Bool
  | .sliceInstanceUnavailable | .nsReauthFailure | .sliceAuthRevocation
  | .cpOnlyNotApplicable => needsN1
  | .mbsrUnauthorized | .mwabBhInvalid | .sliceCongestedOrUnavailable | .noLadnServiceArea
  | .ladnServiceAreaRemoved => true

/-- The AMF may invoke `UpdateSMContext` with a release indication where N1 signalling is needed
before the SM context is released, whatever the reason, or in one of the cases listed on their
own. The slice and authorization procedures that the clause names are examples of the first. -/
@[req "REQ-23502-4.3.4.2-010"]
def relAmfReleaseIndicationAllowed (needsN1 : Bool) (listed : Option RelAmfReleaseReason) :
    Bool :=
  needsN1 || listed.any (relAmfReleaseIndicationCase false)

/-- The AMF may invoke the release when there was no LADN service area for the DNN and S-NSSAI of
the PDU Session and it now configures one, or when the session is subject to LADN per DNN and
S-NSSAI and the service area is removed. -/
@[req "REQ-23502-4.3.4.2-018" "REQ-23502-4.3.4.2-019"]
def relAmfLadnAreaChangeRelease (hadArea configuresArea subjectToLadn areaRemoved : Bool) :
    Bool :=
  (!hadArea && configuresArea) || (subjectToLadn && areaRemoved)

/-- Every AMF `UpdateSMContext` release reason requires N1 signalling to be needed. -/
theorem relAmfUpdateReleaseAllowed_iff (needsN1 : Bool) (reason : RelAmfReleaseReason) :
    relAmfUpdateReleaseAllowed needsN1 reason = needsN1 := by
  cases reason <;> simp [relAmfUpdateReleaseAllowed, relAmfSliceOrAuthReleaseAllowed,
    relAmfOptimizationOrAccessReleaseAllowed, relAmfLadnReleaseAllowed]

/-- Whether a trigger causes the SMF to execute the PDU Session Release procedure. -/
def relTriggerStartsProcedure : RelTrigger → Bool
  | .ueRequested => true
  | .pcfPolicyTermination => true
  | .amfReleaseSmContext => true
  | .ranResourceReleased smfDecides => smfDecides
  | .smfInitiated _ => true
  | .amfUpdateRelease _ => true

/-- Step 1 TSN/CUC action: when interworking with TSN is supported, the SMF/CUC initiates
release of TN streams via UNI. -/
@[req "REQ-23502-4.3.4.2-020"]
def relTsnInitUni (t : RelTsnState) : RelTsnState × List RelTnStreamId :=
  if t.tsnSupported then ({ t with uniStreams := [] }, t.uniStreams) else (t, [])

/-- Step 2a UPF N4 Session Release: the UPF drops all remaining packets and releases all
tunnel resources and N4 session contexts. -/
@[req "REQ-23502-4.3.4.2-021"]
def relUpfReleaseN4 (u : RelUpfSession) : RelUpfSession :=
  { u with
    tunnelIds := []
    pendingPackets := 0
    contextActive := false
    cnTlStreams := []
    bufferingUl := false }

/-- Step 2a preserves that a released UPF is completely cleared. -/
theorem relUpfReleaseN4_cleared (u : RelUpfSession) :
    (relUpfReleaseN4 u).isCleared = true := by
  simp [relUpfReleaseN4, RelUpfSession.isCleared]

/-- Step 2a TSN/CUC CN-TL deletion request: when TSN interworking and CN-TL are supported
and TN streams exist, SMF/CUC requests CN-TL to delete those streams. -/
@[req "REQ-23502-4.3.4.2-022"]
def relTsnCnTlDelete (t : RelTsnState) : RelTsnState × List RelTnStreamId :=
  if t.tsnSupported && t.cnTlSupported && !t.cnTlStreams.isEmpty then
    ({ t with cnTlStreams := [] }, t.cnTlStreams)
  else (t, [])

/-- Step 2b UPF/CN-TL confirmation of TN stream configuration deletion. -/
def relTsnCnTlConfirm (t : RelTsnState) (deleted : List RelTnStreamId) : RelTsnState :=
  if !deleted.isEmpty && t.cnTlStreams.isEmpty then { t with cnTlConfirmed := true } else t

/-- Step 2b TSN/CUC AN-TL deletion request: when TSN interworking and AN-TL are supported
and TN streams exist, SMF/CUC requests AN-TL to delete those streams. -/
@[req "REQ-23502-4.3.4.2-024"]
def relTsnAnTlDelete (t : RelTsnState) : RelTsnState × List RelTnStreamId :=
  if t.tsnSupported && t.anTlSupported && !t.anTlStreams.isEmpty then
    ({ t with anTlStreams := [] }, t.anTlStreams)
  else (t, [])

/-- Step 6 NG-RAN/AN-TL confirmation of TN stream configuration deletion. -/
def relTsnAnTlConfirm (t : RelTsnState) (deleted : List RelTnStreamId) : RelTsnState :=
  if !deleted.isEmpty && t.anTlStreams.isEmpty then { t with anTlConfirmed := true } else t

/-- Confirmation of the deletion of TN stream configurations, sent to the SMF/CUC. -/
structure RelTnConfirmation where
  deletedStreams : List RelTnStreamId
  deriving DecidableEq, Repr

/-- A UPF/CN-TL or an NG-RAN/AN-TL that performed the deletion of TN streams on request of the
SMF/CUC confirms the deletion of the TN stream configurations to it. -/
@[req "REQ-23502-4.3.4.2-023" "REQ-23502-4.3.4.2-037"]
def relTsnDeletionConfirmation (performed : Bool) (requested : List RelTnStreamId) :
    Option RelTnConfirmation :=
  if performed then some ⟨requested⟩ else none

/-- Release all UPFs of a session (releasing usage-reporting UPFs before forwarding UPFs,
per Note 5 of clause 4.3.4.2). -/
def relReleaseAllUpfs (upfs : List RelUpfSession) : List RelUpfSession :=
  let (reporting, others) := upfs.partition (·.usageReporting)
  (reporting ++ others).map relUpfReleaseN4

/-- Every UPF released by `relReleaseAllUpfs` holds no resources or contexts. -/
theorem relReleaseAllUpfs_all_cleared (upfs : List RelUpfSession) :
    (relReleaseAllUpfs upfs).all RelUpfSession.isCleared = true := by
  unfold relReleaseAllUpfs
  simp only [List.all_map]
  rw [List.all_eq_true]
  intro u _
  exact relUpfReleaseN4_cleared u

/-- N1 SM PDU Session Release Command message created by the SMF. -/
structure RelN1Command where
  sessionId : RelPduSessionId
  cause : RelCause
  alternativeSnssai : Option RelAltSnssai := none
  deriving DecidableEq, Repr

/-- Build the N1 SM PDU Session Release Command; Alternative S-NSSAI is included when the
cause indicates re-establishment on an Alternative S-NSSAI (step 3). -/
@[req "REQ-23502-4.3.4.2-025"]
def relBuildCommand (sessionId : RelPduSessionId) (cause : RelCause) : RelN1Command :=
  match cause with
  | .sliceReplacement alt => ⟨sessionId, cause, some alt⟩
  | _ => ⟨sessionId, cause, none⟩

/-- Whether the SMF includes an N2 SM Resource Release request towards the AMF (steps 3,
3b, 3d, 4): included iff the user plane is active and CP CIoT 5GS Optimisation is not
enabled. -/
@[req "REQ-23502-4.3.4.2-026" "REQ-23502-4.3.4.2-027"]
def relIncludeN2Release (upActive cpCiotEnabled : Bool) : Bool :=
  upActive && !cpCiotEnabled

/-- When UP is active and CP CIoT is disabled, N2 Resource Release request is included. -/
theorem relIncludeN2_when_up_active (cpCiot : Bool) (h : cpCiot = false) :
    relIncludeN2Release true cpCiot = true := by
  simp [relIncludeN2Release, h]

/-- When UP is not active, N2 Resource Release request is omitted. -/
theorem relOmitN2_when_up_inactive (cpCiot : Bool) :
    relIncludeN2Release false cpCiot = false := by
  simp [relIncludeN2Release]

/-- When CP CIoT 5GS Optimisation is enabled, N2 Resource Release request is omitted. -/
theorem relOmitN2_when_cp_ciot (upActive : Bool) :
    relIncludeN2Release upActive true = false := by
  simp [relIncludeN2Release]

/-- Message sent by SMF to AMF in step 3a, 3b, 3c, or 3d. -/
structure RelSmfAmfMsg where
  n1Command : Option RelN1Command := none
  n2ResourceRelease : Option RelPduSessionId := none
  skipIndicator : Bool := false
  smallDataRateStatus : Option Nat := none
  apnRateStatus : Option Nat := none
  deriving DecidableEq, Repr

/-- Whether the SMF sets the skip indicator in `Namf_Communication_N1N2MessageTransfer`:
it always does, except when the release serves to change the anchor of an SSC mode 2
session. -/
def relComputeSkipIndicator (cause : RelCause) : Bool :=
  cause != .sscMode2Reestablish

/-- Build the SMF-to-AMF message (`Namf_Communication_N1N2MessageTransfer`) for step 3b
(SMF/PCF initiated) or 3a (UE/(R)AN), including N2 Resource Release request when the UP
connection is active. -/
@[req "REQ-23502-4.3.4.2-028"]
def relSmfToAmf (s : RelSessionState) (cause : RelCause) : RelSmfAmfMsg :=
  { n1Command := some (relBuildCommand s.sessionId cause)
    n2ResourceRelease := if relIncludeN2Release s.upActive s.cpCiotEnabled then some s.sessionId else none
    skipIndicator := relComputeSkipIndicator cause
    smallDataRateStatus := s.upfs.findSome? (·.smallDataRateStatus)
    apnRateStatus := s.upfs.findSome? (·.apnRateStatus) }

/-- Build the `Nsmf_PDUSession_UpdateSMContext` Response for step 3d (AMF-initiated 1f). -/
@[req "REQ-23502-4.3.4.2-032" "REQ-23502-4.3.4.2-033"]
def relSmfRespondAmfUpdate (s : RelSessionState) (cause : RelCause) (includeN1 : Bool) :
    RelSmfAmfMsg :=
  { n1Command := if includeN1 then some (relBuildCommand s.sessionId cause) else none
    n2ResourceRelease := if relIncludeN2Release s.upActive s.cpCiotEnabled then some s.sessionId else none
    smallDataRateStatus := s.upfs.findSome? (·.smallDataRateStatus)
    apnRateStatus := s.upfs.findSome? (·.apnRateStatus) }

/-- Steps 6 and 7 (the (R)AN exchange) run only when the SMF asked to release N2 resources. -/
def relRanStepsRun (msg : RelSmfAmfMsg) : Bool :=
  msg.n2ResourceRelease.isSome

/-- For a Control Plane CIoT 5GS Optimisation enabled PDU Session, the SMF includes no N2 SM
Resource Release request, the AMF only has the NAS message (N1 SM container) to send to the UE,
and steps 6 and 7 are skipped. -/
@[req "REQ-23502-4.3.4.2-034"]
theorem rel_cp_ciot_release_is_nas_only (s : RelSessionState) (cause : RelCause)
    (h : s.cpCiotEnabled = true) :
    (relSmfToAmf s cause).n2ResourceRelease = none ∧
    (relSmfToAmf s cause).n1Command.isSome = true ∧
    relRanStepsRun (relSmfToAmf s cause) = false := by
  simp [relSmfToAmf, relRanStepsRun, relIncludeN2Release, h]

/-- The skip indicator lets the AMF skip sending the N1 SM container to the UE, for example
when the UE is in CM-IDLE state. -/
@[req "REQ-23502-4.3.4.2-029"]
def relAmfSkipsN1 (msg : RelSmfAmfMsg) (ueIdle : Bool) : Bool :=
  msg.skipIndicator && ueIdle

/-- Action taken by the AMF in step 4 on receiving the SMF message. -/
inductive RelAmfStep4Action where
  | skippedNotTransferred
  | initiateServiceRequest
  | transmitNasOnly
  | sendN2AndN1ToRan
  deriving DecidableEq, Repr

/-- AMF dispatch decision in step 4. -/
def relAmfDispatch (s : RelSessionState) (msg : RelSmfAmfMsg) : RelAmfStep4Action :=
  if s.cmState == .idle && (msg.skipIndicator || s.allPagingRestricted) then
    .skippedNotTransferred
  else if s.cmState == .idle then
    .initiateServiceRequest
  else if msg.n2ResourceRelease.isNone || s.cpCiotEnabled then
    .transmitNasOnly
  else
    .sendN2AndN1ToRan

/-- Outcome of NG-RAN delivery in step 5 and acknowledgement in step 6. -/
structure RelRanReleaseOut where
  rrcReleasesNgRanResources : Bool
  nasDelivered : Bool
  secondaryRatReport : Option Nat
  deriving DecidableEq, Repr

/-- NG-RAN delivery of the NAS PDU Session Release Command in an RRC message (step 5)
and optional Secondary RAT usage data report (step 6). -/
def relRanReleaseStep (n2Included secondaryRatConfigured : Bool) (ratUsage : Nat) :
    RelRanReleaseOut :=
  { rrcReleasesNgRanResources := n2Included
    nasDelivered := true
    secondaryRatReport := if n2Included && secondaryRatConfigured then some ratUsage else none }

/-- RRC message of the NG-RAN that carries the NAS message to the UE. -/
structure RelRrcMessage where
  nasMessage : RelN1Command
  releasesSessionResources : Bool
  deriving DecidableEq, Repr

/-- With an NG-RAN, the NAS message is sent to the UE in an RRC message, which may take place with
the UE releasing the NG-RAN resources of the PDU Session. -/
@[req "REQ-23502-4.3.4.2-035"]
def relRanSendNas (nas : RelN1Command) (releasesResources : Bool) : RelRrcMessage :=
  ⟨nas, releasesResources⟩

/-- If the PLMN configured secondary RAT usage reporting, the NG-RAN node may provide the RAN Usage
Data Report. -/
@[req "REQ-23502-4.3.4.2-036"]
def relRanMayReportUsage (configured provides : Bool) (usage : Nat) : Option Nat :=
  if configured && provides then some usage else none

/-- Ordering relation between the N2 release ack (steps 6-7) and the UE release ack
(steps 8-10): either order is permitted by the specification. -/
inductive RelAckOrder where
  | ranAckThenUeAck
  | ueAckThenRanAck
  deriving DecidableEq, Repr

/-- Both acknowledgement orderings (6-7 before 8-10, and 8-10 before 6-7) are valid. -/
def relAckOrderValid : RelAckOrder → Bool
  | .ranAckThenUeAck => true
  | .ueAckThenRanAck => true

/-- Remove AMF/SMF/UE contexts associated with the PDU Session (step 3c). -/
@[req "REQ-23502-4.3.4.2-030" "REQ-23502-4.3.4.2-031"]
def relStep3cCleanup (s : RelSessionState) (sdr ar : Option Nat) : RelSessionState :=
  { s with
    amfContextPresent := false
    smfContextPresent := false
    ueContextPresent := false
    smfEventSubs := []
    amfSmallDataRateStatus := sdr.orElse (fun _ => s.amfSmallDataRateStatus)
    amfApnRateStatus := ar.orElse (fun _ => s.amfApnRateStatus) }

/-- Remove SMF event subscriptions on the AMF during step 11 cleanup. -/
@[req "REQ-23502-4.3.4.2-039"]
def relStep11RemoveEventSubs (s : RelSessionState) : RelSessionState :=
  { s with smfEventSubs := [] }

/-- AMF action on network slice usage control for non-roaming subscribers (step 11). -/
inductive RelSliceUsageAction where
  | none
  | startDeregTimer
  | removeFromAllowedNssai
  deriving DecidableEq, Repr

/-- AMF slice usage control decision upon PDU Session Release (step 11). -/
def relAmfSliceUsageControl (s : RelSessionState) (cause : RelCause) (removeSlice : Bool) :
    RelSliceUsageAction :=
  if s.nonRoaming && s.sliceUsageControl && cause == .sliceInactivity &&
     s.otherSessionsOnSnssai == 0 then
    if removeSlice then .removeFromAllowedNssai else .startDeregTimer
  else .none

/-- For a non-roaming subscriber, when the slice of the released session is under usage control,
the SMF indicated slice inactivity and no other session uses the S-NSSAI over that Access Type,
the AMF may remove the S-NSSAI from the Allowed NSSAI or start its deregistration inactivity
timer for that Access Type. The result is the action it chose and the Access Type. -/
@[req "REQ-23502-4.3.4.2-040"]
def relAmfChooseSliceUsageAction (nonRoaming sliceUsageControl : Bool) (cause : RelCause)
    (otherSessionsSameAccess : Nat) (access : AccessType) (choice : RelSliceUsageAction) :
    Option (RelSliceUsageAction × AccessType) :=
  if nonRoaming && sliceUsageControl && cause == .sliceInactivity &&
     otherSessionsSameAccess == 0 && choice != .none then
    some (choice, access)
  else none

/-- Apply the slice usage control action to the session state. -/
def relApplySliceUsage (s : RelSessionState) (cause : RelCause) (removeSlice : Bool) :
    RelSessionState :=
  match relAmfSliceUsageControl s cause removeSlice with
  | .none => s
  | .startDeregTimer => { s with amfSliceTimerRunning := true }
  | .removeFromAllowedNssai => { s with amfSnssaiRemoved := true }

/-- UDM action on UDR subscription notifications in step 14. -/
@[req "REQ-23502-4.3.4.2-041"]
def relUdmUnsubscribeUdr (s : RelSessionState) (unsubUdr : Bool) : RelSessionState :=
  if s.lastForDnnSnssai then
    { s with
      udmSdmSubscribed := false
      udrSubscribed := if unsubUdr then false else s.udrSubscribed }
  else s

/-- UDM action updating UE-context-in-SMF data in UDR in step 15. -/
@[req "REQ-23502-4.3.4.2-042"]
def relUdmUpdateUdr (s : RelSessionState) (updateUdr : Bool) : RelSessionState :=
  { s with
    udmUecmRegistered := false
    udrContextPresent := if updateUdr then false else s.udrContextPresent }

/-- Execute the full non-roaming / LBO PDU Session Release procedure (clauses 4.3.4.1 and
4.3.4.2) and return the resulting state together with the SMF-to-AMF message. When the AMF
skips the N1 message (step 3b, UE in CM-IDLE), the UE keeps its context until the next Service
Request or Registration (NOTE 7). -/
def relExecuteNonRoaming (s : RelSessionState) (cause : RelCause)
    (removeSlice unsubUdr updateUdr : Bool) : RelSessionState × RelSmfAmfMsg :=
  let (tsn1, _) := relTsnInitUni s.tsn
  let (tsn2, cnDel) := relTsnCnTlDelete tsn1
  let tsn3 := relTsnCnTlConfirm tsn2 cnDel
  let (tsn4, anDel) := relTsnAnTlDelete tsn3
  let tsn5 := relTsnAnTlConfirm tsn4 anDel
  let msg := relSmfToAmf s cause
  let s1 := relReleasePrefixes s
  let s2 : RelSessionState :=
    { s1 with
      upfs := relReleaseAllUpfs s1.upfs
      accessResources := []
      upActive := false
      amfContextPresent := false
      smfContextPresent := false
      ueContextPresent := s.ueContextPresent &&
        relAmfDispatch s msg == .skippedNotTransferred
      pcfPolicyActive := false
      nefConnectionActive := false
      amfSmallDataRateStatus := msg.smallDataRateStatus.orElse (fun _ => s1.amfSmallDataRateStatus)
      amfApnRateStatus := msg.apnRateStatus.orElse (fun _ => s1.amfApnRateStatus)
      tsn := tsn5 }
  let s3 := relStep11RemoveEventSubs s2
  let s4 := relApplySliceUsage s3 cause removeSlice
  let s5 := relUdmUnsubscribeUdr s4 unsubUdr
  let s6 := relUdmUpdateUdr s5 updateUdr
  (s6, msg)

/-- After executing the non-roaming / LBO PDU Session Release procedure with the N1 command
not skipped, the PDU Session
holds no resources whatsoever (no IPs, no UPF tunnels/packets/contexts, no access
resources, no AMF/SMF/UE contexts, no event subscriptions, no PCF/UDM/NEF bindings). -/
theorem rel_after_release_no_resources (s : RelSessionState) (cause : RelCause)
    (removeSlice unsubUdr updateUdr : Bool)
    (hd : relAmfDispatch s (relSmfToAmf s cause) ≠ .skippedNotTransferred) :
    (relExecuteNonRoaming s cause removeSlice unsubUdr updateUdr).1.holdsNoResources =
      true := by
  unfold relExecuteNonRoaming RelSessionState.holdsNoResources
    relUdmUpdateUdr relUdmUnsubscribeUdr relApplySliceUsage relStep11RemoveEventSubs
    relReleasePrefixes
  have hupfs := relReleaseAllUpfs_all_cleared s.upfs
  dsimp only
  cases h : relAmfSliceUsageControl _ cause removeSlice <;>
    by_cases hlast : s.lastForDnnSnssai = true <;>
    simp [hlast, hupfs, hd]

/-- **A UE that was not reached still holds the session.** When the AMF skips the N1 command,
the network releases the session but the UE context is as it was. -/
theorem rel_skipped_ue_keeps_context (s : RelSessionState) (cause : RelCause)
    (removeSlice unsubUdr updateUdr : Bool)
    (hd : relAmfDispatch s (relSmfToAmf s cause) = .skippedNotTransferred) :
    (relExecuteNonRoaming s cause removeSlice unsubUdr updateUdr).1.ueContextPresent =
      s.ueContextPresent := by
  unfold relExecuteNonRoaming relUdmUpdateUdr relUdmUnsubscribeUdr relApplySliceUsage
    relStep11RemoveEventSubs relReleasePrefixes
  dsimp only
  cases relAmfSliceUsageControl _ cause removeSlice <;>
    by_cases hlast : s.lastForDnnSnssai = true <;>
    simp [hlast, hd]

/-! ## Clause 4.3.4.3: UE or network requested PDU Session Release (home-routed roaming) -/

/-- Trigger source for a home-routed roaming PDU Session Release. -/
inductive RelHrTrigger where
  | ueInitiated
  | servingNetworkInitiated
  | hplmnPcfInitiated
  | ranInitiated
  | hplmnSmfInitiated (altHplmn : Option RelSnssai)
  | amfUpdateRelease
  deriving DecidableEq, Repr

/-- State of a home-routed roaming PDU Session spanning V-SMF, H-SMF, V-UPF, H-UPF, and AMF. -/
structure RelHrState where
  sessionId : RelPduSessionId
  vUpf : RelUpfSession
  hUpf : RelUpfSession
  vUpfStopUlForwarding : Bool := false
  hUpfStopDlForwarding : Bool := false
  amfContextPresent : Bool := true
  vSmfContextPresent : Bool := true
  hSmfContextPresent : Bool := true
  pcfPolicyActive : Bool := true
  udmUecmRegistered : Bool := true
  ipPrefixes : List RelIpPrefix := []
  accessResources : List Nat := []
  deriving DecidableEq, Repr

/-- Response returned by V-SMF to H-SMF in step 14 of clause 4.3.4.3. -/
structure RelHrVsmfUpdateResp where
  pco : Option Nat := none
  uli : Option Nat := none
  timeZone : Option Nat := none
  secondaryRatUsage : Option Nat := none
  deriving DecidableEq, Repr

/-- Build the step 5c PDU Session Release Command for home-routed roaming, including
Alternative HPLMN and/or VPLMN S-NSSAI when network slice replacement applies. -/
@[req "REQ-23502-4.3.4.3-001"]
def relHrBuildCommand (sessionId : RelPduSessionId)
    (altHplmn altVplmn : Option RelSnssai) : RelN1Command :=
  if altHplmn.isSome || altVplmn.isSome then
    ⟨sessionId, .sliceReplacement ⟨altHplmn, altVplmn⟩, some ⟨altHplmn, altVplmn⟩⟩
  else
    ⟨sessionId, .normal, none⟩

/-- Build the `Nsmf_PDUSession_Update` response from V-SMF to H-SMF in step 14. -/
@[req "REQ-23502-4.3.4.3-002"]
def relHrBuildUpdateResp (pco uli tz secRat : Option Nat) : RelHrVsmfUpdateResp :=
  ⟨pco, uli, tz, secRat⟩

/-- Step 16 cleanup for UE- or HPLMN-initiated home-routed roaming release: H-SMF removes
all contexts and requests V-SMF and AMF to remove theirs. -/
def relHrStep16Cleanup (s : RelHrState) : RelHrState :=
  { s with
    hSmfContextPresent := false
    vSmfContextPresent := false
    amfContextPresent := false }

/-- For a release initiated by the UE or by the HPLMN, the H-SMF removes all contexts of the PDU
Session (and has the V-SMF and the AMF remove theirs). -/
@[req "REQ-23502-4.3.4.3-003"]
def relHrRemoveContexts (trigger : RelHrTrigger) (s : RelHrState) : RelHrState :=
  match trigger with
  | .ueInitiated | .hplmnPcfInitiated | .hplmnSmfInitiated _ => relHrStep16Cleanup s
  | .servingNetworkInitiated | .ranInitiated | .amfUpdateRelease => s

/-- Execute the full home-routed roaming PDU Session Release procedure. -/
def relExecuteHomeRouted (s : RelHrState) (trigger : RelHrTrigger) : RelHrState :=
  let s1 :=
    match trigger with
    | .ueInitiated | .servingNetworkInitiated | .ranInitiated | .amfUpdateRelease =>
      { s with vUpfStopUlForwarding := true }
    | .hplmnPcfInitiated | .hplmnSmfInitiated _ =>
      { s with hUpfStopDlForwarding := true }
  let s2 : RelHrState :=
    { s1 with
      vUpf := relUpfReleaseN4 s1.vUpf
      hUpf := relUpfReleaseN4 s1.hUpf
      ipPrefixes := []
      accessResources := []
      pcfPolicyActive := false
      udmUecmRegistered := false }
  relHrStep16Cleanup s2

/-- Predicate stating that a home-routed roaming session holds no contexts or resources. -/
def RelHrState.holdsNoResources (s : RelHrState) : Bool :=
  s.vUpf.isCleared && s.hUpf.isCleared &&
  !s.amfContextPresent && !s.vSmfContextPresent && !s.hSmfContextPresent &&
  !s.pcfPolicyActive && !s.udmUecmRegistered &&
  s.ipPrefixes.isEmpty && s.accessResources.isEmpty

/-- After home-routed roaming release, neither V-UPF, H-UPF, AMF, V-SMF, H-SMF, PCF, nor
UDM retain resources or contexts for the session. -/
theorem relHr_after_release_no_resources (s : RelHrState) (t : RelHrTrigger) :
    (relExecuteHomeRouted s t).holdsNoResources = true := by
  unfold relExecuteHomeRouted RelHrState.holdsNoResources relHrStep16Cleanup
  cases t <;> simp [relUpfReleaseN4_cleared]

/-! ## Clause 4.3.5.1: Change of SSC mode 2 PDU Session Anchor (different PDU Sessions) -/

/-- Phases of the SSC mode 2 anchor change procedure (break-before-make). -/
inductive Ssc2Phase where
  | activeOnOldPsa
  | anchorChangeDecided
  | oldSessionReleased
  | newSessionEstablished
  deriving DecidableEq, Repr

/-- Events driving the SSC mode 2 anchor change state machine. -/
inductive Ssc2Event where
  | smfDecidesChange (benefit : Bool) (targetDnai : Option RelDnai)
  | releaseOldSession
  | ueReestablish (newSessionId : RelPduSessionId) (newPsa : RelUpfId)
  deriving DecidableEq, Repr

/-- State of the SSC mode 2 anchor change procedure. -/
structure Ssc2State where
  sscMode : SscMode := .m2
  phase : Ssc2Phase := .activeOnOldPsa
  oldSessionId : RelPduSessionId
  oldPsa : RelUpfId
  newSessionId : Option RelPduSessionId := none
  newPsa : Option RelUpfId := none
  storedTargetDnai : Option RelDnai := none
  oldReleased : Bool := false
  newEstablished : Bool := false
  /-- Chronological trace of key events to verify break-before-make ordering. -/
  trace : List Ssc2Phase := [.activeOnOldPsa]
  deriving DecidableEq, Repr

/-- SMF decision whether the serving UPF needs to be changed for SSC mode 2. -/
def ssc2ShouldChange (s : Ssc2State) (benefit : Bool) : Bool :=
  s.sscMode == .m2 && s.phase == .activeOnOldPsa && benefit

/-- The SMF determines that the serving UPF needs to be changed when one of the events that
occurred is one for which such a change may be of benefit. -/
@[req "REQ-23502-4.3.5.1-001"]
def ssc2SmfDeterminesChange (events : List Nat) (mayBenefit : Nat → Bool) : Bool :=
  events.any mayBenefit

/-- Transition step of the SSC mode 2 anchor change procedure: the old PDU Session is
released before the UE establishes a new PDU Session to the same DN. -/
def ssc2Step (s : Ssc2State) (ev : Ssc2Event) : Ssc2State :=
  match s.phase, ev with
  | .activeOnOldPsa, .smfDecidesChange true targetDnai =>
    { s with
      phase := .anchorChangeDecided
      storedTargetDnai := targetDnai
      trace := s.trace ++ [.anchorChangeDecided] }
  | .anchorChangeDecided, .releaseOldSession =>
    { s with
      phase := .oldSessionReleased
      oldReleased := true
      trace := s.trace ++ [.oldSessionReleased] }
  | .oldSessionReleased, .ueReestablish newId newPsa =>
    { s with
      phase := .newSessionEstablished
      newSessionId := some newId
      newPsa := some newPsa
      storedTargetDnai := none
      newEstablished := true
      trace := s.trace ++ [.newSessionEstablished] }
  | _, _ => s

/-- Invariant for SSC mode 2: a new PDU Session is never established unless the old PDU
Session has already been released, and reaching `oldSessionReleased` implies
`oldReleased = true`. -/
def Ssc2State.wf (s : Ssc2State) : Bool :=
  (!s.newEstablished || s.oldReleased) && (s.phase != .oldSessionReleased || s.oldReleased)

/-- Every SSC mode 2 transition preserves `Ssc2State.wf` (release before re-establish). -/
theorem ssc2Step_preserves_wf (s : Ssc2State) (ev : Ssc2Event) (h : s.wf = true) :
    (ssc2Step s ev).wf = true := by
  unfold ssc2Step
  split <;> simp_all [Ssc2State.wf]

/-- Direct statement: for any well-formed SSC mode 2 state, after a re-establishment step
if the new session is established then the old session has already been released. -/
theorem ssc2_release_before_reestablish (s : Ssc2State) (newId : RelPduSessionId)
    (newPsa : RelUpfId) (h : s.wf = true) :
    (ssc2Step s (.ueReestablish newId newPsa)).newEstablished = true →
    (ssc2Step s (.ueReestablish newId newPsa)).oldReleased = true := by
  intro hnew
  have hw := ssc2Step_preserves_wf s (.ueReestablish newId newPsa) h
  simp [Ssc2State.wf, hnew] at hw
  exact hw.1

/-- SSC mode 2 cannot jump directly from `anchorChangeDecided` to `newSessionEstablished`. -/
theorem ssc2_no_skip_release (s : Ssc2State) (newId : RelPduSessionId) (newPsa : RelUpfId)
    (h : s.phase = .anchorChangeDecided) :
    ssc2Step s (.ueReestablish newId newPsa) = s := by
  simp [ssc2Step, h]

/-! ## Clause 4.3.5.2: Change of SSC mode 3 PDU Session Anchor (multiple PDU Sessions) -/

/-- Outcome of an AF notification response in runtime 5GC-AF coordination. -/
inductive SscAfResponse where
  | positive
  | negative
  | notRequired
  deriving DecidableEq, Repr

/-- Whether the SMF may stop the anchor-change procedure upon a negative AF response. -/
def sscAfStops (r : SscAfResponse) : Bool := r == .negative

/-- Phases of the SSC mode 3 anchor change with multiple PDU Sessions (make-before-break). -/
inductive Ssc3MultiPhase where
  | activeOnOldPsa
  | modCommandSent
  | newSessionEstablished
  | oldSessionReleased
  | stoppedByAf
  deriving DecidableEq, Repr

/-- State of the SSC mode 3 anchor change with multiple PDU Sessions. -/
structure Ssc3MultiState where
  sscMode : SscMode := .m3
  pduType : PduType := .ipv4
  phase : Ssc3MultiPhase := .activeOnOldPsa
  oldSessionId : RelPduSessionId
  oldPsa : RelUpfId
  oldSmf : RelSmfId
  smfReallocRequested : Bool := false
  newSessionId : Option RelPduSessionId := none
  newPsa : Option RelUpfId := none
  newSmf : Option RelSmfId := none
  psa2Buffering : Bool := false
  oldReleased : Bool := false
  newEstablished : Bool := false
  ueNewTrafficUsesNew : Bool := false
  ueMovedExistingFlows : Bool := false
  deriving DecidableEq, Repr

/-- Step 1: whether the SMF may request SMF reallocation (prohibited if PCC indicates no
DNAI change is possible for the application). -/
def ssc3MultiMayReallocSmf (noDnaiChangeAllowed wantRealloc : Bool) : Bool :=
  !noDnaiChangeAllowed && wantRealloc

/-- Step 2: check early AF notification response; negative allows stopping the procedure. -/
def ssc3MultiEarlyAfCheck (s : Ssc3MultiState) (resp : SscAfResponse) : Ssc3MultiState :=
  if sscAfStops resp then { s with phase := .stoppedByAf } else s

/-- On a negative notification response from the AF, the SMF may stop the procedure. -/
@[req "REQ-23502-4.3.5.2-002" "REQ-23502-4.3.5.2-005"]
def ssc3MultiSmfMayStop (s : Ssc3MultiState) (resp : SscAfResponse) (stops : Bool) :
    Ssc3MultiState :=
  if sscAfStops resp && stops then { s with phase := .stoppedByAf } else s

/-- Step 4: UE decision whether to initiate PDU Session Establishment on receiving the
PDU Session Modification Command. -/
@[req "REQ-23502-4.3.5.2-003"]
def ssc3MultiUeMayEstablish (s : Ssc3MultiState) (ueDecides : Bool) : Bool :=
  s.phase == .modCommandSent && ueDecides

/-- Step 4: SMF instruction to PSA2 to buffer uplink data when AF Coordination Information
includes an uplink buffering indication. -/
def ssc3MultiPsa2Buffer (s : Ssc3MultiState) (ulBufferingRequested : Bool) : Ssc3MultiState :=
  if ulBufferingRequested then { s with psa2Buffering := true } else s

/-- If the AF Coordination Information carries a notification correlation id associated with
"uplink buffering", the SMF may also indicate PSA2 to buffer the uplink data of that id. -/
@[req "REQ-23502-4.3.5.2-004"]
def ssc3MultiSmfMayBuffer (bufferingCorrelationId : Option Nat) (indicates : Bool) : Option Nat :=
  if indicates then bufferingCorrelationId else none

/-- Step 4: check late AF notification response; negative allows stopping the procedure. -/
def ssc3MultiLateAfCheck (s : Ssc3MultiState) (resp : SscAfResponse) : Ssc3MultiState :=
  if sscAfStops resp then { s with phase := .stoppedByAf } else s

/-- Step 4: SMF instruction to PSA2 to stop buffering and start forwarding uplink data. -/
def ssc3MultiPsa2Flush (s : Ssc3MultiState) : Ssc3MultiState :=
  { s with psa2Buffering := false }

/-- The SMF may also indicate PSA2 to stop buffering and start forwarding uplink data; the result
says whether PSA2 still buffers. -/
@[req "REQ-23502-4.3.5.2-006" "REQ-23502-4.3.5.6-005" "REQ-23502-4.3.5.6-007"]
def sscSmfMayStopBuffering (indicates buffering : Bool) : Bool :=
  if indicates then false else buffering

/-- Step 5: after the new PDU Session is established, the UE routes all new traffic over
the new session's IP address/prefix and optionally moves existing flows. -/
@[req "REQ-23502-4.3.5.2-007"]
def ssc3MultiUeSwitchTraffic (s : Ssc3MultiState) (moveExisting : Bool) : Ssc3MultiState :=
  if s.newEstablished then
    { s with ueNewTrafficUsesNew := true, ueMovedExistingFlows := moveExisting }
  else s

/-- Events driving the SSC mode 3 multiple-PDU-Session anchor change state machine. -/
inductive Ssc3MultiEvent where
  | sendModCommand (reallocSmf : Bool)
  | earlyAfResponse (resp : SscAfResponse)
  | establishNewSession (newId : RelPduSessionId) (newPsa : RelUpfId) (newSmf : RelSmfId)
      (ulBuf : Bool)
  | lateAfResponse (resp : SscAfResponse)
  | switchTraffic (moveExisting : Bool)
  | releaseOldSession
  deriving DecidableEq, Repr

/-- Transition step for SSC mode 3 anchor change with multiple PDU Sessions: the old PDU
Session is released only after the new PDU Session has been established. -/
def ssc3MultiStep (s : Ssc3MultiState) (ev : Ssc3MultiEvent) : Ssc3MultiState :=
  match s.phase, ev with
  | .activeOnOldPsa, .sendModCommand reallocSmf =>
    { s with phase := .modCommandSent, smfReallocRequested := reallocSmf }
  | .modCommandSent, .earlyAfResponse resp => ssc3MultiEarlyAfCheck s resp
  | .modCommandSent, .establishNewSession newId newPsa newSmf ulBuf =>
    { s with
      phase := .newSessionEstablished
      newSessionId := some newId
      newPsa := some newPsa
      newSmf := some newSmf
      psa2Buffering := ulBuf
      newEstablished := true }
  | .newSessionEstablished, .lateAfResponse resp =>
    let s1 := ssc3MultiLateAfCheck s resp
    if s1.phase == .stoppedByAf then s1 else ssc3MultiPsa2Flush s1
  | .newSessionEstablished, .switchTraffic moveExisting =>
    ssc3MultiUeSwitchTraffic s moveExisting
  | .newSessionEstablished, .releaseOldSession =>
    { s with phase := .oldSessionReleased, oldReleased := true }
  | _, _ => s

/-- Invariant for SSC mode 3 (multiple sessions): the old PDU Session is never released
before the new PDU Session has been established, and reaching `newSessionEstablished`
implies `newEstablished = true`. -/
def Ssc3MultiState.wf (s : Ssc3MultiState) : Bool :=
  (!s.oldReleased || s.newEstablished) && (s.phase != .newSessionEstablished || s.newEstablished)

/-- Every SSC mode 3 multiple-session transition preserves `Ssc3MultiState.wf`. -/
theorem ssc3MultiStep_preserves_wf (s : Ssc3MultiState) (ev : Ssc3MultiEvent)
    (h : s.wf = true) : (ssc3MultiStep s ev).wf = true := by
  unfold ssc3MultiStep
  split <;> try exact h
  · simp_all [Ssc3MultiState.wf]
  · unfold ssc3MultiEarlyAfCheck; split <;> simp_all [Ssc3MultiState.wf]
  · simp_all [Ssc3MultiState.wf]
  · unfold ssc3MultiLateAfCheck
    split
    · simp_all [Ssc3MultiState.wf]
    · rename_i hne
      have : (if s.phase == Ssc3MultiPhase.stoppedByAf then s else ssc3MultiPsa2Flush s).wf = true := by
        split <;> simp_all [Ssc3MultiState.wf, ssc3MultiPsa2Flush]
      simpa [hne] using this
  · unfold ssc3MultiUeSwitchTraffic; split <;> simp_all [Ssc3MultiState.wf]
  · simp_all [Ssc3MultiState.wf]
  all_goals exact h

/-- Direct statement: for any well-formed SSC mode 3 state, after a release step if the
old session is released then the new session is already established. -/
theorem ssc3Multi_new_before_release (s : Ssc3MultiState) (h : s.wf = true) :
    (ssc3MultiStep s .releaseOldSession).oldReleased = true →
    (ssc3MultiStep s .releaseOldSession).newEstablished = true := by
  intro hold
  have hw := ssc3MultiStep_preserves_wf s .releaseOldSession h
  simp [Ssc3MultiState.wf, hold] at hw
  exact hw.1

/-- Direct statement: SSC mode 3 cannot release the old session while still in
`modCommandSent`. -/
theorem ssc3Multi_no_premature_release (s : Ssc3MultiState) (h : s.phase = .modCommandSent) :
    ssc3MultiStep s .releaseOldSession = s := by
  simp [ssc3MultiStep, h]

/-! ## Clause 4.3.5.3: Change of SSC mode 3 PDU Session Anchor (IPv6 Multi-homing) -/

/-- Candidate Branching Point (BP) UPF with an abstract location metric to PSA1 and PSA2. -/
structure SscBpCandidate where
  upfId : RelUpfId
  distToUpf1 : Nat
  distToUpf2 : Nat
  deriving DecidableEq, Repr

/-- Select the Branching Point UPF minimizing the combined distance to UPF1 and UPF2. -/
def ssc3MhSelectBp (candidates : List SscBpCandidate) : Option SscBpCandidate :=
  candidates.foldl
    (fun best c =>
      match best with
      | none => some c
      | some b =>
        if c.distToUpf1 + c.distToUpf2 < b.distToUpf1 + b.distToUpf2 then some c else some b)
    none

/-- The selection of the Branching Point UPF may consider the locations of UPF1 and UPF2; `other`
is a selection that does not. -/
@[req "REQ-23502-4.3.5.3-002"]
def ssc3MhSelectBpMayConsider (considers : Bool)
    (other : List SscBpCandidate → Option SscBpCandidate) (candidates : List SscBpCandidate) :
    Option SscBpCandidate :=
  if considers then ssc3MhSelectBp candidates else other candidates

/-- Phases of IPv6 multi-homed SSC mode 3 anchor change. -/
inductive Ssc3MhPhase where
  | activeOnOldPsa
  | newPsaAndBpReady
  | oldPrefixDeprecated
  | oldPsaReleased
  | bpReleased
  | stoppedByAf
  deriving DecidableEq, Repr

/-- State of IPv6 multi-homed SSC mode 3 anchor change. -/
structure Ssc3MhState where
  supi : RelSupi := 0
  dnn : RelDnn := 0
  snssai : RelSnssai := 0
  pduType : PduType := .ipv6
  phase : Ssc3MhPhase := .activeOnOldPsa
  oldPsa : RelUpfId
  oldPrefix : RelIpPrefix
  oldPreferredLifetime : Nat := 3600
  oldValidLifetime : Nat := 3600
  newPsa : Option RelUpfId := none
  newPrefix : Option RelIpPrefix := none
  bpUpf : Option RelUpfId := none
  psa2Buffering : Bool := false
  newAnchorEstablished : Bool := false
  oldPsaReleased : Bool := false
  ueNewTrafficUsesIp2 : Bool := false
  ueMovedExistingFlows : Bool := false
  bsfEntries : List RelBsfEntry := []
  pcfId : Nat := 1
  deriving DecidableEq, Repr

/-- Step 2: check early AF notification response; negative allows stopping the procedure. -/
def ssc3MhEarlyAfCheck (s : Ssc3MhState) (resp : SscAfResponse) : Ssc3MhState :=
  if sscAfStops resp then { s with phase := .stoppedByAf } else s

/-- On a negative response of the AF to the early notification, the SMF may stop the
procedure. -/
@[req "REQ-23502-4.3.5.3-001" "REQ-23502-4.3.5.4-001" "REQ-23502-4.3.5.6-002"]
def sscSmfMayStopOnEarlyAf (resp : SscAfResponse) (stops : Bool) : Bool :=
  sscAfStops resp && stops

/-- On a negative response of the AF to the late notification, the SMF may stop the procedure. -/
@[req "REQ-23502-4.3.5.3-004" "REQ-23502-4.3.5.4-004" "REQ-23502-4.3.5.6-004"
  "REQ-23502-4.3.5.6-006"]
def sscSmfMayStopOnLateAf (resp : SscAfResponse) (stops : Bool) : Bool :=
  sscAfStops resp && stops

/-- Steps 5-6: SMF may instruct local PSA2 to buffer uplink data. -/
@[req "REQ-23502-4.3.5.3-003"]
def ssc3MhPsa2Buffer (s : Ssc3MhState) (buffer : Bool) : Ssc3MhState :=
  if buffer then { s with psa2Buffering := true } else s

/-- Steps 10-11: check late AF notification response; negative allows stopping. -/
def ssc3MhLateAfCheck (s : Ssc3MhState) (resp : SscAfResponse) : Ssc3MhState :=
  if sscAfStops resp then { s with phase := .stoppedByAf } else s

/-- Steps 10-11: SMF chooses the valid lifetime for the old prefix from local config, and
the UE shall update its valid lifetime to the signalled value regardless of remaining
lifetime (setting preferred lifetime to 0). -/
@[req "REQ-23502-4.3.5.3-005"]
def ssc3MhUpdateValidLifetime (s : Ssc3MhState) (signalledValidLifetime : Nat) : Ssc3MhState :=
  { s with
    oldPreferredLifetime := 0
    oldValidLifetime := signalledValidLifetime
    phase := .oldPrefixDeprecated }

/-- The valid lifetime that the SMF signals for the old prefix. The SMF may decide it from its
local configuration (`usesConfiguration`); otherwise, or with nothing configured, it takes the
value it decided by other means. -/
@[req "REQ-23502-4.3.5.3-006"]
def ssc3MhSignalledValidLifetime (usesConfiguration : Bool) (locallyConfigured : Option Nat)
    (otherwise : Nat) : Nat :=
  if usesConfiguration then locallyConfigured.getD otherwise else otherwise

/-- Regardless of the previous remaining valid lifetime, the UE updates the old prefix
valid lifetime to exactly the signalled value and sets preferred lifetime to 0. -/
theorem ssc3Mh_valid_lifetime_exact (s : Ssc3MhState) (v : Nat) :
    (ssc3MhUpdateValidLifetime s v).oldValidLifetime = v ∧
    (ssc3MhUpdateValidLifetime s v).oldPreferredLifetime = 0 := by
  simp [ssc3MhUpdateValidLifetime]

/-- Steps 10-11: UE starts using IP@2 for all new traffic and may move existing flows. -/
@[req "REQ-23502-4.3.5.3-007"]
def ssc3MhUeSwitchTraffic (s : Ssc3MhState) (moveExisting : Bool) : Ssc3MhState :=
  if s.newAnchorEstablished then
    { s with ueNewTrafficUsesIp2 := true, ueMovedExistingFlows := moveExisting }
  else s

/-- Step 13: PCF invokes `Nbsf_Management_Update` to remove the tuple `(IPv6prefix, PCF id)`
for the PDU Session identified by `(SUPI, DNN, S-NSSAI)` from BSF. -/
@[req "REQ-23502-4.3.5.3-008"]
def ssc3MhPcfRemoveBsf (entries : List RelBsfEntry) (supi : RelSupi) (dnn : RelDnn)
    (snssai : RelSnssai) (prefix_ : RelIpPrefix) (pcfId : Nat) : List RelBsfEntry :=
  entries.filter (fun e =>
    !(e.supi == supi && e.dnn == dnn && e.snssai == snssai &&
      e.ipv6Prefix == prefix_ && e.pcfId == pcfId))

/-- After `ssc3MhPcfRemoveBsf`, the target tuple is no longer present in the BSF table. -/
theorem ssc3Mh_bsf_removed (entries : List RelBsfEntry) (supi : RelSupi) (dnn : RelDnn)
    (snssai : RelSnssai) (prefix_ : RelIpPrefix) (pcfId : Nat) :
    ⟨supi, dnn, snssai, prefix_, pcfId⟩ ∉
      ssc3MhPcfRemoveBsf entries supi dnn snssai prefix_ pcfId := by
  unfold ssc3MhPcfRemoveBsf
  intro h
  have := (List.mem_filter.mp h).2
  simp at this

/-- Steps 14-18: SMF may optionally release the Branching Point and instruct PSA2 to stop
buffering and start forwarding uplink data. -/
@[req "REQ-23502-4.3.5.3-009" "REQ-23502-4.3.5.3-010"]
def ssc3MhFinish (s : Ssc3MhState) (releaseBp flushPsa2 : Bool) : Ssc3MhState :=
  if s.phase == .oldPsaReleased then
    { s with
      bpUpf := if releaseBp then none else s.bpUpf
      phase := if releaseBp then .bpReleased else s.phase
      psa2Buffering := if flushPsa2 then false else s.psa2Buffering }
  else s

/-- Full make-before-break invariant for IPv6 multi-homed SSC mode 3: the old PSA is never
released unless the new PSA has already been established. -/
def Ssc3MhState.wf (s : Ssc3MhState) : Bool :=
  !s.oldPsaReleased || s.newAnchorEstablished

/-- Establish PSA2 and BP UPF before releasing PSA1. -/
def ssc3MhEstablishNewAnchor (s : Ssc3MhState) (newPsa : RelUpfId) (newPrefix : RelIpPrefix)
    (bp : RelUpfId) (ulBuf : Bool) : Ssc3MhState :=
  if s.phase == .activeOnOldPsa && s.pduType.hasIpv6 then
    { s with
      newPsa := some newPsa
      newPrefix := some newPrefix
      bpUpf := some bp
      psa2Buffering := ulBuf
      newAnchorEstablished := true
      phase := .newPsaAndBpReady
      bsfEntries := ⟨s.supi, s.dnn, s.snssai, newPrefix, s.pcfId⟩ :: s.bsfEntries }
  else s

/-- Release old PSA1 and remove its BSF entry only after the old prefix has been deprecated
and the new anchor is active. -/
def ssc3MhReleaseOldPsa (s : Ssc3MhState) : Ssc3MhState :=
  if s.phase == .oldPrefixDeprecated && s.newAnchorEstablished then
    { s with
      oldPsaReleased := true
      phase := .oldPsaReleased
      bsfEntries := ssc3MhPcfRemoveBsf s.bsfEntries s.supi s.dnn s.snssai s.oldPrefix s.pcfId }
  else s

/-- `ssc3MhReleaseOldPsa` always maintains the make-before-break invariant. -/
theorem ssc3Mh_release_preserves_wf (s : Ssc3MhState) (h : s.wf = true) :
    (ssc3MhReleaseOldPsa s).wf = true := by
  unfold ssc3MhReleaseOldPsa
  split
  · rename_i hc
    have hnew : s.newAnchorEstablished = true := by
      simp only [Bool.and_eq_true] at hc; exact hc.2
    simp [Ssc3MhState.wf, hnew]
  · exact h

/-! ## Clause 4.3.5.4: Addition of additional PSA and Branching Point or UL CL -/

/-- Whether an inserted branching UPF operates in IPv6 multi-homing (BP) or UL CL mode. -/
inductive SscBranchMode where
  | ipv6MultiHoming
  | ulCl
  deriving DecidableEq, Repr

/-- A traffic filter entry installed in a Branching Point or UL CL. -/
structure SscTrafficFilter where
  filterId : Nat
  targetPsa : RelUpfId
  ipv6Prefix : Option RelIpPrefix := none
  deriving DecidableEq, Repr

/-- State of adding an additional PSA and a BP or UL CL (clause 4.3.5.4). -/
structure SscAddPsaState where
  mode : SscBranchMode
  psa1 : RelUpfId
  psa2 : RelUpfId
  bpOrUlCl : Option RelUpfId := none
  psa1Prefix : Option RelIpPrefix := none
  psa2Prefix : Option RelIpPrefix := none
  filters : List SscTrafficFilter := []
  ueReconfiguredForPsa1 : Bool := false
  stopped : Bool := false
  deriving DecidableEq, Repr

/-- Step 2: check early AF notification response before configuring PSA2. -/
def sscAddPsaEarlyAf (s : SscAddPsaState) (resp : SscAfResponse) : SscAddPsaState :=
  if sscAfStops resp then { s with stopped := true } else s

/-- Step 3: install traffic filters towards PSA1 and PSA2: for IPv6 multi-homing on the
respective IPv6 prefixes, for an UL CL on the destination traffic of each anchor. -/
@[req "REQ-23502-4.3.5.4-002" "REQ-23502-4.3.5.4-003"]
def sscAddPsaInstallFilters (s : SscAddPsaState) (bpId : RelUpfId)
    (ulClTrafficPsa1 ulClTrafficPsa2 : RelIpPrefix) : SscAddPsaState :=
  match s.mode with
  | .ipv6MultiHoming =>
    { s with
      bpOrUlCl := some bpId
      filters := [⟨1, s.psa1, s.psa1Prefix⟩, ⟨2, s.psa2, s.psa2Prefix⟩] }
  | .ulCl =>
    { s with
      bpOrUlCl := some bpId
      filters := [⟨1, s.psa1, some ulClTrafficPsa1⟩, ⟨2, s.psa2, some ulClTrafficPsa2⟩] }

/-- Step 3: late AF notification response before configuring the UL CL. -/
def sscAddPsaLateAfUlCl (s : SscAddPsaState) (resp : SscAfResponse) : SscAddPsaState :=
  if s.mode == .ulCl && sscAfStops resp then { s with stopped := true } else s

/-- Step 7: late AF notification response before sending the new IP prefix to the UE. -/
def sscAddPsaLateAfPrefix (s : SscAddPsaState) (resp : SscAfResponse) : SscAddPsaState :=
  if s.mode == .ipv6MultiHoming && sscAfStops resp then { s with stopped := true } else s

/-- On a negative notification response from the AF the SMF may stop the procedure. -/
@[req "REQ-23502-4.3.5.4-005"]
def sscAddPsaMayStop (s : SscAddPsaState) (resp : SscAfResponse) (stops : Bool) :
    SscAddPsaState :=
  if sscAfStops resp && stops then { s with stopped := true } else s

/-- Step 8: in IPv6 multi-homing, SMF may reconfigure the UE for the original prefix at
PSA1 via Router Advertisement. -/
@[req "REQ-23502-4.3.5.4-006"]
def sscAddPsaReconfigUe (s : SscAddPsaState) (reconfig : Bool) : SscAddPsaState :=
  if s.mode == .ipv6MultiHoming && reconfig then { s with ueReconfiguredForPsa1 := true } else s

/-- After installing filters in clause 4.3.5.4, both PSA1 and PSA2 have forwarding rules. -/
theorem sscAddPsa_filters_cover_both (s : SscAddPsaState) (bpId : RelUpfId)
    (t1 t2 : RelIpPrefix) :
    let fs := (sscAddPsaInstallFilters s bpId t1 t2).filters
    fs.any (fun f => f.targetPsa == s.psa1) = true ∧
    fs.any (fun f => f.targetPsa == s.psa2) = true := by
  cases hm : s.mode <;> simp [sscAddPsaInstallFilters, hm]

/-! ## Clause 4.3.5.5: Removal of additional PSA and Branching Point or UL CL -/

/-- State of removing an additional PSA (PSA1) and optionally removing the BP or UL CL
(clause 4.3.5.5). -/
structure SscRemovePsaState where
  mode : SscBranchMode
  psa1 : RelUpfSession
  psa2 : RelUpfSession
  bpOrUlCl : Option RelUpfSession
  psa1Prefix : Option RelIpPrefix := none
  ranUpdatedToPsa2 : Bool := false
  pcfNotifiedRelease : Bool := false
  deriving DecidableEq, Repr

/-- Execute removal of PSA1 and, when requested, removal of the Branching Point or UL CL. -/
def sscRemovePsaExecute (s : SscRemovePsaState) (releaseBp : Bool) : SscRemovePsaState :=
  let ranUpd := if releaseBp then true else s.ranUpdatedToPsa2
  let bp' := if releaseBp then s.bpOrUlCl.map relUpfReleaseN4 else s.bpOrUlCl
  { s with
    psa1 := relUpfReleaseN4 s.psa1
    psa1Prefix := if s.mode == .ipv6MultiHoming then none else s.psa1Prefix
    ranUpdatedToPsa2 := ranUpd
    bpOrUlCl := bp'
    pcfNotifiedRelease := if s.mode == .ipv6MultiHoming then true else s.pcfNotifiedRelease }

/-- After removal, PSA1 is cleared and, if requested, the BP/UL CL is also cleared. -/
theorem sscRemovePsa_cleared (s : SscRemovePsaState) :
    (sscRemovePsaExecute s true).psa1.isCleared = true ∧
    (sscRemovePsaExecute s true).ranUpdatedToPsa2 = true ∧
    ((sscRemovePsaExecute s true).bpOrUlCl.all RelUpfSession.isCleared) = true := by
  unfold sscRemovePsaExecute
  refine ⟨relUpfReleaseN4_cleared s.psa1, rfl, ?_⟩
  cases s.bpOrUlCl with
  | none => rfl
  | some bp => simp [relUpfReleaseN4_cleared]

/-! ## Clause 4.3.5.6: Change of additional PSA (IPv6 multi-homing or UL CL) -/

/-- State of changing one additional PSA (PSA1 to PSA2) under the same BP or UL CL, while
retaining the original anchor PSA0. -/
structure SscChangeAddPsaState where
  mode : SscBranchMode
  psa0 : RelUpfId
  psa1 : RelUpfSession
  psa2 : RelUpfSession
  bpOrUlCl : RelUpfId
  filters : List SscTrafficFilter := []
  ueReconfiguredPsa0 : Bool := false
  stopped : Bool := false
  deriving DecidableEq, Repr

/-- Step 1: whether SMF initiates changing an additional PSA due to benefit or AF request. -/
@[req "REQ-23502-4.3.5.6-001"]
def sscChangeAddPsaDecide (benefit afRequest : Bool) : Bool := benefit || afRequest

/-- Step 2: check early AF notification response before configuring PSA2. -/
def sscChangeAddPsaEarlyAf (s : SscChangeAddPsaState) (resp : SscAfResponse) :
    SscChangeAddPsaState :=
  if sscAfStops resp then { s with stopped := true } else s

/-- Step 2: SMF may indicate local PSA2 to buffer uplink data. -/
@[req "REQ-23502-4.3.5.6-003"]
def sscChangeAddPsaPsa2Buffer (s : SscChangeAddPsaState) (buf : Bool) : SscChangeAddPsaState :=
  { s with psa2 := { s.psa2 with bufferingUl := buf } }

/-- Step 3a: check late AF notification response in the UL CL case. -/
def sscChangeAddPsaLateAfUlCl (s : SscChangeAddPsaState) (resp : SscAfResponse) :
    SscChangeAddPsaState :=
  if s.mode == .ulCl && sscAfStops resp then { s with stopped := true } else s

/-- Step 3c: stop buffering and start forwarding uplink data at PSA2 (UL CL). -/
def sscChangeAddPsaFlushUlCl (s : SscChangeAddPsaState) : SscChangeAddPsaState :=
  { s with psa2 := { s.psa2 with bufferingUl := false } }

/-- Step 4: check late AF notification response in the IPv6 multi-homing case. -/
def sscChangeAddPsaLateAfMh (s : SscChangeAddPsaState) (resp : SscAfResponse) :
    SscChangeAddPsaState :=
  if s.mode == .ipv6MultiHoming && sscAfStops resp then { s with stopped := true } else s

/-- Step 4: stop buffering and start forwarding uplink data at PSA2 (IPv6 multi-homing). -/
def sscChangeAddPsaFlushMh (s : SscChangeAddPsaState) : SscChangeAddPsaState :=
  { s with psa2 := { s.psa2 with bufferingUl := false } }

/-- Step 5: in IPv6 multi-homing, SMF may reconfigure the UE for the original prefix at
PSA0 via Router Advertisement. -/
@[req "REQ-23502-4.3.5.6-008"]
def sscChangeAddPsaReconfigPsa0 (s : SscChangeAddPsaState) (reconfig : Bool) :
    SscChangeAddPsaState :=
  if s.mode == .ipv6MultiHoming && reconfig then { s with ueReconfiguredPsa0 := true } else s

/-- Step 6: PSA1 is released only if no traffic filter at the BP or UL CL still forwards
traffic to PSA1; when released, PSA1 frees all tunnel resources and N4 contexts. -/
@[req "REQ-23502-4.3.5.6-009"]
def sscChangeAddPsaReleasePsa1 (s : SscChangeAddPsaState) : SscChangeAddPsaState :=
  if s.filters.any (fun f => f.targetPsa == s.psa1.upfId) then s
  else { s with psa1 := relUpfReleaseN4 s.psa1 }

/-- When no filter points to PSA1, step 6 clears all PSA1 tunnel resources and contexts. -/
theorem sscChangeAddPsa_psa1_cleared_when_unused (s : SscChangeAddPsaState)
    (h : s.filters.any (fun f => f.targetPsa == s.psa1.upfId) = false) :
    (sscChangeAddPsaReleasePsa1 s).psa1.isCleared = true := by
  simp [sscChangeAddPsaReleasePsa1, h, relUpfReleaseN4_cleared]

/-! ## Clause 4.3.5.7: Simultaneous change of BP or UL CL and additional PSA -/

/-- State of simultaneous relocation of Branching Point / UL CL and additional PSA
(PSA1 remote, PSA2 local source, PSA3 local target). -/
structure SscSimChangeState where
  mode : SscBranchMode
  psa1 : RelUpfId
  sourceBp : RelUpfId
  sourcePsa2 : RelUpfSession
  targetBp : Option RelUpfSession := none
  targetPsa3 : Option RelUpfSession := none
  psa1Prefix : Option RelIpPrefix := none
  psa3Prefix : Option RelIpPrefix := none
  filters : List SscTrafficFilter := []
  earlyNotifSent : Bool := false
  ueReconfiguredPsa1 : Bool := false
  stopped : Bool := false
  deriving DecidableEq, Repr

/-- Step 2: SMF may send an early notification to the AF after PSA3 is selected. -/
@[req "REQ-23502-4.3.5.7-001"]
def sscSimSendEarlyNotif (s : SscSimChangeState) (selectedPsa3 : Option RelUpfId)
    (send : Bool) : SscSimChangeState :=
  if send && selectedPsa3.isSome then { s with earlyNotifSent := true } else s

/-- Step 2: on a negative early AF notification response the SMF may stop the procedure
(`stops`). -/
@[req "REQ-23502-4.3.5.7-002"]
def sscSimEarlyAf (s : SscSimChangeState) (resp : SscAfResponse) (stops : Bool) :
    SscSimChangeState :=
  if sscAfStops resp && stops then { s with stopped := true } else s

/-- Step 3: install traffic filters at Target UL CL (towards PSA3, PSA1, and Source UL CL)
or Target BP (for IPv6 prefixes of PSA3 and PSA1). -/
@[req "REQ-23502-4.3.5.7-003" "REQ-23502-4.3.5.7-004"]
def sscSimInstallTargetFilters (s : SscSimChangeState) (tBp : RelUpfSession)
    (tPsa3 : RelUpfSession) (ulClTrafficPsa3 ulClTrafficPsa1 ulClTrafficSource : RelIpPrefix) :
    SscSimChangeState :=
  let fs :=
    match s.mode with
    | .ulCl =>
      [⟨1, tPsa3.upfId, some ulClTrafficPsa3⟩, ⟨2, s.psa1, some ulClTrafficPsa1⟩,
        ⟨3, s.sourceBp, some ulClTrafficSource⟩]
    | .ipv6MultiHoming =>
      [⟨1, tPsa3.upfId, s.psa3Prefix⟩, ⟨2, s.psa1, s.psa1Prefix⟩]
  { s with targetBp := some tBp, targetPsa3 := some tPsa3, filters := fs }

/-- Step 5: SMF may instruct Target PSA3 to buffer uplink data. -/
@[req "REQ-23502-4.3.5.7-005"]
def sscSimPsa3Buffer (s : SscSimChangeState) (buf : Bool) : SscSimChangeState :=
  { s with targetPsa3 := s.targetPsa3.map (fun u => { u with bufferingUl := buf }) }

/-- Step 6: in UL CL mode, on a negative late AF notification response the SMF may stop the
procedure and remove the Target BP/UL CL and PSA3 (`stops`). -/
@[req "REQ-23502-4.3.5.7-006"]
def sscSimLateAfUlCl (s : SscSimChangeState) (resp : SscAfResponse) (stops : Bool) :
    SscSimChangeState :=
  if s.mode == .ulCl && sscAfStops resp && stops then
    { s with
      stopped := true
      targetBp := none
      targetPsa3 := none
      filters := [] }
  else s

/-- When the SMF stops on a negative late AF response in UL CL mode, Target UL CL and PSA3 are
removed. -/
theorem sscSim_neg_late_af_removes_target (s : SscSimChangeState) (hm : s.mode = .ulCl) :
    (sscSimLateAfUlCl s .negative true).targetBp = none ∧
    (sscSimLateAfUlCl s .negative true).targetPsa3 = none ∧
    (sscSimLateAfUlCl s .negative true).stopped = true := by
  simp [sscSimLateAfUlCl, hm, sscAfStops]

/-- Step 7: in IPv6 multi-homing mode, on a negative late AF notification response the SMF
may stop the procedure (`stops`). -/
@[req "REQ-23502-4.3.5.7-007"]
def sscSimLateAfMh (s : SscSimChangeState) (resp : SscAfResponse) (stops : Bool) :
    SscSimChangeState :=
  if s.mode == .ipv6MultiHoming && sscAfStops resp && stops then { s with stopped := true } else s

/-- Step 8: in IPv6 multi-homing, SMF may reconfigure the UE for the original prefix at
PSA1 via Router Advertisement. -/
@[req "REQ-23502-4.3.5.7-008"]
def sscSimReconfigPsa1 (s : SscSimChangeState) (reconfig : Bool) : SscSimChangeState :=
  if s.mode == .ipv6MultiHoming && reconfig then { s with ueReconfiguredPsa1 := true } else s

/-- Step 9: upon positive late AF notification, SMF may instruct PSA3 to stop buffering
and start forwarding uplink data. -/
def sscSimPsa3FlushOnPositive (s : SscSimChangeState) (resp : SscAfResponse) :
    SscSimChangeState :=
  if resp == .positive then
    { s with targetPsa3 := s.targetPsa3.map (fun u => { u with bufferingUl := false }) }
  else s

/-- On a positive response to the late notification the SMF may also indicate PSA3 to stop
buffering and to forward the uplink data. -/
@[req "REQ-23502-4.3.5.7-009"]
def sscSimPsa3FlushIndication (s : SscSimChangeState) (resp : SscAfResponse) (indicates : Bool) :
    SscSimChangeState :=
  if indicates then sscSimPsa3FlushOnPositive s resp else s

/-! ## Clause 4.3.5.8: Ethernet PDU Session Anchor Relocation -/

/-- Ethernet context learned at the Source PSA UPF and transferred to the Target PSA UPF. -/
structure SscEthContext where
  macs : List (Nat × List Nat) := []
  deriving DecidableEq, Repr

/-- State of Ethernet PDU Session Anchor relocation (clause 4.3.5.8). -/
structure SscEthRelocState where
  pduType : PduType := .ethernet
  sourceUpf : RelUpfSession
  targetUpf : Option RelUpfSession := none
  ethContext : SscEthContext := {}
  handover : Bool := false
  /-- Indication to RAN not to expect an end marker packet (steps 9-10). -/
  expectEndMarker : Bool := true
  /-- Whether RAN skips reordering downlink packets. -/
  ranSkipReorder : Bool := false
  /-- Whether Source UPF continues delivering downlink Ethernet frames during transition. -/
  sourceDlActive : Bool := true
  /-- Configurable grace period before Source UPF stops delivering downlink frames. -/
  sourceWaitPeriod : Nat := 0
  /-- Whether Target UPF took action to update DN Ethernet forwarding. -/
  dnForwardingUpdated : Bool := false
  deriving DecidableEq, Repr

/-- Step 6: the SMF decides (`smfDecides`) to relocate the Ethernet PSA; the decision may be
triggered by a mobility event or locally. -/
@[req "REQ-23502-4.3.5.8-002"]
def sscEthShouldRelocate (pduType : PduType) (mobilityEvent localTrigger smfDecides : Bool) :
    Bool :=
  pduType == .ethernet && (mobilityEvent || localTrigger) && smfDecides

/-- Steps 9-10: during handover, SMF indicates to RAN that it should not expect an end
marker packet, and RAN may skip reordering downlink packets. -/
@[req "REQ-23502-4.3.5.8-003" "REQ-23502-4.3.5.8-004"]
def sscEthHandoverSignal (s : SscEthRelocState) (skipReorder : Bool) : SscEthRelocState :=
  { s with
    handover := true
    expectEndMarker := false
    ranSkipReorder := skipReorder }

/-- Handover signalling always informs the RAN not to expect an end marker packet. -/
theorem sscEth_no_end_marker_on_handover (s : SscEthRelocState) (skip : Bool) :
    (sscEthHandoverSignal s skip).expectEndMarker = false := rfl

/-- Step 12 / transition: downlink Ethernet frames may continue from the source UPF to the
RAN node until the configurable wait period elapses. -/
@[req "REQ-23502-4.3.5.8-005"]
def sscEthSourceGracePeriod (s : SscEthRelocState) (continueDl : Bool) (waitPeriod : Nat) :
    SscEthRelocState :=
  { s with sourceDlActive := continueDl, sourceWaitPeriod := waitPeriod }

/-- The source UPF keeps delivering downlink Ethernet frames until the configurable waiting
period has elapsed. -/
@[req "REQ-23502-4.3.5.8-007"]
def sscEthSourceStillDelivers (elapsed waitPeriod : Nat) : Bool :=
  decide (elapsed < waitPeriod)

/-- Step 15: based on the transferred Ethernet context, the Target PSA UPF may take action
to update Ethernet forwarding in the DN. -/
@[req "REQ-23502-4.3.5.8-001"]
def sscEthTargetUpdateDn (s : SscEthRelocState) (performUpdate : Bool) : SscEthRelocState :=
  if s.targetUpf.isSome && !s.ethContext.macs.isEmpty && performUpdate then
    { s with dnForwardingUpdated := true }
  else s

/-- Execute Ethernet PSA relocation: establish target, send handover indication, update DN
forwarding, then release source UPF N4 session. -/
def sscEthRelocExecute (s : SscEthRelocState) (tUpf : RelUpfSession) (waitPeriod : Nat) :
    SscEthRelocState :=
  if s.pduType == .ethernet then
    let s1 := { s with targetUpf := some tUpf }
    let s2 := if s1.handover then sscEthHandoverSignal s1 true else s1
    let s3 := sscEthTargetUpdateDn s2 true
    let s4 := sscEthSourceGracePeriod s3 false waitPeriod
    { s4 with sourceUpf := relUpfReleaseN4 s4.sourceUpf }
  else s

/-- After Ethernet PSA relocation completes, the source UPF holds no N4 resources. -/
theorem sscEthReloc_source_cleared (s : SscEthRelocState) (tUpf : RelUpfSession) (w : Nat)
    (hp : s.pduType = .ethernet) :
    (sscEthRelocExecute s tUpf w).sourceUpf.isCleared = true := by
  unfold sscEthRelocExecute
  simp [hp, relUpfReleaseN4_cleared]

end FiveGLean.TS23502
