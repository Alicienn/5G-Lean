/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.TransportCore

/-!
# TS 24.501 clauses 5.4.5.2.2 to 5.4.5.2.6: UE-initiated NAS transport

Part 1 (UE side): `UlRequest` is what the upper layers ask the UE to transport;
`UeBuildEnv.build` sets the UL NAS TRANSPORT IEs for each of the cases a) to k) of
clause 5.4.5.2.2; `UeTxEnv.gate` decides, with the abnormal cases of clause 5.4.5.2.6, whether
the UE sends the message now, later, via the other access, or aborts; `nasMac` is the NAS MAC
calculation of case i).

Part 2 (AMF side): `amfHandle` is the AMF's handling of a received UL NAS TRANSPORT
(clauses 5.4.5.2.3 to 5.4.5.2.5). The result is a list of `AmfOut`, one per payload
container (several for "Multiple payloads"); each has a list of preliminary actions
(`Prelim`) and a disposition: the payload is forwarded to its target (SMF, SMSF, LMF, UDM,
PCF, location services application, UAS-NF), a DL NAS TRANSPORT is sent back with a 5GMM
cause (and back-off timer), or the procedure is aborted. What the specification leaves
to the AMF ("may", operator policy, SMF selection outcome) is in `AmfCfg` and `AmfCtx`.
-/

namespace FiveGLean.TS24501.MM.Transport

open FiveGLean.Core FiveGLean.Core.Bytes FiveGLean.TS24501.IE FiveGLean.TS24501.IE.Mm2
  FiveGLean.TS24501.IE.Common2 FiveGLean.TS24501.Msg FiveGLean.TS24007

/-! ## UE: contents of the UL NAS TRANSPORT (clause 5.4.5.2.2) -/

/-- The ME support indicators of the acknowledgement of steering of roaming information. -/
structure SorSupport where
  cmci : Bool
  snpnSi : Bool
  snpnSiLs : Bool
  deriving Repr, DecidableEq

/-- What the upper layers ask the UE to transport (the cases of clause 5.4.5.2.1). -/
inductive UlRequest where
  | n1Sm (msg : Bytes) (info : PduSessionInfo)
  | sms (payload : Bytes)
  | lpp (payload : Bytes) (routing : Option Bytes)
  | slpp (payload : Bytes) (routing : Option Bytes)
  /-- The SOR-MAC-I UE (16 octets), computed by the security layer. -/
  | sor (macUe : Bytes)
  | uePolicy (payload : Bytes)
  /-- The UPU-MAC-I UE (16 octets), computed by the security layer. -/
  | ueParamsUpdate (macUe : Bytes)
  | lcs (payload : Bytes) (routing : Option Bytes) (pru : Bool)
  | ciot (data : Bytes) (psi : PduSessionIdentity2) (rai : Option Ddx) (outsideLadnArea : Bool)
  | serviceAa (container : Bytes)
  | uppCmi (container : Bytes) (routing : Option Bytes)
  | multiple (items : List UlRequest)
  deriving Repr

/-- Capabilities and parameters of the UE for building the message. -/
structure UeBuildEnv where
  ueSupportsNaps : Bool
  amfSupportsNaps : Bool
  supportsSnpnCredentials : Bool
  snpnAccessMode : Bool
  /-- The UE makes use of the "may" for SOR-SNPN-SI outside SNPN access operation mode. -/
  sorSnpnSiOptional : Bool
  supportsLocalizedSnpn : Bool
  supportsUhp : Bool

/-- The result of building: the message, and the SOR indicators and the UHP bit that the
payload container of the message carries (also given here for convenience). -/
structure UlBuilt where
  msg : UlNasTransport
  sor : Option SorSupport := none
  uhp : Option Bool := none
  deriving Repr, DecidableEq

namespace UeBuildEnv

/-- Case a): the PDU session information goes along; the NAPS indication only when both
the UE and the AMF support non-3GPP access path switching. The PDU session ID IE is always
set (`none` without a PDU session ID), and an alternative S-NSSAI comes with the S-NSSAI IE
set to the S-NSSAI to be replaced (`none` without an S-NSSAI). -/
@[req "REQ-24501-5.4.5.2.2-001" "REQ-24501-5.4.5.2.2-002" "REQ-24501-5.4.5.2.2-003"
  "REQ-24501-5.4.5.2.2-004" "REQ-24501-5.4.5.2.2-005" "REQ-24501-5.4.5.2.2-006"
  "REQ-24501-5.4.5.2.2-007" "REQ-24501-5.4.5.2.2-009" "REQ-24501-5.4.5.2.2-010"
  "REQ-24501-5.4.5.2.2-011" "REQ-24501-5.4.5.2.2-012"]
def buildN1 (e : UeBuildEnv) (msg : Bytes) (info : PduSessionInfo) : Option UlNasTransport :=
  if info.psi.isNone || (info.alternativeSnssai.isSome && info.snssai.isNone) then none
  else
    some { payloadType := .n1SmInformation, payload := plainContainer msg,
           info := { info with naps := if e.ueSupportsNaps && e.amfSupportsNaps then some true else none } }

/-- The SOR-SNPN-SI indicator: "shall" in SNPN access operation mode, "may" otherwise,
when the UE supports access to an SNPN using credentials from a credentials holder. -/
@[req "REQ-24501-5.4.5.2.2-026" "REQ-24501-5.4.5.2.2-027" "REQ-24501-5.4.5.2.2-028"
  "REQ-24501-5.4.5.3.3-013" "REQ-24501-5.4.5.3.3-014" "REQ-24501-5.4.5.3.3-015"]
def sorSupport (e : UeBuildEnv) : SorSupport :=
  { cmci := true,
    snpnSi := e.supportsSnpnCredentials && (e.snpnAccessMode || e.sorSnpnSiOptional),
    snpnSiLs := e.supportsLocalizedSnpn }

/-- The payload container of the acknowledgement of steering of roaming information (SOR data
type "1"): the ME support indicators and the SOR-MAC-I UE. `none` when the MAC is not 16
octets. -/
def sorAckPayload (e : UeBuildEnv) (macUe : Bytes) : Option Bytes :=
  if macUe.length == 16 then
    let s := e.sorSupport
    some (SorContainer.encode (.acknowledgement s.cmci s.snpnSi s.snpnSiLs macUe))
  else none

/-- The payload container of the acknowledgement of a UE parameters update: the header (UPU
data type "1" in bit 1, the UHP bit in bit 2) and the UPU-MAC-I UE. `none` when the MAC is not
16 octets. -/
def upuAckPayload (e : UeBuildEnv) (macUe : Bytes) : Option Bytes :=
  if macUe.length == 16 then some ((if e.supportsUhp then 3 else 1) :: macUe) else none

/-- Builds the UL NAS TRANSPORT for a request of a single payload type. `none` when the UE
shall not perform the procedure (CIoT user data for a LADN PDU session outside the LADN
service area) or for a nested "multiple" request. -/
@[req "REQ-24501-5.4.5.2.2-013" "REQ-24501-5.4.5.2.2-014" "REQ-24501-5.4.5.2.2-015"
  "REQ-24501-5.4.5.2.2-016" "REQ-24501-5.4.5.2.2-017" "REQ-24501-5.4.5.2.2-018"
  "REQ-24501-5.4.5.2.2-019" "REQ-24501-5.4.5.2.2-020" "REQ-24501-5.4.5.2.2-021"
  "REQ-24501-5.4.5.2.2-022" "REQ-24501-5.4.5.2.2-023" "REQ-24501-5.4.5.2.2-024"
  "REQ-24501-5.4.5.2.2-025" "REQ-24501-5.4.5.2.2-029" "REQ-24501-5.4.5.2.2-030"
  "REQ-24501-5.4.5.2.2-031" "REQ-24501-5.4.5.2.2-032" "REQ-24501-5.4.5.2.2-033"
  "REQ-24501-5.4.5.2.2-034" "REQ-24501-5.4.5.2.2-035" "REQ-24501-5.4.5.2.2-036"
  "REQ-24501-5.4.5.2.2-037" "REQ-24501-5.4.5.2.2-038" "REQ-24501-5.4.5.2.2-039"
  "REQ-24501-5.4.5.2.2-040" "REQ-24501-5.4.5.2.2-041" "REQ-24501-5.4.5.2.2-042"
  "REQ-24501-5.4.5.2.2-043" "REQ-24501-5.4.5.2.2-044" "REQ-24501-5.4.5.2.2-045"
  "REQ-24501-5.4.5.2.2-046" "REQ-24501-5.4.5.2.2-047" "REQ-24501-5.4.5.2.2-048"
  "REQ-24501-5.4.5.2.2-049" "REQ-24501-5.4.5.2.2-050" "REQ-24501-5.4.5.2.2-051"
  "REQ-24501-5.4.5.2.2-052"]
def buildSingle (e : UeBuildEnv) : UlRequest → Option UlBuilt
  | .n1Sm msg info => (e.buildN1 msg info).map fun m => { msg := m }
  | .sms p => some { msg := { payloadType := .sms, payload := plainContainer p } }
  | .lpp p r => some { msg := { payloadType := .lpp, payload := plainContainer p, additionalInfo := r } }
  | .slpp p r => some { msg := { payloadType := .slpp, payload := plainContainer p, additionalInfo := r } }
  | .sor a =>
    (e.sorAckPayload a).map fun p =>
      { msg := { payloadType := .sorTransparent, payload := plainContainer p }, sor := some e.sorSupport }
  | .uePolicy p => some { msg := { payloadType := .uePolicy, payload := plainContainer p } }
  | .ueParamsUpdate a =>
    (e.upuAckPayload a).map fun p =>
      { msg := { payloadType := .ueParametersUpdate, payload := plainContainer p },
        uhp := if e.supportsUhp then some true else none }
  | .lcs p r pru =>
    some { msg := { payloadType := .locationServices, payload := plainContainer p, additionalInfo := r,
                    pru := if pru then some true else none } }
  | .ciot d psi rai outside =>
    if outside then none
    else some { msg := { payloadType := .ciotUserData, payload := plainContainer d,
                         info := { psi := some psi }, releaseAssistance := rai } }
  | .serviceAa c => some { msg := { payloadType := .serviceLevelAa, payload := plainContainer c } }
  | .uppCmi c r => some { msg := { payloadType := .uppCmi, payload := plainContainer c, additionalInfo := r } }
  | .multiple _ => none

/-- Case k): the payload container type is "Multiple payloads" and each item becomes an
entry whose type and contents are those of cases a) to j). A single item that cannot
be built makes the whole request fail. -/
@[req "REQ-24501-5.4.5.2.2-053" "REQ-24501-5.4.5.2.2-054" "REQ-24501-5.4.5.2.2-055"
  "REQ-24501-5.4.5.2.2-056"]
def build (e : UeBuildEnv) : UlRequest → Option UlBuilt
  | .multiple items =>
    match items.mapM e.buildSingle with
    | some bs =>
      some { msg := { payloadType := .multiplePayloads,
                      payload := .multiple (bs.map (·.msg.toEntry)) } }
    | none => none
  | r => e.buildSingle r

end UeBuildEnv

/-! ## UE: abnormal cases (clause 5.4.5.2.6) -/

/-- Inputs of the UE for the abnormal cases of clause 5.4.5.2.6. -/
structure UeTxEnv where
  /-- a): the lower layers indicate that the access attempt is barred. -/
  barred : Bool := false
  /-- aa) 1): access barring applies to all access categories except 0 and 2. -/
  barredAllExcept02 : Bool := false
  /-- aa) 2): access barring applies to all access categories except 0. -/
  barredAllExcept0 : Bool := false
  accessCategory : Nat := 3
  /-- The access category is 6 due to a mobile originated SMS over NAS. -/
  smsOverNas : Bool := false
  registeredBothAccesses : Bool := false
  non3gppAvailable : Bool := false
  /-- The UE makes use of the "may" of case a) (sends the SMS via non-3GPP access). -/
  smsViaNon3gpp : Bool := true
  /-- b): a registration procedure for mobility and periodic registration update is
  pending because of new network slicing information. -/
  regUpdatePendingNewSlicing : Bool := false
  emergencyPduSessionExists : Bool := false
  /-- The PDU session being modified is an emergency PDU session. -/
  modifiesEmergencySession : Bool := false
  /-- No request type and the PDU session modification indicates a change of 3GPP PS data off
  UE status. -/
  psDataOffChange : Bool := false
  t3447Running : Bool := false
  t3346Running : Bool := false
  highPriority : Bool := false
  pagingTriggered : Bool := false
  mtSignallingOrDlData : Bool := false
  /-- NB-N1 mode, upper layer requests user data of an exceptional event and the UE is allowed to
  use exception data reporting. -/
  exceptionDataAllowed : Bool := false
  rrcSuspended : Bool := false
  deriving Repr

/-- Why the UE does not send the message now. -/
inductive Wait where
  | barringAlleviated
  | afterRegistrationUpdate
  | t3447Stopped
  | t3346Expired
  deriving Repr, DecidableEq

/-- What the UE does with a UL NAS TRANSPORT it wants to send. -/
inductive Gate where
  | send
  | sendNon3gpp
  | wait (w : Wait)
  | abort
  deriving Repr, DecidableEq

namespace UeTxEnv

/-- Lower layers indicate that the access attempt is barred (cases a and aa). -/
@[req "REQ-24501-5.4.5.2.6-003"]
def isBarred (e : UeTxEnv) : Bool :=
  e.barred || (e.barredAllExcept02 && e.accessCategory != 0 && e.accessCategory != 2) ||
    (e.barredAllExcept0 && e.accessCategory != 0)

/-- The N1 SM information messages of an emergency PDU session, or the PS data off status
change, are not blocked by T3447 and T3346. -/
def emergencyOrPsDataOff (e : UeTxEnv) (m : UlNasTransport) : Bool :=
  m.payloadType == .n1SmInformation &&
    (match m.info.requestType with
     | some .initialEmergencyRequest => true
     | some .existingEmergencyPduSession => true
     | some .modificationRequest => e.modifiesEmergencySession
     | none => e.psDataOffChange
     | _ => false)

/-- Case f): T3447 is running and none of the exceptions applies. -/
@[req "REQ-24501-5.4.5.2.6-007"]
def blockedByT3447 (e : UeTxEnv) (m : UlNasTransport) : Bool :=
  e.t3447Running && !(emergencyOrPsDataOff e m || e.highPriority || e.pagingTriggered ||
    e.mtSignallingOrDlData || (e.exceptionDataAllowed && m.payloadType == .ciotUserData))

/-- Case h): T3346 is running and none of the exceptions applies. -/
@[req "REQ-24501-5.4.5.2.6-009"]
def blockedByT3346 (e : UeTxEnv) (m : UlNasTransport) : Bool :=
  e.t3346Running && !(emergencyOrPsDataOff e m || e.highPriority)

/-- Case b): N1 SM information with "initial request" or "MA PDU request" while a registration
update is pending and an emergency PDU session exists. -/
@[req "REQ-24501-5.4.5.2.6-004"]
def blockedByPendingRegistration (e : UeTxEnv) (m : UlNasTransport) : Bool :=
  m.payloadType == .n1SmInformation &&
    (m.info.requestType == some .initialRequest || m.info.requestType == some .maPduRequest) &&
    e.regUpdatePendingNewSlicing && e.emergencyPduSessionExists

/-- The UE decision for a UL NAS TRANSPORT (cases g, a and aa, b, f, h of clause
5.4.5.2.6, in this order). -/
@[req "REQ-24501-5.4.5.2.6-001" "REQ-24501-5.4.5.2.6-002" "REQ-24501-5.4.5.2.6-008"]
def gate (e : UeTxEnv) (m : UlNasTransport) : Gate :=
  if e.rrcSuspended then .abort
  else if e.isBarred then
    (if e.smsOverNas && e.accessCategory == 6 && e.registeredBothAccesses && e.non3gppAvailable &&
        e.smsViaNon3gpp then .sendNon3gpp else .wait .barringAlleviated)
  else if blockedByPendingRegistration e m then .wait .afterRegistrationUpdate
  else if blockedByT3447 e m then .wait .t3447Stopped
  else if blockedByT3346 e m then .wait .t3346Expired
  else .send

end UeTxEnv

/-- Result of a transmission failure indication (cases c and d). -/
inductive TxFailure where
  /-- Abort and initiate a registration procedure for mobility and periodic registration update. -/
  | abortAndRegister
  | abort
  /-- It is up to the UE implementation how to re-run the procedure. -/
  | implementationDefined
  deriving Repr, DecidableEq

/-- Transmission failure of the UL NAS TRANSPORT message. -/
@[req "REQ-24501-5.4.5.2.6-005" "REQ-24501-5.4.5.2.6-006"]
def txFailure (taiChanged taiInList partiallyAllowedSnssai taiAllowsSnssai : Bool) : TxFailure :=
  if taiChanged then
    (if !taiInList then .abortAndRegister
     else if partiallyAllowedSnssai && !taiAllowsSnssai then .abort
     else .implementationDefined)
  else .implementationDefined

/-- Result of the NAS MAC calculation indicated by the lower layers (case i). -/
structure MacResult where
  /-- The 5 least significant bits of the uplink NAS COUNT used for the calculation. -/
  lsb5 : Nat
  newCount : Nat
  deriving Repr, DecidableEq

/-- The uplink NAS COUNT used is provided to lower layers (5 LSBs) and then increased. -/
@[req "REQ-24501-5.4.5.2.6-011"]
def nasMac (ulCount : Nat) : MacResult := { lsb5 := ulCount % 32, newCount := ulCount + 1 }

/-! ## AMF: inputs -/

/-- The SMF selection state for a request that needs to select an SMF. -/
inductive Realloc where
  | none
  /-- A reallocation requested indication from the SMF: the SMF is to be reused. -/
  | reuse
  /-- A reallocation requested indication from the SMF: the SMF is to be reallocated. -/
  | reallocate
  deriving Repr, DecidableEq

/-- What the AMF knows about the UE, the connection and the network when the UL NAS
TRANSPORT arrives. Every field is a fact that the AMF evaluates; the clauses use them as
conditions. -/
structure AmfCtx where
  -- the UE
  highPriority : Bool := false
  /-- Service area restrictions are applicable for high priority access (operator policy). -/
  hpServiceAreaRestricted : Bool := false
  /-- The UE is in a non-allowed area or not in an allowed area. -/
  inRestrictedArea : Bool := false
  supportsServiceGapControl : Bool := false
  nbN1 : Bool := false
  prefersUpCiot : Bool := false
  networkAcceptedUpCiot : Bool := false
  upSessionsAtMax : Bool := false
  supportsSliceLocationValidity : Bool := false
  supportsSliceReplacement : Bool := false
  registeredOnboarding : Bool := false
  registeredEmergency : Bool := false
  /-- A REGISTRATION REQUEST for mobility registration updating is awaited and an emergency PDU
  session exists. -/
  regUpdatePendingWithEmergency : Bool := false
  uasNotAllowed : Bool := false
  satelliteNotAllowed : Bool := false
  validPruSubscription : Bool := false
  -- connection and timers
  t3447Running : Bool := false
  triggeredByPaging : Bool := false
  mtSignallingSent : Bool := false
  upResourcesEstablished : Bool := false
  /-- Downlink signalling or data is pending for the UE. -/
  downlinkPending : Bool := false
  -- congestion control that is activated for the (selected or stored) DNN and S-NSSAI
  dnnCongestion : Bool := false
  snssaiDnnCongestion : Bool := false
  snssaiCongestion : Bool := false
  maxPduSessionsReached : Bool := false
  -- slice
  snssaiSubjectToNsAoS : Bool := false
  ueInNsAoS : Bool := true
  nssaaOngoing : Bool := false
  nssaaRejectByLocalPolicy : Bool := false
  dnnOrSnssaiForUas : Bool := false
  /-- The S-NSSAI (or the mapped one) is to be replaced. -/
  snssaiToBeReplaced : Bool := false
  replacedSnssaiAvailable : Bool := false
  -- PDU session routing contexts
  hasCtxPsi : Bool := false
  ctxEmergency : Bool := false
  hasCtxOld : Bool := false
  otherEmergencyCtx : Bool := false
  realloc : Realloc := .none
  -- SMF selection and S-NSSAI checks
  smfSelectionOk : Bool := true
  subscriptionSmfId : Bool := true
  emergencySmfId : Bool := true
  snssaiAllowedByNetwork : Bool := true
  snssaiAllowedForTarget : Bool := true
  snssaiAllowedOnEitherAccess : Bool := true
  transferToNon3gppControlPlaneOnly : Bool := false
  maxUesForSliceReached : Bool := false
  smfForwardFails : Bool := false
  /-- SMF selection fails because the DNN is not supported in the slice identified by the
  S-NSSAI used by the AMF (clause 5.4.5.3.2 case e, cause #91). -/
  dnnNotSupportedInSlice : Bool := false
  /-- SMF selection fails because neither the DNN provided by the UE nor the wildcard DNN are
  in the subscribed DNN list of the UE for the S-NSSAI used by the AMF (cause #91). -/
  dnnNotSubscribed : Bool := false
  -- inputs of the S-NSSAI selection and the DNN determination (clauses 5.4.5.2.3 and 5.4.5.2.5)
  /-- The allowed NSSAI of the UE. -/
  allowedNssai : List SNssai := []
  /-- The partially allowed NSSAI of the UE (empty when the UE has none). -/
  partiallyAllowedNssai : List SNssai := []
  /-- The members of the partially allowed NSSAI whose list of tracking areas contains the
  current TAI. -/
  partialAllowedInCurrentTai : List SNssai := []
  /-- The AMF has provided a NS-AoS to the UE. -/
  nsAoSProvided : Bool := false
  /-- The S-NSSAIs with respect to which the UE is inside the NS-AoS. -/
  insideNsAoS : List SNssai := []
  /-- The default S-NSSAIs of the user's subscription context obtained from the UDM. -/
  subscribedDefaultSnssais : List SNssai := []
  /-- The default DNN of the subscription for an S-NSSAI. -/
  subscribedDefaultDnn : List (SNssai × Dnn) := []
  /-- The locally configured DNN of the AMF. -/
  localDnn : Option Dnn := none
  /-- The DNN selected by the network (the PCF may provide one that differs from the DNN
  determined by the AMF, note 4 of clause 5.4.5.2.3). -/
  networkDnn : Option Dnn := none
  /-- The LADN DNNs with their LADN service area (a list of TAIs). -/
  ladn : List (Dnn × List Bytes) := []
  /-- The current TAI of the UE, if known. -/
  ueTai : Option Bytes := none
  /-- The DNN associated with the PDU session of the routing context. -/
  ctxDnn : Option Dnn := none
  /-- The remaining time of the timer T3447, in seconds. -/
  t3447RemainingSeconds : Nat := 0
  -- other payload targets
  smsfAddress : Bool := true
  smsfForwardOk : Bool := true
  lmfForwardOk : Bool := true
  pcfAddress : Bool := true
  pcfForwardOk : Bool := true
  uppForwardOk : Bool := true
  caaUavIdInContext : Bool := false
  ciotForwardOk : Bool := true
  /-- The service-level device ID in the Service-level-AA container is a CAA-level UAV ID. -/
  serviceLevelDeviceIdIsCaa : Bool := false
  serviceLevelDeviceIdPresent : Bool := false
  deriving Repr

/-- The AMF onboarding configuration data (clause 5.4.5.2.3 case A1). -/
structure OnboardingCfg where
  /-- The S-NSSAI used for onboarding services in SNPN. -/
  snssai : Option SNssai := none
  /-- The DNN used for onboarding services in SNPN. -/
  dnn : Option Dnn := none
  /-- A configured SMF used for onboarding services in SNPN. -/
  smfConfigured : Bool := false
  /-- With the S-NSSAI or the DNN and a configured SMF, local policy decides: use the S-NSSAI
  and the DNN (`true`) or select the configured SMF. -/
  useSnssaiDnn : Bool := true
  deriving Repr, DecidableEq

/-- Choices left to the AMF ("may", "should", operator policy and values). -/
structure AmfCfg where
  backoff : Congestion → BackoffTimer := fun _ => ⟨0⟩
  /-- A back-off timer value in the "DNN not supported" cause #91 reply. -/
  backoffOnCause91 : Option BackoffTimer := none
  /-- The back-off timer set to the remaining time of T3447 is included (a "may"). -/
  includeT3447Backoff : Bool := true
  /-- Back-off timer of cause #69 for a UE outside the NS-AoS. -/
  backoffNsAoS : BackoffTimer := ⟨0⟩
  /-- Back-off timer of cause #69 when the maximum number of UEs for the slice is reached
  (case h4, where the Back-off timer value IE is included). -/
  backoffMaxUes : BackoffTimer := ⟨0⟩
  /-- With T3447 running for a UE that supports service gap control, the 5GSM message is sent
  back as case f) (congestion, cause #22) instead of case e) (cause #90); the specification
  allows both (clause 5.4.5.2.5 a) 17). -/
  serviceGapAsCongestion : Bool := false
  /-- "Based on operator policy": the choice of an S-NSSAI in a list; the result is only used
  when it is a member of the list (otherwise the first member is used). -/
  operatorPick : List SNssai → Option SNssai := fun l => l.head?
  /-- When the UE has both a partially allowed NSSAI and an allowed NSSAI, the operator
  policy selects the S-NSSAI from the partially allowed NSSAI (`true`) or the allowed NSSAI. -/
  preferPartiallyAllowed : Bool := false
  /-- The AMF onboarding configuration data. -/
  onboardingData : OnboardingCfg := {}
  replyNsAoS : Bool := true
  /-- The AMF proceeds with the establishment, indicating control plane CIoT optimisation, instead
  of sending back the message (the choice of clause 5.4.5.2.4). -/
  ciotProceedWithCp : Bool := false
  replyOnSatellite : Bool := true
  replyOnNoSubscriptionSmf : Bool := true
  replyOnForwardFailure : Bool := true
  replyOnUnknownRequestType : Bool := true
  replyExistingEmergencyOnNonEmergency : Bool := true
  forwardExistingOnEmergency : Bool := true
  replyInitialWhenEmergencyRegistered : Bool := false
  replyCiotOnRoutingFailure : Bool := true
  emergencySnssai : Option SNssai := none
  emergencyDnn : Option Dnn := none

/-! ## AMF: outputs -/

/-- The entities a payload is forwarded to. -/
inductive Target where
  | smf | smsf | lmf | udm | pcf | locationApp | uasNf
  deriving Repr, DecidableEq

/-- The exemptionInd attribute towards the SMF (TS 29.502). -/
inductive Exemption where
  | dnn | snssaiDnn | snssai
  deriving Repr, DecidableEq

/-- What is sent towards the SMF. -/
structure SmfFwd where
  msg : Bytes
  info : PduSessionInfo
  /-- The UE presence in the LADN service area; present only when the DNN is a LADN DNN. -/
  ladnPresence : Option Bool := none
  /-- The DNN selected by the network, when it differs from the DNN determined by the AMF. -/
  networkDnn : Option Dnn := none
  /-- The configured SMF used for onboarding services is selected. -/
  onboardingSmf : Bool := false
  onboarding : Bool := false
  exemption : Option Exemption := none
  /-- The "Control Plane CIoT 5GS Optimisation" indication is included. -/
  cpCiot : Bool := false
  deriving Repr, DecidableEq

/-- A forwarded payload. -/
structure Fwd where
  target : Target
  payloadType : PayloadType
  content : Bytes
  routing : Option Bytes := none
  pru : Option Bool := none
  /-- A selected LMF is used (PRU payload) instead of the one of the routing information. -/
  selectedLmf : Bool := false
  smf : Option SmfFwd := none
  deriving Repr, DecidableEq

/-- Actions that the AMF performs before the disposition. -/
inductive Prelim where
  /-- Store the PDU session routing context. The model has no SMF identities: the SMF ID of
  the context is that of the SMF the message is forwarded to, so its source (selected SMF,
  subscription context, context of another or of the old PDU session) is given by the branch
  that emits the action. -/
  | storeRoutingContext (emergency : Bool)
  /-- Local release of the PDU session by the AMF, with the request to the SMF to release
  it locally too. -/
  | localReleaseOfPduSession
  | genericUeConfigurationUpdate
  | useSnssaiToBeReplaced
  | releaseN1Now
  | releaseN1AtNextDownlink
  deriving Repr, DecidableEq

/-- The disposition of a payload. -/
inductive Disp where
  | forward (f : Fwd)
  | reply (d : DlNasTransport)
  | abort
  deriving Repr, DecidableEq

/-- The AMF's handling of one payload. -/
structure AmfOut where
  pre : List Prelim := []
  disp : Disp
  deriving Repr, DecidableEq

namespace Disp
def isForward : Disp → Bool | forward _ => true | _ => false
def isReply : Disp → Bool | reply _ => true | _ => false
def isAbort : Disp → Bool | abort => true | _ => false
end Disp

/-! ## AMF: helpers -/

namespace AmfCtx

/-- "The current NAS signalling connection was not triggered by paging; and mobile terminated
signalling has not been sent or no user-plane resources have been established." -/
def idleCondition (c : AmfCtx) : Bool :=
  !c.triggeredByPaging && (!c.mtSignallingSent || !c.upResourcesEstablished)

/-- T3447 is running, the UE is not configured for high priority access, and the connection
condition holds. The first part (no service gap control / service gap control) is chosen by
the caller. -/
def t3447Block (c : AmfCtx) : Bool :=
  c.t3447Running && !c.highPriority && c.idleCondition

end AmfCtx

def isRt (m : UlNasTransport) (l : List RequestType) : Bool :=
  match m.info.requestType with
  | some r => l.contains r
  | none => false

/-- The reply sending the uplink payload back (clause 5.4.5.3.1). -/
def reply (n : NotFwd) (m : UlNasTransport) (b : Option BackoffTimer := none) : AmfOut :=
  { disp := .reply (DlNasTransport.sendBack n m b) }

/-- The congestion control that applies to the request, if any (clause 5.4.5.2.4 cases a, c, d). -/
def congestionOf (c : AmfCtx) (m : UlNasTransport) : Option NotFwd := 
  let activated : Option Congestion :=
    if c.dnnCongestion then some .dnn
    else if c.snssaiDnnCongestion then some .snssaiDnn
    else if c.snssaiCongestion then some .snssai
    else none
  if c.highPriority then none
  else if isRt m [.initialRequest, .existingPduSession, .maPduRequest] && activated.isSome then
    activated.map NotFwd.congestion
  else if m.info.requestType == some .modificationRequest && !c.ctxEmergency && activated.isSome then
    activated.map NotFwd.congestion
  else if c.t3447Block && !c.supportsServiceGapControl &&
      (isRt m [.initialRequest, .existingPduSession] ||
       (m.info.requestType == some .modificationRequest && !c.ctxEmergency)) then
    some (.congestion .t3447)
  else none

/-- The Back-off timer value IE set to the remaining time of the timer T3447. -/
def t3447Backoff (c : AmfCtx) : BackoffTimer := timer3OfSeconds c.t3447RemainingSeconds

/-- The back-off timer of a reply: the configured value of a congestion control case, the
remaining time of T3447 for the T3447 case (a "may" for a 5GSM message), the Back-off timer value
IE of case h4 and h6 (always included), and the optional back-off timer of cause #91. -/
@[req "REQ-24501-5.4.5.3.2-060"]
def backoffFor (cfg : AmfCfg) (c : AmfCtx) : NotFwd → Option BackoffTimer
  | .congestion .t3447 => if cfg.includeT3447Backoff then some (t3447Backoff c) else none
  | .congestion k => some (cfg.backoff k)
  | .routing true => cfg.backoffOnCause91
  | .maxUesSlice => some cfg.backoffMaxUes
  | .outsideNsAoS => some cfg.backoffNsAoS
  | _ => none

/-! ## AMF: S-NSSAI selection, DNN determination, LADN presence (clauses 5.4.5.2.3, 5.4.5.2.5) -/

/-- What the AMF determines before it selects an SMF. -/
structure Selection where
  /-- The S-NSSAI used (`none` when the UE sent none and the rules determine none). -/
  snssai : Option SNssai := none
  /-- The DNN determined by the AMF. -/
  dnn : Option Dnn := none
  /-- The DNN selected by the network, if different from the DNN determined by the AMF. -/
  networkDnn : Option Dnn := none
  /-- The configured SMF used for onboarding services in SNPN is selected. -/
  configuredSmf : Bool := false
  deriving Repr, DecidableEq

/-- Which selection rules of the clauses apply: `fresh` is clause 5.4.5.2.3 a) 1) iii) A) and
A1) (partially allowed NSSAI, NS-AoS, DNN determination, onboarding); `reallocate` is the SMF
reallocation of clause 5.4.5.2.3 a) 2) ii) A) (allowed NSSAI only, no DNN determination);
`oldCtx` is the cases 4 and 9 of clause 5.4.5.2.5 a) (allowed NSSAI only, DNN determination). -/
inductive SelMode where
  | fresh
  | reallocate
  | oldCtx
  deriving Repr, DecidableEq

/-- The member of a list that the operator policy picks; always a member of the list. -/
def AmfCfg.pick (cfg : AmfCfg) (l : List SNssai) : Option SNssai :=
  match cfg.operatorPick l with
  | some s => if l.contains s then some s else l.head?
  | none => l.head?

/-- The S-NSSAI from the allowed NSSAI when the UE has no partially allowed NSSAI: the only
S-NSSAI (in the NS-AoS, for a UE with a NS-AoS, when `aos`), else with two or more the only
default S-NSSAI of the subscription that is in the allowed NSSAI, else the operator policy's
choice in the allowed NSSAI. With two or more S-NSSAIs and no default in the allowed NSSAI the
text selects nothing. -/
@[req "REQ-24501-5.4.5.2.3-004" "REQ-24501-5.4.5.2.3-005" "REQ-24501-5.4.5.2.3-006"
  "REQ-24501-5.4.5.2.3-007" "REQ-24501-5.4.5.2.3-040" "REQ-24501-5.4.5.2.3-041"
  "REQ-24501-5.4.5.2.3-042" "REQ-24501-5.4.5.2.5-005" "REQ-24501-5.4.5.2.5-006"
  "REQ-24501-5.4.5.2.5-007" "REQ-24501-5.4.5.2.5-017" "REQ-24501-5.4.5.2.5-018"
  "REQ-24501-5.4.5.2.5-019"]
def selectFromAllowed (cfg : AmfCfg) (c : AmfCtx) (aos : Bool) : Option SNssai :=
  match c.allowedNssai with
  | [] => none
  | [s] => if !aos || !c.nsAoSProvided || c.insideNsAoS.contains s then some s else none
  | l =>
    match l.filter (fun x => c.subscribedDefaultSnssais.contains x) with
    | [d] => some d
    | [] => none
    | _ => cfg.pick l

/-- The S-NSSAI selection when the S-NSSAI IE is not included. -/
@[req "REQ-24501-5.4.5.2.3-008" "REQ-24501-5.4.5.2.3-009" "REQ-24501-5.4.5.2.3-010"]
def selectSnssai (cfg : AmfCfg) (c : AmfCtx) (m : UlNasTransport) (mode : SelMode) : Option SNssai :=
  match m.info.snssai with
  | some s => some s
  | none =>
    match mode with
    | .fresh =>
      if c.partiallyAllowedNssai.isEmpty then selectFromAllowed cfg c true
      else if c.allowedNssai.isEmpty then none
      else if cfg.preferPartiallyAllowed then
        cfg.pick (c.partiallyAllowedNssai.filter (fun x => c.partialAllowedInCurrentTai.contains x))
      else
        cfg.pick (if c.nsAoSProvided then c.allowedNssai.filter (fun x => c.insideNsAoS.contains x)
                  else c.allowedNssai)
    | _ => selectFromAllowed cfg c false

/-- The DNN determination: the DNN IE if included, else the default DNN of the subscription for
the S-NSSAI, else the locally configured DNN. -/
@[req "REQ-24501-5.4.5.2.3-013" "REQ-24501-5.4.5.2.3-014" "REQ-24501-5.4.5.2.3-015"
  "REQ-24501-5.4.5.2.5-008" "REQ-24501-5.4.5.2.5-009" "REQ-24501-5.4.5.2.5-020"
  "REQ-24501-5.4.5.2.5-021"]
def determineDnn (c : AmfCtx) (m : UlNasTransport) (s : Option SNssai) : Option Dnn :=
  match m.info.dnn with
  | some d => some d
  | none =>
    match s.bind (fun x => (c.subscribedDefaultDnn.find? (fun e => e.1 == x)).map (·.2)) with
    | some d => some d
    | none => c.localDnn

/-- The selection of a UE not registered for onboarding services, and the common part of the
others. -/
def selectNormal (cfg : AmfCfg) (c : AmfCtx) (m : UlNasTransport) (mode : SelMode) : Selection :=
  let s := selectSnssai cfg c m mode
  let d := if mode == .reallocate then m.info.dnn else determineDnn c m s
  { snssai := s, dnn := d,
    networkDnn := match d with | some x => c.networkDnn.filter (· != x) | none => c.networkDnn }

/-- The S-NSSAI and DNN (or the SMF) of a UE registered for onboarding services in SNPN: with no
configured SMF the onboarding S-NSSAI and DNN are used, if any; with a configured SMF and neither
S-NSSAI nor DNN the configured SMF is selected; with a configured SMF and the S-NSSAI, the DNN or
both, local policy decides. When the onboarding data has none of the three, the handling is
implementation specific: the normal rules apply. -/
@[req "REQ-24501-5.4.5.2.3-017" "REQ-24501-5.4.5.2.3-018" "REQ-24501-5.4.5.2.3-019"
  "REQ-24501-5.4.5.2.3-020"]
def selectOnboarding (cfg : AmfCfg) (c : AmfCtx) (m : UlNasTransport) : Selection :=
  let o := cfg.onboardingData
  let n := selectNormal cfg c m .fresh
  let useCfg := if o.smfConfigured then (o.snssai.isSome || o.dnn.isSome) && o.useSnssaiDnn else true
  if useCfg then { n with snssai := o.snssai <|> n.snssai, dnn := o.dnn <|> n.dnn }
  else { n with configuredSmf := true }

/-- The AMF's S-NSSAI selection and DNN determination for a request that needs an SMF. -/
def select (cfg : AmfCfg) (c : AmfCtx) (m : UlNasTransport) (mode : SelMode) : Selection :=
  if c.registeredOnboarding && mode == .fresh then selectOnboarding cfg c m
  else selectNormal cfg c m mode

/-- The selection for a message whose S-NSSAI and DNN are taken as they are (existing routing
contexts, emergency PDU sessions, the SMF of the old PDU session). -/
def Selection.ofMsg (m : UlNasTransport) : Selection :=
  { snssai := m.info.snssai, dnn := m.info.dnn }

namespace AmfCtx

/-- The UE presence in the LADN service area for a DNN (clause 6.2.6): `none` when the DNN is not
a LADN DNN, else whether the current TAI of the UE is in the LADN service area. -/
@[req "REQ-24501-5.4.5.2.3-021" "REQ-24501-5.4.5.2.3-037" "REQ-24501-5.4.5.2.3-043"
  "REQ-24501-5.4.5.2.5-010" "REQ-24501-5.4.5.2.5-022"]
def ladnPresence (c : AmfCtx) (d : Option Dnn) : Option Bool :=
  match d with
  | none => none
  | some x =>
    (c.ladn.find? (fun e => e.1 == x)).map fun e =>
      match c.ueTai with
      | some t => e.2.contains t
      | none => false

/-- The DNN corresponds to a LADN DNN. -/
def isLadn (c : AmfCtx) (d : Option Dnn) : Bool := (c.ladnPresence d).isSome

end AmfCtx

/-- The DNN of the request for the purpose of the MA PDU session information: the DNN of the UE
request, or for a modification request the DNN associated with the PDU session. -/
def requestedDnn (c : AmfCtx) (m : UlNasTransport) : Option Dnn :=
  if m.info.requestType == some .modificationRequest then c.ctxDnn <|> m.info.dnn else m.info.dnn

/-- Builds the SMF forward: the S-NSSAI and DNN of the selection, the DNN selected by the network
if it differs, the UE presence in the LADN service area for a LADN DNN, and the onboarding
indication. The MA PDU session information is not forwarded for a LADN DNN. -/
@[req "REQ-24501-5.4.5.2.3-023" "REQ-24501-5.4.5.2.3-038" "REQ-24501-5.4.5.2.3-045"
  "REQ-24501-5.4.5.2.5-041" "REQ-24501-5.4.5.2.5-042"]
def smfFwd (c : AmfCtx) (m : UlNasTransport) (sel : Selection) (exemption : Option Exemption := none) :
    SmfFwd :=
  { msg := m.payload.encode,
    info := { m.info with snssai := sel.snssai, dnn := sel.dnn,
                          maInfo := if c.isLadn (requestedDnn c m) then none else m.info.maInfo },
    ladnPresence := c.ladnPresence (sel.networkDnn <|> sel.dnn), networkDnn := sel.networkDnn,
    onboardingSmf := sel.configuredSmf, onboarding := c.registeredOnboarding, exemption := exemption }

def forwardSmf (c : AmfCtx) (m : UlNasTransport) (pre : List Prelim := [])
    (exemption : Option Exemption := none) (sel : Option Selection := none) : AmfOut :=
  { pre := pre,
    disp := .forward { target := .smf, payloadType := .n1SmInformation, content := m.payload.encode,
                       smf := some (smfFwd c m (sel.getD (Selection.ofMsg m)) exemption) } }

/-- Case e) when the routing fails. -/
def routingFailure (_c : AmfCtx) (m : UlNasTransport) : AmfOut := reply (.routing false) m

/-- Case e) when the SMF selection fails: cause #91 when the DNN is not supported in the slice or
not subscribed (with the optional back-off timer when it is not supported), else cause #90. -/
@[req "REQ-24501-5.4.5.3.2-025"]
def selectionFailure (cfg : AmfCfg) (c : AmfCtx) (m : UlNasTransport) (pre : List Prelim := []) : AmfOut :=
  let n : NotFwd := .routing (c.dnnNotSupportedInSlice || c.dnnNotSubscribed)
  { pre := pre,
    disp := (reply n m (if c.dnnNotSupportedInSlice then cfg.backoffOnCause91 else none)).disp }

/-! ## AMF: N1 SM information, rejections before routing (clauses 5.4.5.2.4 and 5.4.5.2.5) -/

/-- Early rejections of a 5GSM message, in the order in which this model checks them. The
specification does not order them; see `ambiguities` in the notes. -/
@[req "REQ-24501-5.4.5.2.4-001" "REQ-24501-5.4.5.2.4-002" "REQ-24501-5.4.5.2.4-003"
  "REQ-24501-5.4.5.2.4-004" "REQ-24501-5.4.5.2.4-005" "REQ-24501-5.4.5.2.4-006"
  "REQ-24501-5.4.5.2.4-007" "REQ-24501-5.4.5.2.4-008" "REQ-24501-5.4.5.2.4-009"
  "REQ-24501-5.4.5.2.4-010" "REQ-24501-5.4.5.2.4-012" "REQ-24501-5.4.5.2.4-014"
  "REQ-24501-5.4.5.2.4-015" "REQ-24501-5.4.5.2.4-017"]
def n1Early (cfg : AmfCfg) (c : AmfCtx) (m : UlNasTransport) : Option (NotFwd × Option BackoffTimer) :=
  let rtCommon := isRt m [.initialRequest, .existingPduSession, .maPduRequest]
  let ciotLimit := c.nbN1 && c.prefersUpCiot && c.networkAcceptedUpCiot && c.upSessionsAtMax
  match congestionOf c m with
  | some n => some (n, backoffFor cfg c n)
  | none =>
  if rtCommon && c.maxPduSessionsReached then some (.maxPduSessions, none)
  else if m.info.requestType == some .initialRequest && ciotLimit then
    (if cfg.ciotProceedWithCp then none else some (.maxUpSessions, none))
  else if m.info.requestType == some .initialRequest && !c.supportsSliceLocationValidity &&
      c.snssaiSubjectToNsAoS && !c.ueInNsAoS && cfg.replyNsAoS then
    some (.outsideNsAoS, backoffFor cfg c .outsideNsAoS)
  else if m.info.requestType == some .existingPduSession && ciotLimit then
    some (.maxUpSessions, none)
  else if isRt m [.initialRequest, .modificationRequest] && c.nssaaOngoing &&
      c.nssaaRejectByLocalPolicy then some (.nssaa, none)
  else if m.info.requestType == some .initialRequest && c.dnnOrSnssaiForUas && c.uasNotAllowed then
    some (.uasNotAllowed, none)
  else none

/-- Rejections of the abnormal cases of clause 5.4.5.2.5 item a) that apply before routing. -/
@[req "REQ-24501-5.4.5.2.5-028" "REQ-24501-5.4.5.2.5-029" "REQ-24501-5.4.5.2.5-030"
  "REQ-24501-5.4.5.2.5-031" "REQ-24501-5.4.5.2.5-032" "REQ-24501-5.4.5.2.5-033"
  "REQ-24501-5.4.5.2.5-037" "REQ-24501-5.4.5.2.5-038" "REQ-24501-5.4.5.2.5-039"
  "REQ-24501-5.4.5.2.5-040"]
def n1Abnormal (cfg : AmfCfg) (c : AmfCtx) (m : UlNasTransport) : Option NotFwd :=
  let areaApplies := !c.highPriority || c.hpServiceAreaRestricted
  if c.t3447Block && c.supportsServiceGapControl &&
      (isRt m [.initialRequest, .existingPduSession] ||
       (m.info.requestType == some .modificationRequest && !c.ctxEmergency)) then
    some (if cfg.serviceGapAsCongestion then .congestion .t3447 else .routing false)
  else if isRt m [.initialRequest, .existingPduSession, .modificationRequest, .maPduRequest] &&
      areaApplies && c.inRestrictedArea then some .serviceArea
  else if isRt m [.initialRequest, .initialEmergencyRequest] && c.satelliteNotAllowed &&
      cfg.replyOnSatellite then some .satellite
  else if isRt m [.initialRequest, .modificationRequest] && !c.snssaiAllowedByNetwork then
    some (if c.maxUesForSliceReached then .maxUesSlice else .routing false)
  else if m.info.requestType == some .existingPduSession && c.hasCtxPsi && !c.ctxEmergency &&
      !c.snssaiAllowedForTarget then some (.routing false)
  else if isRt m [.initialRequest, .maPduRequest] && c.regUpdatePendingWithEmergency then
    some (.routing false)
  else if m.info.requestType == some .maPduRequest && !c.snssaiAllowedOnEitherAccess then
    some (.routing false)
  else if m.info.requestType == some .maPduRequest && c.isLadn m.info.dnn then some .maLadn
  else if m.info.requestType == some .initialRequest && c.registeredEmergency &&
      cfg.replyInitialWhenEmergencyRegistered then some (.routing false)
  else if m.info.requestType == some .existingPduSession && c.transferToNon3gppControlPlaneOnly then
    some (.routing false)
  else none

/-! ## AMF: N1 SM information, routing (clauses 5.4.5.2.3 and 5.4.5.2.5) -/

/-- Emergency PDU session: the S-NSSAI and DNN come from the AMF emergency configuration
data and the received ones are ignored. -/
@[req "REQ-24501-5.4.5.2.3-027"]
def emergencyInfo (cfg : AmfCfg) (m : UlNasTransport) : UlNasTransport :=
  { m with info := { m.info with snssai := cfg.emergencySnssai, dnn := cfg.emergencyDnn } }

/-- A forward after the selection of an SMF, which creates the routing context. The preliminary
actions (`pre`, and the use of the S-NSSAI to be replaced) take place whether or not the SMF
selection succeeds; when it fails the message is sent back (cases e and f). -/
@[req "REQ-24501-5.4.5.2.3-012" "REQ-24501-5.4.5.2.3-044" "REQ-24501-5.4.5.2.5-011"
  "REQ-24501-5.4.5.2.5-012" "REQ-24501-5.4.5.2.5-023" "REQ-24501-5.4.5.2.5-024"]
def selectAndForward (cfg : AmfCfg) (c : AmfCtx) (m : UlNasTransport) (pre : List Prelim := [])
    (mode : SelMode := .fresh) : AmfOut :=
  let repl : List Prelim :=
    if c.snssaiToBeReplaced && m.info.alternativeSnssai.isSome && c.replacedSnssaiAvailable
    then [.useSnssaiToBeReplaced] else []
  if c.smfSelectionOk then
    forwardSmf c m (pre ++ [.storeRoutingContext false] ++ repl) none (some (select cfg c m mode))
  else selectionFailure cfg c m (pre ++ repl)

/-- The S-NSSAI is to be replaced and the UE gave no alternative one: generic UE configuration
update first. The action stands for the retrieval of the alternative S-NSSAI (TS 23.501
clause 5.15.19, outside the model) followed by that procedure. -/
@[req "REQ-24501-5.4.5.2.3-011"]
def freshPre (c : AmfCtx) (m : UlNasTransport) : List Prelim :=
  if c.supportsSliceReplacement && c.snssaiToBeReplaced && m.info.alternativeSnssai.isNone
  then [.genericUeConfigurationUpdate] else []

/-- The AMF has a routing context for the PDU session ID and the UE. -/
@[req "REQ-24501-5.4.5.2.3-001" "REQ-24501-5.4.5.2.3-002" "REQ-24501-5.4.5.2.3-033"
  "REQ-24501-5.4.5.2.5-013" "REQ-24501-5.4.5.2.5-025" "REQ-24501-5.4.5.2.5-026"
  "REQ-24501-5.4.5.2.5-027" "REQ-24501-5.4.5.2.5-034" "REQ-24501-5.4.5.2.5-035"
  "REQ-24501-5.4.5.2.5-036"]
def routeWithCtx (cfg : AmfCfg) (c : AmfCtx) (m : UlNasTransport) : AmfOut :=
  match m.info.requestType with
  | some .initialRequest =>
    selectAndForward cfg { c with hasCtxPsi := false } m (.localReleaseOfPduSession :: freshPre c m)
  | some .existingPduSession =>
    if c.ctxEmergency then
      (if cfg.forwardExistingOnEmergency then forwardSmf c (emergencyInfo cfg m) else routingFailure c m)
    else if c.snssaiAllowedForTarget then forwardSmf c m else routingFailure c m
  | some .maPduRequest =>
    if c.snssaiAllowedForTarget && !c.ctxEmergency then forwardSmf c m else routingFailure c m
  | some .initialEmergencyRequest =>
    if c.ctxEmergency then forwardSmf c (emergencyInfo cfg m) else routingFailure c m
  | some .existingEmergencyPduSession =>
    if c.ctxEmergency then forwardSmf c (emergencyInfo cfg m)
    else if cfg.replyExistingEmergencyOnNonEmergency then routingFailure c m
    else forwardSmf c m
  | _ =>
    let ex :=
      if m.info.requestType.isNone && !c.highPriority && !c.ctxEmergency then
        (if c.dnnCongestion then some Exemption.dnn
         else if c.snssaiDnnCongestion then some Exemption.snssaiDnn
         else if c.snssaiCongestion then some Exemption.snssai else none)
      else none
    forwardSmf c m [] ex

/-- No routing context for the PDU session ID, and no Old PDU session ID. A "MA PDU request"
goes to the SMF of the subscription context when there is one, else an SMF is selected (the
AMF does not use its option to send the message back in that case). -/
@[req "REQ-24501-5.4.5.2.3-024" "REQ-24501-5.4.5.2.3-025" "REQ-24501-5.4.5.2.3-026"
  "REQ-24501-5.4.5.2.3-029" "REQ-24501-5.4.5.2.3-030" "REQ-24501-5.4.5.2.3-031"
  "REQ-24501-5.4.5.2.3-032" "REQ-24501-5.4.5.2.3-034" "REQ-24501-5.4.5.2.3-035"
  "REQ-24501-5.4.5.2.5-001" "REQ-24501-5.4.5.2.5-003" "REQ-24501-5.4.5.2.5-014"]
def routeFresh (cfg : AmfCfg) (c : AmfCtx) (m : UlNasTransport) : AmfOut :=
  let pre := freshPre c m
  match m.info.requestType with
  | some .initialRequest => selectAndForward cfg c m pre
  | some .maPduRequest =>
    if c.subscriptionSmfId then forwardSmf c m [.storeRoutingContext false]
    else selectAndForward cfg c m pre
  | some .existingPduSession =>
    if c.subscriptionSmfId then forwardSmf c m [.storeRoutingContext false]
    else if cfg.replyOnNoSubscriptionSmf then routingFailure c m else { disp := .abort }
  | some .initialEmergencyRequest =>
    let m' := emergencyInfo cfg m
    if c.otherEmergencyCtx then forwardSmf c m' [.storeRoutingContext true]
    else if c.smfSelectionOk then forwardSmf c m' [.storeRoutingContext true]
    else routingFailure c m
  | some .existingEmergencyPduSession =>
    if c.emergencySmfId then forwardSmf c (emergencyInfo cfg m) [.storeRoutingContext true]
    else routingFailure c m
  | _ =>
    if cfg.replyOnUnknownRequestType then routingFailure c m else { disp := .abort }

/-- The Old PDU session ID IE is included (clause 5.4.5.2.3 a) 2) and the abnormal cases 4 and 9). -/
@[req "REQ-24501-5.4.5.2.3-036" "REQ-24501-5.4.5.2.5-002" "REQ-24501-5.4.5.2.5-004"
  "REQ-24501-5.4.5.2.5-016"]
def routeOld (cfg : AmfCfg) (c : AmfCtx) (m : UlNasTransport) : AmfOut :=
  if m.info.requestType == some .initialRequest && !c.hasCtxPsi then
    if c.hasCtxOld then
      match c.realloc with
      | .reuse => forwardSmf c m [.storeRoutingContext false]
      | .reallocate => selectAndForward cfg c m [] .reallocate
      | .none => selectAndForward cfg c m [] .oldCtx
    else selectAndForward cfg c m [] .oldCtx
  else if c.hasCtxPsi then routeWithCtx cfg c m else routeFresh cfg c m

/-- The unsuccessful forward to the SMF: the AMF may send the message back. -/
@[req "REQ-24501-5.4.5.2.5-015"]
def forwardFailure (cfg : AmfCfg) (c : AmfCtx) (m : UlNasTransport) (o : AmfOut) : AmfOut :=
  match o.disp with
  | .forward f =>
    if f.target == .smf && c.smfForwardFails then
      (if cfg.replyOnForwardFailure then routingFailure c m else { disp := .abort })
    else o
  | _ => o

/-- The establishment proceeds with the Control Plane CIoT 5GS Optimisation indication. -/
@[req "REQ-24501-5.4.5.2.4-011"]
def markCpCiot (o : AmfOut) : AmfOut :=
  match o.disp with
  | .forward f => { o with disp := .forward { f with smf := f.smf.map fun s => { s with cpCiot := true } } }
  | _ => o

/-- The AMF handling of a UL NAS TRANSPORT carrying N1 SM information. -/
def n1Handle (cfg : AmfCfg) (c : AmfCtx) (m : UlNasTransport) : AmfOut :=
  match n1Early cfg c m with
  | some r => reply r.1 m r.2
  | none =>
  match n1Abnormal cfg c m with
  | some n => reply n m (backoffFor cfg c n)
  | none =>
    let o := forwardFailure cfg c m
      (if m.info.oldPsi.isSome then routeOld cfg c m
       else if c.hasCtxPsi then routeWithCtx cfg c m else routeFresh cfg c m)
    if m.info.requestType == some .initialRequest && cfg.ciotProceedWithCp &&
        c.nbN1 && c.prefersUpCiot && c.networkAcceptedUpCiot && c.upSessionsAtMax then
      markCpCiot o else o

/-! ## AMF: other payload types -/

def fwd (t : Target) (m : UlNasTransport) : Disp :=
  .forward { target := t, payloadType := m.payloadType, content := m.payload.encode,
             routing := m.additionalInfo, pru := m.pru }

def abortOut : AmfOut := { disp := .abort }

/-- Handling of a single (not "Multiple payloads") payload that is not N1 SM information. -/
@[req "REQ-24501-5.4.5.2.3-046" "REQ-24501-5.4.5.2.3-047" "REQ-24501-5.4.5.2.3-048"
  "REQ-24501-5.4.5.2.3-049" "REQ-24501-5.4.5.2.3-050" "REQ-24501-5.4.5.2.3-051"
  "REQ-24501-5.4.5.2.3-052" "REQ-24501-5.4.5.2.3-053" "REQ-24501-5.4.5.2.3-054"
  "REQ-24501-5.4.5.2.3-055" "REQ-24501-5.4.5.2.3-056" "REQ-24501-5.4.5.2.3-057"
  "REQ-24501-5.4.5.2.3-058" "REQ-24501-5.4.5.2.4-013" "REQ-24501-5.4.5.2.4-016"
  "REQ-24501-5.4.5.2.5-043" "REQ-24501-5.4.5.2.5-044" "REQ-24501-5.4.5.2.5-045"
  "REQ-24501-5.4.5.2.5-046" "REQ-24501-5.4.5.2.5-047" "REQ-24501-5.4.5.2.5-048"
  "REQ-24501-5.4.5.2.5-049" "REQ-24501-5.4.5.2.5-050" "REQ-24501-5.4.5.2.5-051"]
def otherHandle (cfg : AmfCfg) (c : AmfCtx) (m : UlNasTransport) : AmfOut :=
  match m.payloadType with
  | .sms =>
    if c.t3447Block || !c.smsfAddress || !c.smsfForwardOk || c.satelliteNotAllowed then abortOut
    else { disp := fwd .smsf m }
  | .lpp | .slpp =>
    if c.t3447Block || m.additionalInfo.isNone || !c.lmfForwardOk || c.satelliteNotAllowed
    then abortOut else { disp := fwd .lmf m }
  | .uppCmi =>
    if (c.t3447Block && !c.supportsServiceGapControl) || c.satelliteNotAllowed ||
        (m.additionalInfo.isSome && !(c.uppForwardOk && c.lmfForwardOk)) then abortOut
    else if m.additionalInfo.isNone then { disp := fwd .locationApp m } else { disp := fwd .lmf m }
  | .sorTransparent =>
    if c.satelliteNotAllowed then abortOut else { disp := fwd .udm m }
  | .ueParametersUpdate =>
    if c.satelliteNotAllowed then abortOut else { disp := fwd .udm m }
  | .uePolicy =>
    if !c.pcfAddress || !c.pcfForwardOk || c.satelliteNotAllowed then abortOut
    else { disp := fwd .pcf m }
  | .locationServices =>
    if c.satelliteNotAllowed || (m.additionalInfo.isSome && !c.lmfForwardOk) ||
        (m.pru == some true && !c.validPruSubscription) then abortOut
    else if m.additionalInfo.isNone then { disp := fwd .locationApp m }
    else
      { disp := .forward { target := .lmf, payloadType := m.payloadType, content := m.payload.encode,
                           routing := m.additionalInfo, pru := m.pru, selectedLmf := m.pru == some true } }
  | .ciotUserData =>
    if c.t3447Block && !c.supportsServiceGapControl then
      reply (.congestion .t3447) m (some (t3447Backoff c))
    else if c.t3447Block && c.supportsServiceGapControl then reply .ciotRouting m
    else if !c.hasCtxPsi || c.ciotForwardOk == false then
      (if cfg.replyCiotOnRoutingFailure then reply .ciotRouting m else abortOut)
    else
      { pre :=
          (match m.releaseAssistance with
           | some .noFurtherTransmission => if c.downlinkPending then [] else [.releaseN1Now]
           | some .singleDownlink => if c.downlinkPending then [] else [.releaseN1AtNextDownlink]
           | _ => []),
        disp := .forward { target := .smf, payloadType := .ciotUserData, content := m.payload.encode,
                           smf := some { msg := m.payload.encode, info := m.info } } }
  | .serviceLevelAa =>
    if c.satelliteNotAllowed then abortOut
    else if c.serviceLevelDeviceIdPresent then
      (if c.serviceLevelDeviceIdIsCaa then { disp := fwd .uasNf m } else abortOut)
    else if c.caaUavIdInContext then { disp := fwd .uasNf m }
    else abortOut
  | _ => abortOut

/-- A single payload. -/
def handleSingle (cfg : AmfCfg) (c : AmfCtx) (m : UlNasTransport) : AmfOut :=
  match m.payloadType with
  | .n1SmInformation => n1Handle cfg c m
  | _ => otherHandle cfg c m

/-- The AMF handling of a UL NAS TRANSPORT: one `AmfOut` per payload. For "Multiple payloads"
the AMF decodes the entries and handles each one as a single payload with its optional IEs
(clause 5.4.5.2.3 case k); a malformed container is aborted. -/
def amfHandle (cfg : AmfCfg) (c : AmfCtx) (m : UlNasTransport) : List AmfOut :=
  match m.payloadType, m.payload with
  | .multiplePayloads, .multiple es => es.map fun e => handleSingle cfg c (UlNasTransport.ofEntry e)
  | .multiplePayloads, _ => [abortOut]
  | _, _ => [handleSingle cfg c m]

end FiveGLean.TS24501.MM.Transport
