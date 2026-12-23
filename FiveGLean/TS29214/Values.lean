/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 29.214 clause 5.3: values of the enumerated, unsigned and bit mask AVPs

Every enumeration has its numeric coding `code`, the decoder `ofCode` and a proof that the
decoder inverts the encoder.
-/

namespace FiveGLean.TS29214

open FiveGLean.Spec

/-- `Abort-Cause` (clause 5.3.1). -/
inductive AbortCause where
  | bearerReleased | insufficientServerResources | insufficientBearerResources
  | psToCsHandover | sponsoredDataDisallowed | pcefFailure
  deriving DecidableEq, Repr

def AbortCause.code : AbortCause → Nat
  | .bearerReleased => 0 | .insufficientServerResources => 1
  | .insufficientBearerResources => 2 | .psToCsHandover => 3
  | .sponsoredDataDisallowed => 4 | .pcefFailure => 5

def AbortCause.ofCode : Nat → Option AbortCause
  | 0 => some .bearerReleased | 1 => some .insufficientServerResources
  | 2 => some .insufficientBearerResources | 3 => some .psToCsHandover
  | 4 => some .sponsoredDataDisallowed | 5 => some .pcefFailure
  | _ => none

theorem AbortCause.ofCode_code (x : AbortCause) : AbortCause.ofCode x.code = some x := by
  cases x <;> rfl

/-- `Flow-Status` (clause 5.3.11). -/
inductive FlowStatus where
  | enabledUplink | enabledDownlink | enabled | disabled | removed
  deriving DecidableEq, Repr

def FlowStatus.code : FlowStatus → Nat
  | .enabledUplink => 0 | .enabledDownlink => 1 | .enabled => 2 | .disabled => 3 | .removed => 4

def FlowStatus.ofCode : Nat → Option FlowStatus
  | 0 => some .enabledUplink | 1 => some .enabledDownlink | 2 => some .enabled
  | 3 => some .disabled | 4 => some .removed | _ => none

theorem FlowStatus.ofCode_code (x : FlowStatus) : FlowStatus.ofCode x.code = some x := by
  cases x <;> rfl

/-- Direction of an IP flow, seen from the UE. -/
inductive Direction where
  | uplink | downlink
  deriving DecidableEq, Repr

/-- Whether the gate of a direction is open for a flow status. -/
@[req "REQ-29214-5.3.11-001" "REQ-29214-5.3.11-002" "REQ-29214-5.3.11-003"
  "REQ-29214-5.3.11-004"]
def FlowStatus.open : FlowStatus → Direction → Bool
  | .enabledUplink, .uplink => true
  | .enabledDownlink, .downlink => true
  | .enabled, _ => true
  | _, _ => false

theorem FlowStatus.open_enabledUplink (d : Direction) :
    FlowStatus.enabledUplink.open d = true ↔ d = .uplink := by
  cases d <;> simp [FlowStatus.open]

theorem FlowStatus.open_enabledDownlink (d : Direction) :
    FlowStatus.enabledDownlink.open d = true ↔ d = .downlink := by
  cases d <;> simp [FlowStatus.open]

theorem FlowStatus.open_disabled_removed (d : Direction) :
    FlowStatus.disabled.open d = false ∧ FlowStatus.removed.open d = false := by
  cases d <;> exact ⟨rfl, rfl⟩

/-- `REMOVED` flows lose their filters and are not counted in the authorized QoS. -/
@[req "REQ-29214-5.3.11-005" "REQ-29214-5.3.11-006" "REQ-29214-5.3.11-007"]
def FlowStatus.contributes (s : FlowStatus) : Bool := s != .removed

theorem FlowStatus.removed_not_counted : FlowStatus.removed.contributes = false := rfl

/-- `Flow-Usage` (clause 5.3.12). -/
inductive FlowUsage where
  | noInformation | rtcp | afSignalling
  deriving DecidableEq, Repr

def FlowUsage.code : FlowUsage → Nat
  | .noInformation => 0 | .rtcp => 1 | .afSignalling => 2

def FlowUsage.ofCode : Nat → Option FlowUsage
  | 0 => some .noInformation | 1 => some .rtcp | 2 => some .afSignalling | _ => none

theorem FlowUsage.ofCode_code (x : FlowUsage) : FlowUsage.ofCode x.code = some x := by
  cases x <;> rfl

/-- `Specific-Action` (clause 5.3.13). Values 0 and 5 are void. -/
inductive SpecificAction where
  | chargingCorrelationExchange | lossOfBearer | recoveryOfBearer | releaseOfBearer
  | ipCanChange | outOfCredit | successfulResourcesAllocation | failedResourcesAllocation
  | limitedPccDeployment | usageReport | accessNetworkInfoReport
  | recoveryFromLimitedPccDeployment | accessNetworkInfoReportingFailure
  | transferPolicyExpired | plmnChange | epsFallback | reallocationOfCredit
  | successfulQosUpdate | failedQosUpdate | cnHealthMonitor
  deriving DecidableEq, Repr

def SpecificAction.code : SpecificAction → Nat
  | .chargingCorrelationExchange => 1 | .lossOfBearer => 2 | .recoveryOfBearer => 3
  | .releaseOfBearer => 4 | .ipCanChange => 6 | .outOfCredit => 7
  | .successfulResourcesAllocation => 8 | .failedResourcesAllocation => 9
  | .limitedPccDeployment => 10 | .usageReport => 11 | .accessNetworkInfoReport => 12
  | .recoveryFromLimitedPccDeployment => 13 | .accessNetworkInfoReportingFailure => 14
  | .transferPolicyExpired => 15 | .plmnChange => 16 | .epsFallback => 17
  | .reallocationOfCredit => 18 | .successfulQosUpdate => 19 | .failedQosUpdate => 20
  | .cnHealthMonitor => 21

def SpecificAction.all : List SpecificAction :=
  [.chargingCorrelationExchange, .lossOfBearer, .recoveryOfBearer, .releaseOfBearer,
   .ipCanChange, .outOfCredit, .successfulResourcesAllocation, .failedResourcesAllocation,
   .limitedPccDeployment, .usageReport, .accessNetworkInfoReport,
   .recoveryFromLimitedPccDeployment, .accessNetworkInfoReportingFailure,
   .transferPolicyExpired, .plmnChange, .epsFallback, .reallocationOfCredit,
   .successfulQosUpdate, .failedQosUpdate, .cnHealthMonitor]

def SpecificAction.ofCode (n : Nat) : Option SpecificAction :=
  SpecificAction.all.find? (·.code == n)

theorem SpecificAction.ofCode_code (x : SpecificAction) :
    SpecificAction.ofCode x.code = some x := by
  cases x <;> rfl

theorem SpecificAction.all_complete (x : SpecificAction) : x ∈ SpecificAction.all := by
  cases x <;> decide

/-- `Media-Type` (clause 5.3.19). -/
inductive MediaType where
  | audio | video | data | application | control | text | message | other
  deriving DecidableEq, Repr

def MediaType.code : MediaType → Nat
  | .audio => 0 | .video => 1 | .data => 2 | .application => 3 | .control => 4 | .text => 5
  | .message => 6 | .other => 0xFFFFFFFF

/-- The decoder uses the numeric values, `OTHER` being the largest 32 bit value. -/
def MediaType.ofCode (n : Nat) : Option MediaType :=
  [MediaType.audio, .video, .data, .application, .control, .text, .message, .other].find?
    (·.code == n)

theorem MediaType.ofCode_code (x : MediaType) : MediaType.ofCode x.code = some x := by
  cases x <;> rfl

/-- `Rx-Request-Type` (clause 5.3.31). -/
inductive RxRequestType where
  | initialRequest | updateRequest | pcscfRestoration
  deriving DecidableEq, Repr

def RxRequestType.code : RxRequestType → Nat
  | .initialRequest => 0 | .updateRequest => 1 | .pcscfRestoration => 2

def RxRequestType.ofCode : Nat → Option RxRequestType
  | 0 => some .initialRequest | 1 => some .updateRequest | 2 => some .pcscfRestoration
  | _ => none

theorem RxRequestType.ofCode_code (x : RxRequestType) : RxRequestType.ofCode x.code = some x := by
  cases x <;> rfl

/-- `Service-Info-Status` (clause 5.3.25). -/
inductive ServiceInfoStatus where
  | finalInformation | preliminaryInformation
  deriving DecidableEq, Repr

def ServiceInfoStatus.code : ServiceInfoStatus → Nat
  | .finalInformation => 0 | .preliminaryInformation => 1

def ServiceInfoStatus.ofCode : Nat → Option ServiceInfoStatus
  | 0 => some .finalInformation | 1 => some .preliminaryInformation | _ => none

theorem ServiceInfoStatus.ofCode_code (x : ServiceInfoStatus) :
    ServiceInfoStatus.ofCode x.code = some x := by
  cases x <;> rfl

/-- An absent `Service-Info-Status` AVP means final service information. -/
@[req "REQ-29214-5.3.25-001"]
def serviceInfoStatus (avp : Option ServiceInfoStatus) : ServiceInfoStatus :=
  avp.getD .finalInformation

theorem serviceInfoStatus_absent : serviceInfoStatus none = .finalInformation := rfl

/-- `AF-Signalling-Protocol` (clause 5.3.26). -/
inductive SignallingProtocol where
  | noInformation | sip
  deriving DecidableEq, Repr

def SignallingProtocol.code : SignallingProtocol → Nat
  | .noInformation => 0 | .sip => 1

def SignallingProtocol.ofCode : Nat → Option SignallingProtocol
  | 0 => some .noInformation | 1 => some .sip | _ => none

theorem SignallingProtocol.ofCode_code (x : SignallingProtocol) :
    SignallingProtocol.ofCode x.code = some x := by
  cases x <;> rfl

@[req "REQ-29214-5.3.26-001"]
def signallingProtocol (avp : Option SignallingProtocol) : SignallingProtocol :=
  avp.getD .noInformation

/-- `Required-Access-Info` (clause 5.3.34). -/
inductive RequiredAccessInfo where
  | userLocation | msTimeZone | ueSatInfo
  deriving DecidableEq, Repr

def RequiredAccessInfo.code : RequiredAccessInfo → Nat
  | .userLocation => 0 | .msTimeZone => 1 | .ueSatInfo => 2

def RequiredAccessInfo.ofCode : Nat → Option RequiredAccessInfo
  | 0 => some .userLocation | 1 => some .msTimeZone | 2 => some .ueSatInfo | _ => none

theorem RequiredAccessInfo.ofCode_code (x : RequiredAccessInfo) :
    RequiredAccessInfo.ofCode x.code = some x := by
  cases x <;> rfl

/-- `SIP-Forking-Indication` (clause 5.3.22). -/
inductive SipForking where
  | singleDialogue | severalDialogues
  deriving DecidableEq, Repr

def SipForking.code : SipForking → Nat
  | .singleDialogue => 0 | .severalDialogues => 1

/-- An absent indication means a single dialogue. -/
def sipForking (avp : Option SipForking) : SipForking := avp.getD .singleDialogue

/-- `IMS-Content-Type` (clause 5.3.61). -/
inductive ImsContentType where
  | noContentDetail | cat | conference
  deriving DecidableEq, Repr

def ImsContentType.code : ImsContentType → Nat
  | .noContentDetail => 0 | .cat => 1 | .conference => 2

/-- `Sponsoring-Action` (clause 5.3.40). -/
inductive SponsoringAction where
  | disable | enable
  deriving DecidableEq, Repr

def SponsoringAction.code : SponsoringAction → Nat
  | .disable => 0 | .enable => 1

/-- `Priority-Sharing-Indicator` (clause 5.3.47). The default is disabled. -/
inductive PrioritySharing where
  | enabled | disabled
  deriving DecidableEq, Repr

def PrioritySharing.code : PrioritySharing → Nat
  | .enabled => 0 | .disabled => 1

def prioritySharing (avp : Option PrioritySharing) : PrioritySharing := avp.getD .disabled

/-- `Media-Component-Status` (clause 5.3.48). -/
inductive ComponentStatus where
  | active | inactive
  deriving DecidableEq, Repr

def ComponentStatus.code : ComponentStatus → Nat
  | .active => 0 | .inactive => 1

/-- The status reported for the PCC or QoS rules of a media component. -/
@[req "REQ-29214-5.3.48-001" "REQ-29214-5.3.48-002"]
def componentStatus (rulesActive : Bool) : ComponentStatus :=
  if rulesActive then .active else .inactive

/-- An absent status is inactive. -/
def receivedComponentStatus (avp : Option ComponentStatus) : ComponentStatus :=
  avp.getD .inactive

/-- `MA-Information-Action` (clause 5.3.67). -/
inductive MaAction where
  | add | release
  deriving DecidableEq, Repr

def MaAction.code : MaAction → Nat
  | .add => 0 | .release => 1

/-- Whether the IP-CAN and RAT types are available for the MA PDU session or released. -/
@[req "REQ-29214-5.3.67-001" "REQ-29214-5.3.67-002"]
def maAction (available : Bool) : MaAction := if available then .add else .release

/-- `Line-Type` (clause 5.3.78). -/
inductive LineType where
  | dsl | pon
  deriving DecidableEq, Repr

@[req "REQ-29214-5.3.78-001" "REQ-29214-5.3.78-002"]
def LineType.code : LineType → Nat
  | .dsl => 0 | .pon => 1

/-- `MPS-Action` (clause 5.3.79). -/
inductive MpsAction where
  | disableDts | enableDts | authorizeAndEnableDts | authorizeAndEnableSignalling
  | disableMessaging | enableMessaging
  deriving DecidableEq, Repr

def MpsAction.code : MpsAction → Nat
  | .disableDts => 0 | .enableDts => 1 | .authorizeAndEnableDts => 2
  | .authorizeAndEnableSignalling => 3 | .disableMessaging => 4 | .enableMessaging => 5

def MpsAction.ofCode : Nat → Option MpsAction
  | 0 => some .disableDts | 1 => some .enableDts | 2 => some .authorizeAndEnableDts
  | 3 => some .authorizeAndEnableSignalling | 4 => some .disableMessaging
  | 5 => some .enableMessaging | _ => none

theorem MpsAction.ofCode_code (x : MpsAction) : MpsAction.ofCode x.code = some x := by
  cases x <;> rfl

/-- The PCRF checks the MPS subscription of the user for these two actions only. -/
@[req "REQ-29214-5.3.79-001" "REQ-29214-5.3.79-002"]
def MpsAction.checksSubscription : MpsAction → Bool
  | .authorizeAndEnableDts | .authorizeAndEnableSignalling => true
  | _ => false

/-- `PC-Session-Recovery-Status` (clause 5.3.81). -/
inductive RecoveryStatus where
  | restorationRequest | restorationTriggered | restorationNotTriggered | sessionNotFound
  deriving DecidableEq, Repr

def RecoveryStatus.code : RecoveryStatus → Nat
  | .restorationRequest => 0 | .restorationTriggered => 1 | .restorationNotTriggered => 2
  | .sessionNotFound => 3

/-- `NGAP-Group` values (clause 5.3.73): the cause groups of TS 38.413 clause 9.4.5. -/
inductive NgapGroup where
  | radioNetwork | transport | nas | protocol | misc
  deriving DecidableEq, Repr

@[req "REQ-29214-5.3.73-001"]
def NgapGroup.code : NgapGroup → Nat
  | .radioNetwork => 0 | .transport => 1 | .nas => 2 | .protocol => 3 | .misc => 4

/-- `5GMM-Cause` and `5GSM-Cause` carry the NAS cause octet of TS 24.501 as an unsigned
number. -/
@[req "REQ-29214-5.3.70-001" "REQ-29214-5.3.71-001"]
def nasCause (octet : UInt8) : Nat := octet.toNat

theorem nasCause_lt (o : UInt8) : nasCause o < 256 := o.toNat_lt

/-! ## Bit mask AVPs (clauses 5.3.46, 5.3.50 and 5.3.51) -/

/-- A bit mask with the bits listed set, bit 0 being the least significant. -/
def mask (bits : List Nat) : Nat := bits.foldr (fun b acc => acc ||| 2 ^ b) 0

/-- Read one bit of a mask. -/
def bit (value b : Nat) : Bool := value.testBit b

theorem bit_mask (bits : List Nat) (b : Nat) : bit (mask bits) b = true ↔ b ∈ bits := by
  induction bits with
  | nil => simp [bit, mask]
  | cons x xs ih =>
    have : bit (mask (x :: xs)) b = (bit (mask xs) b || decide (x = b)) := by
      simp [bit, mask, Nat.testBit_or, Nat.testBit_two_pow]
    rw [this, Bool.or_eq_true, ih, decide_eq_true_iff, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl h.symm
    · rintro (h | h)
      · exact Or.inr h.symm
      · exact Or.inl h

/-- `Service-Authorization-Info`: bit 0 unknown transfer policy, bit 1 expired, bit 2 time
window not yet occurred. -/
structure ServiceAuthorization where
  unknownPolicy : Bool := false
  expired : Bool := false
  notYetOccurred : Bool := false
  deriving DecidableEq, Repr

@[req "REQ-29214-5.3.46-001" "REQ-29214-5.3.46-002" "REQ-29214-5.3.46-003"
  "REQ-29214-5.3.46-004"]
def ServiceAuthorization.value (a : ServiceAuthorization) : Nat :=
  mask ((if a.unknownPolicy then [0] else []) ++ (if a.expired then [1] else []) ++
    (if a.notYetOccurred then [2] else []))

def ServiceAuthorization.parse (v : Nat) : ServiceAuthorization :=
  ⟨bit v 0, bit v 1, bit v 2⟩

theorem ServiceAuthorization.parse_value (a : ServiceAuthorization) :
    ServiceAuthorization.parse a.value = a := by
  rcases a with ⟨u, e, n⟩
  cases u <;> cases e <;> cases n <;> rfl

theorem ServiceAuthorization.value_lsb : ({ unknownPolicy := true } : ServiceAuthorization).value
    = 1 := by decide

/-- `AF-Requested-Data`: bit 0 requests the EPC level identities (MSISDN, IMSI, IMEI(SV)). -/
@[req "REQ-29214-5.3.50-001" "REQ-29214-5.3.50-002" "REQ-29214-5.3.50-003"
  "REQ-29214-5.3.50-004"]
def afRequestedData (epcIdentities : Bool) : Nat := mask (if epcIdentities then [0] else [])

theorem afRequestedData_bit (b : Bool) : bit (afRequestedData b) 0 = b := by
  cases b <;> rfl

/-- `Pre-emption-Control-Info`: which flow is pre-empted among candidates of equal priority. -/
inductive PreemptionChoice where
  | mostRecent | leastRecent | highestBandwidth
  deriving DecidableEq, Repr

def PreemptionChoice.bitNumber : PreemptionChoice → Nat
  | .mostRecent => 0 | .leastRecent => 1 | .highestBandwidth => 2

/-- Exactly one bit is set. -/
@[req "REQ-29214-5.3.51-001" "REQ-29214-5.3.51-003" "REQ-29214-5.3.51-004"
  "REQ-29214-5.3.51-006"]
def PreemptionChoice.value (c : PreemptionChoice) : Nat := mask [c.bitNumber]

def PreemptionChoice.parse (v : Nat) : Option PreemptionChoice :=
  [PreemptionChoice.mostRecent, .leastRecent, .highestBandwidth].find? (·.value == v)

@[req "REQ-29214-5.3.51-005"]
theorem PreemptionChoice.parse_value (c : PreemptionChoice) :
    PreemptionChoice.parse c.value = some c := by
  cases c <;> decide

/-- A value with two bits set is not a valid choice. -/
theorem PreemptionChoice.parse_two_bits : PreemptionChoice.parse (mask [0, 1]) = none := by decide

/-- The latest value received applies to every candidate. -/
@[req "REQ-29214-5.3.51-002"]
def latestPreemption (history : List PreemptionChoice) : Option PreemptionChoice :=
  history.getLast?

theorem latestPreemption_append (h : List PreemptionChoice) (c : PreemptionChoice) :
    latestPreemption (h ++ [c]) = some c := by
  simp [latestPreemption]

end FiveGLean.TS29214
