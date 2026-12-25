/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23502.Non3gppAccess
import FiveGLean.TS23502.Nsac

/-!
# TS 23.502: trusted non-3GPP access (clauses 4.12.8 and 4.12a)

The converted specification numbers the requirements of clause 4.12a under the
clause identifier `4.12.8`. The module covers mobility to a geographically
selected AMF, registration through the TNGF, the procedures reusing the
untrusted ones with substitutions, QoS over Child SAs and the devices without 5G
NAS behind a TWIF.
-/

namespace FiveGLean.TS23502.Trusted

open FiveGLean.Spec

/-- After moving to the geographically selected AMF the Registration Accept
carries the new 5G-GUTI for both registration contexts. -/
@[req "REQ-23502-4.12.8-002"]
def afterAmfChange (newGuti : Nat) (activate : List Nat) : Nat × Nat × List Nat :=
  (newGuti, newGuti, activate)

/-- During that mobility the UE may activate PDU Sessions over non-3GPP access: each chosen
session, which was not yet active, becomes active on that access. -/
@[req "REQ-23502-4.12.8-001"]
def activateSessions (chosen : List Nat) (active : List (Nat × Nsac.AccessType)) :
    List (Nat × Nsac.AccessType) :=
  active ++ (chosen.filter fun s => !(active.map (·.1)).contains s).map
    fun s => (s, .nonThreeGpp)

/-- Layer-2 technology of the access. -/
inductive AccessLink where
  | ieee80211
  | ppp
  | ethernet
  /-- Any other type of non-3GPP access. -/
  | other
  deriving DecidableEq, Repr

/-- Whether the layer-2 connection step is run: types of access other than IEEE 802.11 and PPP,
Ethernet for example, may do without it. -/
@[req "REQ-23502-4.12.8-003"]
def layer2Step (link : AccessLink) (needed : Bool) : Bool :=
  match link with
  | .ieee80211 => true
  | .ppp => true
  | .ethernet => needed
  | .other => needed

/-- Username part of the NAI of the UE. -/
structure NaiUsername where
  name : String
  mpsIndication : Bool
  deriving DecidableEq, Repr

/-- Over WLAN a UE with an MPS subscription indicates it in the NAI username. -/
@[req "REQ-23502-4.12.8-004"]
def naiUsername (name : String) (wlanAccess mpsSubscription : Bool) : NaiUsername :=
  ⟨name, wlanAccess && mpsSubscription⟩

/-- A 5G-RG acting as TNAP may provide its civic address in the TNAP
identifier. -/
@[req "REQ-23502-4.12.8-005"]
def tnapIdentifier (bssid : Nat) (rgActsAsTnap : Bool) (civic : Option Nat) :
    Nat × Option Nat :=
  (bssid, if rgActsAsTnap then civic else none)

/-- AN parameters of the trusted registration. -/
structure AnParameters where
  requestedNssai : List Nat
  ueId : Option Nat
  onboarding : Bool
  sliceSelection : Bool
  deriving DecidableEq, Repr

/-- The UE includes the Requested NSSAI in the AN parameters only when
allowed. -/
@[req "REQ-23502-4.12.8-007"]
def anParameters (nssaiAllowed : Bool) (nssai : List Nat) (guti : Option Nat)
    (onboarding slices : Bool) : AnParameters :=
  ⟨if nssaiAllowed then nssai else [], guti, onboarding, slices⟩

/-- Indication in the registration request. -/
inductive TrustedRegistrationContent where
  | sliceBasedTngfSelection
  deriving DecidableEq, Repr

/-- A UE that supports the Extended WLANSP rule may indicate support of slice
based TNGF selection. -/
@[req "REQ-23502-4.12.8-006"]
def tngfSelectionIndication (supportsExtendedWlansp indicate : Bool) :
    List TrustedRegistrationContent :=
  if supportsExtendedWlansp && indicate then [.sliceBasedTngfSelection] else []

/-- UE Id of the AN parameters. -/
inductive UeId where
  | guti (value : Nat)
  | suci (value : Nat)
  deriving DecidableEq, Repr

/-- The AN parameters carry a UE Id, a 5G-GUTI from an earlier registration in the
same PLMN or SNPN when the UE has one. -/
@[req "REQ-23502-4.12.8-008"]
def anUeId (gutiOfSameNetwork : Option Nat) (suci : Nat) : UeId :=
  match gutiOfSameNetwork with
  | some g => .guti g
  | none => .suci suci

/-- Indication of the AN parameters. -/
inductive AnIndication where
  | onboarding
  deriving DecidableEq, Repr

/-- A UE in SNPN access mode on Yt that registers for onboarding says so in the
AN parameters. -/
@[req "REQ-23502-4.12.8-009"]
def anOnboarding (snpnAccessMode onboardingRegistration : Bool) : List AnIndication :=
  if snpnAccessMode && onboardingRegistration then [.onboarding] else []

/-- EAP message of the TNGF to the UE. -/
inductive TngfEapMessage where
  | request5gNotification (tngfAddress : Nat)
  | eapSuccess
  deriving DecidableEq, Repr

/-- With the TNGF key from the AMF the TNGF sends an EAP-Request/5G-Notification
with the TNGF Contact Info holding its IP address. -/
@[req "REQ-23502-4.12.8-010"]
def onTngfKey (keyReceived : Bool) (tngfAddress : Nat) : Option TngfEapMessage :=
  if keyReceived then some (.request5gNotification tngfAddress) else none

/-- On the EAP-Response/5G-Notification the TNGF sends the EAP-Success. -/
@[req "REQ-23502-4.12.8-011"]
def onNotificationResponse (received : Bool) : Option TngfEapMessage :=
  if received then some .eapSuccess else none

/-- The IKEv2 identity should be the UE Id of the AN parameters. -/
@[req "REQ-23502-4.12.8-012"]
def identityConsistent (anId ikeId : Nat) : Bool := anId == ikeId

/-- Every IP packet over the signalling IPsec SA is marked with the DSCP value the
TNGF gave. -/
@[req "REQ-23502-4.12.8-013"]
def markSignalling (dscp : Nat) (packet : Untrusted.IpPacket) : Untrusted.IpPacket :=
  Untrusted.markPacket (some dscp) packet

/-- The UE and the TNAP may map the DSCP value to a QoS level of the access
network. -/
@[req "REQ-23502-4.12.8-014"]
def mapAccessLevel (apply : Bool) (dscp : Nat) (levelOf : Nat → Nat) : Option Nat :=
  if apply then some (levelOf dscp) else none

/-- Right after the signalling SA the UE sets up TCP to the NAS_IP_ADDRESS and
port of step 13c. -/
@[req "REQ-23502-4.12.8-015"]
def tcpAfterSignallingSa (sa : Untrusted.SignallingSa) (before : Untrusted.UeNwu) :
    Untrusted.UeNwu :=
  Untrusted.onSignallingSaEstablished sa before

/-- NAS packets use the inner address of the UE and the NAS address, in each
direction. -/
@[req "REQ-23502-4.12.8-016" "REQ-23502-4.12.8-017"]
def nasPath (inner nasIp : Nat) : (Nat × Nat) × (Nat × Nat) := ((inner, nasIp), (nasIp, inner))

/-- The AMF may trigger a UE policy association that does not exist. -/
@[req "REQ-23502-4.12.8-019"]
def amfActions (allowed supported : List Nat) (changePolicy assocExists trigger : Bool) :
    Bool × Bool :=
  (!(allowed.all supported.contains) && changePolicy, !assocExists && trigger)

/-- The AMF determines the allowed subset of the Requested NSSAI and, if the TNGF
does not serve it, whether its policy asks for another TNGF. -/
@[req "REQ-23502-4.12.8-018"]
def useDifferentTngf (requested subscribed tngfSlices : List Nat)
    (operatorPolicy : List Nat → Bool) : Bool :=
  Untrusted.useDifferentN3iwf requested subscribed tngfSlices operatorPolicy

/-- When the AMF can select a UE PCF with policies for slice specific trusted
access selection, it may establish a UE policy association if none exists. -/
@[req "REQ-23502-4.12.8-020"]
def triggerSliceUePolicy (pcfSelectable suitableExists trigger : Bool) : Bool :=
  Untrusted.triggerSliceUePolicy pcfSelectable suitableExists trigger

/-- Target TNAN information in a Registration Reject. -/
structure TargetTnan where
  ssid : Nat
  tngfId : Option Nat
  deriving DecidableEq, Repr

/-- Registration Reject for an inappropriate TNGF. -/
structure TnanReject where
  target : Option TargetTnan
  deriving DecidableEq, Repr

/-- The AMF may give the target TNAN information, SSID and TNGF ID, in the
Registration Reject. -/
@[req "REQ-23502-4.12.8-021"]
def tnanReject (provide : Bool) (target : TargetTnan) : TnanReject :=
  ⟨if provide then some target else none⟩

/-- A UE that supports it and received a target connects to it; otherwise it may
select again with the updated WLANSP rule. -/
@[req "REQ-23502-4.12.8-022"]
def tnanAfterReject (ueSupports : Bool) (reject : TnanReject) (reselect : Bool)
    (updatedWlansp : List TargetTnan) : Option TargetTnan :=
  if ueSupports && reject.target.isSome then reject.target
  else if reselect then updatedWlansp.head?
  else none

/-- A target with a TNGF ID makes the UE build its NAI from that ID. -/
@[req "REQ-23502-4.12.8-023"]
def naiForTarget (target : TargetTnan) (fromTngfId : Nat → String) (usual : String) : String :=
  match target.tngfId with
  | some id => fromTngfId id
  | none => usual

/-- TNAN selection state of the UE. -/
structure TnanSelection where
  fromReject : Option TargetTnan
  stored : List TargetTnan
  deriving DecidableEq, Repr

/-- The target of a reject serves the next selection only and is never stored. -/
@[req "REQ-23502-4.12.8-024"]
def selectNextTnan (state : TnanSelection) : Option TargetTnan × TnanSelection :=
  (state.fromReject.or state.stored.head?, { state with fromReject := none })

/-- After the selection the target of the reject is gone. -/
theorem selectNextTnan_once (s : TnanSelection) :
    (selectNextTnan s).2.fromReject = none ∧ (selectNextTnan s).2.stored = s.stored :=
  ⟨rfl, rfl⟩

/-- The N2 request that gives the TNGF its key in an emergency registration. -/
structure TngfContextSetup where
  tngfKey : List UInt8
  deriving DecidableEq, Repr

/-- Emergency registration over trusted access follows the untrusted procedure, the TNGF and the
TNGF key taking the place of the N3IWF and its key: authentication may be skipped or fail, and a
registration that goes on gives the TNGF the derived key, or a created one without
authentication. -/
@[req "REQ-23502-4.12.8-025"]
def trustedEmergencyRegistration (configuredUnauthenticated emergencyType skip authSucceeds : Bool)
    (derivedTngfKey createdTngfKey : List UInt8) : Option TngfContextSetup :=
  let security := Untrusted.emergencySecurity configuredUnauthenticated emergencyType skip
    authSucceeds
  if security.2 then
    some ⟨(Untrusted.emergencyContextSetup (security.1 && authSucceeds) derivedTngfKey
      createdTngfKey).n3iwfKey⟩
  else none

/-- What starts a deregistration over trusted access. -/
inductive DeregistrationTrigger where
  | ueInitiated
  | networkInitiated
  deriving DecidableEq, Repr

/-- The steps of the deregistration over trusted access. -/
inductive DeregistrationStep where
  | deregistrationExchange (trigger : DeregistrationTrigger)
  | amfToTngfContextReleaseCommand
  | tngfToUeIkeDelete
  | ueToTngfIkeDeleteResponse
  | tngfToAmfContextReleaseComplete
  deriving DecidableEq, Repr

/-- Deregistration over trusted access runs the steps of the untrusted procedure, for a UE or a
network initiated deregistration, with the TNGF in place of the N3IWF. -/
@[req "REQ-23502-4.12.8-029"]
def trustedDeregistration (trigger : DeregistrationTrigger) : List DeregistrationStep :=
  [.deregistrationExchange trigger, .amfToTngfContextReleaseCommand, .tngfToUeIkeDelete,
    .ueToTngfIkeDeleteResponse, .tngfToAmfContextReleaseComplete]

/-- The Service Request over trusted access follows the untrusted one. -/
@[req "REQ-23502-4.12.8-033"]
def serviceRequestScope (state : Untrusted.CmState) (associated requested : List Nat) :
    Untrusted.ServiceRequestScope :=
  Untrusted.serviceRequestScope state associated requested

/-- After registering over trusted access the UE may request a PDU Session with
the message of the untrusted procedure. -/
@[req "REQ-23502-4.12.8-041"]
def establishmentRequest (registered request : Bool) (content : List UInt8) :
    Option Untrusted.UeSmMessage :=
  if registered && request then some (Untrusted.ueSmMessage .establishment content) else none

/-- Connection that carries the user plane of a trusted access. -/
inductive TrustedUserPlane where
  | ikeCreateChildSa
  | ytConnection
  deriving DecidableEq, Repr

/-- The user plane to the TNGF is set up with an IKEv2 Create_Child_SA exchange; a
device behind a TWIF uses its Yt' connection instead. -/
@[req "REQ-23502-4.12.8-036" "REQ-23502-4.12.8-097"]
def trustedUserPlane (behindTwif : Bool) : TrustedUserPlane :=
  if behindTwif then .ytConnection else .ikeCreateChildSa

/-- A UE that reserved resources with the QoS information releases them. -/
@[req "REQ-23502-4.12.8-032"]
def releaseReserved (reserved : List Nat) (_released : Nat) : List Nat := reserved.filter fun _ => false

/-- N3 termination of a gateway. -/
inductive N3Termination where
  | fqdn (name : String)
  | ipAddress (address : Nat)
  deriving DecidableEq, Repr

/-- N2 Uplink NAS Transport with the optional gateway identities and the ULI. -/
structure UplinkNasTransport where
  nas : List UInt8
  identities : Option (List N3Termination)
  uli : Nat
  deriving DecidableEq, Repr

/-- The TNGF may send the AMF a TNGF Identities parameter listing its N3
terminations in an N2 Uplink NAS Transport. -/
@[req "REQ-23502-4.12.8-043" "REQ-23502-4.12.8-044"]
def tngfUplink (sendIdentities : Bool) (nas : List UInt8) (n3Terminations : List N3Termination)
    (uli : Nat) : UplinkNasTransport :=
  ⟨nas, if sendIdentities then some n3Terminations else none, uli⟩

/-- What the AMF passes to the SMF. -/
structure SmfContextRequest where
  gatewayIdentities : Option (List N3Termination)
  uli : Nat
  deriving DecidableEq, Repr

/-- The AMF forwards received TNGF identities to the SMF for UPF selection. -/
@[req "REQ-23502-4.12.8-045"]
def forwardToSmf (received : UplinkNasTransport) : SmfContextRequest :=
  ⟨received.identities, received.uli⟩

/-- What the SMF reports to the PCF about the location of the UE. -/
structure SmfToPcfLocationReport where
  uli : Nat
  deriving DecidableEq, Repr

/-- The ULI from the TNGF goes to the SMF, which propagates it to the PCF. -/
@[req "REQ-23502-4.12.8-046"]
def uliForPcf (received : UplinkNasTransport) : SmfToPcfLocationReport :=
  ⟨(forwardToSmf received).uli⟩

/-- Identities the TWIF may send to the AMF in the N2 Uplink NAS Transport. -/
@[req "REQ-23502-4.12.8-082"]
def twifUplink (sendIdentities : Bool) (nas : List UInt8) (n3Terminations : List N3Termination)
    (uli : Nat) : UplinkNasTransport :=
  tngfUplink sendIdentities nas n3Terminations uli

/-- The AMF forwards the TWIF identities to the SMF in
Nsmf_PDUSession_CreateSMContext. -/
@[req "REQ-23502-4.12.8-083"]
def createSmContextWithTwif (received : UplinkNasTransport) : SmfContextRequest :=
  forwardToSmf received

/-- The SMF may use the identities to select a local UPF that reaches one of the
terminations. -/
@[req "REQ-23502-4.12.8-084"]
def selectLocalUpf (use : Bool) (request : SmfContextRequest)
    (upfs : List (Nat × List N3Termination)) : Option Nat :=
  if use then
    (upfs.find? fun u => (request.gatewayIdentities.getD []).any u.2.contains).map (·.1)
  else none

/-- QoS information of a GBR or non-GBR flow sent with a Child SA request. -/
structure FlowQos where
  qfi : Nat
  dynamic5qi : Bool
  characteristics : Option Nat
  mfbr : Option Nat
  gfbr : Option Nat
  maxLossRate : Option Nat
  notificationControl : Bool
  deriving DecidableEq, Repr

/-- The Additional QoS Information of the flows: Notification Control is not part
of it. -/
@[req "REQ-23502-4.12.8-052"]
def additionalQos (flows : List FlowQos) : List FlowQos :=
  flows.map fun f => { f with notificationControl := false }

/-- IKEv2 request of the TNGF for the QoS flows of a Child SA. -/
structure TngfSaRequest where
  qfis : List Nat
  additionalQosInformation : List FlowQos
  deriving DecidableEq, Repr

/-- The Create_Child_SA request of the TNGF for QoS flows carries the Additional
QoS Information. -/
@[req "REQ-23502-4.12.8-037" "REQ-23502-4.12.8-047" "REQ-23502-4.12.8-061"]
def tngfCreateChildSa (flows : List FlowQos) : TngfSaRequest :=
  ⟨flows.map (·.qfi), additionalQos flows⟩

/-- The Informational request that modifies QoS flows carries the Additional QoS
Information. -/
@[req "REQ-23502-4.12.8-066"]
def tngfModifyChildSa (flows : List FlowQos) : TngfSaRequest :=
  ⟨flows.map (·.qfi), additionalQos flows⟩

/-- QoS characteristics come from N2 for a dynamic 5QI, else from the TNGF
configuration of the standardized 5QI. -/
@[req "REQ-23502-4.12.8-049" "REQ-23502-4.12.8-050" "REQ-23502-4.12.8-053"]
def characteristics (f : FlowQos) (fiveQi : Nat) (configured : Nat → Nat) : Nat :=
  if f.dynamic5qi then f.characteristics.getD (configured fiveQi) else configured fiveQi

/-- The GBR flow information holds MFBR, GFBR and optionally the maximum packet
loss rate. -/
@[req "REQ-23502-4.12.8-051"]
def gbrInfo (f : FlowQos) : Option (Nat × Nat × Option Nat) × Bool :=
  (f.mfbr.bind fun m => f.gfbr.map fun g => (m, g, f.maxLossRate), false)

/-- One entry of the Additional QoS Information. -/
structure QosEntry where
  qfi : Nat
  qosCharacteristics : Nat
  gbrFlowInformation : Option (Nat × Nat × Option Nat)
  deriving DecidableEq, Repr

/-- The information holds the QoS characteristics of the flow, and for a GBR flow
also the GBR QoS Flow Information. -/
@[req "REQ-23502-4.12.8-048"]
def qosEntry (f : FlowQos) (fiveQi : Nat) (configured : Nat → Nat) : QosEntry :=
  ⟨f.qfi, characteristics f fiveQi configured, (gbrInfo f).1⟩

/-- The TNGF may put several GBR flows, or several non-GBR flows, on one Child
SA. -/
@[req "REQ-23502-4.12.8-054"]
def aggregationAllowed (flows : List FlowQos) : Bool :=
  flows.all (·.gfbr.isSome) || flows.all (·.gfbr.isNone)

/-- The UE reserves guaranteed rates and delay bounds from the information. -/
@[req "REQ-23502-4.12.8-055"]
def reserve (info : List FlowQos) : List (Nat × Option Nat) := info.map fun f => (f.qfi, f.gfbr)

/-- Outcome of an IKEv2 request carrying QoS information. -/
inductive Answer where
  | accept
  | reject
  | indicateFailure
  deriving DecidableEq, Repr

/-- A failed reservation rejects a Create Child SA request and is indicated in an
Informational response. -/
@[req "REQ-23502-4.12.8-058" "REQ-23502-4.12.8-062" "REQ-23502-4.12.8-067"]
def answer (createRequest reservationOk : Bool) : Answer :=
  if reservationOk then .accept
  else if createRequest then .reject else .indicateFailure

/-- The network may retry without the QoS information according to operator
policy. -/
@[req "REQ-23502-4.12.8-068" "REQ-23502-4.12.8-063"]
def retry (a : Answer) (operatorRetry : Bool) : Option (Option Nat) :=
  if a != .accept && operatorRetry then some none else none

/-- After the UE rejected a Create Child SA request, the network may, by operator policy,
reattempt to establish the same Child SA without the Additional QoS Information. -/
@[req "REQ-23502-4.12.8-059"]
def reattemptChildSa (operatorRetry : Bool) (a : Answer) (rejected : TngfSaRequest) :
    Option TngfSaRequest :=
  if a == .reject && operatorRetry then some { rejected with additionalQosInformation := [] }
  else none

/-- The TNGF may give an L4S enabled flow a dedicated Child SA. -/
@[req "REQ-23502-4.12.8-056" "REQ-23502-4.12.8-064"]
def tngfL4sSa (l4sEnabled establish : Bool) (session qfi up : Nat) : Option Untrusted.ChildSa :=
  Untrusted.l4sSa l4sEnabled establish session qfi up

/-- The release of a Child SA by the TNGF makes the UE release its resources. -/
@[req "REQ-23502-4.12.8-069"]
def reservations (held : List (Nat × Nat)) (releasedSa : Option Nat) : List (Nat × Nat) :=
  match releasedSa with
  | some sa => held.filter (·.1 != sa)
  | none => held

/-- No reservation survives for a released Child SA. -/
theorem reservations_released (h : List (Nat × Nat)) (sa : Nat) :
    ∀ e ∈ reservations h (some sa), e.1 ≠ sa := by
  intro e he
  simpa [reservations] using (List.mem_filter.mp he).2

/-- The INFORMATIONAL exchange by which the UE deletes one Child SA. -/
structure ChildSaDeletion where
  childSa : Untrusted.ChildSa
  deriving DecidableEq, Repr

/-- A UE that finds the reserved resources of a Child SA released deletes that SA with an
INFORMATIONAL exchange. -/
@[req "REQ-23502-4.12.8-070"]
def onReservationLost (released : Bool) (childSa : Untrusted.ChildSa) :
    Option ChildSaDeletion :=
  if released then some ⟨childSa⟩ else none

/-- A UE moving between TNAPs authenticates fully unless both support the fast
mechanism. -/
@[req "REQ-23502-4.12.8-071"]
def fullAuthentication (ueSupports networkSupports : Bool) : Bool :=
  !(ueSupports && networkSupports)

/-- A device without 5GC NAS over WLAN reaches 5GC through a TWIF. -/
@[req "REQ-23502-4.12.8-072"]
def usesTwif (nas5gOverWlan : Bool) : Bool := !nas5gOverWlan

/-- NAI decoration of a device selecting a VPLMN or using Credentials Holder
credentials. -/
structure Nai where
  user : String
  decoratedRealm : Option String
  deriving DecidableEq, Repr

/-- A device whose selected PLMN is a VPLMN, or that uses credentials of a
Credentials Holder, decorates its NAI with that realm. -/
@[req "REQ-23502-4.12.8-074" "REQ-23502-4.12.8-075"]
def n5cwNai (user : String) (visitedRealm credentialsHolderRealm : Option String) : Nai :=
  ⟨user, visitedRealm.or credentialsHolderRealm⟩

/-- The TWIF selects the AMF from the decoration of the NAI and strips it. -/
@[req "REQ-23502-4.12.8-076"]
def twifSelect (n : Nai) : Option String × Nai :=
  (n.decoratedRealm, { n with decoratedRealm := none })

/-- After stripping, no decoration is left. -/
theorem twifSelect_stripped (n : Nai) : (twifSelect n).2.decoratedRealm = none := rfl

/-- The TWIF may fill default parameters in the PDU Session request it creates, or
leave some to the AMF and SMF. -/
@[req "REQ-23502-4.12.8-078"]
def twifSession (dhcpRequest : Bool) (defaultDnn : Option Nat) (fixedId : Nat) :
    Option (Nat × Option Nat) :=
  if dhcpRequest then some (fixedId, defaultDnn) else none

/-- Creating the PDU Session may be triggered by an IP configuration request of
the device. -/
@[req "REQ-23502-4.12.8-077"]
def twifCreatesSession (ipConfigurationRequest react otherTrigger : Bool) : Bool :=
  (ipConfigurationRequest && react) || otherTrigger

/-- The TWIF gives every session of the device the same PDU Session ID. -/
@[req "REQ-23502-4.12.8-079"]
def validTwifSessionIds (ids : List Nat) : Bool := ids.all (· == ids.headD 0)

/-- A reservation of WLAN access resources for the user plane between one device and the TWIF. -/
structure WlanReservation where
  device : Nat
  qfis : List Nat
  deriving DecidableEq, Repr

/-- The TWIF may reserve WLAN access resources for the user plane towards the device. -/
@[req "REQ-23502-4.12.8-080"]
def twifReserveWlan (reserve : Bool) (device : Nat) (qfis : List Nat) : Option WlanReservation :=
  if reserve then some ⟨device, qfis⟩ else none

/-- The TWIF may offload traffic locally as the URSP rules say. -/
@[req "REQ-23502-4.12.8-081"]
def twifTraffic (offload : Nat → Bool) (flows : List Nat) : List Nat × List Nat :=
  (flows.filter offload, flows.filter fun f => !offload f)

/-- The TWIF may start the deregistration when it loses the device. -/
@[req "REQ-23502-4.12.8-090"]
def twifDeregisters (lostConnectivity ueRequests releaseYt : Bool) : Bool × Bool :=
  (lostConnectivity || ueRequests, releaseYt)

/-- Who exchanges NAS messages with the network. -/
inductive NasEndpoint where
  | ue
  | twif
  deriving DecidableEq, Repr

/-- For a device behind a TWIF the TWIF sends and receives the NAS messages, also
those of deregistration. -/
@[req "REQ-23502-4.12.8-088" "REQ-23502-4.12.8-096"]
def nasEndpoint (behindTwif : Bool) : NasEndpoint := if behindTwif then .twif else .ue

/-- The TWIF requests services from CM-IDLE to restore signalling and user plane,
and from CM-CONNECTED to restore the user plane. -/
@[req "REQ-23502-4.12.8-091" "REQ-23502-4.12.8-092"]
def twifServiceRequestScope (state : Untrusted.CmState) (associated requested : List Nat) :
    Untrusted.ServiceRequestScope :=
  Untrusted.serviceRequestScope state associated requested

/-- The TWIF may release the Yt' connection, at deregistration and at N2
release. -/
@[req "REQ-23502-4.12.8-101"]
def twifRelease (initiate : Bool) : Option String := if initiate then some "Yt'" else none

/-- A release of the Yt' connection between one device and the TWIF. -/
structure YtRelease where
  device : Nat
  deriving DecidableEq, Repr

/-- In a UE or network initiated deregistration the TWIF may initiate the release of the Yt'
connection of the device. -/
@[req "REQ-23502-4.12.8-089"]
def twifDeregistrationRelease (initiate : Bool) (device : Nat) : Option YtRelease :=
  if initiate then some ⟨device⟩ else none

/-- UE and TNGF mark every packet of a Child SA with its DSCP value, if it has
one. -/
@[req "REQ-23502-4.12.8-057" "REQ-23502-4.12.8-065"]
def dscpMark (dscp : Option Nat) (packet : Nat) : Nat × Option Nat := (packet, dscp)

end FiveGLean.TS23502.Trusted
