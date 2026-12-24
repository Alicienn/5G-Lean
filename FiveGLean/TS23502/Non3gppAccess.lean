/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.502: procedures over untrusted non-3GPP access (clauses 4.12.2 to 4.12.7)

Executable model of registration through the N3IWF, emergency registration,
deregistration, service request and PDU session procedures with IPsec Child SAs.
-/

namespace FiveGLean.TS23502.Untrusted

open FiveGLean.Spec

/-- IKE_AUTH request of the UE. -/
structure IkeAuth where
  hasAuthPayload : Bool
  mobike : Bool
  certReq : Bool
  mpsNotify : Bool
  deriving DecidableEq, Repr

/-- Properties of the UE that shape its IKE_AUTH request. -/
structure UeIke where
  supportsMobike : Bool
  hasN3iwfRoot : Bool
  wlan : Bool
  mps : Bool
  deriving DecidableEq, Repr

/-- The UE starts IKE_AUTH without AUTH payload, which signals EAP-5G, with
MOBIKE, CERTREQ and MPS indications when applicable. -/
@[req "REQ-23502-4.12.2.2-001" "REQ-23502-4.12.2.2-002" "REQ-23502-4.12.2.2-003"
  "REQ-23502-4.12.2.2-004"]
def ikeAuth (u : UeIke) : IkeAuth :=
  ⟨false, u.supportsMobike, u.hasN3iwfRoot, u.wlan && u.mps⟩

/-- A WLAN UE with an MPS subscription indicates it. -/
theorem ikeAuth_mps (u : UeIke) (h : u.wlan = true) : (ikeAuth u).mpsNotify = u.mps := by
  simp [ikeAuth, h]

/-- Notify payload of the IKE_AUTH request. -/
inductive IkeAuthNotify where
  | mpsSubscription
  deriving DecidableEq, Repr

/-- Over WLAN a UE with an MPS subscription says so in a Notify payload of the
IKE_AUTH request. -/
@[req "REQ-23502-4.12.2.2-005"]
def mpsNotifyPayload (wlanAccess mpsSubscription : Bool) : List IkeAuthNotify :=
  if wlanAccess && mpsSubscription then [.mpsSubscription] else []

/-- Payload of an IKE_AUTH response of the N3IWF. -/
inductive IkeResponsePayload where
  | certificate (n3iwfCertificate : List UInt8)
  | mobikeSupportedNotify
  deriving DecidableEq, Repr

/-- After a CERTREQ the N3IWF puts its certificate in a CERT payload of the
IKE_AUTH response. -/
@[req "REQ-23502-4.12.2.2-006"]
def certificatePayload (certReqReceived : Bool) (n3iwfCertificate : List UInt8) :
    List IkeResponsePayload :=
  if certReqReceived then [.certificate n3iwfCertificate] else []

/-- When the UE indicated MOBIKE, the IKE_AUTH response of step 11a says that
MOBIKE shall be supported. -/
@[req "REQ-23502-4.12.2.2-028"]
def signallingSaResponsePayloads (mobikeIndicated : Bool) : List IkeResponsePayload :=
  if mobikeIndicated then [.mobikeSupportedNotify] else []

/-- AN parameters and registration request carried in EAP-Response/5G-NAS. -/
structure AnParameters where
  establishmentCause : Nat
  onboarding : Bool
  deriving DecidableEq, Repr

/-- A UE in SNPN access mode that registers for onboarding says so in the AN
parameters. -/
@[req "REQ-23502-4.12.2.2-011"]
def anParameters (cause : Nat) (snpnAccessMode onboardingRegistration : Bool) : AnParameters :=
  ⟨cause, snpnAccessMode && onboardingRegistration⟩

/-- EAP-Response/5G-NAS packet of the IKE_AUTH request. -/
structure Eap5gNasResponse where
  anParameters : AnParameters
  registrationRequest : List UInt8
  deriving DecidableEq, Repr

/-- The UE sends the AN parameters and its Registration Request in an
EAP-Response/5G-NAS packet of an IKE_AUTH request. -/
@[req "REQ-23502-4.12.2.2-007"]
def ikeAuthRegistration (an : AnParameters) (registrationRequest : List UInt8) :
    Eap5gNasResponse :=
  ⟨an, registrationRequest⟩

/-- The N3IWF may take the DSCP value on N2 from the Establishment cause. -/
@[req "REQ-23502-4.12.2.2-008"]
def n2Dscp (useCause : Bool) (cause : Nat) (dscpOfCause : Nat → Nat) (otherwise : Nat) : Nat :=
  if useCause then dscpOfCause cause else otherwise

/-- The AMF may derive the Message Priority header from the Establishment cause,
and from it the DSCP of the following signalling. -/
@[req "REQ-23502-4.12.2.2-015"]
def messagePriority (useCause : Bool) (cause : Nat) (priorityOfCause dscpOfPriority : Nat → Nat) :
    Option (Nat × Nat) :=
  if useCause then some (priorityOfCause cause, dscpOfPriority (priorityOfCause cause)) else none

/-- Optional content of the registration request. -/
inductive RegistrationContent where
  | sliceBasedN3iwfSelection
  | lastVisitedTai (ta : Nat)
  deriving DecidableEq, Repr

/-- A UE that supports the Extended Home N3IWF identifier and Slice-specific
N3IWF prefix configurations may indicate slice based N3IWF selection support. -/
@[req "REQ-23502-4.12.2.2-009"]
def sliceSelectionIndication (extendedHomeId slicePrefix indicate : Bool) :
    List RegistrationContent :=
  if indicate && extendedHomeId && slicePrefix then [.sliceBasedN3iwfSelection] else []

/-- A UE that selected the N3IWF from a Tracking or Location Area of the same
PLMN may give that TA as last visited TAI. -/
@[req "REQ-23502-4.12.2.2-010"]
def lastVisitedTai (selectedByTa include_ : Bool) (ta : Nat) : List RegistrationContent :=
  if selectedByTa && include_ then [.lastVisitedTai ta] else []

/-- The N3IWF selects an AMF with the AN parameters and its local policy. -/
@[req "REQ-23502-4.12.2.2-012"]
def selectAmf (localPolicy : AnParameters → Nat → Bool) (params : AnParameters)
    (amfs : List Nat) : Option Nat :=
  amfs.find? (localPolicy params)

/-- N2 message with the Registration Request and the N2 parameters. -/
structure N2InitialMessage where
  selectedPlmn : Nat
  selectedNid : Option Nat
  establishmentCause : Nat
  registrationRequest : List UInt8
  deriving DecidableEq, Repr

/-- The N3IWF forwards the Registration Request of the UE to the AMF in an N2
message. -/
@[req "REQ-23502-4.12.2.2-013"]
def forwardRegistration (plmn : Nat) (nid : Option Nat) (received : Eap5gNasResponse) :
    N2InitialMessage :=
  ⟨plmn, nid, received.anParameters.establishmentCause, received.registrationRequest⟩

/-- NAS Identity Request for the SUCI. -/
inductive AmfIdentityRequest where
  | suci
  deriving DecidableEq, Repr

/-- The selected AMF may ask the UE for its SUCI with a NAS Identity Request. -/
@[req "REQ-23502-4.12.2.2-014"]
def identityRequest (askSuci : Bool) : Option AmfIdentityRequest :=
  if askSuci then some .suci else none

/-- Identifier of the UE used to select an AUSF. -/
inductive SubscriberId where
  | supi (value : Nat)
  | suci (value : Nat)
  deriving DecidableEq, Repr

/-- The AMF may authenticate the UE: it then selects an AUSF from the SUPI or
SUCI and invokes it, which this returns as the AUSF and the identifier sent. -/
@[req "REQ-23502-4.12.2.2-016" "REQ-23502-4.12.2.2-017"]
def invokeAusf (authenticate : Bool) (selectAusf : SubscriberId → Nat) (id : SubscriberId) :
    Option (Nat × SubscriberId) :=
  if authenticate then some (selectAusf id, id) else none

/-- Keys the AMF derives from the SEAF key. -/
structure AmfKeys where
  nasKeys : List UInt8
  n3iwfKey : List UInt8
  deriving DecidableEq, Repr

/-- The message of step 8h by which the AUSF gives the AMF the anchor key. -/
structure AusfAnchorKey where
  /-- The SEAF key. -/
  seafKey : List UInt8
  deriving DecidableEq, Repr

/-- After a successful authentication the AUSF sends the AMF the SEAF key at
step 8h, and the AMF derives the NAS keys and the N3IWF key from it. -/
@[req "REQ-23502-4.12.2.2-018"]
def keysFromSeaf (authenticated : Bool) (seafKey : List UInt8)
    (nasDerivation n3iwfDerivation : List UInt8 → List UInt8) :
    Option (AusfAnchorKey × AmfKeys) :=
  if authenticated then some (⟨seafKey⟩, ⟨nasDerivation seafKey, n3iwfDerivation seafKey⟩)
  else none

/-- The AUSF returns the SUPI when the AMF gave a SUCI. -/
@[req "REQ-23502-4.12.2.2-019"]
def ausfSupi (givenSuci : Bool) (supi : Nat) : Option Nat := if givenSuci then some supi else none

/-- NAS Security Mode Command of the AMF. -/
structure SecurityModeCommand where
  eapSuccess : Option (List UInt8)
  deriving DecidableEq, Repr

/-- The AMF sends a NAS Security Mode Command, which carries the EAP-Success of
the AUSF when EAP-AKA' succeeded. -/
@[req "REQ-23502-4.12.2.2-020" "REQ-23502-4.12.2.2-021"]
def securityModeCommand (eapAkaSucceeded : Bool) (eapSuccess : List UInt8) :
    SecurityModeCommand :=
  ⟨if eapAkaSucceeded then some eapSuccess else none⟩

/-- EAP-5G packet from the N3IWF to the UE. -/
inductive Eap5gPacket where
  | nas (message : SecurityModeCommand)
  deriving DecidableEq, Repr

/-- The N3IWF forwards the Security Mode Command in an EAP/5G-NAS packet. -/
@[req "REQ-23502-4.12.2.2-022"]
def relaySecurityModeCommand (command : SecurityModeCommand) : Eap5gPacket := .nas command

/-- NGAP Initial Context Setup Request with the N3IWF key. -/
structure ContextSetupRequest where
  n3iwfKey : List UInt8
  deriving DecidableEq, Repr

/-- On the NAS Security Mode Complete the AMF sends an Initial Context Setup
Request with the N3IWF key. -/
@[req "REQ-23502-4.12.2.2-023"]
def onSecurityModeComplete (completeReceived : Bool) (keys : AmfKeys) :
    Option ContextSetupRequest :=
  if completeReceived then some ⟨keys.n3iwfKey⟩ else none

/-- The signalling IPsec SA in tunnel mode, with the addresses given to the UE. -/
structure SignallingSa where
  tunnelMode : Bool
  innerIp : Nat
  nasIp : Nat
  nasPort : Nat
  dscp : Option Nat
  deriving DecidableEq, Repr

/-- The signalling SA runs in tunnel mode and the N3IWF assigns the UE an inner
address, a NAS IP address and a TCP port. -/
@[req "REQ-23502-4.12.2.2-024" "REQ-23502-4.12.2.2-025" "REQ-23502-4.12.2.2-026"]
def signallingSa (inner nasIp port : Nat) (dscp : Option Nat) : SignallingSa :=
  ⟨true, inner, nasIp, port, dscp⟩

/-- An IP packet exchanged over an IPsec SA. -/
structure IpPacket where
  source : Nat
  destination : Nat
  dscp : Option Nat
  deriving DecidableEq, Repr

/-- When an SA has a DSCP value, every IP packet over it, from the UE or the
N3IWF, is marked with it. -/
@[req "REQ-23502-4.12.2.2-027" "REQ-23502-4.12.5-011" "REQ-23502-4.12.5-027"
  "REQ-23502-4.12.6-010"]
def markPacket (saDscp : Option Nat) (packet : IpPacket) : IpPacket :=
  match saDscp with
  | some d => { packet with dscp := some d }
  | none => packet

/-- Transport of the NAS messages between UE and N3IWF. -/
inductive NasTransport where
  | eap5g
  | tcpOverSignallingSa
  deriving DecidableEq, Repr

/-- Once the signalling SA exists all NAS messages go over it, carried on
TCP/IP. -/
@[req "REQ-23502-4.12.2.2-029"]
def nasTransport (signallingSaEstablished : Bool) : NasTransport :=
  if signallingSaEstablished then .tcpOverSignallingSa else .eap5g

/-- A NAS packet over TCP/IP. -/
structure NasPacket where
  source : Nat
  destination : Nat
  deriving DecidableEq, Repr

/-- Source and destination of the NAS packets: the UE sends from its inner
address to the NAS IP address, and the N3IWF the other way. -/
@[req "REQ-23502-4.12.2.2-030" "REQ-23502-4.12.2.2-031"]
def uplinkNas (sa : SignallingSa) : NasPacket × NasPacket :=
  (⟨sa.innerIp, sa.nasIp⟩, ⟨sa.nasIp, sa.innerIp⟩)

/-- The UE connects to the NAS IP address and TCP port. -/
@[req "REQ-23502-4.12.2.2-033"]
def tcpConnect (sa : SignallingSa) : Nat × Nat := (sa.nasIp, sa.nasPort)

/-- State of the NWu connection of the UE. -/
structure UeNwu where
  signallingSaUp : Bool
  tcpTo : Option (Nat × Nat)
  deriving DecidableEq, Repr

/-- Right when the signalling SA is established the UE initiates the TCP
connection. -/
@[req "REQ-23502-4.12.2.2-032"]
def onSignallingSaEstablished (sa : SignallingSa) (_before : UeNwu) : UeNwu :=
  ⟨true, some (tcpConnect sa)⟩

/-- The AMF determines the allowed subset of the Requested NSSAI and, if the
N3IWF does not serve it, whether its policy asks for another N3IWF. -/
@[req "REQ-23502-4.12.2.2-034"]
def useDifferentN3iwf (requested subscribed n3iwfSlices : List Nat)
    (operatorPolicy : List Nat → Bool) : Bool :=
  let allowed := requested.filter subscribed.contains
  !(allowed.all n3iwfSlices.contains) && operatorPolicy allowed

/-- The two directions of the NAS transport mirror each other. -/
theorem uplinkNas_mirror (sa : SignallingSa) :
    (uplinkNas sa).1.source = (uplinkNas sa).2.destination ∧
    (uplinkNas sa).1.destination = (uplinkNas sa).2.source := ⟨rfl, rfl⟩

/-- The N3IWF holds a Registration Accept received before the SA until the SA is
up. -/
@[req "REQ-23502-4.12.2.2-035"]
def deliverAccept (saUp : Bool) (stored : Option Nat) : Option Nat × Option Nat :=
  if saUp then (stored, none) else (none, stored)

/-- The AMF may trigger a UE policy association that does not exist. -/
@[req "REQ-23502-4.12.2.2-036"]
def triggerUePolicy (exists_ trigger : Bool) : Bool := !exists_ && trigger

/-- When the AMF can select a UE PCF with policies for slice specific N3IWF
selection, it may establish a UE policy association if no suitable one exists. -/
@[req "REQ-23502-4.12.2.2-037"]
def triggerSliceUePolicy (pcfSelectable suitableExists trigger : Bool) : Bool :=
  pcfSelectable && !suitableExists && trigger

/-- The UE uses the target N3IWF of a Registration Reject only for the next
selection and does not store it. -/
@[req "REQ-23502-4.12.2.2-040"]
def nextN3iwf (supports : Bool) (target stored : Option Nat) (selected : Nat) :
    Nat × Option Nat :=
  (if supports then target.getD selected else stored.getD selected, stored)

/-- The target from a reject is never stored. -/
theorem nextN3iwf_notStored (s : Bool) (t st : Option Nat) (n : Nat) :
    (nextN3iwf s t st n).2 = st := rfl

/-- Registration Reject for an inappropriate N3IWF. -/
structure RegistrationReject where
  targetN3iwf : Option String
  deriving DecidableEq, Repr

/-- The AMF may give the target N3IWF FQDN or address in the Registration
Reject. -/
@[req "REQ-23502-4.12.2.2-038"]
def registrationReject (provideTarget : Bool) (target : String) : RegistrationReject :=
  ⟨if provideTarget then some target else none⟩

/-- A UE that supports it and received a target connects to it; otherwise it may
select again with the updated N3IWF selection information. -/
@[req "REQ-23502-4.12.2.2-039"]
def n3iwfAfterReject (ueSupports : Bool) (reject : RegistrationReject) (reselect : Bool)
    (updatedSelection : List String) : Option String :=
  if ueSupports && reject.targetN3iwf.isSome then reject.targetN3iwf
  else if reselect then updatedSelection.head?
  else none

/-- Identity sent in an emergency registration. -/
inductive Identity where
  | suci
  | guti
  | pei
  deriving DecidableEq, Repr

/-- Without SUPI and valid GUTI the UE sends its PEI. -/
@[req "REQ-23502-4.12.2.3-001"]
def emergencyIdentity (hasSupi hasGuti : Bool) : Identity × List Nat :=
  (if hasGuti then .guti else if hasSupi then .suci else .pei, [])

/-- A UE includes no NSSAI in an Emergency Registration request. -/
@[req "REQ-23502-4.12.2.3-002"]
def validEmergencyRequest (emergencyType : Bool) (requestedNssai : Option (List Nat)) : Bool :=
  !emergencyType || requestedNssai.isNone

/-- An AMF not configured for Emergency Registration rejects such a request. -/
@[req "REQ-23502-4.12.2.3-004"]
def emergencyAccept (supported : Bool) : Option (List Nat) := if supported then some [] else none

/-- The Registration Accept of an Emergency Registration carries no Allowed
NSSAI. -/
@[req "REQ-23502-4.12.2.3-003"]
def validEmergencyAccept (emergencyType : Bool) (allowedNssai : Option (List Nat)) : Bool :=
  !emergencyType || allowedNssai.isNone

/-- With unauthenticated emergency registration configured and requested, the
AMF skips authentication and security setup (`skip`) or goes on even if they
fail. Returns whether they run and whether the registration continues. -/
@[req "REQ-23502-4.12.2.3-005"]
def emergencySecurity (configuredUnauthenticated emergencyType skip authSucceeds : Bool) :
    Bool × Bool :=
  if configuredUnauthenticated && emergencyType then (!skip, true) else (true, authSucceeds)

/-- The AMF sends the N3IWF an Initial Context Setup Request with the derived
key after authentication, and with a created key after a skipped or failed one. -/
@[req "REQ-23502-4.12.2.3-006" "REQ-23502-4.12.2.3-007"]
def emergencyContextSetup (authenticated : Bool) (derived created : List UInt8) :
    ContextSetupRequest :=
  ⟨if authenticated then derived else created⟩

/-- What the N3IWF does with the Initial Context Setup Request. -/
inductive N3iwfSetupAction where
  | completeIkeSa (key : List UInt8)
  | initialContextSetupResponse
  deriving DecidableEq, Repr

/-- The N3IWF completes the IKE SA with the key and answers the AMF with an
Initial Context Setup Response. -/
@[req "REQ-23502-4.12.2.3-008"]
def onContextSetupRequest (request : ContextSetupRequest) : List N3iwfSetupAction :=
  [.completeIkeSa request.n3iwfKey, .initialContextSetupResponse]

/-- For an unauthenticated UE the UDM is not updated. -/
@[req "REQ-23502-4.12.2.3-009"]
def emergencyChecks (authenticated : Bool) : Bool × Bool := (authenticated, false)

/-- Restriction checks of a registration. -/
inductive RestrictionCheck where
  | access
  | regional
  | subscription
  deriving DecidableEq, Repr

/-- For an Emergency Registration the AMF checks no access, regional or
subscription restriction. -/
@[req "REQ-23502-4.12.2.3-010"]
def restrictionChecks (emergencyType : Bool) : List RestrictionCheck :=
  if emergencyType then [] else [.access, .regional, .subscription]

/-- Deregistration Request of the AMF to the UE. -/
structure AmfDeregistrationRequest where
  deregistrationType : Nat
  accessNon3gpp : Bool
  deriving DecidableEq, Repr

/-- With the UE CM-CONNECTED the AMF may deregister it explicitly with a
Deregistration Request of access type non-3GPP. -/
@[req "REQ-23502-4.12.3-001"]
def amfDeregister (cmConnected deregisterNow : Bool) (deregistrationType : Nat) :
    Option AmfDeregistrationRequest :=
  if cmConnected && deregisterNow then some ⟨deregistrationType, true⟩ else none

/-- Reason of a removal requested by the UDM. -/
inductive RemovalReason where
  | subscriptionWithdrawn
  deriving DecidableEq, Repr

/-- The UDM may ask the registered AMF to delete the RM contexts and PDU
Sessions of the subscriber, with reason subscription withdrawn. -/
@[req "REQ-23502-4.12.3-002"]
def udmRemovalRequest (want : Bool) (registeredAmf : Nat) : Option (Nat × RemovalReason) :=
  if want then some (registeredAmf, .subscriptionWithdrawn) else none

/-- CM state over non-3GPP access. -/
inductive CmState where
  | idle
  | connected
  deriving DecidableEq, Repr

/-- What a Service Request re-establishes. -/
structure ServiceRequestScope where
  signalling : Bool
  userPlane : List Nat
  deriving DecidableEq, Repr

/-- From CM-IDLE the Service Request re-establishes NAS signalling and the user
plane of requested PDU Sessions associated to non-3GPP access, from CM-CONNECTED
their user plane only. -/
@[req "REQ-23502-4.12.4.1-001" "REQ-23502-4.12.4.1-002"]
def serviceRequestScope (s : CmState) (associated requested : List Nat) : ServiceRequestScope :=
  ⟨s == .idle, requested.filter associated.contains⟩

/-- Downlink data for a connected UE without user plane on non-3GPP access runs
steps 1-4a of the network triggered service request. -/
@[req "REQ-23502-4.12.4.1-004"]
def networkTriggered (connected hasUserPlane downlink : Bool) : Bool :=
  connected && !hasUserPlane && downlink

/-- Signalling that establishes the user plane. -/
inductive UserPlaneSignalling where
  | rrc
  | ikeCreateChildSa
  deriving DecidableEq, Repr

/-- Through the N3IWF the user plane is set up with an IKEv2 Create_Child_SA
exchange. -/
@[req "REQ-23502-4.12.4.1-006"]
def userPlaneSignalling (viaN3iwf : Bool) : UserPlaneSignalling :=
  if viaN3iwf then .ikeCreateChildSa else .rrc

/-- The session establishment reaches the AMF transparently through the N3IWF
over the signalling SA. -/
@[req "REQ-23502-4.12.5-002"]
def relayEstablishment (saUp : Bool) (request : List UInt8) : Option (List UInt8) :=
  if saUp then some request else none

/-- Session management procedure a UE initiates. -/
inductive SmProcedure where
  | establishment
  | modification
  deriving DecidableEq, Repr

/-- NAS message of the UE for session management. -/
inductive UeSmMessage where
  | establishmentRequest (content : List UInt8)
  | modificationRequest (content : List UInt8)
  deriving DecidableEq, Repr

/-- The UE sends a PDU Session Establishment Request, or a PDU Session
Modification Request for a modification it initiates. -/
@[req "REQ-23502-4.12.5-001" "REQ-23502-4.12.6-001"]
def ueSmMessage (procedure : SmProcedure) (content : List UInt8) : UeSmMessage :=
  match procedure with
  | .establishment => .establishmentRequest content
  | .modification => .modificationRequest content

/-- N2 PDU Session Request towards the N3IWF. -/
structure N2SessionRequest where
  session : Nat
  smInformation : List UInt8
  deriving DecidableEq, Repr

/-- The AMF sends the N3IWF an N2 PDU Session Request to establish the access
resources of the session. -/
@[req "REQ-23502-4.12.5-003"]
def n2SessionRequest (n3iwf session : Nat) (smInformation : List UInt8) :
    Nat × N2SessionRequest :=
  (n3iwf, ⟨session, smInformation⟩)

/-- A Child SA with the QoS flows it carries. -/
structure ChildSa where
  session : Nat
  qfis : List Nat
  dscp : Option Nat
  isDefault : Bool
  upAddress : Nat
  deriving DecidableEq, Repr

/-- The N3IWF may put all QoS profiles on one Child SA. -/
@[req "REQ-23502-4.12.5-005"]
def singleSa (session : Nat) (qfis : List Nat) (up : Nat) : List ChildSa :=
  [⟨session, qfis, none, true, up⟩]

/-- With its policy, configuration and the QoS profiles the N3IWF decides how
many Child SAs there are and which profiles each carries: one SA for each value
that the policy gives. -/
@[req "REQ-23502-4.12.5-004"]
def planChildSas (saOfProfile : Nat → Nat) (qfis : List Nat) : List (List Nat) :=
  (qfis.map saOfProfile).eraseDups.map fun k => qfis.filter fun q => saOfProfile q == k

/-- The N3IWF may bind the QoS Flow with PDU Set QoS parameters to a Child SA
that carries no other flow. -/
@[req "REQ-23502-4.12.5-006" "REQ-23502-4.12.6-007"]
def pduSetSa (hasPduSetQos bind : Bool) (session qfi up : Nat) : Option ChildSa :=
  if hasPduSetQos && bind then some ⟨session, [qfi], none, false, up⟩ else none

/-- PDUs of an L4S enabled QoS Flow may go over a dedicated Child SA. -/
@[req "REQ-23502-4.12.5-026" "REQ-23502-4.12.6-009"]
def l4sSa (l4sEnabled establish : Bool) (session qfi up : Nat) : Option ChildSa :=
  if l4sEnabled && establish then some ⟨session, [qfi], none, false, up⟩ else none

/-- 3GPP specific Notify payload with the QoS information of a Child SA. -/
structure QosNotify where
  qfis : List Nat
  session : Nat
  dscp : Option Nat
  defaultSa : Bool
  additionalQos : Option Nat
  deriving DecidableEq, Repr

/-- Notify payloads of the Create Child SA request. -/
inductive ChildSaNotify where
  | qos (content : QosNotify)
  | upIpAddress (address : Nat)
  deriving DecidableEq, Repr

/-- IKE Create_Child_SA request of the N3IWF. -/
structure CreateChildSaRequest where
  tunnelMode : Bool
  notifies : List ChildSaNotify
  deriving DecidableEq, Repr

/-- The request asks for tunnel mode and carries the QFIs, the session, the
optional DSCP, default indication and Additional QoS Information, and in a second
Notify payload the UP_IP_ADDRESS. -/
@[req "REQ-23502-4.12.5-008" "REQ-23502-4.12.5-009" "REQ-23502-4.12.5-010"
  "REQ-23502-4.12.4.1-003"]
def createChildSaRequest (s : ChildSa) (additionalQos : Option Nat) : CreateChildSaRequest :=
  ⟨true, [.qos ⟨s.qfis, s.session, s.dscp, s.isDefault, additionalQos⟩, .upIpAddress s.upAddress]⟩

/-- The N3IWF sends a Create_Child_SA request for the first Child SA of the
session. -/
@[req "REQ-23502-4.12.5-007"]
def firstChildSaRequest (planned : List ChildSa) (additionalQos : ChildSa → Option Nat) :
    Option CreateChildSaRequest :=
  planned.head?.map fun s => createChildSaRequest s (additionalQos s)

/-- Each further planned Child SA is established with its own request. -/
@[req "REQ-23502-4.12.5-017"]
def additionalChildSaRequests (planned : List ChildSa)
    (additionalQos : ChildSa → Option Nat) : List CreateChildSaRequest :=
  planned.tail.map fun s => createChildSaRequest s (additionalQos s)

/-- IKE Create_Child_SA response of the UE. -/
structure CreateChildSaResponse where
  session : Nat
  deriving DecidableEq, Repr

/-- A UE that accepts the new Child SA answers with a Create_Child_SA
response. -/
@[req "REQ-23502-4.12.5-015"]
def childSaResponse (accepted : Bool) (s : ChildSa) : Option CreateChildSaResponse :=
  if accepted then some ⟨s.session⟩ else none

/-- The UE is given no IP address while a Child SA is established. -/
@[req "REQ-23502-4.12.5-016"]
def validChildSaExchange (assignedUeAddress : Option Nat) : Bool := assignedUeAddress.isNone

/-- For each Child SA with Additional QoS Information the UE may reserve access
network resources according to it. -/
@[req "REQ-23502-4.12.5-014" "REQ-23502-4.12.5-018"]
def ueReservations (reserve : ChildSa → Bool) (received : List (ChildSa × Option Nat)) :
    List (ChildSa × Nat) :=
  received.filterMap fun r => if reserve r.1 then r.2.map (r.1, ·) else none

/-- Steps of the N3IWF once the Child SAs are up. -/
inductive AfterSaStep where
  | forwardAcceptOnSignallingSa (accept : List UInt8)
  | n2SessionResponse
  deriving DecidableEq, Repr

/-- After all Child SAs are established the N3IWF forwards the PDU Session
Establishment Accept over the signalling SA and sends the AMF an N2 PDU Session
Response. -/
@[req "REQ-23502-4.12.5-019" "REQ-23502-4.12.5-020"]
def afterChildSas (planned established : List ChildSa) (accept : List UInt8) :
    List AfterSaStep :=
  if planned.all established.contains then
    [.forwardAcceptOnSignallingSa accept, .n2SessionResponse]
  else []

/-- A valid SA set of a session has exactly one default SA. -/
@[req "REQ-23502-4.12.5-012"]
def oneDefault (sas : List ChildSa) : Bool := (sas.filter (·.isDefault)).length == 1

/-- The user plane of a PDU Session consists of one or more Child SAs. -/
@[req "REQ-23502-4.12.4.1-007"]
def validUserPlane (sas : List ChildSa) (session : Nat) : Bool :=
  sas.any (·.session == session)

/-- The single SA layout satisfies the rule. -/
theorem singleSa_oneDefault (s : Nat) (q : List Nat) (u : Nat) :
    oneDefault (singleSa s q u) = true := rfl

/-- Uplink mapping: the SA carrying the QFI, else the default SA. -/
@[req "REQ-23502-4.12.5-013"]
def uplinkSa (sas : List ChildSa) (qfi : Nat) : Option ChildSa :=
  (sas.find? fun s => s.qfis.contains qfi).orElse fun _ => sas.find? (·.isDefault)

/-- With a default SA every QFI has an uplink SA. -/
theorem uplinkSa_total (sas : List ChildSa) (q : Nat) (h : sas.any (·.isDefault) = true) :
    (uplinkSa sas q).isSome = true := by
  unfold uplinkSa
  cases sas.find? (fun s => s.qfis.contains q) with
  | some _ => rfl
  | none =>
    simp only [Option.orElse]
    rw [List.find?_isSome]
    simpa using h

/-- GRE encapsulated user packet on a Child SA. -/
structure GrePacket where
  qfi : Nat
  rqi : Bool
  source : Nat
  destination : Nat
  payload : List UInt8
  deriving DecidableEq, Repr

/-- Uplink GRE: UE inner address to the UP address of the SA. -/
@[req "REQ-23502-4.12.5-022"]
def uplinkGre (inner : Nat) (sa : ChildSa) (qfi : Nat) (pdu : List UInt8) : GrePacket :=
  ⟨qfi, false, inner, sa.upAddress, pdu⟩

/-- For an uplink PDU the UE takes the QFI from the QoS rules, encapsulates the
PDU in GRE and sends it on the Child SA of that QFI. -/
@[req "REQ-23502-4.12.5-021"]
def ueUplink (qosRules : List ((List UInt8 → Bool) × Nat)) (sas : List ChildSa) (inner : Nat)
    (pdu : List UInt8) : Option (ChildSa × GrePacket) :=
  (qosRules.find? fun r => r.1 pdu).bind fun r =>
    (uplinkSa sas r.2).map fun sa => (sa, uplinkGre inner sa r.2 pdu)

/-- Downlink GRE: UP address to inner address, with the RQI when reflective QoS
applies. -/
@[req "REQ-23502-4.12.5-024"]
def downlinkGre (inner : Nat) (sa : ChildSa) (qfi : Nat) (rqi : Bool) (pdu : List UInt8) :
    GrePacket :=
  ⟨qfi, rqi, sa.upAddress, inner, pdu⟩

/-- With the RQI in the GRE header the UE enables reflective QoS for the QFI. -/
@[req "REQ-23502-4.12.5-023"]
def reflectiveQosFlow (packet : GrePacket) : Option Nat :=
  if packet.rqi then some packet.qfi else none

/-- For PDU Set handled flows the N3IWF may derive the DSCP from the PDU Set
Importance in the GTP-U header. -/
@[req "REQ-23502-4.12.5-025"]
def dscpFromImportance (setHandling use : Bool) (psi : Nat) (map : Nat → Nat) : Option Nat :=
  if setHandling && use then some (map psi) else none

/-- A UE initiated modification goes through the signalling SA and is forwarded
transparently. -/
@[req "REQ-23502-4.12.6-002" "REQ-23502-4.12.6-003"]
def relayModification (saUp : Bool) (request : List UInt8) : Option (List UInt8) :=
  relayEstablishment saUp request

/-- The N3IWF may create a Child SA for new QoS Flows. -/
@[req "REQ-23502-4.12.6-006"]
def newFlowSa (create : Bool) (session : Nat) (newQfis : List Nat) (up : Nat) : Option ChildSa :=
  if create && !newQfis.isEmpty then some ⟨session, newQfis, none, false, up⟩ else none

/-- The N3IWF may add or remove flows. A non default SA left without flows is
dropped; a PDU Session keeps its default SA. -/
@[req "REQ-23502-4.12.6-011"]
def informational (sa : ChildSa) (add remove : List Nat) : Option ChildSa :=
  let flows := (sa.qfis.filter fun q => !remove.contains q) ++ add
  if flows.isEmpty && !sa.isDefault then none else some { sa with qfis := flows }

/-- A deleted SA is one left without flows, and never the default one. -/
theorem informational_none (sa : ChildSa) (a r : List Nat) (h : informational sa a r = none) :
    a = [] ∧ sa.isDefault = false := by
  unfold informational at h
  simp only at h
  split at h
  · rename_i hc
    rw [Bool.and_eq_true, List.isEmpty_iff, List.append_eq_nil_iff] at hc
    exact ⟨hc.1.2, by simpa using hc.2⟩
  · simp at h

/-- INFORMATIONAL request of the N3IWF. -/
inductive InformationalRequest where
  | update (qfis : List Nat) (additionalQos : Option Nat)
  | delete (session : Nat)
  deriving DecidableEq, Repr

/-- The N3IWF updates the QoS Flow and Child SA mapping with an INFORMATIONAL
request carrying the QFIs and optionally the new Additional QoS Information. -/
@[req "REQ-23502-4.12.6-012"]
def mappingUpdate (updated : ChildSa) (additionalQos : Option Nat) : InformationalRequest :=
  .update updated.qfis additionalQos

/-- The N3IWF may delete an existing Child SA, for example one without QoS Flow,
with an INFORMATIONAL request with a Delete payload: the Child SA deleted and the
request. -/
@[req "REQ-23502-4.12.6-014"]
def deleteChildSa (delete : Bool) (s : ChildSa) : Option (ChildSa × InformationalRequest) :=
  if delete then some (s, .delete s.session) else none

/-- The UE may reserve or update access resources from the QoS information. -/
@[req "REQ-23502-4.12.6-008" "REQ-23502-4.12.6-013"]
def updateReservation (old new : Option Nat) (apply : Bool) : Option Nat :=
  if apply then new.orElse fun _ => old else old

end FiveGLean.TS23502.Untrusted
