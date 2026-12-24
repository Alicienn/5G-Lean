/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Timer
import FiveGLean.Core.Compose
import FiveGLean.TS38413.UeContext.Rules

/-!
# States, inputs and outputs of the UE context management machines (clause 8.3)

The gNB machine and the AMF machine of `Machine.lean` handle the procedures of
clause 8.3 for one UE-associated logical NG-connection. This module defines
their states, the triggers from their environments (`GnbEnv`, `AmfEnv`: an
upper layer decision, a lower layer result), the effects toward their
environments (`GnbOut`, `AmfOut`) and the node parameters (`GnbCfg`).
-/

namespace FiveGLean.TS38413.UeContext

open FiveGLean.ASN1 FiveGLean.Spec FiveGLean.Core

/-! ## Node parameters -/

/-- The components of a Trace Activation IE that the behaviour depends on
(clause 8.3.1.2, the MDT configuration being an open type). -/
structure TraceView where
  /-- The Trace Activation IE is present. -/
  present : Bool := false
  /-- The `MDT Activation` IE of the MDT configuration, as an index of the
  enumeration (0 "Immediate MDT Only", 1 "Logged MDT only",
  2 "Immediate MDT and Trace"). -/
  mdtActivation : Option Nat := none
  mdtConfig : Bool := false
  mdtConfigNr : Bool := false
  mdtConfigEutra : Bool := false
  locationInfo : Bool := false
  sigPlmnList : Bool := false
  bluetooth : Bool := false
  wlan : Bool := false
  sensor : Bool := false
  mnOnly : Bool := false
  pniNpnAreaScope : Bool := false
  netSliceAreaScope : Bool := false
  /-- The `Area Scope of MDT` IE is set to "PNI-NPN Based MDT". -/
  areaScopePniNpnBased : Bool := false
  deriving DecidableEq, Repr

/-- What a node needs to know about the content of the open types that the
generic decoder does not open (`ASN1.Val.open`): the decoders are parameters of
the node, never fixed here. -/
structure OpenViews where
  /-- The relevant components of the `Trace Activation` IE and its MDT
  configuration. -/
  traceView : NgMsg → TraceView
  /-- Whether the `Allowed PNI-NPN List` IE is present (inside the NPN mobility
  information of the Mobility Restriction List). -/
  allowedPniNpn : NgMsg → Bool
  /-- Whether one of the QoS flows of the PDU sessions of the request includes
  the particular ARP value that lifts roaming and access restrictions. -/
  arpExempt : NgMsg → Bool
  /-- Whether the UE Radio Capability for Paging received includes the radio
  capability for paging of all the RATs the UE supports. -/
  pagingCapComplete : NgMsg → Bool
  /-- The QoS flows reported as failed to resume, per PDU session, in the `UE
  Context Resume Response Transfer` items of a UE CONTEXT RESUME RESPONSE
  (decoder of the open type `QoS Flow Failed to Resume List`). -/
  resumeRespQosFailed : NgMsg → List (Nat × List Nat) := fun _ => []

/-- The admission decision of the NG-RAN node for a UE CONTEXT RESUME REQUEST
(clause 8.3.12.2): which of the suspended PDU sessions of the UE context it can
admit, the cause for the others, and for admitted sessions the QoS flows it cannot
admit, from which the node builds the `UE Context Resume Request Transfer` with its `QoS
Flow Failed to Resume List`. The lists of the request are derived from it. -/
structure ResumeAdmission where
  /-- Suspended PDU sessions that the node is able to admit. -/
  admit : List Nat := []
  /-- Cause reported for the suspended PDU sessions the node cannot admit. -/
  cause : Cause := .radioNetwork 0
  /-- Admitted PDU sessions for which some QoS flows cannot be admitted: the
  failed QoS flow identifiers and the cause reported for them. -/
  qosFailed : List (Nat × List Nat × Cause) := []
  /-- ASN.1 encoder of the `UE Context Resume Request Transfer` (an open type). -/
  encodeTransfer : Val → List UInt8 := fun _ => []

/-- Reading of REQ-38413-8.3.3.4-001 (AMB-6401): "If the UE Context Release procedure is not
initiated towards the NG-RAN node before the expiry of the timer TNGRELOCOverall, the NG-RAN node
shall request the AMF to release the UE context". -/
inductive ExpiryReading where
  /-- A UE CONTEXT RELEASE REQUEST of the node that the AMF has not answered yet counts as the
  release being under way: the expiry sends no second request. -/
  | requestIfNone
  /-- Only a UE CONTEXT RELEASE COMMAND (the procedure initiated *towards* the node) counts: the
  expiry sends a UE CONTEXT RELEASE REQUEST even if an earlier request is unanswered. -/
  | requestAlways
  deriving DecidableEq, Repr

/-- Reading of the QoS flow level admission of the UE CONTEXT RESUME REQUEST (AMB-6402,
REQ-38413-8.3.12.2-001, -002 and -006). -/
inductive QosResumeReading where
  /-- A PDU session whose QoS flows are only partly admitted is admitted: the flows that cannot
  be admitted are in the `QoS Flow Failed to Resume List` of its transfer. -/
  | flowLevel
  /-- A PDU session with a QoS flow that cannot be admitted is a PDU session the node cannot
  admit: it is in the `PDU Session Resource Failed to Resume List` and released as a whole. -/
  | sessionLevel
  deriving DecidableEq, Repr

/-- Parameters of the NG-RAN node. -/
structure GnbCfg where
  /-- A gNB (`true`) or an ng-eNB (`false`). -/
  isGnb : Bool := true
  params : Params
  /-- The configured list of allowed encryption algorithms (identifiers 0..3). -/
  allowedEnc : List Nat
  /-- The configured list of allowed integrity protection algorithms. -/
  allowedInt : List Nat
  views : OpenViews
  /-- The node is required to activate security for the UE at the setup. -/
  activateSecurity : Bool := true
  /-- The node initiates NAS Non Delivery Indication procedures after an AMF CP
  Relocation Indication ("may"). -/
  reportNonDelivery : Bool := false
  /-- The UE CONTEXT MODIFICATION FAILURE carries the Old AMF UE NGAP ID rather
  than the New AMF UE NGAP ID ("may use ... New ... or Old ..."). -/
  failureUsesOldAmfId : Bool := false
  /-- The cause reported when an Allowed/Partially Allowed NSSAI inconsistency
  makes a procedure fail. -/
  nssaiCause : Cause := .protocol .semanticError
  /-- The `PDU Session Resource Setup Unsuccessful Transfer` content for a
  cause, used for the PDU sessions of a request that fails as a whole. -/
  unsuccessfulTransfer : Cause → List UInt8 := fun _ => []
  /-- Reading of the expiry of `TNGRELOCOverall` (AMB-6401). -/
  relocExpiryReading : ExpiryReading := .requestIfNone
  /-- Reading of the QoS flow level admission on resume (AMB-6402). -/
  qosResume : QosResumeReading := .flowLevel
  /-- Reading of the Ranging and Sidelink Positioning Service Information IE of the
  CONNECTION ESTABLISHMENT INDICATION (AMB-6403). -/
  rangingCei : RangingReading := .asWritten

/-! ## Timers -/

/-- The timers of the gNB machine: `TNGRELOCOverall` (clause 8.3.3.4). -/
inductive Tm where
  | ngRelocOverall
  deriving DecidableEq, Repr

instance : Enum Tm where
  all := [.ngRelocOverall]
  complete := by intro t; cases t; simp
  nodup := by simp

/-! ## The gNB side -/

/-- The UE context held by the NG-RAN node. -/
structure UeCtx where
  /-- Information received from the AMF. -/
  store : Store := []
  /-- The RRC state of the UE. -/
  rrc : RrcState := .connected
  /-- The RRC Inactive transition reporting in force: `none`, subsequent
  transitions, or a single report on return to RRC_CONNECTED. -/
  report : Option ReportReq := none
  /-- The UE context and its logical NG-connection are suspended (UE in RRC_IDLE). -/
  suspended : Bool := false
  /-- The null integrity algorithm was taken into use and the keys ignored. -/
  nullIntegrity : Bool := false
  /-- The security key was taken into use. -/
  keyInUse : Bool := false
  /-- NAS messages received from the AMF are still delivered to the UE. -/
  nasDelivery : Bool := true
  /-- The AMF announced that there are no further NAS PDUs for the UE. -/
  noFurtherNas : Bool := false
  /-- Roaming and access restrictions apply to the UE. -/
  restricted : Bool := false
  /-- Roaming or access to CAG cells is allowed. -/
  cagAllowed : Bool := false
  /-- The PDU sessions with resources at the node. -/
  pdus : List Nat := []

/-- The state of the gNB machine for one UE-associated logical NG-connection. -/
structure GnbState where
  /-- AMF UE NGAP ID of the connection. -/
  amfId : Option Nat := none
  /-- RAN UE NGAP ID of the connection. -/
  ranId : Option Nat := none
  /-- AMF UE NGAP IDs before a New AMF UE NGAP ID, still acceptable in the
  responses of procedures initiated by the node (clause 8.3.4.4). -/
  oldAmfIds : List Nat := []
  ctx : Option UeCtx := none
  /-- Initial Context Setup in progress: the PDU sessions requested. -/
  ics : Option (List Nat) := none
  /-- UE Context Modification in progress: the request. -/
  mod : Option NgMsg := none
  /-- UE Context Release Request sent; the AMF has not released yet. -/
  relReq : Bool := false
  /-- UE Context Release Command received; the release is being executed. -/
  relCmd : Bool := false
  suspendReq : Bool := false
  resumeReq : Bool := false
  mtReq : Bool := false
  /-- RAN CP Relocation Indication sent; the Connection Establishment Indication
  is awaited. -/
  ranCpReq : Bool := false
  retrieveReq : Bool := false
  /-- The UE radio capability is awaited from the lower layer to be sent in a
  UE RADIO CAPABILITY INFO INDICATION. -/
  awaitRadioCap : Bool := false

/-- The result of the setup of the UE context and of the PDU session resources
(from the lower layers of the node). -/
structure IcsResult where
  /-- The NG UE context could be established. -/
  ok : Bool
  /-- The cause when it could not. -/
  cause : Cause := .radioNetwork 0
  /-- The PDU session resources set up, with the setup response transfer. -/
  setup : List (Nat × List UInt8) := []
  /-- The PDU session resources that failed, with the unsuccessful transfer. -/
  failed : List (Nat × List UInt8) := []

/-- The result of the UE context modification (from the lower layers). -/
structure ModResult where
  ok : Bool
  cause : Cause := .radioNetwork 0
  /-- The user location information to report when the request included the RRC
  Inactive Transition Report Request. -/
  uli : Option Val := none

/-- Triggers from the environment of the NG-RAN node. -/
inductive GnbEnv where
  /-- Not used as an input of the timed machine: the clock tick of
  `Machine.gnb`, mapped to `TInput.tick`. -/
  | tick
  /-- A UE-associated logical NG-connection was established by another
  procedure (INITIAL UE MESSAGE and the first downlink message). -/
  | attach (amf ran : Nat)
  | icsResult (r : IcsResult)
  /-- The NG-RAN node decides to request the release of the UE context: cause,
  PDU session resources to report, GW context release indication, PSCell
  information when the UE has DC radio resources. -/
  | requestRelease (cause : Cause) (pdus : List (Nat × List UInt8)) (gw : Bool)
      (pscell : Option Val)
  /-- All resources are released: the optional IEs of the UE CONTEXT RELEASE
  COMPLETE. -/
  | releaseDone (extra : List NgIE)
  | modResult (r : ModResult)
  /-- The RRC state of the UE changed, with the user location. -/
  | rrcStateChange (st : RrcState) (uli : Val)
  /-- The timer `TNGRELOCOverall` is started with this value (relocation of the
  UE to another NG-RAN node). -/
  | startReloc (v : Nat)
  /-- The UE returned to the node. -/
  | ueReturned
  /-- The UE radio capability obtained from the UE, and the radio capability for
  paging. -/
  | ueRadioCap (cap : Val) (forPaging : Option Val)
  /-- The node suspends the UE context: optional IEs of the request. -/
  | suspend (extra : List NgIE)
  /-- The node resumes the UE context: RRC resume cause and the IEs of the request. -/
  | resume (cause : Val) (adm : ResumeAdmission) (extra : List NgIE)
  /-- The node requests CN based MT communication handling. -/
  | mtComm (act : FiveGAction) (payload : Val) (pdus : List (Nat × List UInt8))
  /-- RAN CP relocation: the RAN UE NGAP ID allocated, 5G-S-TMSI, E-UTRA CGI, TAI
  and UL CP Security Information. -/
  | ranCpReloc (ran : Nat) (stmsi cgi tai ulcp : Val)
  /-- The node retrieves UE information (5G-S-TMSI). -/
  | retrieveUeInfo (stmsi : Val)

/-- Effects of the NG-RAN node toward its environment. -/
inductive GnbOut where
  /-- A use or revocation of received information (clause 8.3 "use it as ..."). -/
  | eff (e : Eff)
  /-- Pass the NAS PDU transparently to the UE. -/
  | passNas (pdu : Val)
  /-- Attempt the PDU session configuration, as in the PDU Session Resource Setup
  procedure. -/
  | attemptPduSetup (ids : List Nat)
  /-- Take the security key into use. -/
  | takeKeyIntoUse
  /-- Take the null integrity algorithm into use and ignore the received keys. -/
  | takeNullIntegrity
  /-- Release all related signalling and user data transport resources. -/
  | releaseAll
  /-- Release the RRC connection. -/
  | releaseRrc
  /-- Suspend the UE context and the PDU session contexts. -/
  | suspendCtx
  /-- Send the UE to RRC_IDLE. -/
  | sendToIdle
  /-- Release the resources of the PDU sessions that failed to resume. -/
  | releasePduResources (ids : List Nat)
  /-- Release the resources of the QoS flows of a PDU session that failed to resume. -/
  | releaseQosFlows (pdu : Nat) (flows : List Nat)
  /-- Request the UE radio capability from the UE. -/
  | requestUeRadioCap
  /-- Compute the UE radio capability for paging of all the RATs. -/
  | computePagingCap
  /-- Forward the DL CP Security Information to the UE. -/
  | forwardDlCpSecurity (v : Val)
  /-- Initiate a NAS Non Delivery Indication procedure. -/
  | initiateNasNonDelivery
  /-- Stop the delivery of NAS messages received from the AMF. -/
  | terminateNasDelivery
  /-- Fail the RRC Re-establishment. -/
  | failRrcReestablishment
  /-- Release the allocated NG resources locally. -/
  | localRelease
  /-- Perform RAN paging of the UE in RRC_INACTIVE (with the policy
  differentiation and DL signalling information taken into account). -/
  | ranPaging (policy dl : Option Val)
  /-- A RAN PAGING REQUEST for a UE that is not in RRC_INACTIVE is not acted on. -/
  | ranPagingNotApplicable
  /-- The node continues to serve the UE (it returned before the release). -/
  | continueServing
  /-- A class 2 procedure is considered failed. -/
  | procedureFailed (ep : EP) (cause : Cause)
  /-- The procedure was refused by the AMF. -/
  | refused (ep : EP) (cause : Cause)
  /-- A message that is not compatible with the state of the node (clause 10.4
  logical error), or with the identifiers of the connection (clause 10.6). -/
  | protocolError (cause : Cause)
  /-- A request of the environment cannot be executed in the current state. -/
  | notApplicable (what : String)
  /-- The AMF acted on the request (a response was received). -/
  | confirmed (ep : EP)

/-! ## The AMF side -/

/-- The state of the AMF machine for one UE-associated logical NG-connection. -/
structure AmfState where
  amfId : Option Nat := none
  ranId : Option Nat := none
  /-- Initial Context Setup request sent: PDU sessions requested. -/
  icsPending : Option (List Nat) := none
  /-- UE Context Modification request sent: the New AMF UE NGAP ID, if any. -/
  modPending : Option (Option Nat) := none
  relPending : Bool := false
  suspendIn : Bool := false
  resumeIn : Bool := false
  /-- The Suspend Request Indication was received in the UE CONTEXT RESUME REQUEST:
  the AMF considers that the node requests an immediate transition to RRC_IDLE
  with Suspend. -/
  suspendRequested : Bool := false
  mtIn : Option FiveGAction := none
  /-- RAN CP Relocation Indication received: the RAN UE NGAP ID awaiting authentication. -/
  ranCpIn : Option Nat := none
  /-- The AMF holds the connection as suspended. -/
  suspended : Bool := false
  /-- Downlink signalling is pending for the UE. -/
  dlSignalling : Bool := false
  /-- Information stored by the AMF from the messages of the NG-RAN node. -/
  store : Store := []
  /-- The last RRC state reported. -/
  rrc : Option RrcState := none

/-- Decision of the AMF on a UE CONTEXT RESUME REQUEST. -/
structure ResumeDecision where
  ok : Bool
  cause : Cause := .radioNetwork 0
  /-- PDU session resources resumed (with transfers). -/
  resumed : List (Nat × List UInt8) := []
  /-- PDU session resources that failed to resume, with the cause of each. -/
  failed : List (Nat × Cause) := []
  sec : Option Val := none
  suspendResponse : Bool := false
  extConnectedTime : Option Val := none

/-- Triggers from the environment of the AMF. -/
inductive AmfEnv where
  | attach (amf ran : Nat)
  /-- Send an INITIAL CONTEXT SETUP REQUEST with these IEs (other than the AMF
  and RAN UE NGAP IDs); `fresh` is the AMF UE NGAP ID to allocate if none is
  allocated; `rfsp` tells that the Index to RAT/Frequency Selection Priority is
  available to the AMF. -/
  | sendIcs (fresh : Nat) (ies : List NgIE) (rfsp : Bool) (isGnb : Bool) (tv : TraceView)
  /-- Order the release of the UE-associated logical NG-connection. -/
  | sendRelease (cause : Cause)
  | sendMod (ies : List NgIE)
  /-- Send a CONNECTION ESTABLISHMENT INDICATION (`fresh` as above). -/
  | establishConn (fresh : Nat) (ies : List NgIE)
  | sendAmfCpReloc (ies : List NgIE)
  | sendUeInfo (stmsi : Val) (ies : List NgIE)
  | suspendDecision (ok : Bool) (sec : Option Val) (cause : Cause)
  | resumeDecision (d : ResumeDecision)
  | mtDecision (ok : Bool) (cause : Cause)
  /-- Result of the authentication of a RAN CP Relocation Indication; `fresh` is
  the AMF UE NGAP ID to allocate and `dl` the DL CP Security Information. -/
  | authDecision (ok : Bool) (fresh : Nat) (dl : Val)
  | ranPage (ies : List NgIE)
  | dlSignalling (b : Bool)
  /-- Answer a RETRIEVE UE INFORMATION: nothing to add, the answer is `sendUeInfo`. -/
  | noop

/-- Effects of the AMF toward its environment. -/
inductive AmfOut where
  | eff (e : Eff)
  /-- The 5GC shall be prepared to receive user data for these PDU sessions
  before the response is received. -/
  | prepareUserData (ids : List Nat)
  /-- Transfer transparently the transfer IEs to the SMFs of these PDU sessions
  (`true`: setup response transfer, `false`: unsuccessful transfer). -/
  | smfTransfer (items : List (Nat × List UInt8)) (success : Bool)
  /-- The NAS PDU of the request was not delivered. -/
  | nasNotDelivered
  /-- Handle the PDU session resource list of the message as in TS 23.502. -/
  | handlePduList (ids : List Nat)
  /-- The UE context may be released (GW context release indication). -/
  | gwContextMayRelease
  /-- A request to release the UE context was received; the release procedure
  should be initiated (`true`) or may be delayed (`false`: user inactivity with
  downlink signalling pending). -/
  | releaseRequested (cause : Cause) (shouldRelease : Bool)
  /-- Act as defined in TS 23.502 on a received request. -/
  | act (ep : EP)
  | rrcStateReport (st : RrcState)
  /-- The SMF considers these PDU sessions as suspended. -/
  | smfSuspend (ids : List Nat)
  /-- MT communication handling: activate or deactivate for these PDU sessions,
  with the PDU session list as received. -/
  | mtHandling (act : FiveGAction) (ids : List Nat) (pdus : Val) (longEdrx : Option Val)
  /-- The AMF considers that the NG-RAN node requests an immediate transition to
  RRC_IDLE with Suspend (Suspend Request Indication of a UE CONTEXT RESUME REQUEST). -/
  | considerSuspendRequest
  /-- Authenticate the UE's request with the UL CP Security Information. -/
  | authenticate (ulcp : Val)
  /-- Provide the UE information for a 5G-S-TMSI. -/
  | provideUeInfo (stmsi : Val)
  /-- Release the allocated NG resources locally. -/
  | localRelease
  /-- The UE radio capability information was received. -/
  | ueRadioCapInfo (cap : Val)
  /-- The environment's request cannot be sent. -/
  | cannotSend (why : String)
  | protocolError (cause : Cause)

end FiveGLean.TS38413.UeContext
