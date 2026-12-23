/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 24.301 clauses 6.5 to 6.7: PDN disconnect, ESM information, transport and ESM STATUS

Computable model of the maximum number of bearers, the PDN disconnect procedure, ESM information
request, protocol configuration options, notification, remote UE report, user data over the
control plane and ESM STATUS. Every `@[req]` declaration cites at most four requirements, all of
which it encodes.
-/

namespace FiveGLean.TS24301.EsmMore

open FiveGLean.Spec

/-! ## Numbers of bearers (clause 6.5.0) -/

/-- Up to 15 bearer contexts, with identities 0 to 15 on both sides when supported. -/
@[req "REQ-24301-6.5.0-002", req "REQ-24301-6.5.0-003"]
def maxBearerIdentity (supports15 : Bool) : Nat := if supports15 then 15 else 7

/-- The default bearers kept and whether the TRACKING AREA UPDATE REQUEST carries the EPS bearer
context status. -/
structure BearerLimit where
  kept : List Nat
  statusInTau : Bool
  deriving DecidableEq, Repr

/-- On a change from N1 mode to NB-S1 mode in EMM-IDLE mode, with user plane CIoT EPS
optimization and more default bearers than radio bearers, the UE deactivates locally until they
fit and reports the status. -/
@[req "REQ-24301-6.5.0-004", req "REQ-24301-6.5.0-005"]
def limitDefaults (n1ToNbS1Idle userPlaneCiot : Bool) (defaults : List Nat) (maxActive : Nat) :
    Option BearerLimit :=
  if n1ToNbS1Idle && userPlaneCiot && maxActive < defaults.length then
    some { kept := defaults.take maxActive, statusInTau := true }
  else none

/-- What the UE does to make a connection transferable to N1 mode. -/
structure Transfer where
  disconnectProcedure : Bool
  localDeactivation : Bool
  statusInTau : Bool
  thenConnectivityProcedure : Bool
  deriving DecidableEq, Repr

/-- After a change from A/Gb or Iu mode to S1 mode, for a connection without PDU session identity
that the UE wants to transfer to N1 mode: a disconnection, or a local deactivation that reports the
status when the last connection remains or none is required, then a connectivity procedure. -/
@[req "REQ-24301-6.5.0-006", req "REQ-24301-6.5.0-007"]
def transferToN1 (gbIuToS1 hasPduSessionId wantsTransfer locally lastRemains withoutPdn : Bool) :
    Option Transfer :=
  if gbIuToS1 && !hasPduSessionId && wantsTransfer then
    some { disconnectProcedure := !locally, localDeactivation := locally,
           statusInTau := locally && (lastRemains || withoutPdn),
           thenConnectivityProcedure := true }
  else none

/-! ## PDN disconnection -/

/-- The UE's procedure transaction state. -/
structure Disconnect where
  pending : Bool
  t3492 : Bool
  expiries : Nat
  linked : Nat
  deriving DecidableEq, Repr

/-- The request carries the default bearer identity, starts T3492 and pends. -/
@[req "REQ-24301-6.5.2.2-001", req "REQ-24301-6.5.2.2-002"]
def request (defaultEbi : Nat) : Disconnect := ⟨true, true, 0, defaultEbi⟩

/-- The network accepts by deactivating the linked default bearer, with the PTI. -/
def accept (pti linked : Nat) : Nat × Nat := (linked, pti)

/-- The matching deactivation ends the transaction. -/
@[req "REQ-24301-6.5.2.3-002"]
def onDeactivate (d : Disconnect) (ptiMatches : Bool) : Disconnect :=
  if ptiMatches then { d with pending := false, t3492 := false } else d

/-- The PTI is not reused immediately. -/
@[req "REQ-24301-6.5.2.3-003"]
def reusable (pti : Nat) (recentlyUsed : List Nat) : Bool := pti ∉ recentlyUsed

/-- The reject message. -/
structure Reject where
  pti : Nat
  cause : Nat
  deriving DecidableEq, Repr

/-- A refused request is rejected with the PTI and a cause. -/
def reject (pti cause : Nat) : Reject := ⟨pti, cause⟩

/-- The linked identity must be a default bearer of an established connection, else #43. -/
@[req "REQ-24301-6.5.2.6-001"]
def checkLinked (defaults : List Nat) (linked pti : Nat) : Option Reject :=
  if linked ∈ defaults then none else some ⟨pti, 43⟩

/-- Effects of a reject on the UE: transaction over, and local deactivation of the bearers of the
connection, except for cause #49 where it may deactivate the others. -/
structure RejectEffect where
  state : Disconnect
  deactivateThis : Bool
  mayDeactivateOthers : Bool
  deriving DecidableEq, Repr

/-- The reject's handling. -/
@[req "REQ-24301-6.5.2.4-003", req "REQ-24301-6.5.2.4-004", req "REQ-24301-6.5.2.4-005"]
def onReject (d : Disconnect) (cause : Nat) (withoutPdn others : Bool) : RejectEffect :=
  { state := { d with pending := false, t3492 := false }
    deactivateThis := !(cause = 49 && !withoutPdn)
    mayDeactivateOthers := cause = 49 && others }

/-- What a T3492 expiry does: resend four times, then abort locally. -/
inductive Expiry where
  | resend
  | abortLocally
  deriving DecidableEq, Repr

/-- The expiry, with the state afterwards. -/
@[req "REQ-24301-6.5.2.5-001"]
def onT3492 (d : Disconnect) : Expiry × Disconnect :=
  if d.expiries < 4 then (.resend, { d with expiries := d.expiries + 1, t3492 := true })
  else (.abortLocally, { d with pending := false, t3492 := false, expiries := d.expiries + 1 })

/-- What the UE does when it gives up on the PDN disconnection. -/
structure T3492Abort where
  deactivatesBearersLocally : Bool
  releasesPti : Bool
  transactionInactive : Bool
  deriving DecidableEq, Repr

/-- After four retransmissions, the fifth expiry of T3492 aborts the procedure: `earlier` counts
the expiries before this one. -/
@[req "REQ-24301-6.5.2.5-002"]
def t3492Abort (earlier : Nat) : Option T3492Abort :=
  if earlier < 4 then none
  else some { deactivatesBearersLocally := true, releasesPti := true, transactionInactive := true }

/-- The TRACKING AREA UPDATE REQUEST that synchronises the contexts. -/
structure StatusTau where
  epsBearerContextStatus : List Nat
  deriving DecidableEq, Repr

/-- Back in E-UTRAN coverage the UE reports its EPS bearer context status. -/
@[req "REQ-24301-6.5.2.5-003"]
def onCoverage (backInEutran : Bool) (activeBearers : List Nat) : Option StatusTau :=
  if backInEutran then some ⟨activeBearers⟩ else none

/-- A message for the connection being disconnected. -/
inductive Collision where
  | activateDedicated
  | modify
  | deactivateDedicated
  deriving DecidableEq, Repr

/-- What happens to the message and to the disconnection. -/
structure CollisionEffect where
  messageIgnored : Bool
  disconnectProceeds : Bool
  deriving DecidableEq, Repr

/-- For the connection being disconnected, activation and modification are ignored and a dedicated
deactivation is carried out too; the disconnection goes on in all three cases. -/
@[req "REQ-24301-6.5.2.5-004", req "REQ-24301-6.5.2.5-005", req "REQ-24301-6.5.2.5-006"]
def onCollision (sameConnection : Bool) : Collision → Option CollisionEffect
  | .deactivateDedicated =>
    if sameConnection then some { messageIgnored := false, disconnectProceeds := true } else none
  | .activateDedicated | .modify =>
    if sameConnection then some { messageIgnored := true, disconnectProceeds := true } else none

/-! ## Protocol configuration options and ESM information -/

/-- With end to end support the extended IE carries the options. -/
@[req "REQ-24301-6.6.1.1-001"]
def usesExtendedPco (networkSupports ueSupports : Bool) : Bool := networkSupports && ueSupports

/-- The header of the information request and response: no bearer identity, the PTI of the
originating request. -/
structure Header where
  ebi : Option Nat
  pti : Nat
  deriving DecidableEq, Repr

/-- The request needs a security context and the transfer flag; its header. -/
@[req "REQ-24301-6.6.1.2.2-001", req "REQ-24301-6.6.1.2.2-002"]
def infoRequest (securityContext flag : Bool) (pti : Nat) : Option Header :=
  if securityContext && flag then some ⟨none, pti⟩ else none

/-- The UE's response with the protected options and the APN if required. -/
structure InfoResponse where
  header : Header
  options : List Nat
  apn : Option Nat
  deriving DecidableEq, Repr

/-- The response. -/
@[req "REQ-24301-6.6.1.2.3-001", req "REQ-24301-6.6.1.2.3-003"]
def infoResponse (request : Header) (options : List Nat) (apn : Option Nat) : InfoResponse :=
  ⟨⟨none, request.pti⟩, options, apn⟩

/-- The response ends the procedure; its options replace those of the attach. -/
@[req "REQ-24301-6.6.1.2.4-002"]
def onInfoResponse (_t3489 : Bool) (stored received : List Nat) : Bool × List Nat :=
  (false, if received.isEmpty then stored else received)

/-- A protocol configuration option of the UE. -/
structure PcoEntry where
  container : Nat
  needsProtection : Bool
  deriving DecidableEq, Repr

/-- The response carries every option that needs security protection, and the APN if required. -/
@[req "REQ-24301-6.6.1.2.3-002"]
def protectedResponse (request : Header) (options : List PcoEntry) (apnRequired : Bool)
    (apn : Nat) : InfoResponse :=
  { header := ⟨none, request.pti⟩
    options := (options.filter (·.needsProtection)).map (·.container)
    apn := if apnRequired then some apn else none }

/-- What a T3489 expiry does: resend twice, then abort and reject with #53. -/
inductive InfoExpiry where
  | resend
  | rejectPdn (cause : Nat)
  deriving DecidableEq, Repr

/-- The `n`-th expiry of T3489. -/
@[req "REQ-24301-6.6.1.2.6-001", req "REQ-24301-6.6.1.2.6-002"]
def onT3489 (n : Nat) : InfoExpiry := if n ≤ 2 then .resend else .rejectPdn 53

/-- The procedures that may carry options. -/
inductive Procedure where
  | activation
  | deactivation
  | modification
  | pdnConnectivity
  | pdnDisconnect
  | resourceAllocation
  | resourceModification
  | connectivityReject
  | disconnectReject
  | allocationReject
  | modificationReject
  deriving DecidableEq, Repr

/-- Options from the UE may ride on its requests and on the bearer procedures. -/
@[req "REQ-24301-6.6.1.3-001"]
def ueMayCarry : Procedure → Bool
  | .activation | .deactivation | .modification | .pdnConnectivity | .pdnDisconnect
  | .resourceAllocation | .resourceModification => true
  | _ => false

/-- Options from the gateway ride on bearer procedures and rejects. -/
@[req "REQ-24301-6.6.1.3-003"]
def gatewayMayCarry : Procedure → Bool
  | .pdnConnectivity | .pdnDisconnect | .resourceAllocation | .resourceModification => false
  | _ => true

/-! ## Notification -/

/-- The network may notify at any time while a connection or a transaction exists. -/
@[req "REQ-24301-6.6.2.1-001"]
def mayNotify (ueSupports connection transaction : Bool) : Bool :=
  ueSupports && (connection || transaction)

/-- The indicator goes up to the upper layer. -/
def onNotification (indicator : Nat) : Nat × String := (indicator, "upper layer")

/-- After an intra MME handover kept the NOTIFICATION message from being delivered, the MME sends it
again, on success or, with an S1 signalling connection, on failure. -/
@[req "REQ-24301-6.6.2.4-001", req "REQ-24301-6.6.2.4-002"]
def retransmitsNotification (notDelivered handoverDone failed s1Exists : Bool) : Bool :=
  notDelivered && (handoverDone || (failed && s1Exists))

/-! ## Remote UE report -/

/-- A remote UE as the relay reports it. -/
structure Remote where
  connected : Bool
  encryptedImsi : Option Nat
  ipv4 : Bool
  udpPorts : Option (Nat × Nat)
  tcpPorts : Option (Nat × Nat)
  deriving DecidableEq, Repr

/-- The report content. -/
structure Report where
  remote : Remote
  pkmfAddress : Option Nat
  defaultEbi : Nat
  udp : Option (Nat × Nat)
  tcp : Option (Nat × Nat)
  deriving DecidableEq, Repr

/-- The remote UEs whose information a report has to give. -/
structure RemoteChanges where
  newlyConnected : List Nat
  disconnected : List Nat
  deriving DecidableEq, Repr

/-- Every remote UE connected or disconnected since the last report. -/
@[req "REQ-24301-6.6.3.2-001"]
def remoteChanges (reported current : List Nat) : RemoteChanges :=
  { newlyConnected := current.filter fun u => u ∉ reported
    disconnected := reported.filter fun u => u ∉ current }

/-- The report about a remote UE: the PKMF address with an encrypted IMSI, the default bearer of
the relay connection and, with IPv4, the NAT port ranges of the enabled transports. -/
@[req "REQ-24301-6.6.3.2-002", req "REQ-24301-6.6.3.2-003", req "REQ-24301-6.6.3.2-004",
  req "REQ-24301-6.6.3.2-005"]
def report (r : Remote) (pkmf defaultEbi : Nat) : Report :=
  ⟨r, r.encryptedImsi.map fun _ => pkmf, defaultEbi,
    if r.ipv4 then r.udpPorts else none, if r.ipv4 then r.tcpPorts else none⟩

/-- No port ranges without IPv4. -/
theorem report_noPorts (r : Remote) (pkmf ebi : Nat) (h : r.ipv4 = false) :
    (report r pkmf ebi).udp = none ∧ (report r pkmf ebi).tcp = none := by
  simp [report, h]

/-- What the MME sends back for a REMOTE UE REPORT. -/
inductive ReportAnswer where
  | remoteUeReportResponse (header : Header)
  | esmStatus (status : Reject)
  deriving DecidableEq, Repr

/-- The response carries the PTI of the report; an unknown bearer gets ESM STATUS #43. -/
@[req "REQ-24301-6.6.3.3-001", req "REQ-24301-6.6.3.3-002", req "REQ-24301-6.6.3.6-001"]
def onReport (bearers : List Nat) (ebi pti : Nat) : ReportAnswer :=
  if ebi ∈ bearers then .remoteUeReportResponse ⟨none, pti⟩ else .esmStatus ⟨pti, 43⟩

/-- The UE's reporting transaction. -/
structure ReportState where
  t3493Running : Bool
  pending : Bool
  deriving DecidableEq, Repr

/-- The response stops T3493 and ends the transaction. -/
@[req "REQ-24301-6.6.3.4-001"]
def onReportResponse (s : ReportState) : ReportState :=
  { s with t3493Running := false, pending := false }

/-- T3493: resend twice, then abort. -/
@[req "REQ-24301-6.6.3.5-001", req "REQ-24301-6.6.3.5-002"]
def onT3493 (n : Nat) : Expiry := if n ≤ 2 then .resend else .abortLocally

/-! ## User data over the control plane -/

/-- The EMM mode. -/
inductive Mode where
  | connected
  | idle
  | idleSuspend
  deriving DecidableEq, Repr

/-- Who starts a transport of user data. -/
inductive Initiator where
  | ue
  | network
  deriving DecidableEq, Repr

/-- Either side may start in connected mode; only the UE may start in idle mode, with or without
suspend indication, inside a CONTROL PLANE SERVICE REQUEST. -/
@[req "REQ-24301-6.6.4.1-001", req "REQ-24301-6.6.4.1-002", req "REQ-24301-6.6.5.1-001",
  req "REQ-24301-6.6.5.1-002"]
def carrier : Initiator → Mode → Option (List String)
  | _, .connected => some ["ESM DATA TRANSPORT"]
  | .ue, .idle | .ue, .idleSuspend =>
    some ["CONTROL PLANE SERVICE REQUEST", "ESM DATA TRANSPORT"]
  | .network, _ => none

/-- The size of user data should not exceed the MTU, payload MTU for Ethernet frames. -/
@[req "REQ-24301-6.6.4.2-001", req "REQ-24301-6.6.4.2-002", req "REQ-24301-6.6.5.2-002",
  req "REQ-24301-6.6.5.2-003"]
def fits (ethernet : Bool) (length linkMtu payloadMtu : Nat) : Bool :=
  length ≤ if ethernet then payloadMtu else linkMtu

/-- The transport message. -/
structure Data where
  ebi : Nat
  payload : List Nat
  release : Option Nat
  deriving DecidableEq, Repr

/-- The UE passes data, bearer identity and release assistance to EMM. -/
def data (ebi : Nat) (payload : List Nat) (release : Option Nat) : Data :=
  ⟨ebi, payload, release⟩

/-- The MME forwards by the bearer identity to the PDN connection. -/
@[req "REQ-24301-6.6.4.2-004", req "REQ-24301-6.6.5.2-004"]
def route (connections : List (Nat × Nat)) (d : Data) : Option (Nat × List Nat) :=
  (connections.find? fun c => c.1 = d.ebi).map fun c => (c.2, d.payload)

/-- The network side passes the data and bearer identity to EMM. -/
@[req "REQ-24301-6.6.5.3-001"]
def netData (ebi : Nat) (payload : List Nat) : Data := ⟨ebi, payload, none⟩

/-- The T3396 timers of the UE. -/
structure T3396 where
  apns : List Nat
  noApn : Bool
  deriving DecidableEq, Repr

/-- Received data goes up and stops T3396 for the connection's APN, or for no APN unless the
request was for emergency. -/
@[req "REQ-24301-6.6.4.3-003", req "REQ-24301-6.6.4.3-004"]
def onData (t : T3396) (d : Data) (apn : Option Nat) (normalRequest : Bool) : List Nat × T3396 :=
  (d.payload, match apn with
    | some a => { t with apns := t.apns.filter (· ≠ a) }
    | none => if normalRequest then { t with noApn := false } else t)

/-- The same when the data arrives through EMM. -/
@[req "REQ-24301-6.6.5.3-004", req "REQ-24301-6.6.5.3-005"]
def onEmmData (t : T3396) (d : Data) (apn : Option Nat) (normalRequest : Bool) :
    List Nat × T3396 :=
  onData t d apn normalRequest

/-- What the ESM entity hands to the upper layers. -/
structure ToUpperLayers where
  userData : List Nat
  deriving DecidableEq, Repr

/-- Received user data, from the message or from EMM, goes to the upper layers. -/
@[req "REQ-24301-6.6.4.3-002", req "REQ-24301-6.6.5.3-003"]
def forwardToUpperLayers (d : Data) : ToUpperLayers := { userData := d.payload }

/-- With T3396 running only high priority or exception data may be sent. -/
@[req "REQ-24301-6.6.4.4-001"]
def maySendData (t3396 ac11to15 exceptionData exceptionAllowed : Bool) : Bool :=
  !t3396 || ac11to15 || (exceptionData && exceptionAllowed)

/-- The same rule with overhead reduction. -/
@[req "REQ-24301-6.6.5.4-001", req "REQ-24301-6.6.5.4-002", req "REQ-24301-6.6.5.4-003"]
def maySendReduced (t3396 ac11to15 exceptionData exceptionAllowed : Bool) : Bool :=
  maySendData t3396 ac11to15 exceptionData exceptionAllowed

/-- What follows a transmission failure indication. -/
inductive Retry where
  | afterTau (signallingActive : Bool)
  | serviceRequestNow
  | nothing
  deriving DecidableEq, Repr

/-- Outside the TAI list: abort, update with "signalling active", retry; inside it or unchanged:
retry at once with a service request, if data remains. -/
@[req "REQ-24301-6.6.4.4-002", req "REQ-24301-6.6.4.4-003"]
def onTransmissionFailure (taiChanged inList cpStillUsed dataExists : Bool) : Retry :=
  if taiChanged && !inList then
    (if cpStillUsed && dataExists then .afterTau true else .nothing)
  else if dataExists then .serviceRequestNow else .nothing

/-- With the TAI unchanged or still in the TAI list, data that remains is sent again at once in an
ESM DATA TRANSPORT message inside a CONTROL PLANE SERVICE REQUEST. -/
@[req "REQ-24301-6.6.4.4-004"]
def reinitiateAtOnce (taiChanged inList dataExists : Bool) : Option (List String) :=
  if (!taiChanged || inList) && dataExists then
    some ["CONTROL PLANE SERVICE REQUEST", "ESM DATA TRANSPORT"]
  else none

/-- What the NAS gives the lower layers, and the uplink NAS COUNT afterwards. -/
structure NasMacResult where
  nasMac : Nat
  countLsb5 : Nat
  nextUplinkCount : Nat
  deriving DecidableEq, Repr

/-- The NAS MAC with the five low bits of the uplink NAS COUNT used for it, after which the count
goes up by one. The MAC computation itself (TS 33.401) is a parameter. -/
@[req "REQ-24301-6.6.4.4-005", req "REQ-24301-6.6.4.4-006"]
def nasMacFor (mac : Nat → Nat) (uplinkCount : Nat) : NasMacResult :=
  { nasMac := mac uplinkCount
    countLsb5 := uplinkCount % 32
    nextUplinkCount := uplinkCount + 1 }

/-! ## ESM STATUS -/

/-- The action on a received ESM STATUS. -/
inductive Action where
  | abortAndDeactivateBearer
  | abortByPti
  | abortByPtiOrBearer
  | none
  deriving DecidableEq, Repr

/-- UE and MME react alike to the causes. -/
def actionFor (cause : Nat) : Action :=
  if cause = 43 then .abortAndDeactivateBearer
  else if cause = 81 then .abortByPti
  else if cause = 97 then .abortByPtiOrBearer
  else .none

/-- The UE's reaction. -/
@[req "REQ-24301-6.7-002", req "REQ-24301-6.7-003", req "REQ-24301-6.7-004"]
def onStatusUe (cause : Nat) : Action := actionFor cause

/-- The MME's reaction. -/
@[req "REQ-24301-6.7-007", req "REQ-24301-6.7-008", req "REQ-24301-6.7-009"]
def onStatusMme (cause : Nat) : Action := actionFor cause

/-- Any other cause leads to no state transition. -/
@[req "REQ-24301-6.7-005"]
theorem other_cause (cause : Nat) (h43 : cause ≠ 43) (h81 : cause ≠ 81) (h97 : cause ≠ 97) :
    onStatusUe cause = .none := by
  simp [onStatusUe, actionFor, h43, h81, h97]

end FiveGLean.TS24301.EsmMore
