/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29274.Ie.Indication
import FiveGLean.TS29274.Cause
import FiveGLean.TS29274.Transport
import FiveGLean.TS29274.Ie.Part1

/-!
# Behaviour attached to the tunnel management messages (clause 7.2)

What a node does besides filling the elements of a message: collisions of Create
Session Request with an existing PDN connection, forwarding to another PGW,
which identities are communicated in shared networks, Downlink Data
Notification, and the reporting of changes with Modify Bearer Request.
-/

namespace FiveGLean.TS29274.MessageRules

open FiveGLean.Spec FiveGLean.TS29274

/-! ## Common rules (clause 7.2.0) -/

/-- The Recovery element is included on first contact and after a restart. -/
@[req "REQ-29274-7.2.0-001"]
def includeRecovery (firstContact selfRestarted peerRestarted : Bool) : Bool :=
  firstContact || selfRestarted || peerRestarted

/-- A received Recovery element is handled as in an Echo Response; the rest of
the message is processed against the peer's new state. -/
@[req "REQ-29274-7.2.0-002"]
def onRecovery (stored received : Nat) : Bool × Nat := (decide (stored < received), max stored received)

/-! ## Direction of Create Session Request -/

/-- Nodes of the message paths. -/
inductive Node where
  | mme | s4sgsn | sgw | pgw | twan | epdg
  deriving DecidableEq, Repr

/-- Create Session Request goes from the MME or S4-SGSN to the SGW, from the SGW
to the PGW, and from the ePDG or TWAN to the PGW; its response goes back. -/
@[req "REQ-29274-7.2.1-001" "REQ-29274-7.2.5-001" "REQ-29274-7.2.9.1-001"]
def requestPath : Node → Node → Bool
  | .mme, .sgw | .s4sgsn, .sgw | .sgw, .pgw | .epdg, .pgw | .twan, .pgw => true
  | _, _ => false

/-- The PGW initiated bearer messages go the other way. -/
@[req "REQ-29274-7.2.3-001" "REQ-29274-7.2.9.2-001"
  "REQ-29274-7.2.15-001"]
def pgwInitiatedPath (a b : Node) : Bool := requestPath b a

theorem pgwInitiated_pgw_sgw : pgwInitiatedPath .pgw .sgw = true := rfl

/-! ## Collisions of Create Session Request (clause 7.2.1) -/

/-- The existing PDN connection the request collides with. -/
structure Collision where
  /-- It collides with a dedicated rather than the default bearer. -/
  dedicated : Bool
  /-- The request carries TEID zero in its header. -/
  teidZero : Bool
  /-- PGW S5/S8 control plane address of the new request differs. -/
  otherPgw : Bool
  deriving DecidableEq, Repr

/-- What is deleted before the new session is created. -/
inductive Deletion where
  | nothing | connection | dedicatedBearer
  deriving DecidableEq, Repr

/-- At the SGW: the PDN connection is deleted locally if the header TEID is zero
or the request collides with its default bearer; otherwise the colliding
dedicated bearer is deleted. -/
@[req "REQ-29274-7.2.1-024" "REQ-29274-7.2.1-025"]
def sgwDeletes (c : Collision) : Deletion :=
  if c.teidZero || !c.dedicated then .connection else .dedicatedBearer

/-- At the PGW the same applies, whatever the TEID. -/
@[req "REQ-29274-7.2.1-034" "REQ-29274-7.2.1-035"]
def pgwDeletes (c : Collision) : Deletion :=
  if c.dedicated then .dedicatedBearer else .connection

theorem pgwDeletes_something (c : Collision) : pgwDeletes c ≠ .nothing := by
  unfold pgwDeletes
  split <;> simp

/-- When the PDN connection is deleted and the request names another PGW, the
old connection at the former PGW is also released. -/
@[req "REQ-29274-7.2.1-026"]
def releaseAtOldPgw (c : Collision) : Bool := sgwDeletes c == .connection && c.otherPgw

/-- The PGW gives the new connection a fresh control plane F-TEID. -/
@[req "REQ-29274-7.2.1-036"]
def freshTeid (old : Nat) (next : Nat) : Nat := if next = old then next + 1 else next

theorem freshTeid_ne (o n : Nat) : freshTeid o n ≠ o := by
  unfold freshTeid
  split <;> omega

/-! ## Forwarding to another PGW -/

/-- A Create Session Request as seen on the wire. -/
structure Forwarded where
  destinationIp : Nat
  sourceIp : Nat
  sourcePort : Nat
  csrmfi : Bool
  body : List UInt8
  deriving DecidableEq, Repr

/-- A PGW that selects another PGW forwards the request unchanged but for the
destination, the CSRMFI flag and its own source address and port. -/
@[req "REQ-29274-7.2.1-029" "REQ-29274-7.2.1-030" "REQ-29274-7.2.1-031"]
def forwardToPgw (m : Forwarded) (selected own ownPort : Nat) : Forwarded :=
  { m with destinationIp := selected, sourceIp := own, sourcePort := ownPort, csrmfi := true }

@[req "REQ-29274-7.2.1-028"]
theorem forwardToPgw_body (m : Forwarded) (s o p : Nat) : (forwardToPgw m s o p).body = m.body :=
  rfl

/-! ## Communicating identities in shared networks -/

/-- PLMN identities carried towards the PGW. -/
structure PlmnIdentities where
  /-- Primary PLMN, sent in the ECGI. -/
  primary : Nat
  /-- Common PLMN shared by the operators, sent in the Common TAI. -/
  common : Nat
  /-- Core network operator selected for the UE. -/
  operator : Nat
  deriving DecidableEq, Repr

/-- The PLMN identity of the ECGI. -/
def ecgiPlmn (p : PlmnIdentities) : Nat := p.primary

/-- When the MME/S4-SGSN and the PGW are of the same PLMN, the ECGI carries the
Primary PLMN identity and the SAI or CGI the Common one. The result is the pair
(ECGI, SAI/CGI). -/
@[req "REQ-29274-7.2.1-285" "REQ-29274-7.2.4-043" "REQ-29274-7.2.5-036"
  "REQ-29274-7.2.7-208"]
def locationPlmns (p : PlmnIdentities) : Nat × Nat := (ecgiPlmn p, p.common)


/-- TAI, RAI and ULI's other fields carry the core network operator. -/
@[req "REQ-29274-7.2.1-286" "REQ-29274-7.2.4-044" "REQ-29274-7.2.5-037"
  "REQ-29274-7.2.7-209"]
def taiPlmn (p : PlmnIdentities) : Nat := p.operator


/-! ## Bearer resource failure and the response cause -/

/-- A Bearer Resource Failure Indication answers a failed UE or MS initiated
bearer resource allocation or modification. -/
@[req "REQ-29274-7.2.6-001" "REQ-29274-7.2.6-002"]
def bearerResourceReply (succeeded : Bool) : Option Nat := if succeeded then none else some 69

/-- When the default bearer fails, the message level cause is a failure. -/
@[req "REQ-29274-7.2.8-003" "REQ-29274-7.2.25-002"]
def messageCause (defaultBearerFailed : Bool) (bearerCauses : List Nat) : Nat :=
  if defaultBearerFailed then CauseValue.requestRejected
  else if bearerCauses.all (· == CauseValue.requestAccepted) then CauseValue.requestAccepted
  else CauseValue.requestAcceptedPartially

theorem messageCause_default (l : List Nat) :
    messageCause true l = CauseValue.requestRejected := rfl

/-- A command of a Delete Bearer Command that could not delete any bearer is
answered with a failure indication; with TEID zero and "Context not found" the
SGW releases the bearers. -/
@[req "REQ-29274-7.2.17.2-003" "REQ-29274-7.2.17.2-004"]
def deleteBearerFailure (deleted : List Nat) (cause teid : Nat) : Bool × Bool :=
  (deleted.isEmpty, teid == 0 && cause == CauseValue.contextNotFound)

/-! ## Delete Session Request (clause 7.2.9.1) -/

/-- With ISR active the SGW deactivates ISR on a Delete Session Request, and
forwards it to the PGW only once both the MME and the SGSN have sent theirs.
The result is the pair (deactivate ISR, forward now). -/
@[req "REQ-29274-7.2.9.1-016" "REQ-29274-7.2.9.1-015"]
def onDeleteSessionIsr (isrActive otherNodeReceived : Bool) : Bool × Bool :=
  (isrActive, !isrActive || otherNodeReceived)

/-- It takes precedence over other tunnel management messages and does not
release the indirect forwarding tunnels during a handover. -/
@[req "REQ-29274-7.2.9.1-017"]
def precedence (isDeleteSession : Bool) : Nat := if isDeleteSession then 1 else 0

/-- The Delete Session Response carries a Cause. -/
@[req "REQ-29274-7.2.10.2-001" "REQ-29274-7.2.16-001" "REQ-29274-7.2.19-001" "REQ-29274-7.2.25-001"]
def responseFor (request : Nat) : Nat := request + 1

/-! ## Downlink Data Notification (clause 7.2.11) -/

/-- Events for which the SGW sends a Downlink Data Notification. -/
inductive DdnEvent where
  | downlinkData | errorIndicationFromSgsn | other
  deriving DecidableEq, Repr

/-- It shall be sent for downlink data without a user plane, and may be sent on
S4 after an Error Indication across S4-U. -/
@[req "REQ-29274-7.2.11.1-006"]
def ddn (e : DdnEvent) : Bool × Bool :=
  match e with
  | .downlinkData => (true, true)
  | .errorIndicationFromSgsn => (false, true)
  | .other => (false, false)

/-- The MME/SGSN acknowledges, and reports a failed paging or a rejected
service request with a Failure Indication, never once the Service Request was
received successfully. -/
@[req "REQ-29274-7.2.11.3-001" "REQ-29274-7.2.11.3-002" "REQ-29274-7.2.11.3-004"]
def failureIndication (paged responded rejected : Bool) : Bool :=
  paged && (!responded || rejected)

@[req "REQ-29274-7.2.11.3-005"]
theorem failureIndication_success (p : Bool) : failureIndication p true false = false := by
  simp [failureIndication]

/-! ## Modify Bearer Request and Modify Access Bearers -/



/-- A ULI change is reported as soon as it is detected unless the MME/S4-SGSN is
configured to defer it until a user plane is established and none is. -/
@[req "REQ-29274-7.2.7-210"]
def reportUliNow (configuredDefer userPlaneEstablished : Bool) : Bool :=
  !configuredDefer || userPlaneEstablished



/-- The "MO Exception data" counter is incremented per RRC cause, may be deferred
and is reset once reported. -/
@[req "REQ-29274-7.2.7-066" "REQ-29274-7.2.8-002"
  "REQ-29274-7.3.14-004"]
def moCounter (count : Nat) (received reported : Bool) : Nat :=
  if reported then 0 else if received then count + 1 else count

theorem moCounter_reported (c : Nat) (r : Bool) : moCounter c r true = 0 := rfl

/-- An SGW F-TEID serving a handover between IP versions carries both
addresses: flags V4 (bit 8) and V6 (bit 7) of octet 5. -/
@[req "REQ-29274-7.2.25-022" "REQ-29274-7.2.8-064"]
def carriesBothFamilies (fteid : FiveGLean.TS29244.Ie.Env) : Bool :=
  FiveGLean.TS29244.Ie.bitAt fteid 0 8 && FiveGLean.TS29244.Ie.bitAt fteid 0 7

/-- Modify Access Bearers is used by an MME to an SGW that both support MABR,
and carries all bearer contexts of the UE. -/
@[req "REQ-29274-7.2.24-002"]
def mayUseMabr (sgwSupports mmeSupports : Bool) : Bool := sgwSupports && mmeSupports


/-- A Release Access Bearers Request from an MME is refused when the SGW holds
SGSN user plane TEIDs, and the other way round. -/
@[req "REQ-29274-7.2.21-016"]
def releaseAllowed (holdsSgsnTeids originatorIsMme : Bool) : Bool :=
  !(holdsSgsnTeids && originatorIsMme)

/-- With deferred reporting of subscription changes supported everywhere, the
MME holds the Modify Bearer Command until the UE is reachable. -/
@[req "REQ-29274-7.2.14.1-003"]
def sendModifyBearerCommand (deferredReporting reachable : Bool) : Bool :=
  !deferredReporting || reachable


/-- A Remote UE Report Acknowledge answers the notification, which travels from
the MME to the SGW and the PGW. -/
@[req "REQ-29274-7.2.26-001"]
def remoteUePath : List Node := [.mme, .sgw, .pgw]

/-! ## Presence of the Indication element -/

/-- The Indication element is sent exactly when one of the flags that apply to
the message is set. -/
@[req "REQ-29274-7.2.1-085" "REQ-29274-7.2.3-019" "REQ-29274-7.2.7-101"
  "REQ-29274-7.2.8-019"]
def indicationIncluded (applicable : List Ie.Flag) (value : List UInt8) : Bool :=
  !(Ie.applicableFlags applicable value).isEmpty

end FiveGLean.TS29274.MessageRules
