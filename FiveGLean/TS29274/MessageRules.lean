/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29274.Cause
import FiveGLean.TS29274.Procedures
import FiveGLean.TS29274.Transport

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
@[req "REQ-29274-7.2.1-001" "REQ-29274-7.2.3-001" "REQ-29274-7.2.9.1-001"
  "REQ-29274-7.2.9.2-001"]
def requestPath : Node → Node → Bool
  | .mme, .sgw | .s4sgsn, .sgw | .sgw, .pgw | .epdg, .pgw | .twan, .pgw => true
  | _, _ => false

/-- The PGW initiated bearer messages go the other way. -/
def pgwInitiatedPath (a b : Node) : Bool := requestPath b a

theorem pgwInitiated_pgw_sgw : pgwInitiatedPath .pgw .sgw = true := rfl

/-! ## Collisions of Create Session Request (clause 7.2.1) -/

/-- The existing PDN connection the request collides with. -/
structure Collision where
  /-- It collides with a dedicated rather than the default bearer. -/
  dedicated : Bool
  /-- The request carries TEID zero, or an unassigned one. -/
  teidZeroOrUnknown : Bool
  /-- PGW S5/S8 control plane address of the new request differs. -/
  otherPgw : Bool
  deriving DecidableEq, Repr

/-- What is deleted before the new session is created. -/
inductive Deletion where
  | nothing | connection | dedicatedBearer
  deriving DecidableEq, Repr

/-- At the SGW: the connection, or the colliding dedicated bearer, is deleted
locally if the header TEID is zero or unknown. -/
@[req "REQ-29274-7.2.1-022" "REQ-29274-7.2.1-023" "REQ-29274-7.2.1-024"
  "REQ-29274-7.2.1-025"]
def sgwDeletes (c : Collision) : Deletion :=
  if !c.teidZeroOrUnknown then .nothing
  else if c.dedicated then .dedicatedBearer else .connection

/-- At the PGW the same applies, whatever the TEID. -/
@[req "REQ-29274-7.2.1-032" "REQ-29274-7.2.1-033" "REQ-29274-7.2.1-034"
  "REQ-29274-7.2.1-035"]
def pgwDeletes (c : Collision) : Deletion :=
  if c.dedicated then .dedicatedBearer else .connection

theorem pgwDeletes_something (c : Collision) : pgwDeletes c ≠ .nothing := by
  unfold pgwDeletes
  split <;> simp

/-- When the colliding request names another PGW, the old connection at the
former PGW is also released. -/
@[req "REQ-29274-7.2.1-026"]
def releaseAtOldPgw (c : Collision) : Bool := c.otherPgw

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
@[req "REQ-29274-7.2.1-027" "REQ-29274-7.2.1-028" "REQ-29274-7.2.1-029"
  "REQ-29274-7.2.1-030"]
def forwardToPgw (m : Forwarded) (selected own ownPort : Nat) : Forwarded :=
  { m with destinationIp := selected, sourceIp := own, sourcePort := ownPort, csrmfi := true }

@[req "REQ-29274-7.2.1-031"]
theorem forwardToPgw_body (m : Forwarded) (s o p : Nat) : (forwardToPgw m s o p).body = m.body :=
  rfl

/-! ## Elements of a restoration request -/

/-- Element groups of the Create Session Request for a PDN connection restored
after a PGW-C/SMF change: the mandatory ones and the identities of the UE must,
the described context elements shall, the UE local access ones may be sent. -/
@[req "REQ-29274-7.2.1-037" "REQ-29274-7.2.1-038" "REQ-29274-7.2.1-039"
  "REQ-29274-7.2.1-040"]
def restorationRequired : List String :=
  ["mandatory IEs", "IMSI or MEI", "MSISDN and PDN address", "location and serving network"]

/-- The UE local access elements are optional, and both indication flags are
set. -/
@[req "REQ-29274-7.2.1-041" "REQ-29274-7.2.1-042"]
def restorationOptional : List String := ["UE local IP, ports and WLAN location"]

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

/-- The ECGI carries the Primary PLMN identity when the MME/S4-SGSN and PGW are
of the same PLMN. -/
@[req "REQ-29274-7.2.1-285" "REQ-29274-7.2.4-043" "REQ-29274-7.2.5-036"
  "REQ-29274-7.2.7-208"]
def ecgiPlmn (p : PlmnIdentities) : Nat := p.primary

/-- The same rule in the other messages that carry location. -/
@[req "REQ-29274-7.2.9.1-082" "REQ-29274-7.2.10.2-051" "REQ-29274-7.2.16-043"
  "REQ-29274-7.2.17.1-025"]
def ecgiPlmnAlso (p : PlmnIdentities) : Nat := ecgiPlmn p

/-- TAI, RAI and ULI's other fields carry the core network operator. -/
@[req "REQ-29274-7.2.1-286" "REQ-29274-7.2.4-044" "REQ-29274-7.2.5-037"
  "REQ-29274-7.2.7-209"]
def taiPlmn (p : PlmnIdentities) : Nat := p.operator

/-- The same rule in the other messages. -/
@[req "REQ-29274-7.2.9.1-083" "REQ-29274-7.2.10.2-052" "REQ-29274-7.2.16-044"
  "REQ-29274-7.2.17.1-026"]
def taiPlmnAlso (p : PlmnIdentities) : Nat := taiPlmn p

/-! ## Elements sent on the S5/S8, S4/S11 and S2a/S2b interfaces -/

/-- Some elements (the Private Extension) may be sent on all of these
interfaces. -/
@[req "REQ-29274-7.2.1-284" "REQ-29274-7.2.3-047" "REQ-29274-7.2.4-042"
  "REQ-29274-7.2.9.1-081"]
def privateExtensionAllowed (_interface : Transport.Interface) : Bool := true

@[req "REQ-29274-7.2.9.2-075" "REQ-29274-7.2.10.1-042" "REQ-29274-7.2.10.2-050"
  "REQ-29274-7.2.14.1-016"]
def privateExtensionAllowedB : Transport.Interface → Bool := privateExtensionAllowed

@[req "REQ-29274-7.2.14.2-014" "REQ-29274-7.2.15-068" "REQ-29274-7.2.16-042"]
def privateExtensionAllowedC : Transport.Interface → Bool := privateExtensionAllowed

/-! ## Bearer resource failure and the response cause -/

/-- A Bearer Resource Failure Indication answers a failed UE or MS initiated
bearer resource allocation or modification. -/
@[req "REQ-29274-7.2.5-001" "REQ-29274-7.2.6-001" "REQ-29274-7.2.6-002"]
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

/-- With ISR, the SGW deactivates ISR and forwards the request on S5/S8. -/
@[req "REQ-29274-7.2.9.1-015" "REQ-29274-7.2.9.1-016"]
def onDeleteSessionIsr (isrActive : Bool) : Bool × Bool := (isrActive, true)

/-- It takes precedence over other tunnel management messages and does not
release the indirect forwarding tunnels during a handover. -/
@[req "REQ-29274-7.2.9.1-017" "REQ-29274-7.2.9.1-018"]
def precedence (isDeleteSession : Bool) : Nat := if isDeleteSession then 1 else 0

/-- The Delete Session Response carries a Cause. -/
@[req "REQ-29274-7.2.10.1-017" "REQ-29274-7.2.10.2-001" "REQ-29274-7.2.16-001"
  "REQ-29274-7.2.19-001"]
def responseFor (request : Nat) : Nat := request + 1

/-! ## Downlink Data Notification (clause 7.2.11) -/

/-- Events for which the SGW sends a Downlink Data Notification. -/
inductive DdnEvent where
  | downlinkData | errorIndicationFromSgsn | other
  deriving DecidableEq, Repr

/-- It shall be sent for downlink data without a user plane, and may be sent on
S4 after an Error Indication across S4-U. -/
@[req "REQ-29274-7.2.11.1-001" "REQ-29274-7.2.11.1-005" "REQ-29274-7.2.11.1-006"]
def ddn (e : DdnEvent) : Bool × Bool :=
  match e with
  | .downlinkData => (true, true)
  | .errorIndicationFromSgsn => (false, true)
  | .other => (false, false)

/-- The MME/SGSN acknowledges, and reports a failed paging or a rejected
service request with a Failure Indication, never once the Service Request was
received successfully. -/
@[req "REQ-29274-7.2.11.2-001" "REQ-29274-7.2.11.3-001" "REQ-29274-7.2.11.3-002"
  "REQ-29274-7.2.11.3-003"]
def failureIndication (paged responded rejected : Bool) : Bool :=
  paged && (!responded || rejected)

@[req "REQ-29274-7.2.11.3-004" "REQ-29274-7.2.11.3-005"]
theorem failureIndication_success (p : Bool) : failureIndication p true false = false := by
  simp [failureIndication]

/-! ## Modify Bearer Request and Modify Access Bearers -/

/-- The PGW accepts a Modify Bearer Request with no element. -/
@[req "REQ-29274-7.2.7-053" "REQ-29274-7.2.7-001" "REQ-29274-7.2.7-050"]
def emptyIsError (_elements : Nat) : Bool := false

/-- Changes reported by a Modify Bearer Request from the SGSN or MME. -/
inductive Change where
  | servingNetwork | userLocation | presenceReportingArea | ratType
  deriving DecidableEq, Repr

/-- Changes that make the MME or SGSN report to the SGW and PGW. -/
@[req "REQ-29274-7.2.7-054" "REQ-29274-7.2.7-055" "REQ-29274-7.2.7-056"
  "REQ-29274-7.2.7-057"]
def sgsnReports (changes : List Change) : Bool :=
  changes.contains .servingNetwork || changes.contains .userLocation

/-- The MME may report location changes too, and ISR active with a RAT change or
the CPRAI flag makes it report. -/
@[req "REQ-29274-7.2.7-058" "REQ-29274-7.2.7-061" "REQ-29274-7.2.7-065"
  "REQ-29274-7.2.7-210"]
def mmeReports (changed isrRatChanged cprai deferAllowed : Bool) : Bool :=
  (changed && !deferAllowed) || isrRatChanged || cprai

/-- Charging pause and unpause wait for the PGW acknowledgement; the SGW
forwards changes the PGW asked for. -/
@[req "REQ-29274-7.2.7-059" "REQ-29274-7.2.7-060" "REQ-29274-7.2.7-207"]
def sgwSendsModify (pauseRequested reportRequested anyCondition : Bool) : Bool :=
  pauseRequested || reportRequested || anyCondition

/-- At a TAU or RAU with SGW change the old MME or SGSN reports the change, and
the SGW passes presence reporting and secondary RAT usage on to the PGW. -/
@[req "REQ-29274-7.2.7-062" "REQ-29274-7.2.7-063" "REQ-29274-7.2.7-068"
  "REQ-29274-7.2.7-211"]
def sgwRelays (presence secondaryUsage : Bool) : Bool := presence || secondaryUsage

/-- The "MO Exception data" counter is incremented per RRC cause, may be deferred
and is reset once reported. -/
@[req "REQ-29274-7.2.7-066" "REQ-29274-7.2.7-067" "REQ-29274-7.2.8-002"]
def moCounter (count : Nat) (received reported : Bool) : Nat :=
  if reported then 0 else if received then count + 1 else count

theorem moCounter_reported (c : Nat) (r : Bool) : moCounter c r true = 0 := rfl

/-- The F-TEID of the SGW carries both address families, as the target node may
use another one than the source. -/
@[req "REQ-29274-7.2.8-063" "REQ-29274-7.2.8-064" "REQ-29274-7.2.25-021"
  "REQ-29274-7.2.25-022"]
def bothFamilies (ipv4 ipv6 : Bool) : Bool := ipv4 && ipv6

/-- Modify Access Bearers is used by an MME to an SGW that both support MABR,
and carries all bearer contexts of the UE. -/
@[req "REQ-29274-7.2.24-001" "REQ-29274-7.2.24-002" "REQ-29274-7.2.24-013"
  "REQ-29274-7.2.25-001"]
def mayUseMabr (sgwSupports mmeSupports : Bool) : Bool := sgwSupports && mmeSupports

/-- The SGW answers "Modifications not limited to S1-U bearers" when the request
needs signalling to the PGW, and the MME then repeats it with one Modify Bearer
Request per PDN connection. -/
@[req "REQ-29274-7.2.25-003" "REQ-29274-7.2.25-004"]
def onNotLimitedToS1U (connections : List Nat) : List Nat := connections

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

/-- Long NAS transmission delays extend the time allowed for a Delete Bearer
procedure. -/
@[req "REQ-29274-7.2.9.2-015" "REQ-29274-7.2.9.2-007"]
def waitTime (base : Nat) (extendedDelay : Bool) : Nat := if extendedDelay then 2 * base else base

/-- A Remote UE Report Acknowledge answers the notification, which travels from
the MME to the SGW and the PGW. -/
@[req "REQ-29274-7.2.26-001" "REQ-29274-7.2.27-001"]
def remoteUePath : List Node := [.mme, .sgw, .pgw]

end FiveGLean.TS29274.MessageRules
