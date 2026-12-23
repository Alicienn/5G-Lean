/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38413.Misc.Views
import FiveGLean.TS38413.ApId
import FiveGLean.Core.LTS
import FiveGLean.Core.Compose

/-!
# State, inputs and effects of the miscellaneous procedures

One state type serves both sides: each side uses the fields that concern it.
The machines are `Machine NodeState (NgMsg ⊕ Env) (NgMsg ⊕ Eff)`: the left
summand of an input is a message received from the peer, the right one a
trigger from the environment (upper layer, lower layer, implementation
decision); outputs are messages to the peer or effects toward the environment.

Implementation choices (whether resources are available, whether a feature is
supported, the cause of a failure) are parameters (`Cfg`) or environment inputs
(`Env.decide`), never fixed by the model.
-/

namespace FiveGLean.TS38413.Misc

open FiveGLean.ASN1 FiveGLean.Core

/-- A procedure instance in progress: the procedure, the UE NGAP IDs and the IEs
that the response copies from the request. -/
structure Pend where
  ep : EP
  amfUe : Option Nat := none
  ranUe : Option Nat := none
  key : List (Nat × Val) := []
  deriving BEq, Repr, Inhabited

/-- The identity of the procedure instance started by an initiating message. -/
def pendOf (m : NgMsg) : Pend :=
  { ep := m.ep, amfUe := m.amfUeId, ranUe := m.ranUeId,
    key := (echoIds m.ep).filterMap fun i => (m.find? i).map (i, ·) }

/-- The outcome chosen by the responder of a class 1 procedure. -/
inductive Decision where
  /-- Successful outcome; `extras` are the IEs of the response that are not
  copied from the request. -/
  | accept (extras : List (Nat × Val))
  /-- Unsuccessful outcome (only for the procedures that have a failure
  message); `extras` are the IEs other than the copied ones and the cause. -/
  | reject (cause : Cause) (extras : List (Nat × Val))
  deriving Repr, Inhabited, BEq

/-- Static parameters of a node. -/
structure Cfg where
  /-- Whether the node supports the optional feature carried by an IE ("if
  supported" in the clauses). -/
  supported : Nat → Bool := fun _ => true
  /-- Whether the NG-RAN node is a gNB (an ng-eNB otherwise). -/
  isGnb : Bool := true
  /-- Non-terrestrial network operation is supported. -/
  ntn : Bool := false
  /-- Cells designated by a warning area (`Warning Area List` item or area). -/
  cellsOf : Val → List Nat := fun _ => []
  /-- All the cells of the NG-RAN node. -/
  allCells : List Nat := []
  /-- The value reporting the given cells in a completed/cancelled area list. -/
  areasVal : List Nat → Val := fun cs => .seqOf (cs.map fun (c : Nat) => Val.int (c : Int))
  /-- The `Broadcast Cancelled Area List` for the given cells; the flag asks for
  the *Number of Broadcasts* set to 0 (cancel-all). -/
  cancelledVal : List Nat → Bool → Val := fun cs z => .seq [some (.seqOf (cs.map fun (c : Nat) => Val.int (c : Int))), some (.bool z)] []
  /-- The cells listed by a `Broadcast Completed Area List` value. -/
  completedCells : Val → List Nat := fun v => (V.elems v).filterMap V.nat?
  /-- The cells listed by a `Broadcast Cancelled Area List` value. -/
  cancelledCells : Val → List Nat := fun v =>
    match V.field? v 0 with
    | some l => (V.elems l).filterMap V.nat?
    | none => []
  /-- Decodes the contents of an open type or `OCTET STRING (CONTAINING T)`. -/
  decodeOpen : String → Val → Option Val := fun _ v =>
    match v with | .open _ | .octets _ => none | v => some v
  /-- Whether each optional MDT measurement configuration is supported. -/
  itemSupported : MdtItem → Bool := fun _ => true
  /-- Optional measurement configurations of an MDT configuration. -/
  mdtItems : Val → List MdtItem := fun _ => []
  /-- Cause of the Error Indication raised by an AP ID error (clause 10.6). -/
  apCause : Cause := .radioNetwork 15
  /-- Cause of a Trace Failure Indication due to an ongoing handover. -/
  traceCause : Cause := .radioNetwork 0
  /-- Cause of a Location Reporting Failure Indication (duplicate reference IDs). -/
  locCause : Cause := .protocol .semanticError
  /-- The A-IoT CN node initiates the release of a session by itself where the
  text says "should" (clauses 8.20.2.2 and 8.20.5.2). -/
  autoRelease : Bool := true
  /-- Contents of the transfer IE of an A-IoT Session Release Command sent on
  the initiative of the AMF side. -/
  releaseTransfer : Val := .octets []

/-- An ongoing warning broadcast in one cell. -/
structure Bcast where
  msgId : Val
  serial : Val
  cell : Nat
  deriving BEq, Repr, Inhabited

/-- The plan to broadcast a warning message in some cells (effect of a
WRITE-REPLACE WARNING REQUEST). -/
structure BcastPlan where
  cells : List Nat
  msgId : Val
  serial : Val
  /-- Broadcast the Primary Notification irrespective of the repetition period
  and the number of broadcasts (Warning Type present). -/
  primary : Bool
  /-- Schedule the warning message itself (Data Coding Scheme and Warning
  Message Contents both present, and not excluded by the abnormal conditions). -/
  secondary : Bool
  /-- Broadcast indefinitely. -/
  indefinite : Bool
  repetition : Nat
  broadcasts : Nat
  /-- The warning area coordinates to broadcast with the message. -/
  coords : Option Val
  /-- Cells where other messages are being broadcast and are kept
  (Concurrent Warning Message Indicator present). -/
  concurrent : Bool
  deriving BEq, Repr, Inhabited

/-- The effect of a TRACE START on the trace and MDT sessions. -/
structure TracePlan where
  traceSession : Bool
  mdtSession : Bool
  ignoreInterfacesAndDepth : Bool
  items : List MdtItem
  plmnList : Option Val
  pniNpnScope : Option Val
  usesAreaScopePniNpn : Bool
  sliceScope : Option Val
  mnOnly : Bool
  deriving BEq, Repr, Inhabited

/-- Why the machine did not apply a trigger of the environment. -/
inductive Refusal where
  /-- Not a message this side may initiate, or a malformed one. -/
  | notInitiable
  | missingIEs (ids : List Nat)
  /-- The UE NGAP ID pair is not an established UE-associated connection. -/
  | noConnection
  /-- The decision concerns no received request. -/
  | noRequest
  /-- A failure was chosen for a procedure without failure message. -/
  | noFailureMessage
  /-- The response built is not well formed (a mandatory IE is missing). -/
  | badResponse (ids : List Nat)
  /-- The sender-side rule of the clause is violated by the message. -/
  | senderRule
  deriving BEq, Repr, Inhabited

/-- Why a received message was ignored. -/
inductive Ignored where
  /-- Unknown or unreachable Routing ID (clause 8.10.4). -/
  | unknownRouting
  /-- Logical error (clause 10.4). -/
  | logicalError
  /-- The IE is ignored by rule. -/
  | ie (id : Nat)
  /-- The Area of Interest List of a Location Reporting Request Type (clause 8.12.1.3). -/
  | aoiList
  deriving BEq, Repr, Inhabited

/-- Effects toward the environment. -/
inductive Eff where
  | refused (why : Refusal)
  /-- Initiate an Error Indication for UE-associated AP ID errors (clause 10.6). -/
  | apError (ids : List Nat) (cause : Cause)
  /-- A message that is not expected in the current state or direction. -/
  | unexpected (m : NgMsg)
  | ignored (m : NgMsg) (why : Ignored)
  /-- A received request for the environment to decide upon (`Env.decide`). -/
  | request (m : NgMsg)
  /-- A received indication; the node acts as specified elsewhere. -/
  | act (m : NgMsg)
  /-- The response or failure message received for a request that was sent. -/
  | outcome (req : NgMsg) (resp : NgMsg)
  /-- The node takes the IE into account (or uses it) in the named procedure. -/
  | use (ep : EP) (ie : Nat) (v : Val)
  /-- Warning broadcast (8.9). -/
  | prioritise
  | broadcast (plan : BcastPlan)
  | stopBroadcast (cells : List Nat) (msgId serial : Val)
  | stopAllBroadcasts (cells : List Nat)
  /-- AMF: outcome of a Write-Replace Warning: the cells where the broadcast is
  completed, `none` when the IE is absent (unsuccessful in every cell). -/
  | warnOutcome (msgId serial : Val) (requested : List Nat) (completed : List Nat)
      (allUnsuccessful : Bool)
  /-- AMF: outcome of a PWS Cancel: for each requested area whether a broadcast
  was stopped (`false`: the node had none to stop). -/
  | cancelOutcome (msgId serial : Val) (requested : List Nat) (stopped : List Nat)
      (noneToStop : Bool)
  /-- NRPPa PDU for the NRPPa layer (8.10): routing ID, PDU, UE IDs. -/
  | nrppa (routing pdu : Val) (amfUe ranUe : Option Nat)
  /-- Trace (8.11). -/
  | startTrace (ranUe : Nat) (traceId : Val) (plan : TracePlan)
  | stopTrace (ranUe : Nat) (traceId : Val)
  | privacy (v : Val)
  /-- Location reporting (8.12). -/
  | locationAction (ranUe : Nat) (ev : EventType) (includePSCell : Bool)
  | locationStore (ranUe : Nat) (aoiRefs : List Nat)
  | locationStop (ranUe : Nat) (refs : List Nat)
  /-- TNLA binding (8.13). -/
  | releaseBinding (ranUe : Nat)
  /-- Radio capability (8.14). -/
  | determineIms (cap : Val)
  | requestUeCapability (ranUe : Nat)
  | storeCapability (amfUe : Nat) (cap : Val)
  /-- Secondary RAT (8.15): the PDU sessions whose usage is buffered
  (Handover Flag) and those handed to the SMF. -/
  | smfUsage (pduSession : Nat) (transfer : Val) (buffer : Bool)
  /-- RIM (8.16): transparent transfer toward the target RAN node. -/
  | forwardRim (target : Val) (m : NgMsg)
  | rim (v : Val)
  /-- MBS (8.17, 8.18): effects on the NG-RAN node resources and on the MB-SMF. -/
  | ntnServiceArea (session : Val) (v : Val)
  | mbsEstablish (session : Val) (broadcast : Bool)
  | mbsRelease (session : Val)
  | mbsActivate (session : Val)
  | mbsDeactivate (session : Val)
  | mbSmf (session : Val) (what : String) (v : Val)
  /-- Timing synchronisation (8.19). -/
  | tssStart (routing : Val)
  | tssStop (routing : Val)
  /-- A-IoT (8.20). -/
  | aiotRelease (id : AiotId)
  | aiotComplete (id : AiotId)
  deriving BEq, Repr, Inhabited

/-- Triggers from the environment. -/
inductive Env where
  /-- The upper layer asks for the initiating message `m` to be sent. -/
  | initiate (m : NgMsg)
  /-- The implementation decides the outcome of a received class 1 request. -/
  | decide (p : Pend) (d : Decision)
  /-- A UE-associated logical connection was established by another procedure
  (`loc` allocated by this node, `rem` by the peer). -/
  | newConn (loc rem : Nat)
  /-- gNB: the UE is (or is no longer) being handed over. -/
  | handover (ranUe : Nat) (b : Bool)
  /-- gNB: UE context and NG-U exist for the UE; the UE TNLA binding exists. -/
  | ueContext (ranUe : Nat)
  /-- gNB: UE radio capability information is (not) available. -/
  | ueCapKnown (ranUe : Nat) (b : Bool)
  /-- gNB: the UE radio capability information was obtained from the UE. -/
  | ueCapability (ranUe : Nat) (cap : Val)
  /-- gNB: new UE location information (a location change, a PSCell change when
  `pscell`, or the answer to a request). -/
  | location (ranUe : Nat) (uli : Val) (presence : Option Val) (pscell : Bool)
  /-- gNB: a location reporting request of another procedure failed, or an
  ongoing aerial UE flight information reporting failed. -/
  | locationFailed (ranUe : Nat) (cause : Cause) (aerial : Option Val)
  /-- AMF: the Routing ID is (no longer) known and reachable. -/
  | route (r : Val) (known : Bool)
  /-- AMF: the Routing ID is known for the UE. -/
  | ueRoute (amfUe : Nat) (r : Val) (known : Bool)
  /-- A multicast MBS session known to the node (`locDep`: location dependent). -/
  | mbsSession (session : Val) (locDep : Bool)
  /-- AMF: the follow-on commands of an A-IoT session have all been transmitted. -/
  | followOnDone (id : AiotId)
  deriving Repr, Inhabited

/-- A trace session of a UE (gNB). -/
structure TraceRec where
  ranUe : Nat
  traceId : Val
  deriving BEq, Repr, Inhabited

/-- Location reporting of a UE (gNB). -/
structure LocRec where
  ranUe : Nat
  reqType : Val
  event : EventType
  refs : List Nat
  psCell : Bool
  deriving BEq, Repr, Inhabited

/-- An MBS session known to the node. -/
structure MbsRec where
  session : Val
  broadcast : Bool
  active : Bool
  locDep : Bool
  /-- Shared NG-U transport is unicast (the Distribution Setup request carried
  the Shared NG-U Unicast TNL Information). -/
  unicast : Bool
  deriving BEq, Repr, Inhabited

/-- An A-IoT session. -/
structure AiotRec where
  id : AiotId
  followOn : Bool
  complete : Bool
  followDone : Bool
  deriving BEq, Repr, Inhabited

/-- The state of a node. -/
structure NodeState where
  /-- Requests sent and not yet answered. -/
  awaiting : List (Pend × NgMsg) := []
  /-- Requests received and not yet answered. -/
  serving : List (Pend × NgMsg) := []
  /-- UE-associated logical connections (local ID, remote ID). gNB: local is
  the RAN UE NGAP ID; AMF: local is the AMF UE NGAP ID. -/
  conns : List Conn := []
  /-- gNB: warning broadcasts in progress. -/
  bcasts : List Bcast := []
  /-- AMF: routing IDs known and reachable. -/
  routes : List Val := []
  /-- AMF: routing IDs known for a UE. -/
  ueRoutes : List (Nat × Val) := []
  /-- gNB: trace sessions. -/
  traces : List TraceRec := []
  /-- gNB: UEs being handed over. -/
  handover : List Nat := []
  /-- gNB: location reporting. -/
  locs : List LocRec := []
  /-- gNB: UEs with a UE TNLA binding. -/
  bound : List Nat := []
  /-- gNB: UEs whose context and NG-U are kept. -/
  kept : List Nat := []
  /-- gNB: UEs with radio capability information. -/
  capKnown : List Nat := []
  /-- AMF: stored radio capability per AMF UE NGAP ID. -/
  capStore : List (Nat × Val) := []
  /-- AMF: further radio capability information per (AMF UE NGAP ID, IE identifier). -/
  capOther : List ((Nat × Nat) × Val) := []
  /-- Known MBS sessions. -/
  mbs : List MbsRec := []
  /-- gNB: routing IDs for which timing synchronisation status is reported. -/
  tss : List Val := []
  /-- A-IoT sessions. -/
  aiot : List AiotRec := []
  deriving Repr, Inhabited

abbrev Out := NgMsg ⊕ Eff

end FiveGLean.TS38413.Misc
