/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29274.Cause
import FiveGLean.TS29274.Ie.Part3
import FiveGLean.TS29274.MessageRules
import FiveGLean.TS29274.Transport

/-!
# TS 29.274 clause 7.2.9.1: when the elements of a Delete Session Request are sent

The message tables give each element a presence letter; the condition cells say
when it is sent, on which interface and with which value. Each rule here takes
the facts the condition names as parameters and returns what is sent. The
interface tells the sender: S11 the MME, S4 the SGSN, S5 and S8 the SGW, S2a
the TWAN and S2b the ePDG.
-/

namespace FiveGLean.TS29274.DeleteSession

open FiveGLean.Spec
open FiveGLean.TS29274.Transport (Interface)
open FiveGLean.TS29274.MessageRules (Node)

/-- S11 and S4, between the MME or SGSN and the SGW. -/
def fromCore (i : Interface) : Bool := i == .s11 || i == .s4

/-- S5 and S8, between the SGW and the PGW. -/
def toPgw (i : Interface) : Bool := i == .s5 || i == .s8

/-! ## Cause -/

/-- Cause value "ISR deactivation". -/
def isrDeactivationValue : Nat := 5

/-- The Cause of a request that deactivates ISR. -/
def isrCause (deactivating : Bool) (i : Interface) : Option Nat :=
  if deactivating && fromCore i then some isrDeactivationValue else none

/-- What the SGW sends in the Delete Bearer Request toward the node on which ISR
was activated. -/
def isrBearerDeletionCause (received : Nat) : Option Nat :=
  if received = isrDeactivationValue then some received else none

/-- Deactivating ISR on S4 or S11 sends the cause "ISR deactivation", and the SGW
passes the same value to the other node in a Delete Bearer Request. -/
@[req "REQ-29274-7.2.9.1-019"]
theorem isr_cause_passed_on (i : Interface) (h : fromCore i = true) :
    (isrCause true i).bind isrBearerDeletionCause = some isrDeactivationValue := by
  simp [isrCause, h, isrBearerDeletionCause]

/-- The MME or SGSN includes the Cause for an ISR deactivation or a network
failure. -/
@[req "REQ-29274-7.2.9.1-020"]
def coreSendsCause (deactivating networkFailure : Bool) (i : Interface) : Bool :=
  fromCore i && (deactivating || networkFailure)

/-- The SGW repeats on S5 and S8 the Cause it received. -/
@[req "REQ-29274-7.2.9.1-021"]
def sgwCause (received : Option Nat) (i : Interface) : Option Nat :=
  if toPgw i then received else none

/-! ## Linked EPS Bearer ID and Originating Node -/

/-- The default bearer of the connection being closed, on every interface of the
message except during a mobility with SGW relocation. -/
@[req "REQ-29274-7.2.9.1-022"]
def linkedBearer (defaultBearer : Nat) (sgwRelocation : Bool) (i : Interface) : Option Nat :=
  if !sgwRelocation && [.s4, .s11, .s5, .s8, .s2a, .s2b].contains i then some defaultBearer
  else none

/-- With ISR active the sender names its own node type. -/
@[req "REQ-29274-7.2.9.1-039"]
def originatingNode (isrActive : Bool) (sender : Node) (i : Interface) : Option Node :=
  if isrActive && fromCore i then some sender else none

/-- A bearer context held by the SGW for one of the two nodes of ISR. -/
structure NodeContext where
  node : Node
  lbi : Nat
  ebi : Nat
  deriving DecidableEq, Repr

/-- The SGW releases the contexts of the originating node in the connection
named by the LBI. -/
@[req "REQ-29274-7.2.9.1-040"]
def releaseForNode (contexts : List NodeContext) (node : Node) (lbi : Nat) : List NodeContext :=
  contexts.filter fun c => !(c.node == node && c.lbi == lbi)

/-- The contexts of the other node stay. -/
theorem releaseForNode_keeps (contexts : List NodeContext) (node : Node) (lbi : Nat)
    (c : NodeContext) (h : c ∈ contexts) (other : c.node ≠ node) :
    c ∈ releaseForNode contexts node lbi := by
  simp [releaseForNode, h, other]

/-! ## User location and time zone -/

/-- The MME or SGSN sends the location for a detach and for a disconnection
asked by the UE or the MME. -/
@[req "REQ-29274-7.2.9.1-023" "REQ-29274-7.2.9.1-026"]
def coreSendsLocation (detach disconnection : Bool) (i : Interface) : Bool :=
  fromCore i && (detach || disconnection)

/-- The identity carried by the location. -/
inductive LocationIdentity where
  | ecgi | cgiSai
  deriving DecidableEq, Repr

/-- The MME gives the E-UTRAN cell, the SGSN the CGI or SAI. -/
@[req "REQ-29274-7.2.9.1-024" "REQ-29274-7.2.9.1-027"]
def locationIdentity (sgsn : Bool) : LocationIdentity := if sgsn then .cgiSai else .ecgi

/-- The SGW repeats on S5 and S8 the location it received. -/
@[req "REQ-29274-7.2.9.1-025" "REQ-29274-7.2.9.1-028"]
def sgwLocation {α : Type} (received : Option α) (i : Interface) : Option α :=
  if toPgw i then received else none

/-- The location timestamp goes with the location. -/
@[req "REQ-29274-7.2.9.1-049"]
def coreSendsLocationTime (locationPresent : Bool) (i : Interface) : Bool :=
  fromCore i && locationPresent

/-- The SGW repeats the location timestamp it received. -/
@[req "REQ-29274-7.2.9.1-050"]
def sgwLocationTime (received : Option Nat) (i : Interface) : Option Nat :=
  if toPgw i then received else none

/-- The MME or SGSN sends the time zone for a detach or a disconnection when it
has changed. -/
@[req "REQ-29274-7.2.9.1-046"]
def coreSendsTimeZone (detach disconnection changed : Bool) (i : Interface) : Bool :=
  fromCore i && (detach || disconnection) && changed

/-- The SGW repeats the time zone only when the Operation Indication it received
is set. -/
@[req "REQ-29274-7.2.9.1-047"]
def sgwTimeZone {α : Type} (received : Option α) (operationIndication : Bool) (i : Interface) :
    Option α :=
  if toPgw i && operationIndication then received else none

/-- The TWAN sends its time zone on S2a. -/
@[req "REQ-29274-7.2.9.1-048"]
def twanSendsTimeZone (i : Interface) : Bool := i == .s2a

/-! ## Indication flags -/

/-- The element is sent when one of the flags of this message is set: Operation,
Scope or Release Over Any Access Indication. -/
@[req "REQ-29274-7.2.9.1-029"]
def indicationPresent (operation scope releaseAnyAccess : Bool) : Bool :=
  operation || scope || releaseAnyAccess

/-- The procedure that leads the MME or SGSN to delete the session. -/
inductive Procedure where
  | other
  | srnsRelocationCancelS4 (sgwChange : Bool)
  | interRatCancelSgwChange
  | tauSgwChange
  | rauSgwChange
  | gnGbRau
  | x2HandoverSgwChange
  | s1HandoverSgwChange
  | s1HandoverCancelSgwChange
  deriving DecidableEq, Repr

/-- Procedures in which the Operation Indication is not set. -/
def keepsPgwSession : Procedure → Bool
  | .srnsRelocationCancelS4 _ | .interRatCancelSgwChange | .tauSgwChange | .gnGbRau
  | .x2HandoverSgwChange | .s1HandoverSgwChange | .s1HandoverCancelSgwChange => true
  | .other | .rauSgwChange => false

/-- Operation Indication: set when the SGW has to forward the request to the
PGW, never by the ISR associated node in a detach nor in the listed mobility
cases. -/
@[req "REQ-29274-7.2.9.1-030" "REQ-29274-7.2.9.1-031" "REQ-29274-7.2.9.1-032"
  "REQ-29274-7.2.9.1-033"]
def operationIndication (pgwMustBeTold isrAssociatedSender detach : Bool) (p : Procedure)
    (i : Interface) : Bool :=
  fromCore i && pgwMustBeTold && !(isrAssociatedSender && detach) && !keepsPgwSession p

/-- Procedures that change the SGW and set the Scope Indication. -/
def changesSgw : Procedure → Bool
  | .tauSgwChange | .rauSgwChange | .x2HandoverSgwChange | .s1HandoverSgwChange
  | .interRatCancelSgwChange | .s1HandoverCancelSgwChange => true
  | .srnsRelocationCancelS4 sgwChange => sgwChange
  | .other | .gnGbRau => false

/-- Scope Indication. -/
@[req "REQ-29274-7.2.9.1-034"]
def scopeIndication (p : Procedure) (i : Interface) : Bool := fromCore i && changesSgw p

/-- Release Over Any Access Indication. -/
@[req "REQ-29274-7.2.9.1-035"]
def releaseAnyAccess (nbifomCapable wanted : Bool) (i : Interface) : Bool :=
  fromCore i && nbifomCapable && wanted

/-! ## Protocol configuration options -/

/-- The SGW passes to the PGW the options it received. -/
@[req "REQ-29274-7.2.9.1-037"]
def sgwPco (received : Option (List UInt8)) (i : Interface) : Option (List UInt8) :=
  if toPgw i then received else none

/-- The same for the extended options. -/
@[req "REQ-29274-7.2.9.1-072"]
def sgwExtendedPco (received : Option (List UInt8)) (i : Interface) : Option (List UInt8) :=
  if toPgw i then received else none

/-- A TWAN in multi-connection mode passes the options of the UE to the PGW. -/
@[req "REQ-29274-7.2.9.1-038"]
def twanPco (multiConnection : Bool) (fromUe : Option (List UInt8)) : Option (List UInt8) :=
  if multiConnection then fromUe else none

/-! ## Sender F-TEID for Control Plane -/

/-- The source MME or SGSN may send its F-TEID, except when it deletes
connections the target node does not support, in a mobility that changes the MME
or SGSN and keeps the SGW. -/
@[req "REQ-29274-7.2.9.1-041"]
def coreMaySendFteid (deletingUnsupported mmeOrSgsnChange sgwChange : Bool)
    (i : Interface) : Bool :=
  fromCore i && !(deletingUnsupported && mmeOrSgsnChange && !sgwChange)

/-- The SGW and the access gateways may send theirs. -/
@[req "REQ-29274-7.2.9.1-043"]
def gatewayMaySendFteid (i : Interface) : Bool := toPgw i || i == .s2a || i == .s2b

/-- The SGW sends it when it clears a PGW context left by a colliding Create
Session Request. -/
@[req "REQ-29274-7.2.9.1-045"]
def sgwSendsFteid (clearingCollision : Bool) (i : Interface) : Bool :=
  toPgw i && clearingCollision

/-- A received Sender F-TEID must be the last one received on that interface in
a Create Session or Modify Bearer Request. `history` is newest first. -/
@[req "REQ-29274-7.2.9.1-042" "REQ-29274-7.2.9.1-044"]
def acceptsFteid (history : List (Interface × Nat)) (i : Interface) (received : Option Nat) :
    Bool :=
  match received with
  | none => true
  | some f => history.lookup i == some f

/-- A newer F-TEID on the interface replaces the older one. -/
theorem acceptsFteid_newest (history : List (Interface × Nat)) (i : Interface) (old new : Nat)
    (h : old ≠ new) : acceptsFteid ((i, new) :: history) i (some old) = false := by
  simp [acceptsFteid, List.lookup, Ne.symm h]

/-! ## Release causes -/

/-- The MME sends the NAS release cause if it has one its policy lets the PGW
operator see. -/
@[req "REQ-29274-7.2.9.1-051"]
def mmeSendsReleaseCause (available permitted : Bool) (i : Interface) : Bool :=
  i == .s11 && available && permitted

/-- The SGW repeats it only when the Operation Indication it received is set. -/
@[req "REQ-29274-7.2.9.1-052"]
def sgwReleaseCause {α : Type} (received : Option α) (operationIndication : Bool)
    (i : Interface) : Option α :=
  if toPgw i && operationIndication then received else none

/-- The TWAN and the ePDG send their release cause under the same conditions. -/
@[req "REQ-29274-7.2.9.1-053" "REQ-29274-7.2.9.1-055"]
def accessSendsReleaseCause (available permitted : Bool) (i : Interface) : Bool :=
  (i == .s2a || i == .s2b) && available && permitted

/-- The protocols the release cause of an access gateway is taken from. -/
@[req "REQ-29274-7.2.9.1-054" "REQ-29274-7.2.9.1-056"]
def releaseCauseProtocols : Interface → List Ie.RanNasProtocol
  | .s2a => [.diameter, .esm]
  | .s2b => [.diameter, .ikev2]
  | _ => []

/-! ## TWAN and ePDG elements -/

/-- The TWAN sends its identifier on S2a. -/
@[req "REQ-29274-7.2.9.1-057"]
def twanSendsIdentifier (i : Interface) : Bool := i == .s2a

/-- With the identifier goes the time at which the TWAN acquired it. -/
@[req "REQ-29274-7.2.9.1-058" "REQ-29274-7.2.9.1-059"]
def twanIdentifierTime (identifierPresent : Bool) (acquiredAt : Nat) (i : Interface) :
    Option Nat :=
  if i == .s2a && identifierPresent then some acquiredAt else none

/-- The ePDG sends the WLAN location and its timestamp when it has them. -/
@[req "REQ-29274-7.2.9.1-067" "REQ-29274-7.2.9.1-068"]
def epdgWlanLocation {α β : Type} (location : Option α) (time : Option β) (i : Interface) :
    Option α × Option β :=
  if i == .s2b then (location, time) else (none, none)

/-- The ePDG always sends the local IP address of the UE. -/
@[req "REQ-29274-7.2.9.1-069"]
def epdgSendsLocalAddress (i : Interface) : Bool := i == .s2b

/-- How the IKE traffic of the UE is encapsulated. -/
inductive Encapsulation where
  | none | udp | tcp
  deriving DecidableEq, Repr

/-- Behind a NAT the ePDG sends the UDP or the TCP port of the UE, according to
the encapsulation. -/
@[req "REQ-29274-7.2.9.1-070" "REQ-29274-7.2.9.1-073"]
def epdgPort (natDetected : Bool) (e : Encapsulation) (udpPort tcpPort : Nat) (i : Interface) :
    Option Nat × Option Nat :=
  if i == .s2b && natDetected then
    (if e = .udp then some udpPort else none, if e = .tcp then some tcpPort else none)
  else (none, none)

/-! ## Secondary RAT usage, cell and overload -/

/-- What the MME is doing when it reports secondary RAT usage. -/
inductive UsageCase where
  | detach
  | pdnDisconnection
  | s1x2HandoverSgwRelocation
  | mmeSgwRelocation
  | interRatToGeranGb
  | interRatToUtranIu
  | combinedHandoverSrnsRelocation
  | routingAreaUpdate
  deriving DecidableEq, Repr

/-- The cases in which the request goes to the source SGW of a mobility. -/
def towardSourceSgw : UsageCase → Bool
  | .detach | .pdnDisconnection => false
  | .s1x2HandoverSgwRelocation | .mmeSgwRelocation | .interRatToGeranGb | .interRatToUtranIu
  | .combinedHandoverSrnsRelocation | .routingAreaUpdate => true

/-- Whether the MME includes a usage report it received from the eNodeB on S11,
and the IRPGW value it forces. A detach or disconnection needs the PLMN to have
configured reporting; toward the source SGW of a mobility IRPGW is 0. -/
@[req "REQ-29274-7.2.9.1-074" "REQ-29274-7.2.9.1-075" "REQ-29274-7.2.9.1-076"]
def mmeUsageReport (configured received : Bool) (c : UsageCase) (i : Interface) :
    Option (Option Bool) :=
  if i != .s11 || !received then none
  else if towardSourceSgw c then some (some false)
  else if configured then some none else none

/-- The SGW passes the report to the PGW when IRPGW is 1. -/
@[req "REQ-29274-7.2.9.1-078"]
def sgwUsageReport {α : Type} (received : Option α) (irpgw : Bool) (i : Interface) : Option α :=
  if toPgw i && irpgw then received else none

/-- The MME passes on the PSCell ID the eNodeB gave it. -/
@[req "REQ-29274-7.2.9.1-080"]
def mmePsCell {α : Type} (fromEnodeb : Option α) (i : Interface) : Option α :=
  if i == .s11 then fromEnodeb else none

/-- A SGW supporting overload control passes the information of the MME or SGSN
to the PGW. -/
@[req "REQ-29274-7.2.9.1-062"]
def sgwOverload {α : Type} (supports : Bool) (received : Option α) (i : Interface) : Option α :=
  if toPgw i && supports then received else none

/-- The Period of Validity sent with an overload metric: 0 when the metric is
null. -/
@[req "REQ-29274-7.2.9.1-084"]
def periodOfValiditySent (metric validity : Nat) : Nat := if metric = 0 then 0 else validity

/-- A receiver ignores the Period of Validity of a null metric. -/
@[req "REQ-29274-7.2.9.1-085"]
def periodOfValidityRead (metric validity : Nat) : Option Nat :=
  if metric = 0 then none else some validity

end FiveGLean.TS29274.DeleteSession
