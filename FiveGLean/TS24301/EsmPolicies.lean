/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 24.301 clause 6.3: identities, retransmission, congestion and rate control, services

Computable model of the PTI and EPS bearer identity of ESM messages, retransmission after
mobility, APN and group congestion control, rate control, PS data off, Reliable Data Service and
UAS services. Every `@[req]` declaration cites at most four requirements, all of which it encodes.
-/

namespace FiveGLean.TS24301.EsmPolicy

open FiveGLean.Spec

/-! ## Message identities -/

/-- A procedure transaction identity: a value or "no PTI assigned". -/
abbrev Pti := Option Nat

/-- The header identities: PTI and EPS bearer identity, `none` meaning "not assigned". -/
structure Header where
  pti : Pti
  ebi : Option Nat
  deriving DecidableEq, Repr

/-- A transaction request: a valid PTI and no EPS bearer identity. -/
@[req "REQ-24301-6.3.2-001"]
def transactionRequest (pti : Nat) : Header := ⟨some pti, none⟩

/-- The remote UE report of a ProSe UE-to-network relay: a valid PTI and a valid EPS bearer
identity. -/
@[req "REQ-24301-6.3.2-002"]
def remoteReportRequest (pti ebi : Nat) : Header := ⟨some pti, some ebi⟩

/-- The response to a transaction: the same PTI, no bearer, except the remote report response
which echoes the relay's bearer. -/
@[req "REQ-24301-6.3.2-003", req "REQ-24301-6.3.2-004", req "REQ-24301-6.3.2-005"]
def transactionResponse (request : Header) (remoteReport : Bool) : Header :=
  ⟨request.pti, if remoteReport then request.ebi else none⟩

/-- What triggered a network EPS bearer context procedure. -/
inductive Trigger where
  | transaction (pti : Nat)
  | internal
  | controlPlaneData
  deriving DecidableEq, Repr

/-- The network's bearer context request: a valid bearer identity, the PTI only when triggered
by a transaction. -/
@[req "REQ-24301-6.3.2-006", req "REQ-24301-6.3.2-008"]
def bearerRequest (ebi : Nat) : Trigger → Header
  | .transaction p => ⟨some p, some ebi⟩
  | _ => ⟨none, some ebi⟩

/-- Internally triggered and data triggered requests carry no PTI. -/
@[req "REQ-24301-6.3.2-009", req "REQ-24301-6.3.2-010"]
theorem bearerRequest_noPti (ebi : Nat) :
    (bearerRequest ebi .internal).pti = none ∧ (bearerRequest ebi .controlPlaneData).pti = none :=
  ⟨rfl, rfl⟩

/-- The UE's response: the bearer identity it received, no PTI. -/
@[req "REQ-24301-6.3.2-011"]
def bearerResponse (received : Header) : Header := ⟨none, received.ebi⟩

/-- A request the UE initiates for the transport of user data via the control plane: a valid
bearer identity and no PTI. -/
@[req "REQ-24301-6.3.2-012"]
def ueDataRequest (ebi : Nat) : Header := ⟨none, some ebi⟩

/-! ## Abort and retransmission after mobility -/

/-- What the UE does with an ongoing ESM procedure on a TAI change. -/
inductive EsmAbort where
  | abortAndReinitiateAfterTau
  deriving DecidableEq, Repr

/-- A change to a TAI outside the TAI list aborts the procedure, which is initiated again after a
successful tracking area update. -/
@[req "REQ-24301-6.3.3-001"]
def onTaiChange (taiChanged inList : Bool) : Option EsmAbort :=
  if taiChanged && !inList then some .abortAndReinitiateAfterTau else none

/-- Why the lower layers could not deliver the message. -/
inductive Failure where
  | intraMmeHandover (targetInList : Bool)
  | handoverFailure
  | interENodeBMobility (mmeChanged : Bool)
  | mobilityFailure
  deriving DecidableEq, Repr

/-- The MME retransmits after successful or failed mobility while the S1 connection exists. -/
@[req "REQ-24301-6.3.4-001", req "REQ-24301-6.3.4-002", req "REQ-24301-6.3.4-003",
  req "REQ-24301-6.3.4-004"]
def retransmits (s1Exists : Bool) : Failure → Bool
  | .intraMmeHandover inList => inList
  | .interENodeBMobility changed => !changed
  | .handoverFailure | .mobilityFailure => s1Exists

/-! ## APN and group congestion control -/

/-- Session management request kinds. -/
inductive Sm where
  | bearerModification
  | otherRequest
  deriving DecidableEq, Repr

/-- What congestion control lets the network do, with the ESM cause. -/
structure CongestionPowers where
  rejectRequest : Option Nat
  disconnectExisting : Option Nat
  deriving DecidableEq, Repr

/-- With APN congestion control active the network may reject session management requests with
#26, except a bearer resource modification, or disconnect existing PDN connections with it. -/
@[req "REQ-24301-6.3.5-003"]
def apnCongestion (active : Bool) (r : Sm) : CongestionPowers :=
  { rejectRequest := if active && r != .bearerModification then some 26 else none
    disconnectExisting := if active then some 26 else none }

/-- The UE memorizes the APN it used to establish the connection. -/
@[req "REQ-24301-6.3.5-004", req "REQ-24301-6.3.6-005"]
def memorize (apns : List Nat) (apn : Nat) : List Nat :=
  if apn ∈ apns then apns else apn :: apns

/-- Without T3396 in a #26 reject a local back-off timer may block the APN until it expires. -/
@[req "REQ-24301-6.3.5-005", req "REQ-24301-6.3.5-006", req "REQ-24301-6.3.5-007"]
def apnBlocked (cause : Nat) (t3396 localRunning : Bool) : Bool :=
  cause = 26 && !t3396 && localRunning

/-- Group specific control follows the APN mechanism. -/
@[req "REQ-24301-6.3.5A-002"]
def groupCongestion (groupActive : Bool) (r : Sm) : CongestionPowers := apnCongestion groupActive r

/-- The content of a back-off in a reject. -/
structure Backoff where
  timer : Option Nat
  reattemptAllowed : Option Bool
  equivalentPlmns : Bool
  deriving DecidableEq, Repr

/-- The reject may carry a timer, and for causes other than #26 the re-attempt indicator. -/
@[req "REQ-24301-6.3.6-001", req "REQ-24301-6.3.6-002"]
def backoffIn (cause : Nat) (timer : Option Nat) (reattempt : Option Bool) : Backoff :=
  ⟨timer, if cause = 26 then none else reattempt, false⟩

/-- The protocols the timer blocks. -/
inductive Protocol where
  | esm
  | gsm
  | fiveGsm
  deriving DecidableEq, Repr

/-- With re-attempt allowed only S1 session management is blocked, otherwise all three. -/
@[req "REQ-24301-6.3.6-003", req "REQ-24301-6.3.6-004"]
def blockedProtocols (reattemptAllowed : Bool) : List Protocol :=
  if reattemptAllowed then [.esm] else [.esm, .gsm, .fiveGsm]

/-- The back-off may also cover the equivalent PLMNs known when the reject arrived. -/
@[req "REQ-24301-6.3.6-006"]
def coveredPlmns (current : Nat) (equivalentAtReject : List Nat) (forEquivalent : Bool) :
    List Nat :=
  if forEquivalent then current :: equivalentAtReject else [current]

/-- Without a back-off timer in a reject with these causes, a local one may block. -/
@[req "REQ-24301-6.3.6-007", req "REQ-24301-6.3.6-008", req "REQ-24301-6.3.6-009"]
def localBlocked (cause : Nat) (networkTimer localRunning : Bool) : Bool :=
  cause ∈ [29, 30, 31, 34, 38] && !networkTimer && localRunning

/-! ## Rate control -/

/-- The MME starts the serving PLMN rate control with the first control plane data message. -/
@[req "REQ-24301-6.3.8-001"]
def servingPlmnStarts (enabled started firstData : Bool) : Bool :=
  enabled && (started || firstData)

/-- Messages the UE may still send within a limit. -/
@[req "REQ-24301-6.3.8-002", req "REQ-24301-6.3.9-001"]
def maySend (limit : Option Nat) (sent : Nat) : Bool := limit.all (sent < ·)

/-- The serving PLMN information is discarded on registration to another PLMN. -/
@[req "REQ-24301-6.3.8-003"]
def servingPlmnInfo (info : Option Nat) (registeredOtherPlmn : Bool) : Option Nat :=
  if registeredOtherPlmn then none else info

/-- The support indications of a UE. -/
inductive RateSupport where
  | apnRateControl
  | additionalExceptionData
  deriving DecidableEq, Repr

/-- A UE supporting APN rate control indicates it, with the additional rate control for exception
data reporting. -/
@[req "REQ-24301-6.3.9-003"]
def supportIndications (supportsApnRate : Bool) : List RateSupport :=
  if supportsApnRate then [.apnRateControl, .additionalExceptionData] else []

/-- Exception data parameters only go to UEs that indicated their support. -/
@[req "REQ-24301-6.3.9-004", req "REQ-24301-6.3.9-005"]
def exceptionParameters (ueSupportsException : Bool) (params : Option Nat) : Option Nat :=
  if ueSupportsException then params else none

/-- The APN rate control status stored when moving to N1 mode. -/
structure Status where
  apn : Nat
  validUntil : Nat
  remaining : Nat
  deriving DecidableEq, Repr

/-- On the change to N1 mode the UE stores the current status of each APN of the connections to be
transferred. -/
@[req "REQ-24301-6.3.9-006"]
def statusOnLeave (current : List Status) (toTransfer : List Nat) : List Status :=
  current.filter fun x => x.apn ∈ toTransfer

/-- Back in S1 mode the status is used while valid for a transferred connection; releasing all
its PDU sessions in N1 mode deletes it. -/
@[req "REQ-24301-6.3.9-007", req "REQ-24301-6.3.9-008", req "REQ-24301-6.3.9-009"]
def statusOnReturn (s : List Status) (transferred : List Nat) (now : Nat) : List Status :=
  s.filter fun x => x.apn ∈ transferred && now < x.validUntil

/-- Release of all PDU sessions of the APN deletes the status. -/
@[req "REQ-24301-6.3.9-010"]
def statusOnRelease (s : List Status) (apn : Nat) (allReleased : Bool) : List Status :=
  if allReleased then s.filter fun x => x.apn ≠ apn else s

/-! ## PS data off -/

/-- The list of exempt services configured for the home PLMN applies in visited ones when no
other list exists. -/
@[req "REQ-24301-6.3.10-001"]
def exemptList (home visited : Option (List Nat)) : Option (List Nat) := visited.or home

/-- The UE reports the status in the listed procedures. -/
inductive Procedure where
  | attach
  | pdnConnectivity
  | bearerModification
  | other
  deriving DecidableEq, Repr

/-- Status reporting. -/
@[req "REQ-24301-6.3.10-002"]
def reportsStatus (supports : Bool) (p : Procedure) : Bool := supports && p != .other

/-- Changes are only signalled when the network indicated support. -/
def reportsChange (networkSupports : Bool) : Bool := networkSupports

/-! ## Reliable Data Service -/

/-- A UE supporting the Reliable Data Service may request it during attach and UE requested PDN
connectivity. -/
@[req "REQ-24301-6.3.11-001"]
def mayRequestRds (supports : Bool) (p : Procedure) : Bool :=
  supports && (p == .attach || p == .pdnConnectivity)

/-- It may only be used on a "Control plane only" connection, or one using control plane CIoT EPS
optimization that the MME does not move to the user plane. -/
@[req "REQ-24301-6.3.11-002"]
def rdsUsable (controlPlaneOnly cpCiot movedToUserPlane : Bool) : Bool :=
  controlPlaneOnly || (cpCiot && !movedToUserPlane)

/-- The answer to a request, carried in the ACTIVATE DEFAULT EPS BEARER CONTEXT REQUEST. -/
@[req "REQ-24301-6.3.11-003"]
def rdsAnswerInActivation (requested networkAccepts : Bool) : Option Bool :=
  if requested then some networkAccepts else none

/-- With acceptance the connection carries only RDS, without it no RDS. -/
@[req "REQ-24301-6.3.11-004"]
def mayTransfer (accepted rdsData : Bool) : Bool := accepted == rdsData

/-! ## UAS services -/

/-- A UE supporting UAS services may give the USS address from the upper layers in the protocol
configuration options during attach and UE requested PDN connectivity. -/
@[req "REQ-24301-6.3.13.2-003"]
def ussAddressOption (supportsUas : Bool) (fromUpper : Option Nat) (p : Procedure) : Option Nat :=
  if supportsUas && (p == .attach || p == .pdnConnectivity) then fromUpper else none

/-- After UUAA-SM the network may re-authenticate through a bearer modification. -/
@[req "REQ-24301-6.3.13.2-004"]
def mayReauthorize (uuaaDone : Bool) : Option String :=
  if uuaaDone then some "MODIFY EPS BEARER CONTEXT REQUEST" else none

/-- What happens when the pairing is revoked. -/
structure Revocation where
  c2Disabled : Bool
  released : Bool
  deriving DecidableEq, Repr

/-- A UE supporting no-transmit zones passes its latest assistance information down. -/
@[req "REQ-24301-6.3.13.5-002"]
def ntzToLower (supports : Bool) (latest : Option Nat) : Option Nat :=
  if supports then latest else none

end FiveGLean.TS24301.EsmPolicy
