/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 24.301 clause 7: handling of unknown, unforeseen and erroneous protocol data

Computable model of the handling of too short messages, erroneous PTI and EPS bearer identity,
unknown message types, mandatory IE errors, unknown or repeated IEs and semantically incorrect
messages. Every `@[req]` declaration cites at most four requirements, all of which it encodes.
-/

namespace FiveGLean.TS24301.Errors

open FiveGLean.Spec

/-- Who receives the message. -/
inductive Side where
  | ue
  | network
  deriving DecidableEq, Repr

/-- The reaction to erroneous data. -/
inductive Reaction where
  | ignore
  | ignoreOrTreat
  | reject (cause : Nat)
  | status (cause : Nat)
  | accept
  deriving DecidableEq, Repr

/-- The checks of clause 7 apply in this order of precedence. -/
def precedence : List String :=
  ["7.2 too short", "7.3 PTI and bearer identity", "7.4 message type", "7.5 mandatory IE",
    "7.6 unknown and unforeseen IE", "7.7 non-mandatory IE", "7.8 semantics"]

/-- Network handling is implementation dependent, with the mandatory and recommended behaviour of
this clause assumed for extensions. -/
def assumedForExtensions (mandatoryOrRecommended : Bool) : Bool := mandatoryOrRecommended

/-- A message too short to hold the message type is ignored. -/
@[req "REQ-24301-7.2-001"]
def onTooShort (length minimum : Nat) : Option Reaction :=
  if length < minimum then some .ignore else none

/-! ## PTI (clause 7.3.1) -/

/-- The class of a PTI value. -/
inductive Pti where
  | unassigned
  | reserved
  | matching
  | unmatched
  deriving DecidableEq, Repr

/-- The messages whose PTI handling differs. -/
inductive Message where
  | pdnConnectivityRequest
  | pdnDisconnectRequest
  | allocationRequest
  | modificationRequest
  | informationResponse
  | pdnConnectivityReject
  | pdnDisconnectReject
  | allocationReject
  | modificationReject
  | informationRequest
  | notification
  | activateDefault
  | activateDedicated
  | modify
  | deactivate
  | dataTransport
  | emmTransport
  | other
  deriving DecidableEq, Repr

/-- The requests the network answers with a REJECT for a bad PTI or identity. -/
def rejectsBadPti : Message → Bool
  | .pdnConnectivityRequest | .pdnDisconnectRequest | .allocationRequest
  | .modificationRequest => true
  | _ => false

/-- A message sent back with its ESM cause. -/
structure Reply where
  message : Message
  cause : Nat
  deriving DecidableEq, Repr

/-- A request with an unassigned or reserved PTI is answered by the matching REJECT with #81. -/
@[req "REQ-24301-7.3.1-002", req "REQ-24301-7.3.1-003", req "REQ-24301-7.3.1-004",
  req "REQ-24301-7.3.1-005"]
def badPtiRequestReply (m : Message) (p : Pti) : Option Reply :=
  if p = .unassigned || p = .reserved then
    match m with
    | .pdnConnectivityRequest => some ⟨.pdnConnectivityReject, 81⟩
    | .pdnDisconnectRequest => some ⟨.pdnDisconnectReject, 81⟩
    | .allocationRequest => some ⟨.allocationReject, 81⟩
    | .modificationRequest => some ⟨.modificationReject, 81⟩
    | _ => none
  else none

/-- The network's handling of a bad or unmatched PTI: an ESM INFORMATION RESPONSE with a bad PTI is
ignored and one with an unmatched PTI gets ESM STATUS #81; other messages with a reserved PTI are
ignored. -/
@[req "REQ-24301-7.3.1-006", req "REQ-24301-7.3.1-007", req "REQ-24301-7.3.1-008"]
def networkPti (m : Message) (p : Pti) : Option Reaction :=
  match m, p with
  | .informationResponse, .unassigned | .informationResponse, .reserved => some .ignore
  | .informationResponse, .unmatched => some (.status 81)
  | _, .unassigned => if rejectsBadPti m then some (.reject 81) else none
  | _, .reserved => if rejectsBadPti m then some (.reject 81) else some .ignore
  | _, _ => none

/-- The REJECT messages the UE gets. -/
def ignoresUncorrelatedReject : Message → Bool
  | .pdnConnectivityReject | .pdnDisconnectReject | .allocationReject
  | .modificationReject => true
  | _ => false

/-- The UE ignores a REJECT whose PTI is unassigned, reserved or not one in use. -/
@[req "REQ-24301-7.3.1-010", req "REQ-24301-7.3.1-011", req "REQ-24301-7.3.1-012",
  req "REQ-24301-7.3.1-013"]
def onRejectPti (m : Message) (p : Pti) : Option Reaction :=
  if ignoresUncorrelatedReject m && p != .matching then some .ignore else none

/-- ESM INFORMATION REQUEST: an unassigned or reserved PTI is ignored; an assigned one that is not
the PTI of a pending PDN connectivity procedure with the ESM information transfer flag set gets
ESM STATUS #47. -/
@[req "REQ-24301-7.3.1-014", req "REQ-24301-7.3.1-015"]
def onInformationRequestPti (p : Pti) (ofFlaggedPendingProcedure : Bool) : Option Reaction :=
  match p with
  | .unassigned | .reserved => some .ignore
  | _ => if ofFlaggedPendingProcedure then none else some (.status 47)

/-- NOTIFICATION: a reserved PTI gets ESM STATUS #81 and one not in use #47. -/
@[req "REQ-24301-7.3.1-017", req "REQ-24301-7.3.1-018"]
def onNotificationPti (p : Pti) : Option Reaction :=
  match p with
  | .reserved => some (.status 81)
  | .unmatched => some (.status 47)
  | _ => none

/-- Activation of a default bearer with an unmatched PTI: accept a retransmission, else reject
#47; a reserved or unassigned one is rejected #81. -/
@[req "REQ-24301-7.3.1-019", req "REQ-24301-7.3.1-020", req "REQ-24301-7.3.1-021"]
def onActivateDefault (p : Pti) (retransmission : Bool) : Option Reaction :=
  match p with
  | .unmatched => some (if retransmission then .accept else .reject 47)
  | .reserved | .unassigned => some (.reject 81)
  | .matching => none

/-- Dedicated activation: the same for unmatched, #81 only for reserved. -/
@[req "REQ-24301-7.3.1-022", req "REQ-24301-7.3.1-023", req "REQ-24301-7.3.1-024"]
def onActivateDedicated (p : Pti) (retransmission : Bool) : Option Reaction :=
  match p with
  | .unmatched => some (if retransmission then .accept else .reject 47)
  | .reserved => some (.reject 81)
  | _ => none

/-- Modification. -/
@[req "REQ-24301-7.3.1-025", req "REQ-24301-7.3.1-026", req "REQ-24301-7.3.1-027"]
def onModify (p : Pti) (retransmission : Bool) : Option Reaction :=
  onActivateDedicated p retransmission

/-- Deactivation: accept a retransmission, else STATUS #47. -/
@[req "REQ-24301-7.3.1-028", req "REQ-24301-7.3.1-029"]
def onDeactivatePti (p : Pti) (retransmission : Bool) : Option Reaction :=
  match p with
  | .reserved | .unmatched => some (if retransmission then .accept else .status 47)
  | _ => none

/-- The messages whose PTI handling items a to m give. -/
def hasOwnPtiRule : Message → Bool
  | .pdnConnectivityReject | .pdnDisconnectReject | .allocationReject | .modificationReject
  | .informationRequest | .notification | .activateDefault | .activateDedicated | .modify
  | .deactivate => true
  | _ => false

/-- The UE ignores a reserved or unmatched PTI in any other ESM message (EMM TRANSPORT is not an
ESM message). -/
@[req "REQ-24301-7.3.1-030"]
def ueOtherPti (m : Message) (p : Pti) : Option Reaction :=
  if !hasOwnPtiRule m && m != .emmTransport && (p = .reserved || p = .unmatched) then
    some .ignore
  else none

/-! ## EPS bearer identity (clause 7.3.2) -/

/-- The class of a bearer identity. -/
inductive Ebi where
  | unassigned
  | assignedKnown
  | assignedUnknown
  | reserved
  deriving DecidableEq, Repr

/-- Transaction requests must not carry an identity. -/
@[req "REQ-24301-7.3.2-002", req "REQ-24301-7.3.2-003", req "REQ-24301-7.3.2-004",
  req "REQ-24301-7.3.2-005"]
def networkTransactionEbi (m : Message) (e : Ebi) : Option Reaction :=
  if rejectsBadPti m && e != .unassigned then some (.reject 43) else none

/-- The network's other cases. -/
@[req "REQ-24301-7.3.2-006", req "REQ-24301-7.3.2-007", req "REQ-24301-7.3.2-008"]
def networkOtherEbi (m : Message) (e : Ebi) : Option Reaction :=
  match m with
  | .informationResponse => if e = .unassigned then none else some .ignore
  | .dataTransport | .emmTransport =>
    if e = .reserved || e = .assignedUnknown then some (.status 43) else none
  | _ =>
    if !rejectsBadPti m && (e = .reserved || e = .assignedUnknown) then some .ignore else none

/-- The UE ignores a reject carrying an identity. -/
@[req "REQ-24301-7.3.2-010", req "REQ-24301-7.3.2-011", req "REQ-24301-7.3.2-012",
  req "REQ-24301-7.3.2-013"]
def ueRejectEbi (m : Message) (e : Ebi) : Option Reaction :=
  if ignoresUncorrelatedReject m && e != .unassigned then some .ignore else none

/-- Information request, notification and default activation. -/
@[req "REQ-24301-7.3.2-014", req "REQ-24301-7.3.2-015",
  req "REQ-24301-7.3.2-016"]
def ueEbiStatus (m : Message) (e : Ebi) (ptiUnassigned : Bool) : Option Reaction :=
  match m with
  | .informationRequest => if e = .unassigned then none else some (.status 43)
  | .notification =>
    if e = .reserved || e = .assignedUnknown || (ptiUnassigned && e = .unassigned) then
      some (.status 43)
    else none
  | .activateDefault => if e = .unassigned || e = .reserved then some (.reject 43) else none
  | _ => none

/-- Dedicated activation and modification. -/
@[req "REQ-24301-7.3.2-017", req "REQ-24301-7.3.2-018"]
def ueEbiReject (m : Message) (e : Ebi) : Option Reaction :=
  match m with
  | .activateDedicated => if e = .unassigned || e = .reserved then some (.reject 43) else none
  | .modify =>
    if e = .unassigned || e = .reserved || e = .assignedUnknown then some (.reject 43) else none
  | _ => none

/-- A DEACTIVATE EPS BEARER CONTEXT ACCEPT with its EPS bearer identity. -/
structure DeactivateAccept where
  ebi : Nat
  deriving DecidableEq, Repr

/-- A deactivation with an unassigned, reserved or unmatched identity is accepted with the received
identity. -/
@[req "REQ-24301-7.3.2-019"]
def deactivateEbiAccept (e : Ebi) (received : Nat) : Option DeactivateAccept :=
  if e = .assignedKnown then none else some ⟨received⟩

/-- The messages whose identity handling the items before "other ESM messages" give. -/
def hasOwnEbiRule : Message → Bool
  | .pdnConnectivityReject | .pdnDisconnectReject | .allocationReject | .modificationReject
  | .informationRequest | .notification | .activateDefault | .activateDedicated | .modify
  | .deactivate | .dataTransport | .emmTransport => true
  | _ => false

/-- Data transport with a bad identity gets STATUS #43; any message without a rule of its own is
ignored for an unassigned, reserved or unmatched identity. -/
@[req "REQ-24301-7.3.2-020", req "REQ-24301-7.3.2-021"]
def ueEbiRest (m : Message) (e : Ebi) : Option Reaction :=
  let bad := e = .unassigned || e = .reserved || e = .assignedUnknown
  match m with
  | .dataTransport | .emmTransport =>
    if e = .reserved || e = .assignedUnknown then some (.status 43) else none
  | _ => if bad && !hasOwnEbiRule m then some .ignore else none

/-! ## Message type, mandatory IE and IE errors -/

/-- Unknown or unimplemented types get STATUS #97, at the network only in a state that foresees
an unsolicited message (otherwise the action is implementation dependent). An incompatible message
gets #98 from the UE. -/
@[req "REQ-24301-7.4-001", req "REQ-24301-7.4-002", req "REQ-24301-7.4-003"]
def onBadType (side : Side) (unknownType incompatible foreseen : Bool) : Option Reaction :=
  if unknownType then
    if side = .ue || foreseen then some (.status 97) else none
  else if incompatible && side = .ue then some (.status 98) else none

/-- The UE's answers to messages with a mandatory IE error that are not status reports. -/
@[req "REQ-24301-7.5.3-002", req "REQ-24301-7.5.3-003", req "REQ-24301-7.5.3-004",
  req "REQ-24301-7.5.3-005"]
def ueMandatory : Message → Option Reaction
  | .activateDefault | .activateDedicated | .modify => some (.reject 96)
  | .deactivate => some .accept
  | _ => none

/-- The network's answers. -/
@[req "REQ-24301-7.5.3-008", req "REQ-24301-7.5.3-009", req "REQ-24301-7.5.3-010",
  req "REQ-24301-7.5.3-011"]
def networkMandatory (m : Message) : Option Reaction :=
  if rejectsBadPti m then some (.reject 96) else none

/-- A deactivation with a mandatory IE error releases the bearer resources at the UE. -/
@[req "REQ-24301-7.5.3-006"]
def releasesResources (side : Side) (m : Message) : Bool := side = .ue && m = .deactivate

/-- The mandatory information element errors of clause 7.5.1. -/
inductive MandatoryError where
  | imperativeMessagePart
  | missingMandatory
  | syntacticallyIncorrect
  | unknownComprehensionRequired
  | outOfSequenceComprehensionRequired
  deriving DecidableEq, Repr

/-- When such an error is diagnosed, the UE treats the messages of clause 7.5.3 items a to d as
stated there and returns STATUS #96 for any other. -/
@[req "REQ-24301-7.5.1-002"]
def ueMandatoryOther (m : Message) (errors : List MandatoryError) : Option Reaction :=
  if errors.isEmpty then none else some ((ueMandatory m).getD (.status 96))

/-- What the network may do about a mandatory IE error in a message without its own rule. -/
inductive NetworkChoice where
  | tryToTreat
  | ignoreWithStatus (cause : Nat)
  deriving DecidableEq, Repr

/-- Outside the messages of items e to h the network either tries to treat the message or ignores
it, returning STATUS #96. -/
@[req "REQ-24301-7.5.1-004", req "REQ-24301-7.5.1-005", req "REQ-24301-7.5.1-006"]
def networkMandatoryOther (m : Message) : List NetworkChoice :=
  if rejectsBadPti m then [] else [.tryToTreat, .ignoreWithStatus 96]

/-- The messages with an ESM message container that the network does not diagnose further. -/
inductive ContainerMessage where
  | attachRequest
  | attachAccept
  | attachComplete
  | controlPlaneServiceRequest
  deriving DecidableEq, Repr

/-- The diagnoses that could be made on an IE. -/
inductive Diagnosis where
  | presence
  | length
  | syntactical
  | semantical
  deriving DecidableEq, Repr

/-- On the ESM message container of these messages only presence and length are checked. -/
@[req "REQ-24301-7.5.2-001"]
def containerChecks : ContainerMessage → List Diagnosis
  | .attachRequest | .attachAccept | .attachComplete
  | .controlPlaneServiceRequest => [.presence, .length]

/-- An IE of a received message. -/
structure Ie where
  known : Bool
  comprehensionRequired : Bool
  inOrder : Bool
  deriving DecidableEq, Repr

/-- Unknown and out of sequence IEs not marked "comprehension required" are ignored. -/
@[req "REQ-24301-7.6.1-001", req "REQ-24301-7.6.1-002", req "REQ-24301-7.6.2-001",
  req "REQ-24301-7.6.2-002"]
def ignoredIe (i : Ie) : Bool := (!i.known || !i.inOrder) && !i.comprehensionRequired

/-- Repeated IEs: only the first ones up to the specified repetitions are handled. -/
@[req "REQ-24301-7.6.3-001", req "REQ-24301-7.6.3-002", req "REQ-24301-7.6.3-003",
  req "REQ-24301-7.6.3-004"]
def handled (limit : Option Nat) (occurrences : List Nat) : List Nat :=
  occurrences.take (limit.getD 1)

/-- Syntactically incorrect optional IEs count as absent. -/
@[req "REQ-24301-7.7.1-001", req "REQ-24301-7.7.1-002"]
def optionalIe (value : Option Nat) (wellFormed : Bool) : Option Nat :=
  if wellFormed then value else none

/-- Conditional IE errors: the UE ignores the message and returns STATUS #100; the network may
treat or ignore. -/
@[req "REQ-24301-7.7.2-001"]
def conditionalError : Side → Reaction
  | .ue => .status 100
  | .network => .ignoreOrTreat

/-- What the network may do about a conditional IE error: try to treat the message, or ignore it
and return STATUS #100. -/
@[req "REQ-24301-7.7.2-003", req "REQ-24301-7.7.2-004"]
def networkConditionalChoices : List NetworkChoice := [.tryToTreat, .ignoreWithStatus 100]

/-- A semantically incorrect message without a foreseen reaction is ignored with STATUS #95; the
network does not normally send the status. -/
@[req "REQ-24301-7.8-001", req "REQ-24301-7.8-002", req "REQ-24301-7.8-003"]
def onSemantic (side : Side) (foreseen : Option Reaction) : Reaction :=
  match foreseen with
  | some r => r
  | none => if side = .ue then .status 95 else .ignore

end FiveGLean.TS24301.Errors
