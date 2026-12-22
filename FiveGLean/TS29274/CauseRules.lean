/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29274.Cause

/-!
# Use of the Cause IE (clause 8.4)

Rules on who sends which cause, and how a relaying SGW marks it.
-/

namespace FiveGLean.TS29274.CauseRules

open FiveGLean.Spec FiveGLean.TS29274

/-- A Cause without offending IE has a 2-octet value; with one it has 6 octets. -/
@[req "REQ-29274-8.4-001" "REQ-29274-8.4-002" "REQ-29274-8.4-003"]
def causeOctets (offending : Bool) : Nat := if offending then 6 else 2

/-- The offending IE is reported for a faulty or missing mandatory or verifiable
conditional IE; its length and spare bits are zero. -/
@[req "REQ-29274-8.4-010" "REQ-29274-8.4-011" "REQ-29274-8.4-012"]
def reportsOffendingIe (cause : Nat) : Bool :=
  cause == CauseValue.mandatoryIeIncorrect || cause == CauseValue.mandatoryIeMissing ||
    cause == CauseValue.conditionalIeMissing

/-- A response carries a Cause; a request may. -/
@[req "REQ-29274-8.4-009" "REQ-29274-8.4-013"]
def causeRequired (isResponse : Bool) : Bool := isResponse

/-- The CS flag an SGW sets when it relays a cause between the MME or SGSN and
the PGW or LMA. -/
@[req "REQ-29274-8.4-005" "REQ-29274-8.4-006" "REQ-29274-8.4-004"]
def relayedCs (relayed : Bool) : Bool := relayed

/-- An acceptance cause makes the PCE and BCE bits meaningless. -/
@[req "REQ-29274-8.4-007" "REQ-29274-8.4-008" "REQ-29274-8.4-027"]
def errorBits (cause : Nat) (pce bce : Bool) : Bool × Bool :=
  if CauseValue.cls cause = .acceptance then (false, false) else (pce, bce)

/-- "Context Not Found" with a known TEID in the header: some bearer contexts
are unknown to the peer. -/
@[req "REQ-29274-8.4-014"]
def someBearersUnknown (cause : Nat) (teidKnown : Bool) : Bool :=
  cause == CauseValue.contextNotFound && teidKnown

/-- During an access handover, the PGW may answer a Create Session Request for an
unknown PDN connection with "Context Not Found". -/
@[req "REQ-29274-8.4-015" "REQ-29274-8.4-016"]
def handoverUnknownConnection (handover exists_ : Bool) : Option Nat :=
  if handover && !exists_ then some CauseValue.contextNotFound else none

/-- Bearer requests from the PGW that meet an ongoing mobility procedure are
rejected. -/
@[req "REQ-29274-8.4-017" "REQ-29274-8.4-018"]
def rejectDuringMobility (mobilityOngoing : Bool) : Bool := mobilityOngoing

/-- Choose the most appropriate rejection value among those listed: a retired or
unassigned value is never sent. -/
@[req "REQ-29274-8.4-021" "REQ-29274-8.4-026"]
def sendableRejection (v : Nat) : Bool :=
  !CauseValue.retired v && decide (CauseValue.cls v = .rejection)

/-- Delete Bearer Request causes of the default bearer, and DDN related causes. -/
@[req "REQ-29274-8.4-019" "REQ-29274-8.4-020" "REQ-29274-8.4-025"]
def defaultBearerDeletionNames : List String :=
  ["RAT changed from 3GPP to Non-3GPP", "Reactivation requested",
    "Reactivation disallowed to APN"]

/-- LIPA and SIPTO connections do not accept Bearer Resource Commands. -/
@[req "REQ-29274-8.4-022"]
def lgwAcceptsBearerResourceCommand (lipaOrSipto : Bool) : Bool := !lipaOrSipto

/-- A second PDN connection to the same APN needs support in both gateways; a
second access needs NBIFOM. -/
@[req "REQ-29274-8.4-023" "REQ-29274-8.4-024"]
def extraConnectionAllowed (sgwSupports pgwSupports : Bool) : Bool := sgwSupports && pgwSupports

end FiveGLean.TS29274.CauseRules
