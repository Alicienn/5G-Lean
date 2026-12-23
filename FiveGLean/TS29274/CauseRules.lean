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

/-- The offending IE is reported for a faulty or missing mandatory or verifiable
conditional IE; its length and spare bits are zero. -/
def reportsOffendingIe (cause : Nat) : Bool :=
  cause == CauseValue.mandatoryIeIncorrect || cause == CauseValue.mandatoryIeMissing ||
    cause == CauseValue.conditionalIeMissing

/-- An acceptance cause makes the PCE and BCE bits meaningless. -/
@[req "REQ-29274-8.4-007" "REQ-29274-8.4-008"]
def errorBits (cause : Nat) (pce bce : Bool) : Bool × Bool :=
  if CauseValue.cls cause = .acceptance then (false, false) else (pce, bce)

/-- During an access handover, the PGW may answer a Create Session Request for an
unknown PDN connection with "Context Not Found". -/
@[req "REQ-29274-8.4-015" "REQ-29274-8.4-016"]
def handoverUnknownConnection (handover exists_ : Bool) : Option Nat :=
  if handover && !exists_ then some CauseValue.contextNotFound else none

/-- "Context Not Found" at message level with a known TEID-C means that some
bearer contexts are not known by the peer. -/
@[req "REQ-29274-8.4-014"]
def someBearersUnknown (cause : Nat) (teidKnown : Bool) : Bool :=
  cause == CauseValue.contextNotFound && teidKnown

/-- LIPA and SIPTO connections do not accept Bearer Resource Commands. -/
def lgwAcceptsBearerResourceCommand (lipaOrSipto : Bool) : Bool := !lipaOrSipto

/-- A second PDN connection to the same APN needs support in both gateways; a
second access needs NBIFOM. -/
def extraConnectionAllowed (sgwSupports pgwSupports : Bool) : Bool := sgwSupports && pgwSupports

end FiveGLean.TS29274.CauseRules
