/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29272.Avps
import FiveGLean.TS29272.LocationNode

/-!
# TS 29.272 clause 5.2: contents of the answers

The information elements that report the outcome in the Update Location, Cancel Location and
Purge UE answers, and the default external identifier sent on a subscription data update.
-/

namespace FiveGLean.TS29272

open FiveGLean.Spec FiveGLean.TS29212 FiveGLean.TS23003

/-- The outcome part of an answer: the result AVPs and, for some Update Location errors, an Error
Diagnostic. -/
structure Outcome where
  result : ResultAvps
  diagnostic : Option ErrorDiagnostic
  deriving DecidableEq, Repr

/-- Whether an Error Diagnostic may accompany the result: GPRS subscription information for
"Unknown EPS Subscription", the type of ODB for "Roaming Not Allowed". -/
def diagnosticFits (c : ResultCode) (d : ErrorDiagnostic) : Bool :=
  match c, d with
  | .unknownEpsSubscription, .gprsDataSubscribed => true
  | .unknownEpsSubscription, .noGprsDataSubscribed => true
  | .roamingNotAllowed, .odbAllApn => true
  | .roamingNotAllowed, .odbHplmnApn => true
  | .roamingNotAllowed, .odbVplmnApn => true
  | _, _ => false

/-- The outcome IEs of the Update Location answer: base codes in Result-Code, S6a/S6d errors in
the grouped Experimental-Result, and the diagnostic only where it fits. -/
@[req "REQ-29272-5.2.1.1.1-032" "REQ-29272-5.2.1.1.1-033" "REQ-29272-5.2.1.1.1-034"
  "REQ-29272-5.2.1.1.1-035"]
def ulaOutcome (c : ResultCode) (d : Option ErrorDiagnostic) : Outcome :=
  { result := c.avps, diagnostic := d.filter (diagnosticFits c) }

/-- Exactly one of Result-Code and Experimental-Result is present. -/
theorem ulaOutcome_exclusive (c : ResultCode) (d : Option ErrorDiagnostic) :
    (ulaOutcome c d).result.resultCode.isSome = !(ulaOutcome c d).result.experimental.isSome :=
  c.avps_exclusive

/-- A diagnostic is only ever sent with "Unknown EPS Subscription" or "Roaming Not Allowed". -/
@[req "REQ-29272-5.2.1.1.1-036" "REQ-29272-5.2.1.1.1-037"]
theorem ulaOutcome_diagnostic (c : ResultCode) (d : Option ErrorDiagnostic)
    (h : (ulaOutcome c d).diagnostic.isSome) :
    c = .unknownEpsSubscription ∨ c = .roamingNotAllowed := by
  cases d with
  | none => simp [ulaOutcome] at h
  | some d =>
    cases c <;> cases d <;> simp [ulaOutcome, Option.filter, diagnosticFits] at h ⊢

/-- The IEs of the Cancel Location request and answer: IMSI, optional feature lists of the
origin host and the result. -/
@[req "REQ-29272-5.2.1.2.1-007" "REQ-29272-5.2.1.2.1-008" "REQ-29272-5.2.1.2.1-009"
  "REQ-29272-5.2.1.2.1-010"]
structure ClrExchange where
  imsi : String
  requestFeatures : Option Nat := none
  answerFeatures : Option Nat := none
  answer : ResultAvps
  deriving Repr

/-- The IEs of the Purge UE exchange: optional feature lists and the result. -/
@[req "REQ-29272-5.2.1.3.1-003" "REQ-29272-5.2.1.3.1-006" "REQ-29272-5.2.1.3.1-007"
  "REQ-29272-5.2.1.3.1-008"]
structure PurExchange where
  requestFeatures : Option Nat := none
  answerFeatures : Option Nat := none
  outcome : ResultCode
  deriving Repr

/-- The result AVPs of the Purge UE answer: S6a/S6d errors are grouped with the vendor. -/
@[req "REQ-29272-5.2.1.3.1-009" "REQ-29272-5.2.1.3.1-010" "REQ-29272-5.2.4.1.1-012"]
def PurExchange.resultAvps (x : PurExchange) : ResultAvps := x.outcome.avps

theorem pur_error_grouped (x : PurExchange) (h : x.outcome.experimental = true) :
    x.resultAvps.experimental = some (vendor3gpp, x.outcome.value) := by
  simp [PurExchange.resultAvps, ResultCode.avps, h]

/-- PUA-Flags are present only in a successful answer. -/
@[req "REQ-29272-5.2.1.3.1-012"]
def puaFlagsIe (x : PurExchange) (flags : Nat) : Option Nat :=
  if x.outcome = .success then some flags else none

theorem puaFlags_only_success (x : PurExchange) (f : Nat) (h : (puaFlagsIe x f).isSome) :
    x.outcome = .success := by
  unfold puaFlagsIe at h; split at h
  · assumption
  · simp at h

/-- With several external identifiers, the subscription data carry the default one, and each
monitoring configuration the specific one where it differs. -/
@[req "REQ-29272-5.2.2.1.3-042"]
def externalIdentifiersOnInsert (feature : Bool) (default_ : String)
    (specifics : List (Option String)) : Option String × List (Option String) :=
  ((externalIdentifiers feature default_ none).1,
    specifics.map fun s => (externalIdentifiers feature default_ s).2)

end FiveGLean.TS29272
