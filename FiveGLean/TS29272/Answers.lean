/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29272.Avps
import FiveGLean.TS29272.LocationNode

/-!
# TS 29.272 clause 5.2: further information elements

The information elements that report the outcome in the Update Location, Cancel Location and
Purge UE answers, the active APNs of an Update Location request, what a node keeps of the
received barring and zone codes, and the default external identifier.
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

/-- An active APN of an explicitly subscribed APN: context identifier, name, the PDN GW in use
and the PLMN where it was allocated are all present. -/
@[req "REQ-29272-5.2.1.1.1-041" "REQ-29272-5.2.1.1.1-042" "REQ-29272-5.2.1.1.1-043"
  "REQ-29272-5.2.1.1.1-044"]
def explicitActiveApn (contextId : Nat) (name : String) (pgw : Mip6AgentInfo)
    (network : String) : ActiveApn :=
  { contextId, serviceSelection := some name, pgw, visitedNetwork := some network }

/-- The active APN entry of the wildcard APN: its context identifier and the APNs in use, each
with its PDN GW. -/
structure WildcardActiveApn where
  contextId : Nat
  specificApns : List (String × Mip6AgentInfo)

/-- Build the wildcard entry. -/
@[req "REQ-29272-5.2.1.1.1-045" "REQ-29272-5.2.1.1.1-046"]
def wildcardActiveApn (contextId : Nat) (inUse : List (String × Mip6AgentInfo)) :
    WildcardActiveApn := { contextId, specificApns := inUse }

/-- A Purge UE request carries the last known EPS location whenever it is available. -/
@[req "REQ-29272-5.2.1.3.1-013"]
def purgeLocation (lastKnown : Option EpsLocation) : Option EpsLocation := lastKnown

/-- Barring categories the node does not support need not be stored. -/
@[req "REQ-29272-5.2.2.1.2-071" "REQ-29272-5.2.2.1.2-072"]
def storedBarring {α : Type} (supported : α → Bool) (received : List α) : List α :=
  received.filter supported

theorem storedBarring_supported {α : Type} (p : α → Bool) (l : List α) :
    ∀ c ∈ storedBarring p l, p c = true :=
  fun _ h => (List.mem_filter.mp h).2

/-- A node without regional subscription need not store zone codes. -/
@[req "REQ-29272-5.2.2.1.2-073"]
def storedZoneCodes (regionalSubscription : Bool) (codes : List Nat) : List Nat :=
  if regionalSubscription then codes else []

end FiveGLean.TS29272
