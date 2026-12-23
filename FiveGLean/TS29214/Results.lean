/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29212.Avp
import FiveGLean.Core.Spec

/-!
# TS 29.214 clause 5.5: result codes of the Rx application

Experimental-Result-Code values of the Rx application, and the retry behaviour of the two
failure classes of the Diameter base protocol.
-/

namespace FiveGLean.TS29214

open FiveGLean.Spec

/-- The Rx specific Experimental-Result-Code values (clauses 5.5.1 and 5.5.2). -/
inductive RxError where
  | invalidServiceInformation | filterRestrictions | serviceNotAuthorized
  | duplicatedAfSession | ipCanSessionNotAvailable | unauthorizedNonEmergencySession
  | unauthorizedSponsoredData | temporaryNetworkFailure | unauthorizedNonRlosSession
  | temporarilyNotAuthorized | pcefFailure
  deriving DecidableEq, Repr

def RxError.code : RxError → Nat
  | .invalidServiceInformation => 5061 | .filterRestrictions => 5062
  | .serviceNotAuthorized => 5063 | .duplicatedAfSession => 5064
  | .ipCanSessionNotAvailable => 5065 | .unauthorizedNonEmergencySession => 5066
  | .unauthorizedSponsoredData => 5067 | .temporaryNetworkFailure => 5068
  | .unauthorizedNonRlosSession => 5069 | .temporarilyNotAuthorized => 4261
  | .pcefFailure => 4262

def RxError.all : List RxError :=
  [.invalidServiceInformation, .filterRestrictions, .serviceNotAuthorized,
   .duplicatedAfSession, .ipCanSessionNotAvailable, .unauthorizedNonEmergencySession,
   .unauthorizedSponsoredData, .temporaryNetworkFailure, .unauthorizedNonRlosSession,
   .temporarilyNotAuthorized, .pcefFailure]

def RxError.ofCode (n : Nat) : Option RxError := RxError.all.find? (·.code == n)

theorem RxError.ofCode_code (e : RxError) : RxError.ofCode e.code = some e := by
  cases e <;> rfl

theorem RxError.all_complete (e : RxError) : e ∈ RxError.all := by cases e <;> decide

/-- The class of an error: permanent (5xxx) or transient (4xxx). -/
def RxError.permanent (e : RxError) : Bool := 5000 ≤ e.code

/-- A permanently failed request is not attempted again; a transiently failed one may succeed
later. -/
@[req "REQ-29214-5.5.1-001" "REQ-29214-5.5.2-001"]
def mayRetry (e : RxError) : Bool := !e.permanent

theorem mayRetry_iff (e : RxError) : mayRetry e = true ↔ e.code < 5000 := by
  cases e <;> decide

theorem transient_errors (e : RxError) :
    e.permanent = false ↔ e = .temporarilyNotAuthorized ∨ e = .pcefFailure := by
  cases e <;> decide

/-- The `Experimental-Result` grouped AVP: the 3GPP Vendor-ID and the code. -/
structure ExperimentalResult where
  vendorId : Nat
  code : Nat
  deriving DecidableEq, Repr

@[req "REQ-29214-5.5.1-002"]
def experimentalResult (e : RxError) : ExperimentalResult :=
  ⟨FiveGLean.TS29212.vendor3gpp, e.code⟩

theorem experimentalResult_vendor (e : RxError) : (experimentalResult e).vendorId = 10415 := rfl

/-- The result of a Rx answer: success, a base protocol result code or an Rx error. -/
inductive Result where
  | success
  | unknownSessionId
  | error (e : RxError)
  deriving DecidableEq, Repr

/-- The number carried by the answer, `DIAMETER_SUCCESS` 2001 and
`DIAMETER_UNKNOWN_SESSION_ID` 5002 from the Diameter base protocol. -/
def Result.code : Result → Nat
  | .success => 2001
  | .unknownSessionId => 5002
  | .error e => e.code

def Result.successful (r : Result) : Bool := r == .success

theorem Result.successful_iff (r : Result) : r.successful = true ↔ r = .success := by
  cases r <;> simp [Result.successful]

end FiveGLean.TS29214
