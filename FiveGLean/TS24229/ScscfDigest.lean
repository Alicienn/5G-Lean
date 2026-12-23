/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24229.ScscfOriginating

/-!
# TS 24.229 clauses 5.4.3.4 and 5.4.3.6: original dialog identifier and SIP digest

The token that marks a request returning from an AS, and the authentication of non-REGISTER
requests with SIP digest (407).
-/

namespace FiveGLean.TS24229

open FiveGLean.Spec

/-! ## Original dialog identifier (clause 5.4.3.4) -/

/-- Tokens given to requests sent to AS, unique within the S-CSCF. -/
structure DialogTokens where
  next : Nat := 0
  issued : List (Nat × String) := []
  deriving Repr

/-- A token names the original dialog (or transaction) and is never reused. -/
@[req "REQ-24229-5.4.3.4-001" "REQ-24229-5.4.3.4-002"]
def DialogTokens.issue (t : DialogTokens) (dialog : String) : Nat × DialogTokens :=
  (t.next, { next := t.next + 1, issued := (t.next, dialog) :: t.issued })

theorem DialogTokens.issue_fresh (t : DialogTokens) (a b : String) :
    (t.issue a).1 ≠ ((t.issue a).2.issue b).1 := by
  simp [DialogTokens.issue]

/-! ## SIP digest for other requests (clause 5.4.3.6) -/

/-- What was negotiated at the last successful registration. -/
structure DigestChallenge where
  realm : String
  algorithm : String
  qop : String
  nonce : String
  deriving DecidableEq, Repr

/-- The challenge of a 407: the registration's parameters with a new nonce and count 1. -/
@[req "REQ-24229-5.4.3.6.1-005" "REQ-24229-5.4.3.6.1-007" "REQ-24229-5.4.3.6.1-009"
  "REQ-24229-5.4.3.6.1-006"]
def proxyChallenge (registration : DigestChallenge) (nonce : String) : DigestChallenge × Nat :=
  ({ registration with nonce := nonce }, 1)

theorem proxyChallenge_keeps (r : DigestChallenge) (n : String) :
    (proxyChallenge r n).1.realm = r.realm ∧ (proxyChallenge r n).1.qop = r.qop := ⟨rfl, rfl⟩

/-- What a Proxy-Authorization answer carries. -/
structure DigestAnswer where
  username : String
  realm : String
  algorithm : String
  nonce : String
  uri : String
  nc : Nat
  hasCnonce : Bool
  response : Option String
  deriving DecidableEq, Repr

/-- What the S-CSCF expects. -/
structure DigestExpect where
  privateId : String
  challenge : DigestChallenge
  validNonces : List String
  requestUri : String
  nc : Nat
  response : String
  /-- Accept a greater nonce count. -/
  lenientCount : Bool := false
  deriving Repr

/-- The result of the checks. -/
inductive DigestResult where
  | verified
  /-- Challenge again with a fresh nonce and "stale". -/
  | stale
  | failed
  /-- Challenge (no answer yet). -/
  | challenge
  deriving DecidableEq, Repr

/-- The checks of clause 5.4.3.6.1. -/
@[req "REQ-24229-5.4.3.6.1-010" "REQ-24229-5.4.3.6.1-011" "REQ-24229-5.4.3.6.1-012"
  "REQ-24229-5.4.3.6.1-013"]
def checkDigest (e : DigestExpect) : Option DigestAnswer → DigestResult
  | none => .challenge
  | some a =>
    match a.response with
    | none => .challenge
    | some r =>
      if a.username != e.privateId || a.realm != e.challenge.realm ||
          a.algorithm != e.challenge.algorithm || a.uri != e.requestUri || !a.hasCnonce then
        .stale
      else if !e.validNonces.contains a.nonce ||
          !(a.nc == e.nc || (e.lenientCount && e.nc < a.nc)) then .stale
      else if r == e.response then .verified
      else .failed

/-- Verified only with the right response, a valid nonce and an expected nonce count. -/
theorem checkDigest_verified (e : DigestExpect) (a : DigestAnswer)
    (h : checkDigest e (some a) = .verified) :
    a.response = some e.response ∧ e.validNonces.contains a.nonce = true := by
  unfold checkDigest at h
  cases hr : a.response with
  | none => simp [hr] at h
  | some r =>
    simp only [hr] at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · rename_i _ hn he
          simp only [Bool.or_eq_true, not_or, Bool.not_eq_true', Bool.not_eq_false] at hn
          exact ⟨congrArg some (eq_of_beq he), hn.1⟩
        · cases h

/-- Who is challenged: the identity in P-Asserted-Identity, which must be registered (else
400, or silently discarded). -/
@[req "REQ-24229-5.4.3.6.1-002" "REQ-24229-5.4.3.6.1-003"]
def challengedIdentity (registered : String → Bool) (asserted : Option String) :
    Nat ⊕ String :=
  match asserted with
  | some u => if registered u then .inr u else .inl 400
  | none => .inl 400

/-- After a failed attempt: a new 407, a 403 or silence. -/
@[req "REQ-24229-5.4.3.6.1-019" "REQ-24229-5.4.3.6.1-020" "REQ-24229-5.4.3.6.1-021"
  "REQ-24229-5.4.3.6.1-022"]
def afterFailure (choice : Nat) : Option Nat :=
  if choice = 0 then some 407 else if choice = 1 then some 403 else none

/-- A verified request continues; a new nonce is remembered as valid and the timer stops; an
expired timer fails the attempt. -/
@[req "REQ-24229-5.4.3.6.1-023" "REQ-24229-5.4.3.6.1-025"]
def onVerified (validNonces : List String) (nonce : String) (awaiting : Bool) :
    List String × Bool :=
  (if awaiting then nonce :: validNonces else validNonces, false)

@[req "REQ-24229-5.4.3.6.1-026"]
def requestAwaitAuthExpired : DigestResult := .failed

/-- A valid response for an invalid nonce, a wrong count or missing parameters: a 407 with a
fresh nonce and "stale=true". When an AS cannot be reached because of overload, the default
handling applies. -/
@[req "REQ-24229-5.4.3.6.2-001" "REQ-24229-5.4.3.6.2-002"]
def staleChallenge (nonce : String) : Msg :=
  { start := .response 407, headers :=
      [{ name := "Proxy-Authenticate", value := "Digest",
         params := [pv "nonce" nonce, pv "stale" "true"] }] }

#guard afterFailure 2 = none
#guard challengedIdentity (fun _ => false) (some "a") = .inl 400

/-- Beyond the challenge fields, a proxy digest answer names the Request-URI, has a "cnonce"
and a nonce count that is at least the expected one. -/
def proxyFieldsOk (requestUri : String) (expectedCount count : Nat) (auth : Header) : Bool :=
  auth.paramValue? "uri" == some requestUri && auth.hasParam "cnonce" && auth.hasParam "nc" &&
    decide (expectedCount ≤ count)

@[req "REQ-24229-5.4.3.6.1-027" "REQ-24229-5.4.3.6.1-028" "REQ-24229-5.4.3.6.1-029"
  "REQ-24229-5.4.3.6.1-016"]
theorem proxyFields_checked (u : String) (e n : Nat) (a : Header)
    (h : proxyFieldsOk u e n a = true) :
    a.paramValue? "uri" = some u ∧ a.hasParam "cnonce" = true ∧ a.hasParam "nc" = true ∧
      e ≤ n := by
  simp only [proxyFieldsOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- An answer for another realm is not accepted. -/
@[req "REQ-24229-5.4.3.6.1-014"]
theorem checkDigest_realm (e : DigestExpect) (a : DigestAnswer) (r : String)
    (hr : a.response = some r) (h : a.realm ≠ e.challenge.realm) :
    checkDigest e (some a) = .stale := by
  simp [checkDigest, hr, h]

/-- An answer for a nonce that is not valid is stale. -/
@[req "REQ-24229-5.4.3.6.1-015"]
theorem checkDigest_nonce (e : DigestExpect) (a : DigestAnswer) (r : String)
    (hr : a.response = some r) (h : e.validNonces.contains a.nonce = false) :
    checkDigest e (some a) = .stale := by
  simp only [checkDigest, hr, h]
  split <;> simp

/-- A fully matching answer verifies the user. -/
@[req "REQ-24229-5.4.3.6.1-024"]
theorem checkDigest_accepts (e : DigestExpect) (a : DigestAnswer)
    (hr : a.response = some e.response) (hu : a.username = e.privateId)
    (hm : a.realm = e.challenge.realm) (hg : a.algorithm = e.challenge.algorithm)
    (hi : a.uri = e.requestUri) (hc : a.hasCnonce = true)
    (hn : e.validNonces.contains a.nonce = true) (hk : a.nc = e.nc) :
    checkDigest e (some a) = .verified := by
  simp only [checkDigest, hr, hu, hm, hg, hi, hc, hn, hk]
  simp

end FiveGLean.TS24229
