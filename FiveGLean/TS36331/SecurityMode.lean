/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clause 5.3.4.3: reception of `SecurityModeCommand`

The keys derived, what the lower layers are told and the answer, as a function
of the integrity check.
-/

namespace FiveGLean.TS36331.SecurityMode

/-- An access stratum key. -/
inductive AsKey
  | kenb
  | rrcInt
  | rrcEnc
  | upEnc
  | upInt
  deriving Repr, DecidableEq

/-- The answer of the UE. -/
inductive Answer
  | complete
  | failure
  deriving Repr, DecidableEq

/-- The outcome of the procedure. -/
structure Outcome where
  derived : List AsKey
  integrity : Bool
  /-- Ciphering starts after the procedure, not on the answer. -/
  cipheringAfter : Bool
  drbIntegrity : Bool
  activated : Bool
  stopUlGaps : Bool
  answer : Answer
  deriving Repr, DecidableEq

/-- The keys needed to verify the command. -/
@[req "REQ-36331-5.3.4.3-002" "REQ-36331-5.3.4.3-003" "REQ-36331-5.3.4.3-004"]
def beforeCheck : List AsKey := [.kenb, .rrcInt]

/-- Ciphering keys, and `KUPint` for an RN or a UE with user plane integrity. -/
@[req "REQ-36331-5.3.4.3-005" "REQ-36331-5.3.4.3-006"]
def afterCheck (rn upIntegrity : Bool) : List AsKey :=
  [.rrcEnc, .upEnc] ++ (if rn || upIntegrity then [.upInt] else [])

/-- The whole procedure. On a failed check nothing changes and
`SecurityModeFailure` is sent. -/
@[req "REQ-36331-5.3.4.3-007" "REQ-36331-5.3.4.3-008" "REQ-36331-5.3.4.3-009"
  "REQ-36331-5.3.4.3-011"]
def onCommand (verified rn upIntegrity atSetup needsUlGaps : Bool) : Outcome :=
  if verified then
    { derived := beforeCheck ++ afterCheck rn upIntegrity, integrity := true
      cipheringAfter := true, drbIntegrity := rn, activated := true
      stopUlGaps := atSetup && !needsUlGaps, answer := .complete }
  else
    { derived := beforeCheck, integrity := false, cipheringAfter := false,
      drbIntegrity := false, activated := false, stopUlGaps := false, answer := .failure }

/-- Security is activated exactly when `SecurityModeComplete` is sent. -/
theorem activated_iff_complete (v rn up s g : Bool) :
    (onCommand v rn up s g).activated = true ↔ (onCommand v rn up s g).answer = .complete := by
  cases v <;> simp [onCommand]

/-- No ciphering key is derived before the message is verified. -/
theorem no_enc_on_failure (rn up s g : Bool) :
    AsKey.rrcEnc ∉ (onCommand false rn up s g).derived := by
  simp [onCommand, beforeCheck]

end FiveGLean.TS36331.SecurityMode
