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

/-- The algorithms of `SecurityModeCommand`. -/
structure Command where
  integrityAlgorithm : Nat
  cipheringAlgorithm : Nat

/-- An access stratum key, with the algorithm it is associated with. -/
inductive AsKey
  | kenb
  | rrcInt (algorithm : Nat)
  | rrcEnc (algorithm : Nat)
  | upEnc (algorithm : Nat)
  | upInt (algorithm : Nat)

/-- The answer of the UE. -/
inductive Answer
  | complete
  | failure

/-- The outcome of the procedure. -/
structure Outcome where
  derived : List AsKey
  /-- Algorithm of the integrity protection applied at once, to the answer too. -/
  integrity : Option Nat
  /-- Algorithm of the ciphering applied after the procedure. -/
  ciphering : Option Nat
  answerCiphered : Bool
  /-- Algorithm of the integrity protection of DRBs that are configured with it
  later (RN). -/
  drbIntegrity : Option Nat
  activated : Bool
  stopUlGaps : Bool
  answer : Answer

/-- The keys needed to verify the command and the algorithm to verify it with. -/
@[req "REQ-36331-5.3.4.3-002" "REQ-36331-5.3.4.3-003" "REQ-36331-5.3.4.3-004"]
def verification (c : Command) : List AsKey × Nat :=
  ([.kenb, .rrcInt c.integrityAlgorithm], c.integrityAlgorithm)

/-- Ciphering keys, and `KUPint` for an RN or a UE with user plane integrity. -/
@[req "REQ-36331-5.3.4.3-005" "REQ-36331-5.3.4.3-006"]
def afterCheck (c : Command) (rn upIntegrity : Bool) : List AsKey :=
  [.rrcEnc c.cipheringAlgorithm, .upEnc c.cipheringAlgorithm] ++
  (if rn || upIntegrity then [.upInt c.integrityAlgorithm] else [])

/-- The whole procedure. On a failed check nothing changes and
`SecurityModeFailure` is sent. -/
@[req "REQ-36331-5.3.4.3-007" "REQ-36331-5.3.4.3-008" "REQ-36331-5.3.4.3-009"
  "REQ-36331-5.3.4.3-011"]
def onCommand (c : Command) (verified rn upIntegrity atSetup needsUlGaps : Bool) : Outcome :=
  if verified then
    { derived := (verification c).1 ++ afterCheck c rn upIntegrity
      integrity := some c.integrityAlgorithm, ciphering := some c.cipheringAlgorithm
      answerCiphered := false
      drbIntegrity := if rn then some c.integrityAlgorithm else none
      activated := true, stopUlGaps := atSetup && !needsUlGaps, answer := .complete }
  else
    { derived := (verification c).1, integrity := none, ciphering := none,
      answerCiphered := false, drbIntegrity := none, activated := false, stopUlGaps := false,
      answer := .failure }

/-- Security is activated exactly when `SecurityModeComplete` is sent. -/
theorem activated_iff_complete (c : Command) (v rn up s g : Bool) :
    (onCommand c v rn up s g).activated = true ↔
      (onCommand c v rn up s g).answer = .complete := by
  cases v <;> simp [onCommand]

/-- No ciphering key is derived before the message is verified. -/
theorem no_enc_on_failure (c : Command) (rn up s g : Bool) (a : Nat) :
    AsKey.rrcEnc a ∉ (onCommand c false rn up s g).derived := by
  simp [onCommand, verification]

end FiveGLean.TS36331.SecurityMode
