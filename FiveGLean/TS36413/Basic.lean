/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# S1AP (TS 36.413): common types

S1AP runs between an eNB and an MME. The model keeps of each information element only what a
behaviour of the procedure text depends on; transport layer addresses, TEIDs, containers and
other opaque values are natural numbers. The procedure and message tables generated from the
ASN.1 are in `FiveGLean.RanAp.S1`.
-/

namespace FiveGLean.TS36413

/-- `E-RAB-ID ::= INTEGER (0..15, ...)`, root values. -/
abbrev ErabId := Fin 16

/-- The two ends of the S1 interface. -/
inductive Node where
  | enb
  | mme
  deriving DecidableEq, Repr

/-- The cause values of the `Cause` IE that the model distinguishes (names of the ASN.1
`CauseRadioNetwork`, `CauseProtocol`, `CauseTransport` and `CauseMisc` values). -/
inductive Cause where
  | multipleErabIdInstances
  | unknownErabId
  | invalidQosCombination
  | radioResourcesNotAvailable
  | failureInRadioInterfaceProcedure
  | upIntegrityProtectionNotPossible
  | x2HandoverTriggered
  | s1IntraSystemHandoverTriggered
  | s1InterSystemHandoverTriggered
  | encryptionAndOrIntegrityAlgorithmsNotSupported
  | userInactivity
  | radioConnectionWithUeLost
  | csgSubscriptionExpiry
  | csFallbackTriggered
  | redirectionTowards1xRtt
  | interRatRedirection
  | ueNotAvailableForPsService
  | releaseDueToPreemption
  | unknownMmeUeS1apId
  | unknownEnbUeS1apId
  | unknownPairOfUeS1apId
  | unknownPlmn
  | csgNotAccessible
  | handoverCancelled
  | tS1relocOverallExpiry
  | tS1relocPrepExpiry
  | transferSyntaxError
  | abstractSyntaxErrorFalselyConstructedMessage
  | semanticError
  | unspecified
  deriving DecidableEq, Repr

/-- The first occurrence of each element, in order. -/
def dedup {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a :: l => a :: (dedup l).filter (· ≠ a)

theorem mem_dedup {α : Type} [DecidableEq α] (a : α) (l : List α) : a ∈ dedup l ↔ a ∈ l := by
  induction l with
  | nil => simp [dedup]
  | cons b t ih =>
    by_cases h : a = b
    · simp [dedup, h]
    · simp [dedup, h, ih]

theorem nodup_dedup {α : Type} [DecidableEq α] (l : List α) : (dedup l).Nodup := by
  induction l with
  | nil => simp [dedup]
  | cons b t ih =>
    rw [dedup, List.nodup_cons]
    exact ⟨by simp, ih.filter _⟩

end FiveGLean.TS36413
