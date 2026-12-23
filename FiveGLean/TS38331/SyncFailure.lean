/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clauses 5.3.5.8.3 and 5.4.3.5: failed reconfiguration with sync and
failed handover to another RAT
-/

namespace FiveGLean.TS38331.SyncFailure

open FiveGLean.Spec

inductive Action where
  | reestablish
  | reestablishEutra
  | scgFailureInformation
  | otherRatProcedure
  | idle (cause : String)
  deriving Repr, DecidableEq

structure Recovery where
  action : Action
  releaseDedicatedRach : Bool := false
  resetMac : Bool := false
  revertSource : Bool := false
  deriving Repr, DecidableEq

inductive Kind where
  /-- T304 of the MCG expired. -/
  | mcg
  /-- T304 of the SCG expired, with MCG transmission suspended or not, in
  NR-DC or in (NG)EN-DC. -/
  | scg (mcgSuspended nrDc : Bool)
  | fromOtherRat
  deriving Repr, DecidableEq

@[req "REQ-38331-5.3.5.8.3-023" "REQ-38331-5.3.5.8.3-024" "REQ-38331-5.3.5.8.3-025"
  "REQ-38331-5.3.5.8.3-026"]
def syncFailure : Kind → Recovery
  | .mcg => { action := .reestablish, releaseDedicatedRach := true, revertSource := true }
  | .scg false _ => { action := .scgFailureInformation, releaseDedicatedRach := true }
  | .scg true true => { action := .reestablish }
  | .scg true false => { action := .reestablishEutra }
  | .fromOtherRat => { action := .otherRatProcedure, resetMac := true }

/-- In (NG)EN-DC with the MCG suspended, the E-UTRA procedure re-establishes. -/
@[req "REQ-38331-5.3.5.8.3-027"]
theorem en_dc_reestablishes_in_eutra :
    (syncFailure (.scg true false)).action = .reestablishEutra := rfl

/-- A failed handover to NR resets MAC and follows the other RAT. -/
@[req "REQ-38331-5.3.5.8.3-028" "REQ-38331-5.3.5.8.3-029"]
theorem other_rat_failure_resets_mac :
    (syncFailure .fromOtherRat).resetMac = true ∧
      (syncFailure .fromOtherRat).action = .otherRatProcedure := ⟨rfl, rfl⟩

theorem scg_failure_keeps_connection (k : Kind)
    (h : (syncFailure k).action = .scgFailureInformation) : ∃ n, k = .scg false n := by
  cases k with
  | mcg => simp [syncFailure] at h
  | scg m n =>
    cases m
    · exact ⟨n, rfl⟩
    · cases n <;> simp [syncFailure] at h
  | fromOtherRat => simp [syncFailure] at h

structure MobilityFromNr where
  /-- The connection to the target could not be established. -/
  targetFailed : Bool
  emergencyOrVoiceFallback : Bool := false
  /-- A suitable E-UTRA cell, or an acceptable one for an ongoing emergency
  call, was selected. -/
  eutraCellSelected : Bool := false
  eutraTarget : Bool := false
  interRatReport : Bool := false
  deriving Repr, DecidableEq

@[req "REQ-38331-5.4.3.5-006" "REQ-38331-5.4.3.5-007" "REQ-38331-5.4.3.5-009"
  "REQ-38331-5.4.3.5-010"]
def mobilityFailure (m : MobilityFromNr) : Recovery :=
  if m.targetFailed && m.emergencyOrVoiceFallback && m.eutraCellSelected then
    { action := .idle "RRC connection failure" }
  else { action := .reestablish, revertSource := true }

@[req "REQ-38331-5.4.3.5-008"]
def storesHandoverFailure (m : MobilityFromNr) : Bool := m.eutraTarget && m.interRatReport

theorem reverts_before_reestablishing (m : MobilityFromNr)
    (h : (mobilityFailure m).action = .reestablish) : (mobilityFailure m).revertSource = true := by
  unfold mobilityFailure at h ⊢
  split at h
  · simp at h
  · next c => simp [c]

/-! ## Examples -/

#guard (mobilityFailure { targetFailed := true }).action = .reestablish
#guard (syncFailure (.scg false true)).revertSource = false

end FiveGLean.TS38331.SyncFailure
