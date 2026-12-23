/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 5.3.5.8.3: T304 expiry of the SCG and handover to NR failure

The MCG case is in `ReconfigFailure`.
-/

namespace FiveGLean.TS38331.SyncFailure

open FiveGLean.Spec

inductive Action where
  | releaseDedicatedPreambles
  | releaseDedicatedMsgAPusch
  | initiateScgFailureInformation
  | reconfigurationEnds
  | reestablishNr
  | reestablishEutra
  | resetMac
  | otherRatFailureActions
  deriving Repr, DecidableEq

structure Scg where
  mcgSuspended : Bool := false
  /-- NR-DC, else (NG)EN-DC. -/
  nrDc : Bool := false
  /-- Dedicated preambles are configured in `rach-ConfigDedicated`. -/
  preambles : Bool := false
  /-- Dedicated msgA PUSCH resources are configured in it. -/
  msgAPusch : Bool := false
  deriving Repr, DecidableEq

/-- The dedicated random access resources that are configured are given back. -/
@[req "REQ-38331-5.3.5.8.3-023" "REQ-38331-5.3.5.8.3-024"]
def releaseDedicated (s : Scg) : List Action :=
  (if s.preambles then [.releaseDedicatedPreambles] else []) ++
    (if s.msgAPusch then [.releaseDedicatedMsgAPusch] else [])

/-- T304 of the SCG expires: with MCG transmission the failure is reported and
the reconfiguration ends; without it the connection is re-established, by the
NR procedure in NR-DC and the E-UTRA one in (NG)EN-DC. -/
@[req "REQ-38331-5.3.5.8.3-025" "REQ-38331-5.3.5.8.3-026" "REQ-38331-5.3.5.8.3-027"]
def scgT304Expiry (s : Scg) : List Action :=
  if !s.mcgSuspended then
    releaseDedicated s ++ [.initiateScgFailureInformation, .reconfigurationEnds]
  else if s.nrDc then [.reestablishNr]
  else [.reestablishEutra]

/-- A failed handover to NR resets MAC and follows the other RAT. -/
@[req "REQ-38331-5.3.5.8.3-028" "REQ-38331-5.3.5.8.3-029"]
def handoverToNrFailure : List Action := [.resetMac, .otherRatFailureActions]

theorem no_reestablishment_with_mcg (s : Scg) (h : s.mcgSuspended = false) :
    .reestablishNr ∉ scgT304Expiry s ∧ .reestablishEutra ∉ scgT304Expiry s := by
  obtain ⟨m, n, p, a⟩ := s
  subst h
  cases p <;> cases a <;> simp [scgT304Expiry, releaseDedicated]

theorem eutra_only_outside_nr_dc (s : Scg) (h : .reestablishEutra ∈ scgT304Expiry s) :
    s.mcgSuspended = true ∧ s.nrDc = false := by
  obtain ⟨m, n, p, a⟩ := s
  cases m <;> cases n <;> cases p <;> cases a <;> simp [scgT304Expiry, releaseDedicated] at h ⊢

/-! ## Examples -/

#guard scgT304Expiry { preambles := true } =
  [.releaseDedicatedPreambles, .initiateScgFailureInformation, .reconfigurationEnds]
#guard scgT304Expiry { mcgSuspended := true, nrDc := true } = [.reestablishNr]

end FiveGLean.TS38331.SyncFailure
