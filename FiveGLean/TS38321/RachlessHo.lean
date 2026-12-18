/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38321.RestCommon

/-!
# TS 38.321 clause 5.33: first PUSCH transmission of a RACH-less handover

In plain words: in a handover without Random Access (`rach-LessHO`) the UE can make its first
uplink transmission on a configured uplink grant of Type 1 prepared by RRC
(`cg-RRC-Configuration`), or on a dynamic grant. With a configured grant the MAC entity selects
it, transmits in the first available occasion and monitors the PDCCH. Without it, the MAC entity
tells the lower layers which TCI state or SSB to use for the target cell (if the configuration
gives one) and monitors the PDCCH, waiting for a dynamic grant.

Main theorems: `rachlessHo_cg_actions`, `rachlessHo_monitors` (the PDCCH is always monitored).
-/

namespace FiveGLean.TS38321

open FiveGLean.Core FiveGLean.Spec

/-- The `rach-LessHO` configuration as far as the MAC entity is concerned. -/
structure RachlessHoConfig where
  /-- `cg-RRC-Configuration` is configured. -/
  cgRrcConfigured : Bool
  /-- `tci-StateID` of `rach-LessHO`. -/
  tciStateId : Option Nat := none
  /-- `ssb-Index` of `rach-LessHO`. -/
  ssbIndex : Option Nat := none
  deriving Repr, DecidableEq

inductive RachlessHoAction where
  /-- Select a configured uplink grant for the first PUSCH transmission (clause 5.8.2). -/
  | selectConfiguredGrant
  /-- Perform the first PUSCH transmission in the first available CG occasion for RACH-less
  handover (clause 5.8.2). -/
  | firstPuschInCgOccasion
  /-- Monitor the PDCCH as specified in clause 5.7 and TS 38.213 (configured grant case). -/
  | monitorPdcchCg
  /-- Indicate to lower layers the TCI state information included in `tci-StateID`. -/
  | indicateTciState (id : Nat)
  /-- Indicate to lower layers the SSB index included in `ssb-Index`. -/
  | indicateSsbIndex (idx : Nat)
  /-- Monitor the PDCCH as specified in TS 38.213 (no configured grant). -/
  | monitorPdcch
  deriving Repr, DecidableEq

/-- The actions of the MAC entity when `rach-LessHO` is configured. A `tci-StateID` takes
precedence over an `ssb-Index`. -/
@[req "REQ-38321-5.33-001" "REQ-38321-5.33-002" "REQ-38321-5.33-003" "REQ-38321-5.33-004"
  "REQ-38321-5.33-005" "REQ-38321-5.33-006" "REQ-38321-5.33-007"]
def rachlessHo (c : RachlessHoConfig) : List RachlessHoAction :=
  if c.cgRrcConfigured then [.selectConfiguredGrant, .firstPuschInCgOccasion, .monitorPdcchCg]
  else
    (match c.tciStateId, c.ssbIndex with
     | some t, _ => [.indicateTciState t]
     | none, some i => [.indicateSsbIndex i]
     | none, none => []) ++ [.monitorPdcch]

theorem rachlessHo_cg_actions (c : RachlessHoConfig) (h : c.cgRrcConfigured = true) :
    rachlessHo c = [.selectConfiguredGrant, .firstPuschInCgOccasion, .monitorPdcchCg] := by
  simp [rachlessHo, h]

/-- The PDCCH is monitored in every case. -/
theorem rachlessHo_monitors (c : RachlessHoConfig) :
    RachlessHoAction.monitorPdcchCg ∈ rachlessHo c ∨ RachlessHoAction.monitorPdcch ∈ rachlessHo c := by
  unfold rachlessHo
  split
  · simp
  · right; simp

/-- With a TCI state configured, the SSB index is not indicated. -/
theorem rachlessHo_tci_precedence (t : Nat) (i : Option Nat) :
    rachlessHo { cgRrcConfigured := false, tciStateId := some t, ssbIndex := i } =
      [.indicateTciState t, .monitorPdcch] := rfl

end FiveGLean.TS38321
