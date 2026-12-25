/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38321.Bwp

/-!
# TS 38.321 clause 5.15.1: PDCCH for BWP switching during a Random Access procedure
-/

namespace FiveGLean.TS38321

open FiveGLean.Core

/-- While a Random Access procedure is ongoing, a PDCCH for BWP switching (downlink, uplink or
paired) that does not complete it is ignored or followed as the UE implementation decides
(`switchDuringRa`), whereas the one addressed to the C-RNTI that completes it is followed
whatever that decision. -/
@[req "REQ-38321-5.15.1-052"]
theorem pdcch_switch_during_ra_any_direction (cfg : BwpConfig) (ctx : TCtx BwpTimer)
    (s : BwpState) (target : BwpId) (switchDuringRa : Bool) (dir : BwpSwitchDir)
    (h : s.raOngoing = true) :
    bwpHandle cfg ctx s (.input (.pdcchSwitch target false false dir)) = (s, [], []) ∧
    (∀ out, out = (bwpHandle cfg ctx s (.input (.pdcchSwitch target false true dir))).2.2 →
      (dir ≠ .uplink → .switchDl target ∈ out) ∧ (dir ≠ .downlink → .switchUl target ∈ out)) ∧
    (∀ out, out = (bwpHandle cfg ctx s
        (.input (.pdcchSwitch target true switchDuringRa dir))).2.2 →
      (dir ≠ .uplink → .switchDl target ∈ out) ∧ (dir ≠ .downlink → .switchUl target ∈ out)) := by
  cases dir <;>
    simp [bwpHandle, bwpPdcchSwitchStep, bwpPdcchSwitchNormal, bwpSwitchTo, h]

end FiveGLean.TS38321
