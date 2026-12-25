/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38321.TimingAdvance

/-!
# TS 38.321 clause 5.2: the PTAG timer after an Absolute Timing Advance Command

The handler starts the timer of the TAG it is given. On an SpCell without two TAGs that TAG is
the PTAG, which the statement below says explicitly.
-/

namespace FiveGLean.TS38321

open FiveGLean.Core

/-- Absolute Timing Advance Command MAC CE for an SpCell not configured with two TAGs, with no
CG-SDT procedure ongoing: the `timeAlignmentTimer` of the PTAG is started or restarted
(clause 5.2). -/
@[req "REQ-38321-5.2-030"]
theorem taHandle_absTac_oneTag_ptagTimer (cfg : TaConfig) (ctx : TCtx TaTimer) (s : TaState)
    (ptag : TagId) (cmd : Nat) (_hp : cfg.isPtag ptag = true)
    (h : (cfg.otherTag ptag).isSome = false) (hc : s.cgSdtOngoing = false) :
    TimerCmd.start (TaTimer.timeAlignmentTimer ptag) (cfg.tatValue ptag) ∈
      (taHandle cfg ctx s (.input (.absoluteTacMacCe ptag cmd))).2.1 := by
  simp [taHandle, onAbsoluteTac, absTacOneTagPosSrs, tacCgSdtOrTatTimer, tatStart, h, hc]

end FiveGLean.TS38321
