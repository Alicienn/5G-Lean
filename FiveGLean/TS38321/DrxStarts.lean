/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38321.DrxMbs

/-!
# TS 38.321 clause 5.7: the start of the DL HARQ round-trip timer and of the PTM on-duration

The timer commands of the two DRX machines, stated with the timer and its value.
-/

namespace FiveGLean.TS38321

open FiveGLean.Core

/-- In a Serving Cell with `downlinkHARQ-FeedbackDisabled`, for a HARQ process with HARQ feedback
enabled, the round-trip timer of the process is set to `drx-HARQ-RTT-TimerDL` plus the latest
UE-gNB RTT value and started in the first symbol after the end of the transmission carrying the
DL HARQ feedback (the NTN variant of the timer is the same timer of the process here). -/
@[req "REQ-38321-5.7-010" "REQ-38321-5.7-011"]
theorem dl_rtt_ntn_after_harq_feedback (c : DrxConfig) (ctx : TCtx DrxTimer) (s : DrxState)
    (h : DrxHarqId) (ueGnbRtt : Nat) :
    (drxHandle c ctx s (.input (.firstSymbolAfterDlHarqFeedback h true true ueGnbRtt))).2.1
      = [.start (.rttDl h) (c.rttDlTicks + ueGnbRtt)] := rfl

/-- In a Serving Cell without `downlinkHARQ-FeedbackDisabled`, `drx-HARQ-RTT-TimerDL` of the
HARQ process is started in the first symbol after the end of the transmission carrying the DL
HARQ feedback. -/
@[req "REQ-38321-5.7-012"]
theorem dl_rtt_plain_after_harq_feedback (c : DrxConfig) (ctx : TCtx DrxTimer) (s : DrxState)
    (h : DrxHarqId) (procFeedbackEnabled : Bool) (ueGnbRtt : Nat) :
    (drxHandle c ctx s
        (.input (.firstSymbolAfterDlHarqFeedback h false procFeedbackEnabled ueGnbRtt))).2.1
      = [.start (.rttDl h) c.rttDlTicks] := rfl

/-- When the cycle formula holds, `drx-onDurationTimerPTM` starts `drx-SlotOffsetPTM` after the
beginning of the subframe: at once when the offset is zero, at the expiry of the offset
otherwise. -/
@[req "REQ-38321-5.7-016" "REQ-38321-5.7-042"]
theorem mbs_onDurationPtm_starts_after_any_slot_offset (c : MbsDrxConfig) (ctx : TCtx MbsTimer)
    (s : MbsState) (hm : c.mode ≠ .multicastUnicastDrx) (sfn sub : Nat)
    (h : longStart c.longCycle c.startOffset sfn sub = true) :
    (c.slotOffset = 0 →
        (mbsHandle c ctx s (.input (.beginningOfSubframe sfn sub))).2.1
          = [.start .onDurationPtm c.onDurationTicks]) ∧
      (c.slotOffset ≠ 0 →
        (mbsHandle c ctx s (.input (.beginningOfSubframe sfn sub))).2.1
            = [.start .slotOffsetPtm c.slotOffset] ∧
          (mbsHandle c ctx s (.expiry .slotOffsetPtm)).2.1
            = [.start .onDurationPtm c.onDurationTicks]) :=
  ⟨fun ho => by simp [mbsHandle, mbsCycleStart, h, hm, ho],
    fun ho => ⟨by simp [mbsHandle, mbsCycleStart, h, hm, ho], rfl⟩⟩

end FiveGLean.TS38321
