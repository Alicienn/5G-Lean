/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38321.DrxMbs

/-!
# TS 38.321 clause 5.7b: when the round-trip timers of a multicast transmission start

`MbsDrxMachine` computes every timer command of a DL multicast transmission at
its reception. Clause 5.7b stops the retransmission timers at that instant, but
starts the round-trip timers later: in the first symbol after the end of the
transmission carrying the DL HARQ feedback (sent, or that would be sent if HARQ
feedback were enabled), or, for a PDCCH transmission in RRC_INACTIVE without
HARQ feedback, in the first symbol after the end of the multicast transmission.

`MbsDrxTimedMachine` refines `MbsDrxMachine` with these two instants: the start
commands of a transmission are held for its HARQ process until the instant of
the clause, all other commands keep their place.
-/

namespace FiveGLean.TS38321

open FiveGLean.Core FiveGLean.Spec

/-- The instant at which the round-trip timers of a DL multicast transmission start. -/
inductive McStartPoint where
  /-- First symbol after the end of the transmission carrying the DL HARQ
  feedback, sent or that would be sent if HARQ feedback were enabled. -/
  | afterDlHarqFeedback
  /-- First symbol after the end of the multicast transmission. -/
  | afterMulticastTx
  deriving Repr, DecidableEq

/-- The instant of clause 5.7b for a transmission: after the multicast
transmission itself for a PDCCH transmission in RRC_INACTIVE without HARQ
feedback, after the HARQ feedback transmission otherwise. -/
def mcStartPoint (src : McSrc) (x : McTxCtx) : McStartPoint :=
  if src != .configured && !x.feedbackEnabled && x.rrcInactive then .afterMulticastTx
  else .afterDlHarqFeedback

/-- Inputs of the refined context. -/
inductive McTimedInput where
  /-- An input of `MbsDrxMachine`. -/
  | base (i : MbsInput)
  /-- The first symbol after the end of the transmission carrying (or that would
  carry) the DL HARQ feedback of process `h`. -/
  | firstSymbolAfterDlHarqFeedback (h : DrxHarqId)
  /-- The first symbol after the end of the multicast transmission of process `h`. -/
  | firstSymbolAfterMulticastTx (h : DrxHarqId)

/-- The input that stands for an instant. -/
def McStartPoint.input : McStartPoint → DrxHarqId → McTimedInput
  | .afterDlHarqFeedback, h => .firstSymbolAfterDlHarqFeedback h
  | .afterMulticastTx, h => .firstSymbolAfterMulticastTx h

/-- State of the refined context: the state of `MbsDrxMachine` and the start
commands that wait for their instant. -/
structure McTimedState where
  inner : MbsState := {}
  pending : List (DrxHarqId × McStartPoint × List (TimerCmd MbsTimer)) := []

/-- Whether a timer command starts a timer. -/
def isStartCmd : TimerCmd MbsTimer → Bool
  | .start _ _ => true
  | .stop _ => false

/-- Release the start commands of process `h` that wait for the instant `p`. -/
def mcRelease (s : McTimedState) (h : DrxHarqId) (p : McStartPoint) :
    McTimedState × List (TimerCmd MbsTimer) × List MbsOutput :=
  ({ s with pending := s.pending.filter fun e => !(e.1 == h && e.2.1 == p) },
    s.pending.flatMap fun e => if e.1 = h ∧ e.2.1 = p then e.2.2 else [], [])

/-- The handler of the refined context. -/
def mbsTimedHandle (c : MbsDrxConfig) (ctx : TCtx MbsTimer) (s : McTimedState) :
    TEvent McTimedInput MbsTimer → McTimedState × List (TimerCmd MbsTimer) × List MbsOutput
  | .input (.base (.mcDl h src x)) =>
    let r := mbsHandle c ctx s.inner (.input (.mcDl h src x))
    ({ inner := r.1
       pending := (h, mcStartPoint src x, r.2.1.filter isStartCmd)
         :: s.pending.filter fun e => e.1 != h },
      r.2.1.filter (fun cmd => !isStartCmd cmd), r.2.2)
  | .input (.base i) =>
    let r := mbsHandle c ctx s.inner (.input i)
    ({ s with inner := r.1 }, r.2.1, r.2.2)
  | .input (.firstSymbolAfterDlHarqFeedback h) => mcRelease s h .afterDlHarqFeedback
  | .input (.firstSymbolAfterMulticastTx h) => mcRelease s h .afterMulticastTx
  | .expiry t =>
    let r := mbsHandle c ctx s.inner (.expiry t)
    ({ s with inner := r.1 }, r.2.1, r.2.2)

/-- One MBS DRX context with the start instants of clause 5.7b. -/
def MbsDrxTimedMachine (c : MbsDrxConfig) :
    TimedMachine McTimedState McTimedInput MbsOutput MbsTimer where
  init := {}
  handle := mbsTimedHandle c

/-- A start command of a transmission is not issued at its reception but at the
instant `mcStartPoint` of the clause. -/
theorem mcTimed_start_at_point (c : MbsDrxConfig) (ctx ctx' : TCtx MbsTimer)
    (s : McTimedState) (h : DrxHarqId) (src : McSrc) (x : McTxCtx) (cmd : TimerCmd MbsTimer)
    (hs : isStartCmd cmd = true)
    (hc : cmd ∈ (mbsHandle c ctx s.inner (.input (.mcDl h src x))).2.1) :
    let r := mbsTimedHandle c ctx s (.input (.base (.mcDl h src x)))
    cmd ∉ r.2.1 ∧
      cmd ∈ (mbsTimedHandle c ctx' r.1 (.input ((mcStartPoint src x).input h))).2.1 := by
  intro r
  refine ⟨by simp [r, mbsTimedHandle, hs], ?_⟩
  have key : ∀ p, p = mcStartPoint src x → cmd ∈ (mcRelease r.1 h p).2.1 := by
    intro p hp
    simp [r, mbsTimedHandle, mcRelease, hp, hs, hc]
  cases hp : mcStartPoint src x
  · exact key _ hp.symm
  · exact key _ hp.symm

/-- The same for a command of `mcDlCmds` received in a configured multicast
assignment, or by PDCCH in Active Time: issued after the HARQ feedback. -/
theorem mcTimed_start_after_feedback (c : MbsDrxConfig) (ctx ctx' : TCtx MbsTimer)
    (s : McTimedState) (h : DrxHarqId) (src : McSrc) (x : McTxCtx) (cmd : TimerCmd MbsTimer)
    (hs : isStartCmd cmd = true) (hp : mcStartPoint src x = .afterDlHarqFeedback)
    (ha : src ≠ .configured → mbsActiveTime c ctx.timers = true)
    (hc : cmd ∈ mcDlCmds c src x h) :
    let r := mbsTimedHandle c ctx s (.input (.base (.mcDl h src x)))
    cmd ∉ r.2.1 ∧
      cmd ∈ (mbsTimedHandle c ctx' r.1 (.input (.firstSymbolAfterDlHarqFeedback h))).2.1 := by
  have hb : cmd ∈ (mbsHandle c ctx s.inner (.input (.mcDl h src x))).2.1 := by
    cases src
    · simpa [mbsHandle, ha] using hc
    · simpa [mbsHandle, ha] using hc
    · simpa [mbsHandle] using hc
  have := mcTimed_start_at_point c ctx ctx' s h src x cmd hs hb
  rwa [hp] at this

/-- Same after the multicast transmission itself. -/
theorem mcTimed_start_after_tx (c : MbsDrxConfig) (ctx ctx' : TCtx MbsTimer)
    (s : McTimedState) (h : DrxHarqId) (src : McSrc) (x : McTxCtx) (cmd : TimerCmd MbsTimer)
    (hs : isStartCmd cmd = true) (hp : mcStartPoint src x = .afterMulticastTx)
    (hc : cmd ∈ (mbsHandle c ctx s.inner (.input (.mcDl h src x))).2.1) :
    let r := mbsTimedHandle c ctx s (.input (.base (.mcDl h src x)))
    cmd ∉ r.2.1 ∧
      cmd ∈ (mbsTimedHandle c ctx' r.1 (.input (.firstSymbolAfterMulticastTx h))).2.1 := by
  have := mcTimed_start_at_point c ctx ctx' s h src x cmd hs hc
  rwa [hp] at this

/-! ### Multicast DRX not configured (unicast timers) -/

/-- Multicast DRX not configured, first HARQ-ACK mode and HARQ feedback enabled,
NTN with UE support: `HARQ-RTT-TimerDL-NTN` starts in the first symbol after the
end of the transmission carrying the DL HARQ feedback. -/
@[req "REQ-38321-5.7-024"]
theorem mcTimed_unicast_rtt_ntn (c : MbsDrxConfig) (ctx ctx' : TCtx MbsTimer)
    (s : McTimedState) (hm : c.mode = .multicastUnicastDrx)
    (src : McSrc) (x : McTxCtx) (h : DrxHarqId) (ha : mcUniAllowed c src = true)
    (hk : x.ackNack = true) (hf : x.feedbackEnabled = true) (hn : x.ntn = true)
    (hc : c.ntnMulticastCap = true) :
    let r := mbsTimedHandle c ctx s (.input (.base (.mcDl h src x)))
    TimerCmd.start (MbsTimer.rttUniNtn h) (c.rttUniTicks + x.rtt) ∉ r.2.1 ∧
      TimerCmd.start (MbsTimer.rttUniNtn h) (c.rttUniTicks + x.rtt)
        ∈ (mbsTimedHandle c ctx' r.1 (.input (.firstSymbolAfterDlHarqFeedback h))).2.1 :=
  by
    have hb := mcTimed_start_at_point c ctx ctx' s h src x _ rfl
      (by simpa [mbsHandle, hm] using mcDl_unicast_rtt_ntn c hm src x h ha hk hf hn hc)
    rwa [show mcStartPoint src x = .afterDlHarqFeedback by simp [mcStartPoint, hf]] at hb

/-- Same without NTN or UE support: `drx-HARQ-RTT-TimerDL`. -/
@[req "REQ-38321-5.7-025"]
theorem mcTimed_unicast_rtt_plain (c : MbsDrxConfig) (ctx ctx' : TCtx MbsTimer)
    (s : McTimedState) (hm : c.mode = .multicastUnicastDrx)
    (src : McSrc) (x : McTxCtx) (h : DrxHarqId) (ha : mcUniAllowed c src = true)
    (hk : x.ackNack = true) (hf : x.feedbackEnabled = true)
    (hn : (x.ntn && c.ntnMulticastCap) = false) :
    let r := mbsTimedHandle c ctx s (.input (.base (.mcDl h src x)))
    TimerCmd.start (MbsTimer.rttUni h) c.rttUniTicks ∉ r.2.1 ∧
      TimerCmd.start (MbsTimer.rttUni h) c.rttUniTicks
        ∈ (mbsTimedHandle c ctx' r.1 (.input (.firstSymbolAfterDlHarqFeedback h))).2.1 :=
  by
    have hb := mcTimed_start_at_point c ctx ctx' s h src x _ rfl
      (by simpa [mbsHandle, hm] using mcDl_unicast_rtt_plain c hm src x h ha hk hf hn)
    rwa [show mcStartPoint src x = .afterDlHarqFeedback by simp [mcStartPoint, hf]] at hb

/-! ### Multicast DRX, configured downlink multicast assignment -/

/-- Configured multicast assignment with HARQ feedback enabled, NTN with UE
support: `HARQ-RTT-TimerDL-PTM-NTN` starts after the HARQ feedback. -/
@[req "REQ-38321-5.7-028"]
theorem mcTimed_cfg_fb_ptm_ntn (c : MbsDrxConfig) (ctx ctx' : TCtx MbsTimer)
    (s : McTimedState) (hm : c.mode = .multicastConfigured) (v : Nat)
    (hv : c.rttPtmTicks = some v) (hc : c.ntnMulticastCap = true) (x : McTxCtx)
    (h : DrxHarqId) (hf : x.feedbackEnabled = true) (hn : x.ntn = true) :
    let r := mbsTimedHandle c ctx s (.input (.base (.mcDl h .configured x)))
    TimerCmd.start (MbsTimer.rttPtmNtn h) (v + x.rtt) ∉ r.2.1 ∧
      TimerCmd.start (MbsTimer.rttPtmNtn h) (v + x.rtt)
        ∈ (mbsTimedHandle c ctx' r.1 (.input (.firstSymbolAfterDlHarqFeedback h))).2.1 :=
  mcTimed_start_after_feedback c ctx ctx' s h .configured x _ rfl (by simp [mcStartPoint])
    (fun hh => absurd rfl hh) (mcDl_ntn_value c hm v hv hc .configured x h hf hn)

/-- Same without NTN or UE support: `drx-HARQ-RTT-TimerDL-PTM`. -/
@[req "REQ-38321-5.7-029"]
theorem mcTimed_cfg_fb_ptm_plain (c : MbsDrxConfig) (ctx ctx' : TCtx MbsTimer)
    (s : McTimedState) (hm : c.mode = .multicastConfigured) (v : Nat)
    (hv : c.rttPtmTicks = some v) (x : McTxCtx) (h : DrxHarqId)
    (hf : x.feedbackEnabled = true) (hn : (x.ntn && c.ntnMulticastCap) = false) :
    let r := mbsTimedHandle c ctx s (.input (.base (.mcDl h .configured x)))
    TimerCmd.start (MbsTimer.rttPtm h) v ∉ r.2.1 ∧
      TimerCmd.start (MbsTimer.rttPtm h) v
        ∈ (mbsTimedHandle c ctx' r.1 (.input (.firstSymbolAfterDlHarqFeedback h))).2.1 :=
  mcTimed_start_after_feedback c ctx ctx' s h .configured x _ rfl (by simp [mcStartPoint])
    (fun hh => absurd rfl hh) (mcDl_terrestrial_value c hm v hv .configured x h hf hn)

/-- Configured multicast assignment, ack-nack mode, CS-RNTI configured, NTN with
UE support: `HARQ-RTT-TimerDL-NTN` starts after the HARQ feedback. -/
@[req "REQ-38321-5.7-031"]
theorem mcTimed_cfg_uni_ntn (c : MbsDrxConfig) (ctx ctx' : TCtx MbsTimer)
    (s : McTimedState) (hm : c.mode = .multicastConfigured)
    (x : McTxCtx) (h : DrxHarqId) (hcs : c.csRntiConfigured = true)
    (hk : x.ackNack = true) (hf : x.feedbackEnabled = true) (hn : x.ntn = true)
    (hc : c.ntnMulticastCap = true) :
    let r := mbsTimedHandle c ctx s (.input (.base (.mcDl h .configured x)))
    TimerCmd.start (MbsTimer.rttUniNtn h) (c.rttUniTicks + x.rtt) ∉ r.2.1 ∧
      TimerCmd.start (MbsTimer.rttUniNtn h) (c.rttUniTicks + x.rtt)
        ∈ (mbsTimedHandle c ctx' r.1 (.input (.firstSymbolAfterDlHarqFeedback h))).2.1 :=
  mcTimed_start_after_feedback c ctx ctx' s h .configured x _ rfl (by simp [mcStartPoint])
    (fun hh => absurd rfl hh) (mcDl_cfg_uni_ntn c hm x h hcs hk hf hn hc)

/-- Same without NTN or UE support: `drx-HARQ-RTT-TimerDL`. -/
@[req "REQ-38321-5.7-032"]
theorem mcTimed_cfg_uni_plain (c : MbsDrxConfig) (ctx ctx' : TCtx MbsTimer)
    (s : McTimedState) (hm : c.mode = .multicastConfigured)
    (x : McTxCtx) (h : DrxHarqId) (hcs : c.csRntiConfigured = true)
    (hk : x.ackNack = true) (hf : x.feedbackEnabled = true)
    (hn : (x.ntn && c.ntnMulticastCap) = false) :
    let r := mbsTimedHandle c ctx s (.input (.base (.mcDl h .configured x)))
    TimerCmd.start (MbsTimer.rttUni h) c.rttUniTicks ∉ r.2.1 ∧
      TimerCmd.start (MbsTimer.rttUni h) c.rttUniTicks
        ∈ (mbsTimedHandle c ctx' r.1 (.input (.firstSymbolAfterDlHarqFeedback h))).2.1 :=
  mcTimed_start_after_feedback c ctx ctx' s h .configured x _ rfl (by simp [mcStartPoint])
    (fun hh => absurd rfl hh) (mcDl_cfg_uni_plain c hm x h hcs hk hf hn)

/-- Configured multicast assignment without HARQ feedback, NTN with UE support:
`HARQ-RTT-TimerDL-PTM-NTN` starts after the feedback transmission that would be
performed if HARQ feedback were enabled. -/
@[req "REQ-38321-5.7-034"]
theorem mcTimed_cfg_nofb_ntn (c : MbsDrxConfig) (ctx ctx' : TCtx MbsTimer)
    (s : McTimedState) (hm : c.mode = .multicastConfigured)
    (v : Nat) (hv : c.rttPtmTicks = some v) (x : McTxCtx) (h : DrxHarqId)
    (hf : x.feedbackEnabled = false) (hn : x.ntn = true) (hc : c.ntnMulticastCap = true) :
    let r := mbsTimedHandle c ctx s (.input (.base (.mcDl h .configured x)))
    TimerCmd.start (MbsTimer.rttPtmNtn h) (v + x.rtt) ∉ r.2.1 ∧
      TimerCmd.start (MbsTimer.rttPtmNtn h) (v + x.rtt)
        ∈ (mbsTimedHandle c ctx' r.1 (.input (.firstSymbolAfterDlHarqFeedback h))).2.1 :=
  mcTimed_start_after_feedback c ctx ctx' s h .configured x _ rfl (by simp [mcStartPoint])
    (fun hh => absurd rfl hh) (mcDl_cfg_nofb_ntn c hm v hv x h hf hn hc)

/-- Same without NTN or UE support: `drx-HARQ-RTT-TimerDL-PTM`. -/
@[req "REQ-38321-5.7-035"]
theorem mcTimed_cfg_nofb_plain (c : MbsDrxConfig) (ctx ctx' : TCtx MbsTimer)
    (s : McTimedState) (hm : c.mode = .multicastConfigured)
    (v : Nat) (hv : c.rttPtmTicks = some v) (x : McTxCtx) (h : DrxHarqId)
    (hf : x.feedbackEnabled = false) (hn : (x.ntn && c.ntnMulticastCap) = false) :
    let r := mbsTimedHandle c ctx s (.input (.base (.mcDl h .configured x)))
    TimerCmd.start (MbsTimer.rttPtm h) v ∉ r.2.1 ∧
      TimerCmd.start (MbsTimer.rttPtm h) v
        ∈ (mbsTimedHandle c ctx' r.1 (.input (.firstSymbolAfterDlHarqFeedback h))).2.1 :=
  mcTimed_start_after_feedback c ctx ctx' s h .configured x _ rfl (by simp [mcStartPoint])
    (fun hh => absurd rfl hh) (mcDl_cfg_nofb_plain c hm v hv x h hf hn)

/-! ### Multicast DRX, PDCCH transmission -/

/-- PDCCH multicast transmission in Active Time with HARQ feedback enabled, NTN
with UE support: `HARQ-RTT-TimerDL-PTM-NTN` starts after the HARQ feedback. -/
@[req "REQ-38321-5.7-045"]
theorem mcTimed_pdcch_fb_ptm_ntn (c : MbsDrxConfig) (ctx ctx' : TCtx MbsTimer)
    (s : McTimedState) (hm : c.mode = .multicastConfigured)
    (ha : mbsActiveTime c ctx.timers = true) (v : Nat) (hv : c.rttPtmTicks = some v)
    (src : McSrc) (hsrc : src ≠ .configured) (x : McTxCtx) (h : DrxHarqId)
    (hf : x.feedbackEnabled = true) (hn : x.ntn = true) (hc : c.ntnMulticastCap = true) :
    let r := mbsTimedHandle c ctx s (.input (.base (.mcDl h src x)))
    TimerCmd.start (MbsTimer.rttPtmNtn h) (v + x.rtt) ∉ r.2.1 ∧
      TimerCmd.start (MbsTimer.rttPtmNtn h) (v + x.rtt)
        ∈ (mbsTimedHandle c ctx' r.1 (.input (.firstSymbolAfterDlHarqFeedback h))).2.1 :=
  have _ := hsrc
  mcTimed_start_after_feedback c ctx ctx' s h src x _ rfl (by simp [mcStartPoint, hf])
    (fun _ => ha) (mcDl_ntn_value c hm v hv hc src x h hf hn)

/-- Same without NTN or UE support: `drx-HARQ-RTT-TimerDL-PTM`. -/
@[req "REQ-38321-5.7-046"]
theorem mcTimed_pdcch_fb_ptm_plain (c : MbsDrxConfig) (ctx ctx' : TCtx MbsTimer)
    (s : McTimedState) (hm : c.mode = .multicastConfigured)
    (ha : mbsActiveTime c ctx.timers = true) (v : Nat) (hv : c.rttPtmTicks = some v)
    (src : McSrc) (hsrc : src ≠ .configured) (x : McTxCtx) (h : DrxHarqId)
    (hf : x.feedbackEnabled = true) (hn : (x.ntn && c.ntnMulticastCap) = false) :
    let r := mbsTimedHandle c ctx s (.input (.base (.mcDl h src x)))
    TimerCmd.start (MbsTimer.rttPtm h) v ∉ r.2.1 ∧
      TimerCmd.start (MbsTimer.rttPtm h) v
        ∈ (mbsTimedHandle c ctx' r.1 (.input (.firstSymbolAfterDlHarqFeedback h))).2.1 :=
  have _ := hsrc
  mcTimed_start_after_feedback c ctx ctx' s h src x _ rfl (by simp [mcStartPoint, hf])
    (fun _ => ha) (mcDl_terrestrial_value c hm v hv src x h hf hn)

/-- PDCCH multicast transmission in Active Time, ack-nack mode, G-RNTI or
G-CS-RNTI with CS-RNTI, NTN with UE support: `HARQ-RTT-TimerDL-NTN` starts after
the HARQ feedback. -/
@[req "REQ-38321-5.7-048"]
theorem mcTimed_pdcch_fb_uni_ntn (c : MbsDrxConfig) (ctx ctx' : TCtx MbsTimer)
    (s : McTimedState) (hm : c.mode = .multicastConfigured)
    (ha : mbsActiveTime c ctx.timers = true)
    (src : McSrc) (hsrc : src ≠ .configured) (hu : mcUniAllowed c src = true)
    (x : McTxCtx) (h : DrxHarqId) (hk : x.ackNack = true) (hf : x.feedbackEnabled = true)
    (hn : x.ntn = true) (hc : c.ntnMulticastCap = true) :
    let r := mbsTimedHandle c ctx s (.input (.base (.mcDl h src x)))
    TimerCmd.start (MbsTimer.rttUniNtn h) (c.rttUniTicks + x.rtt) ∉ r.2.1 ∧
      TimerCmd.start (MbsTimer.rttUniNtn h) (c.rttUniTicks + x.rtt)
        ∈ (mbsTimedHandle c ctx' r.1 (.input (.firstSymbolAfterDlHarqFeedback h))).2.1 :=
  mcTimed_start_after_feedback c ctx ctx' s h src x _ rfl (by simp [mcStartPoint, hf])
    (fun _ => ha) (by
      have hb := mcDl_pdcch_fb_uni_ntn c ctx s.inner hm ha src hsrc hu x h hk hf hn hc
      rwa [mbsHandle_pdcch_active c ctx s.inner ha] at hb)

/-- Same without NTN or UE support: `drx-HARQ-RTT-TimerDL`. -/
@[req "REQ-38321-5.7-049"]
theorem mcTimed_pdcch_fb_uni_plain (c : MbsDrxConfig) (ctx ctx' : TCtx MbsTimer)
    (s : McTimedState) (hm : c.mode = .multicastConfigured)
    (ha : mbsActiveTime c ctx.timers = true)
    (src : McSrc) (hsrc : src ≠ .configured) (hu : mcUniAllowed c src = true)
    (x : McTxCtx) (h : DrxHarqId) (hk : x.ackNack = true) (hf : x.feedbackEnabled = true)
    (hn : (x.ntn && c.ntnMulticastCap) = false) :
    let r := mbsTimedHandle c ctx s (.input (.base (.mcDl h src x)))
    TimerCmd.start (MbsTimer.rttUni h) c.rttUniTicks ∉ r.2.1 ∧
      TimerCmd.start (MbsTimer.rttUni h) c.rttUniTicks
        ∈ (mbsTimedHandle c ctx' r.1 (.input (.firstSymbolAfterDlHarqFeedback h))).2.1 :=
  mcTimed_start_after_feedback c ctx ctx' s h src x _ rfl (by simp [mcStartPoint, hf])
    (fun _ => ha) (by
      have hb := mcDl_pdcch_fb_uni_plain c ctx s.inner hm ha src hsrc hu x h hk hf hn
      rwa [mbsHandle_pdcch_active c ctx s.inner ha] at hb)

/-- PDCCH multicast transmission in RRC_INACTIVE without HARQ feedback, NTN,
`ptm-RetransmissionInactive` supported: `HARQ-RTT-TimerDL-PTM-NTN` starts in the
first symbol after the end of the multicast transmission. -/
@[req "REQ-38321-5.7-051"]
theorem mcTimed_pdcch_inactive_ntn (c : MbsDrxConfig) (ctx ctx' : TCtx MbsTimer)
    (s : McTimedState) (hm : c.mode = .multicastConfigured)
    (ha : mbsActiveTime c ctx.timers = true) (v : Nat) (hv : c.rttPtmTicks = some v)
    (src : McSrc) (hsrc : src ≠ .configured) (x : McTxCtx) (h : DrxHarqId)
    (hf : x.feedbackEnabled = false) (hr : x.rrcInactive = true)
    (hn : x.ntn = true) (hc : c.ptmRetxInactiveCap = true) :
    let r := mbsTimedHandle c ctx s (.input (.base (.mcDl h src x)))
    TimerCmd.start (MbsTimer.rttPtmNtn h) (v + x.rtt) ∉ r.2.1 ∧
      TimerCmd.start (MbsTimer.rttPtmNtn h) (v + x.rtt)
        ∈ (mbsTimedHandle c ctx' r.1 (.input (.firstSymbolAfterMulticastTx h))).2.1 :=
  mcTimed_start_after_tx c ctx ctx' s h src x _ rfl (by simp [mcStartPoint, hsrc, hf, hr])
    (mcDl_pdcch_inactive_ntn c ctx s.inner hm ha v hv src hsrc x h hf hr hn hc)

/-- Same without NTN: `drx-HARQ-RTT-TimerDL-PTM`. -/
@[req "REQ-38321-5.7-052"]
theorem mcTimed_pdcch_inactive_plain (c : MbsDrxConfig) (ctx ctx' : TCtx MbsTimer)
    (s : McTimedState) (hm : c.mode = .multicastConfigured)
    (ha : mbsActiveTime c ctx.timers = true) (v : Nat) (hv : c.rttPtmTicks = some v)
    (src : McSrc) (hsrc : src ≠ .configured) (x : McTxCtx) (h : DrxHarqId)
    (hf : x.feedbackEnabled = false) (hr : x.rrcInactive = true)
    (hn : x.ntn = false) (hc : c.ptmRetxInactiveCap = true) :
    let r := mbsTimedHandle c ctx s (.input (.base (.mcDl h src x)))
    TimerCmd.start (MbsTimer.rttPtm h) v ∉ r.2.1 ∧
      TimerCmd.start (MbsTimer.rttPtm h) v
        ∈ (mbsTimedHandle c ctx' r.1 (.input (.firstSymbolAfterMulticastTx h))).2.1 :=
  mcTimed_start_after_tx c ctx ctx' s h src x _ rfl (by simp [mcStartPoint, hsrc, hf, hr])
    (mcDl_pdcch_inactive_plain c ctx s.inner hm ha v hv src hsrc x h hf hr hn hc)

/-- PDCCH multicast transmission without HARQ feedback outside RRC_INACTIVE, NTN
with UE support: `HARQ-RTT-TimerDL-PTM-NTN` starts after the feedback
transmission that would be performed if HARQ feedback were enabled. -/
@[req "REQ-38321-5.7-054"]
theorem mcTimed_pdcch_nofb_ntn (c : MbsDrxConfig) (ctx ctx' : TCtx MbsTimer)
    (s : McTimedState) (hm : c.mode = .multicastConfigured)
    (ha : mbsActiveTime c ctx.timers = true) (v : Nat) (hv : c.rttPtmTicks = some v)
    (src : McSrc) (hsrc : src ≠ .configured) (x : McTxCtx) (h : DrxHarqId)
    (hf : x.feedbackEnabled = false) (hr : x.rrcInactive = false)
    (hn : x.ntn = true) (hc : c.ntnMulticastCap = true) :
    let r := mbsTimedHandle c ctx s (.input (.base (.mcDl h src x)))
    TimerCmd.start (MbsTimer.rttPtmNtn h) (v + x.rtt) ∉ r.2.1 ∧
      TimerCmd.start (MbsTimer.rttPtmNtn h) (v + x.rtt)
        ∈ (mbsTimedHandle c ctx' r.1 (.input (.firstSymbolAfterDlHarqFeedback h))).2.1 :=
  mcTimed_start_after_feedback c ctx ctx' s h src x _ rfl (by simp [mcStartPoint, hr])
    (fun _ => ha) (by
      have hb := mcDl_pdcch_nofb_ntn c ctx s.inner hm ha v hv src hsrc x h hf hr hn hc
      rwa [mbsHandle_pdcch_active c ctx s.inner ha] at hb)

/-- Same without NTN or UE support: `drx-HARQ-RTT-TimerDL-PTM`. -/
@[req "REQ-38321-5.7-055"]
theorem mcTimed_pdcch_nofb_plain (c : MbsDrxConfig) (ctx ctx' : TCtx MbsTimer)
    (s : McTimedState) (hm : c.mode = .multicastConfigured)
    (ha : mbsActiveTime c ctx.timers = true) (v : Nat) (hv : c.rttPtmTicks = some v)
    (src : McSrc) (hsrc : src ≠ .configured) (x : McTxCtx) (h : DrxHarqId)
    (hf : x.feedbackEnabled = false) (hr : x.rrcInactive = false)
    (hn : (x.ntn && c.ntnMulticastCap) = false) :
    let r := mbsTimedHandle c ctx s (.input (.base (.mcDl h src x)))
    TimerCmd.start (MbsTimer.rttPtm h) v ∉ r.2.1 ∧
      TimerCmd.start (MbsTimer.rttPtm h) v
        ∈ (mbsTimedHandle c ctx' r.1 (.input (.firstSymbolAfterDlHarqFeedback h))).2.1 :=
  mcTimed_start_after_feedback c ctx ctx' s h src x _ rfl (by simp [mcStartPoint, hr])
    (fun _ => ha) (by
      have hb := mcDl_pdcch_nofb_plain c ctx s.inner hm ha v hv src hsrc x h hf hr hn
      rwa [mbsHandle_pdcch_active c ctx s.inner ha] at hb)

end FiveGLean.TS38321
