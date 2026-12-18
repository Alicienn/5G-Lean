/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38322.Am
import Mathlib.Tactic.Set

/-!
# TS 38.322: safety properties of the AM receiving side (N3)

Proved for every configuration, every combination of running timers and every sequence of
received AMD PDUs and timer expiries:

* `handleAmd_discard`: an AMD PDU whose SN is outside the receiving window, or all of whose bytes
  were received before, delivers nothing and leaves the reception buffer unchanged
  (clause 5.2.3.2.2, duplicate detection).
* `handleAmd_deliver_fresh`: an SDU is delivered only for an SN inside the receiving window whose
  SDU was not already delivered, and at most one SDU per PDU; afterwards the SDU is marked as
  delivered in the buffer.
* `no_duplicate_delivery`: over any run, the SDUs delivered by the receiving side are pairwise
  different, where an SDU is identified by its SN unwrapped by the advance of `RX_Next`
  (`absolute position = number of RX_Next advances + distance from RX_Next`). This is the
  statement "no SDU is delivered twice" for the modular SN space, under the usual assumption of
  the window protocol that PDUs older than the window are not reordered into it.
* `receive_deliver_eq`: the SDU delivered for an SN is the original SDU whenever the segments
  received for that SN are slices of it (reassembly is faithful).

Not proved (and not true of NR RLC): in-sequence delivery. The AM receiver of NR delivers an
RLC SDU as soon as all its bytes are received, even when earlier SNs are still missing
(clause 5.2.3.2.3); reordering is done by PDCP. See `AMB-9303` and `docs/TS38322.md`. End-to-end
faithfulness over an unreliable channel is in `AmLink.lean`, liveness under fairness in
`AmLive.lean`.
-/

namespace FiveGLean.TS38322

open FiveGLean.Core

/-! ## Reception buffer lemmas -/

namespace RxBuf

theorem lookup_filter {α : Type} (rb : List (Nat × α)) (f : Nat → Bool) (s : Nat) :
    (rb.filter (fun p => f p.1)).lookup s = if f s then rb.lookup s else none := by
  induction rb with
  | nil => simp [List.lookup]
  | cons p rb ih =>
    obtain ⟨k, v⟩ := p
    by_cases hk : k = s
    · subst hk
      by_cases hf : f k = true
      · simp [List.filter, hf, List.lookup]
      · simp only [Bool.not_eq_true] at hf
        simp [List.filter, hf, ih]
    · have hk' : (s == k) = false := by simp [Ne.symm hk]
      by_cases hf : f k = true
      · simp [List.filter, hf, List.lookup, hk', ih]
      · simp only [Bool.not_eq_true] at hf
        simp [List.filter, hf, ih, List.lookup, hk']

theorem isDone_keep (rb : RxBuf) (f : Nat → Bool) (s : Nat) :
    (rb.keep f).isDone s = (rb.isDone s && f s) := by
  unfold keep isDone get
  rw [lookup_filter]
  by_cases hf : f s = true <;> simp [hf]

theorem commit_isDone_ne (rb : RxBuf) {sn sn' : Nat} (h : sn' ≠ sn) (b : SduBuf) :
    (rb.commit sn b).1.isDone sn' = rb.isDone sn' := by
  unfold commit
  split <;> exact isDone_set_ne rb h _

theorem commit_isDone_of_some (rb : RxBuf) (sn : Nat) (b : SduBuf) (d : Bytes)
    (h : (rb.commit sn b).2 = some d) : (rb.commit sn b).1.isDone sn = true := by
  unfold commit at h ⊢
  split at h
  · rename_i hc; simp only [hc, if_true]; rw [isDone_set_self]; rfl
  · simp at h

theorem receive_isDone_ne (rb : RxBuf) {sn sn' : Nat} (h : sn' ≠ sn) (so : Nat) (data : Bytes)
    (last : Bool) : (rb.receive sn so data last).1.isDone sn' = rb.isDone sn' := by
  unfold receive
  split
  · rfl
  · exact commit_isDone_ne rb h _
  · exact commit_isDone_ne rb h _

theorem receive_isDone_of_some (rb : RxBuf) (sn so : Nat) (data : Bytes) (last : Bool) (d : Bytes)
    (h : (rb.receive sn so data last).2 = some d) :
    (rb.receive sn so data last).1.isDone sn = true := by
  unfold receive at h ⊢
  split at h
  · simp at h
  · rename_i hp
    exact commit_isDone_of_some rb sn _ d h
  · rename_i hn
    exact commit_isDone_of_some rb sn _ d h

theorem receive_none_of_done (rb : RxBuf) {sn : Nat} (h : rb.get sn = some .done) (so : Nat)
    (data : Bytes) (last : Bool) : rb.receive sn so data last = (rb, none) := by
  unfold receive; rw [h]

end RxBuf

/-! ## The AMD PDU handler -/

namespace AmRxState

theorem reassTimer_frame (cfg : AmConfig) (r : Bool) (st : AmRxState) :
    (reassTimer cfg r st).1.vars.rxNext = st.vars.rxNext ∧ (reassTimer cfg r st).1.buf = st.buf := by
  unfold reassTimer
  dsimp only
  split <;> simp

theorem discardTimer_frame (cfg : AmConfig) (r : Bool) (st : AmRxState) :
    (discardTimer cfg r st).1.vars.rxNext = st.vars.rxNext ∧
      (discardTimer cfg r st).1.buf = st.buf := by
  unfold discardTimer
  split
  · simp
  · dsimp only
    split <;> simp

theorem releasePoll_frame (l : AmSn) (st : AmRxState) :
    (releasePoll l st).vars = st.vars ∧ (releasePoll l st).buf = st.buf := by
  unfold releasePoll
  split
  · split <;> simp
  · simp

/-- A discarded PDU changes neither the reception buffer nor `RX_Next`, and delivers nothing
(clause 5.2.3.2.2: out of the window, or received before). -/
@[req "REQ-38322-5.2.3.2.2-001" "REQ-38322-5.2.3.2.2-002" "REQ-38322-4.2.1.3.3-002"]
theorem handleAmd_discard (cfg : AmConfig) (rRun dRun : Bool) (st : AmRxState) (x : Amd)
    (h : (!(st.vars.inRxWindow cfg.snLen x.sn) || st.isDup x) = true) :
    (handleAmd cfg rRun dRun st x).2.2 = [] ∧ (handleAmd cfg rRun dRun st x).1.buf = st.buf ∧
      (handleAmd cfg rRun dRun st x).1.vars = st.vars := by
  unfold handleAmd
  simp only [h, if_true]
  simp

theorem newVars_rxNext (l : AmSn) (v : AmRxVars) (sn : Nat) (rb : RxBuf) (done : Bool) :
    (newVars l v sn rb done).rxNext =
      if done = true ∧ sn = v.rxNext then rb.skipDone l.modulus l.modulus ((sn + 1) % l.modulus)
      else v.rxNext := by
  unfold newVars
  dsimp only
  by_cases hd : done = true
  · simp only [hd, if_true, true_and]
    by_cases hs : sn = v.rxNext
    · subst hs
      split <;> split <;> simp_all
    · have : (sn == v.rxNext) = false := by simpa using hs
      split <;> split <;> simp_all
  · simp [hd]
    split <;> rfl

theorem accept_frame (cfg : AmConfig) (rRun dRun : Bool) (st : AmRxState) (x : Amd) (rb : RxBuf)
    (out : Option Bytes) :
    (accept cfg rRun dRun st x rb out).1.vars.rxNext =
      (newVars cfg.snLen st.vars x.sn rb out.isSome).rxNext ∧
    (accept cfg rRun dRun st x rb out).1.buf =
      rb.keep (fun s => Modular.inWindow cfg.snLen.modulus
        (newVars cfg.snLen st.vars x.sn rb out.isSome).rxNext cfg.snLen.windowSize s) := by
  unfold accept
  dsimp only
  obtain ⟨h1, h2⟩ := reassTimer_frame cfg rRun
    { st with vars := newVars cfg.snLen st.vars x.sn rb out.isSome,
              buf := rb.keep (fun s => Modular.inWindow cfg.snLen.modulus
                (newVars cfg.snLen st.vars x.sn rb out.isSome).rxNext cfg.snLen.windowSize s) }
  obtain ⟨h3, h4⟩ := discardTimer_frame cfg dRun
    (reassTimer cfg rRun
      { st with vars := newVars cfg.snLen st.vars x.sn rb out.isSome,
                buf := rb.keep (fun s => Modular.inWindow cfg.snLen.modulus
                  (newVars cfg.snLen st.vars x.sn rb out.isSome).rxNext cfg.snLen.windowSize s) }).1
  obtain ⟨h5, h6⟩ := releasePoll_frame cfg.snLen
    (if x.p = true then { (discardTimer cfg dRun
      (reassTimer cfg rRun
      { st with vars := newVars cfg.snLen st.vars x.sn rb out.isSome,
                buf := rb.keep (fun s => Modular.inWindow cfg.snLen.modulus
                  (newVars cfg.snLen st.vars x.sn rb out.isSome).rxNext cfg.snLen.windowSize s) }).1).1
      with pollWait := some x.sn } else
      (discardTimer cfg dRun
      (reassTimer cfg rRun
      { st with vars := newVars cfg.snLen st.vars x.sn rb out.isSome,
                buf := rb.keep (fun s => Modular.inWindow cfg.snLen.modulus
                  (newVars cfg.snLen st.vars x.sn rb out.isSome).rxNext cfg.snLen.windowSize s) }).1).1)
  rw [h5, h6]
  split <;> simp_all

/-- Characterization of the handler for an accepted PDU. -/
theorem handleAmd_accept (cfg : AmConfig) (rRun dRun : Bool) (st : AmRxState) (x : Amd)
    (h : (!(st.vars.inRxWindow cfg.snLen x.sn) || st.isDup x) = false) :
    ∃ rb out, st.buf.receive x.sn x.so x.data x.si.isLastSeg = (rb, out) ∧
      (handleAmd cfg rRun dRun st x).2.2 = out.toList.map (AmOut.deliver x.sn) ∧
      (handleAmd cfg rRun dRun st x).1.vars.rxNext =
        (if out.isSome = true ∧ x.sn = st.vars.rxNext then
          rb.skipDone cfg.snLen.modulus cfg.snLen.modulus ((x.sn + 1) % cfg.snLen.modulus)
         else st.vars.rxNext) ∧
      (handleAmd cfg rRun dRun st x).1.buf =
        rb.keep (fun s => Modular.inWindow cfg.snLen.modulus
          (handleAmd cfg rRun dRun st x).1.vars.rxNext cfg.snLen.windowSize s) := by
  obtain ⟨rb, out, hr⟩ : ∃ rb out, st.buf.receive x.sn x.so x.data x.si.isLastSeg = (rb, out) :=
    ⟨_, _, rfl⟩
  have hh : handleAmd cfg rRun dRun st x =
      ((accept cfg rRun dRun st x rb out).1, (accept cfg rRun dRun st x rb out).2,
        out.toList.map (AmOut.deliver x.sn)) := by
    unfold handleAmd; simp only [h, Bool.false_eq_true, if_false, hr]
  obtain ⟨f1, f2⟩ := accept_frame cfg rRun dRun st x rb out
  rw [hh]
  refine ⟨rb, out, hr, rfl, ?_, ?_⟩
  · simp only [f1, newVars_rxNext]
  · simp only [f2, f1]

/-! ### Fresh delivery -/

theorem isDone_eq_false_of_not_dup {st : AmRxState} {x : Amd} (h : st.isDup x = false) :
    st.buf.isDone x.sn = false := by
  unfold isDup at h
  unfold RxBuf.isDone
  split at h <;> simp_all

/-- An SDU is delivered only for an SN inside the receiving window whose SDU was not delivered
before, at most one SDU per PDU, and afterwards the SDU is marked as delivered (or `RX_Next`
has moved beyond it). -/
@[req "REQ-38322-5.2.3.2.2-001" "REQ-38322-5.2.3.2.2-002" "REQ-38322-5.2.3.2.3-003"
  "REQ-38322-4.2.1.3.3-002" "REQ-38322-4.2.1.3.3-004"]
theorem handleAmd_deliver_fresh (cfg : AmConfig) (rRun dRun : Bool) (st : AmRxState) (x : Amd)
    (outs : List AmOut) (hout : (handleAmd cfg rRun dRun st x).2.2 = outs) (hne : outs ≠ []) :
    (∃ d, outs = [AmOut.deliver x.sn d]) ∧ st.vars.inRxWindow cfg.snLen x.sn = true ∧
      st.buf.isDone x.sn = false ∧
      ((handleAmd cfg rRun dRun st x).1.buf.isDone x.sn = true ∨
        Modular.inWindow cfg.snLen.modulus (handleAmd cfg rRun dRun st x).1.vars.rxNext
          cfg.snLen.windowSize x.sn = false) := by
  by_cases hd : (!(st.vars.inRxWindow cfg.snLen x.sn) || st.isDup x) = true
  · exact absurd (hout.symm.trans (handleAmd_discard cfg rRun dRun st x hd).1) hne
  · have hd' : (!(st.vars.inRxWindow cfg.snLen x.sn) || st.isDup x) = false := by simpa using hd
    obtain ⟨rb, out, hr, ho, hn, hb⟩ := handleAmd_accept cfg rRun dRun st x hd'
    have hwin : st.vars.inRxWindow cfg.snLen x.sn = true := by
      simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hd'; exact hd'.1
    have hdup : st.isDup x = false := by
      simp only [Bool.or_eq_false_iff] at hd'; exact hd'.2
    rw [ho] at hout
    cases out with
    | none => simp at hout; exact absurd hout hne
    | some d =>
      refine ⟨⟨d, by simpa using hout.symm⟩, hwin, isDone_eq_false_of_not_dup hdup, ?_⟩
      have := RxBuf.receive_isDone_of_some st.buf x.sn x.so x.data x.si.isLastSeg d (by rw [hr])
      rw [hr] at this
      rw [hb, RxBuf.isDone_keep]
      simp only [this, Bool.true_and]
      cases hw : Modular.inWindow cfg.snLen.modulus (handleAmd cfg rRun dRun st x).1.vars.rxNext
        cfg.snLen.windowSize x.sn <;> simp

end AmRxState

/-! ## No duplicate delivery -/

/-- Ghost variables for the unwrapped numbering of the delivered SDUs: `abs` is the number of
SNs by which `RX_Next` has advanced, `log` the absolute positions of the delivered SDUs
(`abs` + distance from `RX_Next` at the time of delivery). -/
structure Ghost where
  abs : Nat
  log : List Nat

/-- The invariant: every delivered SDU still in the receiving window is marked as delivered. -/
def GInv (l : AmSn) (st : AmRxState) (g : Ghost) : Prop :=
  st.vars.rxNext < l.modulus ∧
  ∀ a ∈ g.log, g.abs ≤ a → a < g.abs + l.windowSize ∧
    st.buf.isDone ((st.vars.rxNext + (a - g.abs)) % l.modulus) = true

theorem ginv_init (l : AmSn) : GInv l ({} : AmRxState) ⟨0, []⟩ :=
  ⟨l.modulus_pos, by simp⟩

theorem mod_add_eq_self {m r e : Nat} (hr : r < m) (he : e < m) (h : (r + e) % m = r) : e = 0 := by
  by_cases hc : r + e < m
  · rw [Nat.mod_eq_of_lt hc] at h; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega

/-- An old delivered SDU is still marked in the buffer after `RX_Next` advanced by `adv`. -/
theorem old_elem {m W : Nat} (hm : 0 < m) (hWm : W ≤ m) {r r' abs adv a : Nat}
    (hr' : r' = (r + adv) % m) (hge : abs + adv ≤ a) (hlt : a < abs + W) {rb buf' : RxBuf}
    (hdone : rb.isDone ((r + (a - abs)) % m) = true)
    (hbuf : buf' = rb.keep (fun s => Modular.inWindow m r' W s)) :
    buf'.isDone ((r' + (a - (abs + adv))) % m) = true := by
  have hp : (r' + (a - (abs + adv))) % m = (r + (a - abs)) % m := by
    rw [hr', Nat.mod_add_mod]; congr 1; omega
  rw [hp, hbuf, RxBuf.isDone_keep, hdone]
  have : Modular.inWindow m r' W ((r' + (a - (abs + adv))) % m) = true :=
    Modular.inWindow_of_lt hm (by omega) hWm
  rw [hp] at this
  simp [this]

theorem ginv_amd (cfg : AmConfig) (rRun dRun : Bool) (st : AmRxState) (x : Amd) (g : Ghost)
    (hx : x.sn < cfg.snLen.modulus) (hi : GInv cfg.snLen st g) (hnd : g.log.Nodup) :
    ∃ g', GInv cfg.snLen (AmRxState.handleAmd cfg rRun dRun st x).1 g' ∧ g'.log.Nodup ∧
      g'.log.length = g.log.length + (AmRxState.handleAmd cfg rRun dRun st x).2.2.length := by
  by_cases hd : (!(st.vars.inRxWindow cfg.snLen x.sn) || st.isDup x) = true
  · obtain ⟨h1, h2, h3⟩ := AmRxState.handleAmd_discard cfg rRun dRun st x hd
    refine ⟨g, ?_, hnd, by simp [h1]⟩
    unfold GInv; rw [h2, h3]; exact hi
  · have hd' : (!(st.vars.inRxWindow cfg.snLen x.sn) || st.isDup x) = false := by simpa using hd
    obtain ⟨rb, out, hr, ho, hn, hb⟩ := AmRxState.handleAmd_accept cfg rRun dRun st x hd'
    have hwin : st.vars.inRxWindow cfg.snLen x.sn = true := by
      simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hd'; exact hd'.1
    have hdup : st.isDup x = false := by
      simp only [Bool.or_eq_false_iff] at hd'; exact hd'.2
    have hnot := AmRxState.isDone_eq_false_of_not_dup hdup
    obtain ⟨hr0, hlog⟩ := hi
    set l := cfg.snLen with hl
    set m := l.modulus with hm
    have hm0 : 0 < m := l.modulus_pos
    have hW := l.windowSize_mul_two
    have hWpos := l.windowSize_pos
    have hWm : l.windowSize ≤ m := by omega
    set r := st.vars.rxNext with hrdef
    set sn := x.sn with hsn
    have hwin' : Modular.sub m sn r < l.windowSize := by
      have := hwin; unfold AmRxVars.inRxWindow Modular.inWindow at this
      simpa using this
    have hpos : (r + Modular.sub m sn r) % m = sn := by
      have := Modular.add_sub hm0 sn r
      unfold Modular.add at this; rw [this, Nat.mod_eq_of_lt hx]
    have hrbn : ∀ p, p ≠ sn → rb.isDone p = st.buf.isDone p := by
      intro p hp
      have := RxBuf.receive_isDone_ne st.buf hp x.so x.data x.si.isLastSeg
      rw [hr] at this; exact this
    by_cases hadv : out.isSome = true ∧ sn = r
    · -- RX_Next advances
      rw [if_pos hadv] at hn
      obtain ⟨hsome, hsr⟩ := hadv
      set k := rb.skipCount m m ((sn + 1) % m) with hk
      have hr' : (AmRxState.handleAmd cfg rRun dRun st x).1.vars.rxNext = (r + (1 + k)) % m := by
        have hk' : k = rb.skipCount m m ((sn + 1) % m) := rfl
        rw [hn]; unfold RxBuf.skipDone
        rw [Nat.mod_add_mod]; congr 1; omega
      have hnew := hr'
      refine ⟨⟨g.abs + (1 + k), g.log ++ [g.abs]⟩, ⟨?_, ?_⟩, ?_, ?_⟩
      · rw [hnew]; exact Nat.mod_lt _ hm0
      · intro a ha hge
        dsimp only at hge ⊢
        rcases List.mem_append.mp ha with ha | ha
        · have hge' : g.abs ≤ a := by omega
          obtain ⟨hlt, hdn⟩ := hlog a ha hge'
          have hne : (r + (a - g.abs)) % m ≠ sn := by
            intro heq
            rw [hsr] at heq
            have := mod_add_eq_self hr0 (by omega) heq
            omega
          refine ⟨by omega, ?_⟩
          have hdn' : rb.isDone ((r + (a - g.abs)) % m) = true := by rw [hrbn _ hne]; exact hdn
          exact old_elem (buf' := (AmRxState.handleAmd cfg rRun dRun st x).1.buf) hm0 hWm hnew
            hge hlt hdn' (by rw [hb, hnew])
        · have ha2 : a = g.abs := List.mem_singleton.mp ha
          subst ha2
          omega
      · rw [List.nodup_append]
        refine ⟨hnd, by simp, ?_⟩
        intro a ha b hb' hab
        have hb2 : b = g.abs := List.mem_singleton.mp hb'
        have ha2 : a = g.abs := hab.trans hb2
        rw [ha2] at ha
        have := (hlog g.abs ha (Nat.le_refl _)).2
        rw [Nat.sub_self, Nat.add_zero, Nat.mod_eq_of_lt hr0, ← hsr, hnot] at this
        simp at this
      · rw [ho]
        cases out with
        | none => simp at hsome
        | some d => simp
    · rw [if_neg hadv] at hn
      have hr' : (AmRxState.handleAmd cfg rRun dRun st x).1.vars.rxNext = (r + 0) % m := by
        rw [hn, Nat.add_zero, Nat.mod_eq_of_lt hr0]
      have hold : ∀ a ∈ g.log, g.abs ≤ a →
          a < g.abs + l.windowSize ∧
            (AmRxState.handleAmd cfg rRun dRun st x).1.buf.isDone
              (((AmRxState.handleAmd cfg rRun dRun st x).1.vars.rxNext + (a - g.abs)) % m) = true := by
        intro a ha hge
        obtain ⟨hlt, hdn⟩ := hlog a ha hge
        have hne : (r + (a - g.abs)) % m ≠ sn := by
          intro heq; rw [heq, hnot] at hdn; simp at hdn
        refine ⟨hlt, ?_⟩
        have hdn' : rb.isDone ((r + (a - g.abs)) % m) = true := by rw [hrbn _ hne]; exact hdn
        have := old_elem (buf' := (AmRxState.handleAmd cfg rRun dRun st x).1.buf) hm0 hWm hr'
          (by omega : g.abs + 0 ≤ a) hlt hdn' (by rw [hb, hr'])
        simpa using this
      cases out with
      | none =>
        refine ⟨g, ⟨by rw [hr', Nat.add_zero, Nat.mod_eq_of_lt hr0]; exact hr0, hold⟩, hnd, ?_⟩
        rw [ho]; simp
      | some d =>
        refine ⟨⟨g.abs, g.log ++ [g.abs + Modular.sub m sn r]⟩,
          ⟨by rw [hr', Nat.add_zero, Nat.mod_eq_of_lt hr0]; exact hr0, ?_⟩, ?_, ?_⟩
        · intro a ha hge
          dsimp only at hge ⊢
          rcases List.mem_append.mp ha with ha | ha
          · exact hold a ha hge
          · simp at ha; subst ha
            refine ⟨by omega, ?_⟩
            have hr1 : (AmRxState.handleAmd cfg rRun dRun st x).1.vars.rxNext = r := by
              rw [hr', Nat.add_zero, Nat.mod_eq_of_lt hr0]
            have h1 : (r + (g.abs + Modular.sub m sn r - g.abs)) % l.modulus = sn := by
              rw [show g.abs + Modular.sub m sn r - g.abs = Modular.sub m sn r by omega]; exact hpos
            rw [hb, RxBuf.isDone_keep, hr1, h1]
            have h2 := RxBuf.receive_isDone_of_some st.buf x.sn x.so x.data x.si.isLastSeg d
              (by rw [hr])
            rw [hr] at h2
            have h3 : Modular.inWindow m r l.windowSize sn = true := by
              unfold AmRxVars.inRxWindow at hwin; exact hwin
            simp only [h3, Bool.and_true]; exact h2
        · rw [List.nodup_append]
          refine ⟨hnd, by simp, ?_⟩
          intro a ha b hb' hab
          simp at hb'; subst hb'
          by_cases hge : g.abs ≤ g.abs + Modular.sub m sn r
          · have := (hlog (g.abs + Modular.sub m sn r) (by rw [← hab]; exact ha) hge).2
            rw [show g.abs + Modular.sub m sn r - g.abs = Modular.sub m sn r by omega, hpos,
              hnot] at this
            simp at this
          · omega
        · rw [ho]; simp

theorem expireReass_frame (cfg : AmConfig) (st : AmRxState) :
    (AmRxState.expireReass cfg st).1.vars.rxNext = st.vars.rxNext ∧
      (AmRxState.expireReass cfg st).1.buf = st.buf := by
  unfold AmRxState.expireReass
  dsimp only
  split <;> simp

theorem ginv_reass (cfg : AmConfig) (st : AmRxState) (g : Ghost) (hi : GInv cfg.snLen st g) :
    GInv cfg.snLen (AmRxState.expireReass cfg st).1 g := by
  obtain ⟨h1, h2⟩ := expireReass_frame cfg st
  unfold GInv; rw [h1, h2]; exact hi

theorem expireDiscard_frame (cfg : AmConfig) (d : Nat) (st : AmRxState) :
    (AmRxState.expireDiscard cfg d st).1.vars.rxNext =
      (st.buf.keep (fun s => !(Modular.lt cfg.snLen.modulus st.vars.rxNext s
        st.vars.rxNextDiscardTrigger))).skipDone cfg.snLen.modulus cfg.snLen.modulus
          st.vars.rxNextDiscardTrigger ∧
    (AmRxState.expireDiscard cfg d st).1.buf =
      (st.buf.keep (fun s => !(Modular.lt cfg.snLen.modulus st.vars.rxNext s
        st.vars.rxNextDiscardTrigger))).keep (fun s => Modular.inWindow cfg.snLen.modulus
          (AmRxState.expireDiscard cfg d st).1.vars.rxNext cfg.snLen.windowSize s) := by
  have hv : (AmRxState.expireDiscard cfg d st).1.vars.rxNext =
      (st.buf.keep (fun s => !(Modular.lt cfg.snLen.modulus st.vars.rxNext s
        st.vars.rxNextDiscardTrigger))).skipDone cfg.snLen.modulus cfg.snLen.modulus
          st.vars.rxNextDiscardTrigger := by
    unfold AmRxState.expireDiscard
    dsimp only
    split <;> split <;> simp
  refine ⟨hv, ?_⟩
  rw [hv]
  unfold AmRxState.expireDiscard
  dsimp only
  split <;> split <;> simp

theorem ginv_discard (cfg : AmConfig) (d : Nat) (st : AmRxState) (g : Ghost)
    (hi : GInv cfg.snLen st g) :
    ∃ g', GInv cfg.snLen (AmRxState.expireDiscard cfg d st).1 g' ∧ g'.log = g.log := by
  obtain ⟨hr0, hlog⟩ := hi
  obtain ⟨hn, hb⟩ := expireDiscard_frame cfg d st
  set l := cfg.snLen with hl
  set m := l.modulus with hm
  have hm0 : 0 < m := l.modulus_pos
  have hW := l.windowSize_mul_two
  have hWpos := l.windowSize_pos
  have hWm : l.windowSize ≤ m := by omega
  set r := st.vars.rxNext with hrdef
  set dt := st.vars.rxNextDiscardTrigger with hdt
  set rb1 := st.buf.keep (fun s => !(Modular.lt m r s dt)) with hrb1
  set k := rb1.skipCount m m dt with hk
  set δ := Modular.sub m dt r with hδ
  have hnext : (AmRxState.expireDiscard cfg d st).1.vars.rxNext = (r + (δ + k)) % m := by
    rw [hn]; unfold RxBuf.skipDone
    have := Modular.add_sub hm0 dt r
    unfold Modular.add at this
    have e : (r + (δ + k)) % m = (dt + k) % m := by
      rw [← Nat.add_assoc, Nat.add_mod, this, ← Nat.add_mod]
    rw [e]
  refine ⟨⟨g.abs + (δ + k), g.log⟩, ⟨?_, ?_⟩, rfl⟩
  · rw [hnext]; exact Nat.mod_lt _ hm0
  · intro a ha hge
    dsimp only at hge ⊢
    have hge' : g.abs ≤ a := by omega
    obtain ⟨hlt, hdn⟩ := hlog a ha hge'
    refine ⟨by omega, ?_⟩
    have hsub : Modular.sub m ((r + (a - g.abs)) % m) r = a - g.abs := by
      rw [Modular.sub_mod_left, Modular.sub_add_left hm0, Nat.mod_eq_of_lt (by omega)]
    have hdn1 : rb1.isDone ((r + (a - g.abs)) % m) = true := by
      rw [hrb1, RxBuf.isDone_keep, hdn]
      have : Modular.lt m r ((r + (a - g.abs)) % m) dt = false := by
        unfold Modular.lt; rw [hsub]; simp; omega
      simp [this]
    exact old_elem (buf' := (AmRxState.expireDiscard cfg d st).1.buf) hm0 hWm hnext hge hlt hdn1
      (by rw [hb, hnext])

/-! ### Runs of the receiving side -/

/-- Events of the receiving side of an AM entity: an AMD PDU (with the state of the timers
`t-Reassembly` and `t-RxDiscard` at that moment), or the expiry of one of the two timers. -/
inductive RxEv where
  | amd (rRun dRun : Bool) (x : Amd)
  | reassExpiry
  | discardExpiry
  deriving Repr

/-- One step of the receiving side with its delivered SDUs. -/
def rxStep (cfg : AmConfig) (st : AmRxState) : RxEv → AmRxState × List AmOut
  | .amd r d x => let t := AmRxState.handleAmd cfg r d st x; (t.1, t.2.2)
  | .reassExpiry => ((AmRxState.expireReass cfg st).1, [])
  | .discardExpiry =>
    match cfg.tRxDiscard with
    | some d => ((AmRxState.expireDiscard cfg d st).1, [])
    | none => (st, [])

/-- A run of the receiving side: final state and all delivered SDUs, in order. -/
def rxRun (cfg : AmConfig) : AmRxState → List RxEv → AmRxState × List AmOut
  | st, [] => (st, [])
  | st, e :: es =>
    let r := rxStep cfg st e
    let r' := rxRun cfg r.1 es
    (r'.1, r.2 ++ r'.2)

/-- Every AMD PDU of the run has an SN inside the SN space (true of decoded PDUs). -/
def RxEv.wf (l : AmSn) : RxEv → Prop
  | .amd _ _ x => x.sn < l.modulus
  | _ => True

theorem ginv_step (cfg : AmConfig) (st : AmRxState) (g : Ghost) (e : RxEv) (he : e.wf cfg.snLen)
    (hi : GInv cfg.snLen st g) (hnd : g.log.Nodup) :
    ∃ g', GInv cfg.snLen (rxStep cfg st e).1 g' ∧ g'.log.Nodup ∧
      g'.log.length = g.log.length + (rxStep cfg st e).2.length := by
  cases e with
  | amd r d x => exact ginv_amd cfg r d st x g he hi hnd
  | reassExpiry => exact ⟨g, ginv_reass cfg st g hi, hnd, by simp [rxStep]⟩
  | discardExpiry =>
    cases h : cfg.tRxDiscard with
    | some d =>
      obtain ⟨g', h1, h2⟩ := ginv_discard cfg d st g hi
      exact ⟨g', by simpa [rxStep, h] using h1, h2 ▸ hnd, by simp [rxStep, h, h2]⟩
    | none => exact ⟨g, by simpa [rxStep, h] using hi, hnd, by simp [rxStep, h]⟩

/-- **No duplicate delivery.** Over every run of the receiving side of an AM RLC entity (any
configuration, any interleaving of PDUs and expiries of `t-Reassembly` and `t-RxDiscard`, any
timer states), the delivered SDUs are in one-to-one correspondence with distinct absolute
positions: no SDU is delivered twice. -/
@[req "REQ-38322-4.2.1.3.3-002" "REQ-38322-5.2.3.2.2-001" "REQ-38322-5.2.3.2.2-002"
  "REQ-38322-5.2.3.2.3-003"]
theorem no_duplicate_delivery (cfg : AmConfig) :
    ∀ (es : List RxEv) (st : AmRxState) (g : Ghost), (∀ e ∈ es, e.wf cfg.snLen) →
      GInv cfg.snLen st g → g.log.Nodup →
      ∃ g', GInv cfg.snLen (rxRun cfg st es).1 g' ∧ g'.log.Nodup ∧
        g'.log.length = g.log.length + (rxRun cfg st es).2.length := by
  intro es
  induction es with
  | nil => intro st g _ hi hnd; exact ⟨g, hi, hnd, by simp [rxRun]⟩
  | cons e es ih =>
    intro st g hwf hi hnd
    obtain ⟨g1, h1, h2, h3⟩ := ginv_step cfg st g e (hwf e List.mem_cons_self) hi hnd
    obtain ⟨g2, k1, k2, k3⟩ := ih _ g1 (fun e' he' => hwf e' (List.mem_cons_of_mem _ he')) h1 h2
    refine ⟨g2, ?_, k2, ?_⟩
    · simpa [rxRun] using k1
    · simp only [rxRun, List.length_append]; omega

/-- The same statement from the initial state. -/
theorem no_duplicate_delivery_init (cfg : AmConfig) (es : List RxEv)
    (hwf : ∀ e ∈ es, e.wf cfg.snLen) :
    ∃ g' : Ghost, g'.log.Nodup ∧ g'.log.length = (rxRun cfg {} es).2.length := by
  obtain ⟨g', _, h2, h3⟩ := no_duplicate_delivery cfg es {} (⟨0, []⟩ : Ghost) hwf (ginv_init _)
    (List.nodup_nil)
  exact ⟨g', h2, by simpa using h3⟩

end FiveGLean.TS38322
