/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38322.AmLink

/-!
# TS 38.322: liveness of AM delivery under fairness (N3)

Bounded liveness of the receiving side of the link `amLink` (two AM entities over a channel
that loses, duplicates, reorders and delays PDUs), for an SDU with SN `s` that is pending at
the receiver (inside its receiving window and not yet delivered):

* `am_link_live`: for every continuation of the schedule that (1) does not re-establish or
  release the receiving entity and (2) is *fair for `s`*: every byte of the SDU is carried by
  some AMD PDU of SN `s` that the schedule delivers to the receiver after it was sent (the
  copies may come from different transmissions, segmentations and retransmissions, and may be
  interleaved with any loss, duplicate, reordering, tick, timer expiry or other PDU), the
  receiving entity delivers the SDU `D s` to its upper layer during the continuation. With
  `no_duplicate_delivery` (at most once) this gives "exactly once".

Assumptions: `t-RxDiscard` is not configured (its expiry abandons missing SDUs on purpose,
clause 5.2.3.2.5), and the faithfulness hypothesis of `am_link_faithful` (no SN reuse during
the run). What is not proved: that a fair continuation exists, i.e. that the transmitter's ARQ
(STATUS reports, polling, retransmission until `maxRetxThreshold`) eventually produces the
covering PDUs; and that every SDU numbered by the transmitter becomes pending at the receiver
(window synchronisation). See `docs/TS38322.md`.
-/

namespace FiveGLean.TS38322

open FiveGLean.Core
open FiveGLean.Core.Bytes
theorem decodeAmd_sn_lt {l : AmSn} {bs : Bytes} {y : Amd} (h : decodeAmd l bs = .ok y) :
    y.sn < l.modulus := by
  unfold decodeAmd at h
  split at h
  · simp at h
  · rename_i b1 r
    split at h
    · simp at h
    · split at h
      · split at h
        · simp at h
        · rename_i b2 r2
          simp only [bind, Except.bind] at h
          split at h
          · simp at h
          · unfold nonEmpty at h
            split at h
            · simp at h
            · simp only [Except.ok.injEq] at h
              subst h
              have := field_lt b1 1 4; have := toNat_lt_256 b2
              simp only [AmSn.modulus, AmSn.bits]; omega
      · split at h
        · rename_i b2 b3 r3
          simp only [bind, Except.bind] at h
          split at h
          · simp at h
          · unfold nonEmpty at h
            split at h
            · simp at h
            · simp only [Except.ok.injEq] at h
              subst h
              have := field_lt b1 1 2; have := toNat_lt_256 b2; have := toNat_lt_256 b3
              simp only [AmSn.modulus, AmSn.bits]; omega
        · simp at h

theorem decode_data_sn_lt {l : AmSn} {bs : Bytes} {x : Amd}
    (h : decodeAmPdu l bs = .ok (.data x)) : x.sn < l.modulus := by
  unfold decodeAmPdu at h
  split at h
  · simp at h
  · split at h
    · cases hd : decodeAmd l _ with
      | error e => rw [hd] at h; simp [Except.map] at h
      | ok y =>
        rw [hd] at h; simp [Except.map] at h; subst h; exact decodeAmd_sn_lt hd
    · simp only [Except.map] at h
      split at h <;> simp at h

/-! ## Reception buffer: knowledge only grows -/

/-- All bytes `[so, so + len)` of the SDU `s` were received, and the SDU is not delivered. -/
def Got (rb : RxBuf) (s so len : Nat) : Prop :=
  ∃ b, rb.get s = some (.part b) ∧ b.knows so len = true

theorem RxBuf.receive_get_ne (rb : RxBuf) {sn s : Nat} (h : s ≠ sn) (so : Nat) (data : Bytes)
    (last : Bool) : (rb.receive sn so data last).1.get s = rb.get s := by
  unfold RxBuf.receive RxBuf.commit
  split <;> (try split) <;> simp [RxBuf.get_set_ne _ h]

theorem RxBuf.isDone_of_get {rb rb' : RxBuf} {s : Nat} (h : rb'.get s = rb.get s) :
    rb'.isDone s = rb.isDone s := by
  unfold RxBuf.isDone; rw [h]

theorem SduBuf.knows_insert_old {b : SduBuf} {so len : Nat} (h : b.knows so len = true) (a : Nat)
    (d : Bytes) (l : Bool) : (b.insert a d l).knows so len = true := by
  simp only [SduBuf.knows, List.all_eq_true, List.mem_range] at h ⊢
  exact fun k hk => SduBuf.covered_insert_old (h k hk) _ _ _

theorem SduBuf.knows_insert_new (b : SduBuf) (so : Nat) (d : Bytes) (l : Bool) :
    (b.insert so d l).knows so d.length = true := by
  simp only [SduBuf.knows, List.all_eq_true, List.mem_range]
  exact fun k hk => SduBuf.covered_insert_new _ (by omega)

theorem skipCount_le (rb : RxBuf) (m : Nat) :
    ∀ (f a j : Nat), rb.isDone ((a + j) % m) = false → rb.skipCount m f a ≤ j
  | 0, _, _, _ => by simp [RxBuf.skipCount]
  | f + 1, a, j, h => by
    unfold RxBuf.skipCount
    split
    · rename_i hd
      cases j with
      | zero => simp at h; rw [h] at hd; simp at hd
      | succ j =>
        have := skipCount_le rb m f (a + 1) j (by rw [show a + 1 + j = a + (j + 1) by omega]; exact h)
        omega
    · omega

theorem sub_mod_right (m a b : Nat) : Modular.sub m a (b % m) = Modular.sub m a b := by
  simp [Modular.sub]

/-- When `RX_Next` advances over delivered SDUs, an SDU of the window that is not delivered
stays in the window. -/
theorem inWindow_advance {m W : Nat} (hm : 0 < m) {r s : Nat} (rb : RxBuf) (hs : s < m)
    (hr : r < m) (hsr : s ≠ r) (hw : Modular.inWindow m r W s = true)
    (hnd : rb.isDone s = false) :
    Modular.inWindow m (rb.skipDone m m ((r + 1) % m)) W s = true := by
  unfold Modular.inWindow at hw ⊢
  simp only [decide_eq_true_eq] at hw ⊢
  set δ := Modular.sub m s r with hδ
  have hsδ : (r + δ) % m = s := by
    have := Modular.add_sub hm s r
    unfold Modular.add at this; rw [this, Nat.mod_eq_of_lt hs]
  have hδ0 : δ ≠ 0 := by
    intro h0; rw [h0, Nat.add_zero, Nat.mod_eq_of_lt hr] at hsδ; exact hsr hsδ.symm
  set k := rb.skipCount m m ((r + 1) % m) with hk
  have hkle : k ≤ δ - 1 := by
    apply skipCount_le
    rw [Nat.mod_add_mod, show r + 1 + (δ - 1) = r + δ by omega, hsδ]; exact hnd
  unfold RxBuf.skipDone
  rw [← hk, sub_mod_right]
  have e : s = ((r + 1) % m + k + (δ - 1 - k)) % m := by
    rw [show (r + 1) % m + k + (δ - 1 - k) = (r + 1) % m + (δ - 1) by omega, Nat.mod_add_mod,
      show r + 1 + (δ - 1) = r + δ by omega, hsδ]
  rw [e, Modular.sub_mod_left, Modular.sub_add_left hm]
  have : δ - 1 - k < m := by have := Modular.sub_lt hm s r; omega
  rw [Nat.mod_eq_of_lt this]; omega

/-! ## One AMD PDU -/

/-- The SDU `s` is pending at an AM entity: the entity is not released, `s` is inside the
receiving window and was not delivered. -/
def Pend (l : AmSn) (s : Nat) (st : AmState) : Prop :=
  st.released = false ∧ st.rx.vars.inRxWindow l s = true ∧ st.rx.buf.isDone s = false

/-- Receiving one AMD PDU: either the SDU `s` is delivered, or it stays pending, every byte of it
received before is still known, and if the PDU has SN `s` its bytes are now known. -/
theorem handleAmd_live (cfg : AmConfig) (rRun dRun : Bool) (st : AmRxState) (x : Amd) {s : Nat}
    (hs : s < cfg.snLen.modulus) (hx : x.sn < cfg.snLen.modulus)
    (hw : st.vars.inRxWindow cfg.snLen s = true) (hnd : st.buf.isDone s = false) :
    (∃ d', AmOut.deliver s d' ∈ (AmRxState.handleAmd cfg rRun dRun st x).2.2) ∨
      ((AmRxState.handleAmd cfg rRun dRun st x).1.vars.inRxWindow cfg.snLen s = true ∧
        (AmRxState.handleAmd cfg rRun dRun st x).1.buf.isDone s = false ∧
        (∀ so len, Got st.buf s so len → Got (AmRxState.handleAmd cfg rRun dRun st x).1.buf s so len) ∧
        (x.sn = s → Got (AmRxState.handleAmd cfg rRun dRun st x).1.buf s x.so x.data.length)) := by
  have hm := cfg.snLen.modulus_pos
  by_cases hd : (!(st.vars.inRxWindow cfg.snLen x.sn) || st.isDup x) = true
  · obtain ⟨_, h2, h3⟩ := AmRxState.handleAmd_discard cfg rRun dRun st x hd
    right
    refine ⟨by unfold AmRxVars.inRxWindow at hw ⊢; rw [h3]; exact hw, by rw [h2]; exact hnd,
      fun so len hg => by rw [h2]; exact hg, ?_⟩
    intro hxs
    rw [h2]
    subst hxs
    have hdup : st.isDup x = true := by
      simp only [hw, Bool.not_true, Bool.false_or] at hd; exact hd
    unfold AmRxState.isDup at hdup
    unfold RxBuf.isDone at hnd
    split at hdup
    · rename_i he; rw [he] at hnd; simp at hnd
    · rename_i b he; exact ⟨b, he, hdup⟩
    · simp at hdup
  · have hd' : (!(st.vars.inRxWindow cfg.snLen x.sn) || st.isDup x) = false := by simpa using hd
    obtain ⟨rb, out, hr, ho, hn, hb⟩ := AmRxState.handleAmd_accept cfg rRun dRun st x hd'
    rw [ho]
    by_cases hxs : x.sn = s
    · -- the PDU belongs to the SDU `s`
      cases out with
      | some d' => left; exact ⟨d', by simp [hxs]⟩
      | none =>
        right
        have hn' : (AmRxState.handleAmd cfg rRun dRun st x).1.vars.rxNext = st.vars.rxNext := by
          rw [hn]; simp
        have hw' : (AmRxState.handleAmd cfg rRun dRun st x).1.vars.inRxWindow cfg.snLen s = true := by
          unfold AmRxVars.inRxWindow at hw ⊢; rw [hn']; exact hw
        -- the entry of `s` after reception
        have key : ∃ b', rb.get s = some (.part b') ∧ (∀ so len, Got st.buf s so len →
            b'.knows so len = true) ∧ b'.knows x.so x.data.length = true := by
          subst hxs
          unfold RxBuf.receive at hr
          unfold RxBuf.isDone at hnd
          split at hr
          · rename_i he; rw [he] at hnd; simp at hnd
          · rename_i b he
            unfold RxBuf.commit at hr
            split at hr
            · simp at hr
            · simp only [Prod.mk.injEq] at hr
              obtain ⟨rfl, _⟩ := hr
              refine ⟨_, RxBuf.get_set_self _ _ _, ?_, SduBuf.knows_insert_new _ _ _ _⟩
              rintro so len ⟨b0, hb0, hk⟩
              rw [he] at hb0; cases hb0
              exact SduBuf.knows_insert_old hk _ _ _
          · rename_i he
            unfold RxBuf.commit at hr
            split at hr
            · simp at hr
            · simp only [Prod.mk.injEq] at hr
              obtain ⟨rfl, _⟩ := hr
              refine ⟨_, RxBuf.get_set_self _ _ _, ?_, SduBuf.knows_insert_new _ _ _ _⟩
              rintro so len ⟨b0, hb0, _⟩
              rw [he] at hb0; cases hb0
        obtain ⟨b', hb', hold, hnew⟩ := key
        have hget : (AmRxState.handleAmd cfg rRun dRun st x).1.buf.get s = some (.part b') := by
          rw [hb, RxBuf.get_keep]
          unfold AmRxVars.inRxWindow at hw'
          simp only [hw', ↓reduceIte]; rw [hb']
        refine ⟨hw', by unfold RxBuf.isDone; rw [hget], fun so len hg => ⟨b', hget, hold so len hg⟩,
          fun _ => ⟨b', hget, hnew⟩⟩
    · -- another SDU
      right
      have hget0 : rb.get s = st.buf.get s := by
        have := RxBuf.receive_get_ne st.buf (sn := x.sn) (s := s) (Ne.symm hxs) x.so x.data
          x.si.isLastSeg
        rw [hr] at this; exact this
      have hnd0 : rb.isDone s = false := by rw [RxBuf.isDone_of_get hget0]; exact hnd
      have hw' : (AmRxState.handleAmd cfg rRun dRun st x).1.vars.inRxWindow cfg.snLen s = true := by
        unfold AmRxVars.inRxWindow at hw ⊢
        rw [hn]
        split
        · rename_i hc
          obtain ⟨_, hc2⟩ := hc
          rw [hc2]
          rw [hc2] at hx
          exact inWindow_advance hm rb hs hx (by rw [← hc2]; exact Ne.symm hxs) hw hnd0
        · exact hw
      have hget : (AmRxState.handleAmd cfg rRun dRun st x).1.buf.get s = st.buf.get s := by
        rw [hb, RxBuf.get_keep]
        unfold AmRxVars.inRxWindow at hw'
        simp only [hw', ↓reduceIte]; rw [hget0]
      refine ⟨hw', by rw [RxBuf.isDone_of_get hget]; exact hnd,
        fun so len ⟨b, hb1, hk⟩ => ⟨b, by rw [hget]; exact hb1, hk⟩, fun h => absurd h hxs⟩

end FiveGLean.TS38322
