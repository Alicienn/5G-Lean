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

/-! ## The AM entity -/

theorem pend_same {l : AmSn} {s : Nat} {st st' : AmState} (hp : Pend l s st)
    (h1 : st'.rx.vars.rxNext = st.rx.vars.rxNext) (h2 : st'.rx.buf = st.rx.buf)
    (h3 : st'.released = false) :
    Pend l s st' ∧ ∀ so len, Got st.rx.buf s so len → Got st'.rx.buf s so len := by
  obtain ⟨p1, p2, p3⟩ := hp
  refine ⟨⟨h3, ?_, h2 ▸ p3⟩, fun so len hg => h2 ▸ hg⟩
  unfold AmRxVars.inRxWindow at p2 ⊢; rw [h1]; exact p2

set_option hygiene false in
/-- The side conditions of `pend_same`. -/
local macro "pend_leaf" : tactic => `(tactic| first
  | rfl
  | (simp [hrel]; done)
  | exact (expireReass_frame cfg _).1
  | exact (expireReass_frame cfg _).2
  | (split <;> (try split) <;> rfl))

set_option hygiene false in
/-- Shows that an event leaving the reception state alone keeps `s` pending. -/
local macro "pend_tac" : tactic => `(tactic| first
  | (refine (pend_same hp ?_ ?_ ?_).1 <;> pend_leaf)
  | (refine (pend_same hp ?_ ?_ ?_).2 <;> pend_leaf)
  | (intro so len hg
     first
     | (rw [(expireReass_frame cfg _).2]; exact hg)
     | (split <;> (try split) <;> exact hg)))

/-- Any event of the receiving AM entity other than re-establishment and release, with
`t-RxDiscard` not configured: either the SDU `s` is delivered, or it stays pending, every byte
received before is still known, and the bytes of a received AMD PDU of SN `s` are now known. -/
theorem amHandle_live (cfg : AmConfig) (hcfg : cfg.tRxDiscard = none) (ctx : TCtx AmTimer)
    (st : AmState) (ev : TEvent AmIn AmTimer)
    (hev : ev ≠ .input .reestablish ∧ ev ≠ .input .release) {s : Nat}
    (hs : s < cfg.snLen.modulus) (hp : Pend cfg.snLen s st) :
    (∃ d', AmOut.deliver s d' ∈ (amHandle cfg ctx st ev).2.2) ∨
      (Pend cfg.snLen s (amHandle cfg ctx st ev).1 ∧
        (∀ so len, Got st.rx.buf s so len → Got (amHandle cfg ctx st ev).1.rx.buf s so len) ∧
        ∀ bs x, ev = .input (.pdu bs) → decodeAmPdu cfg.snLen bs = .ok (.data x) → x.sn = s →
          Got (amHandle cfg ctx st ev).1.rx.buf s x.so x.data.length) := by
  have hrel : st.released = false := hp.1
  have nopdu : ∀ e, (∀ bs, e ≠ AmIn.pdu bs) → ∀ bs x, TEvent.input (τ := AmTimer) e =
      .input (.pdu bs) → decodeAmPdu cfg.snLen bs = .ok (.data x) → x.sn = s →
        Got (amHandle cfg ctx st (.input e)).1.rx.buf s x.so x.data.length := by
    intro e he bs x h; cases h; exact absurd rfl (he bs)
  cases ev with
  | input i =>
    cases i with
    | pdu bs =>
      simp only [amHandle, hrel, Bool.false_eq_true, ite_false]
      split
      · refine .inr ⟨?_, ?_,
          fun bs' x h hx _ => by cases h; simp_all⟩ <;> pend_tac
      · rename_i x hx
        rcases handleAmd_live cfg _ _ st.rx x hs (decode_data_sn_lt hx) hp.2.1 hp.2.2 with
          h | ⟨h1, h2, h3, h4⟩
        · exact .inl h
        · refine .inr ⟨⟨by simp [hrel], h1, h2⟩, h3, ?_⟩
          intro bs' y hbs hy hys
          cases hbs; rw [hx] at hy; cases hy; exact h4 hys
      · refine .inr ⟨?_, ?_,
          fun bs' x h hx _ => by cases h; simp_all⟩ <;> pend_tac
    | sdu id d =>
      refine .inr ⟨?_, ?_, nopdu _ (fun _ h => by cases h)⟩ <;>
        simp only [amHandle, hrel, Bool.false_eq_true, ite_false] <;> (repeat' split) <;> pend_tac
    | discard id =>
      refine .inr ⟨?_, ?_, nopdu _ (fun _ h => by cases h)⟩ <;>
        simp only [amHandle, hrel, Bool.false_eq_true, ite_false] <;> (repeat' split) <;> pend_tac
    | txOpp g =>
      refine .inr ⟨?_, ?_, nopdu _ (fun _ h => by cases h)⟩ <;>
        simp only [amHandle, hrel, Bool.false_eq_true, ite_false] <;> pend_tac
    | pollInd =>
      refine .inr ⟨?_, ?_, nopdu _ (fun _ h => by cases h)⟩ <;>
        simp only [amHandle, hrel, Bool.false_eq_true, ite_false] <;> pend_tac
    | retxInd id =>
      refine .inr ⟨?_, ?_, nopdu _ (fun _ h => by cases h)⟩ <;>
        simp only [amHandle, hrel, Bool.false_eq_true, ite_false] <;> (repeat' split) <;> pend_tac
    | reestablish => exact absurd rfl hev.1
    | release => exact absurd rfl hev.2
  | expiry t =>
    have nopdu' : ∀ bs x, TEvent.expiry (ι := AmIn) t = .input (.pdu bs) →
        decodeAmPdu cfg.snLen bs = .ok (.data x) → x.sn = s →
        Got (amHandle cfg ctx st (.expiry t)).1.rx.buf s x.so x.data.length := by
      intro bs x h; cases h
    refine .inr ⟨?_, ?_, nopdu'⟩ <;> cases t <;>
      simp only [amHandle, hrel, Bool.false_eq_true, ite_false, hcfg] <;> (repeat' split) <;>
      pend_tac

theorem amHandle_expiry_no_deliver (cfg : AmConfig) (ctx : TCtx AmTimer) (st : AmState)
    (t : AmTimer) (h : PeerInv cfg.snLen st) (sn : Nat) (d : Bytes) :
    AmOut.deliver sn d ∉ (amHandle cfg ctx st (.expiry t)).2.2 := by
  intro hm
  by_cases hrel : st.released = true
  · simp [amHandle, hrel] at hm
  have hrel' : st.released = false := by simpa using hrel
  cases t with
  | pollRetransmit =>
    simp only [amHandle, hrel', Bool.false_eq_true, ite_false] at hm
    split at hm
    · split at hm
      · have := (AmTxState.considerAll_inv cfg h.1 _ _).2 _ hm
        simp [AmOut.isInd] at this
      · simp at hm
    · simp at hm
  | reassembly => simp [amHandle, hrel'] at hm
  | statusProhibit => simp [amHandle, hrel'] at hm
  | rxDiscard =>
    simp only [amHandle, hrel', Bool.false_eq_true, ite_false] at hm
    split at hm <;> simp at hm

theorem mem_envOuts_of {L : List AmOut} {sn : Nat} {d : Bytes} (h : AmOut.deliver sn d ∈ L) :
    AmOut.deliver sn d ∈ envOuts (L.map amOutSplit) := by
  unfold envOuts
  exact List.mem_filterMap.mpr ⟨.inr (.deliver sn d), List.mem_map.mpr ⟨_, h, rfl⟩, rfl⟩

/-- `amHandle_live` for an AM peer of the link (ticks included). -/
theorem amPeer_live (cfg : AmConfig) (hcfg : cfg.tRxDiscard = none) (ord : ExpiryOrder AmTimer)
    (st : TState AmState AmTimer) (i : Bytes ⊕ TInput AmIn)
    (hi : i ≠ .inr (.input .reestablish) ∧ i ≠ .inr (.input .release)) {s : Nat}
    (hs : s < cfg.snLen.modulus) (hpi : PeerInv cfg.snLen st.st) (hp : Pend cfg.snLen s st.st) :
    (∃ d', AmOut.deliver s d' ∈ envOuts ((amPeer cfg ord).step st i).2) ∨
      (Pend cfg.snLen s ((amPeer cfg ord).step st i).1.st ∧
        (∀ so len, Got st.st.rx.buf s so len → Got ((amPeer cfg ord).step st i).1.st.rx.buf s so len) ∧
        ∀ bs x, i = .inl bs → decodeAmPdu cfg.snLen bs = .ok (.data x) → x.sn = s →
          Got ((amPeer cfg ord).step st i).1.st.rx.buf s x.so x.data.length) := by
  have hin : ∀ e, TEvent.input (τ := AmTimer) e ≠ .input .reestablish →
      TEvent.input (τ := AmTimer) e ≠ .input .release →
      (∃ d', AmOut.deliver s d' ∈ envOuts (((amEntity cfg).handleEvent st (.input e)).2.map
        amOutSplit)) ∨
      (Pend cfg.snLen s ((amEntity cfg).handleEvent st (.input e)).1.st ∧
        (∀ so len, Got st.st.rx.buf s so len →
          Got ((amEntity cfg).handleEvent st (.input e)).1.st.rx.buf s so len) ∧
        ∀ bs x, TEvent.input (τ := AmTimer) e = .input (.pdu bs) →
          decodeAmPdu cfg.snLen bs = .ok (.data x) → x.sn = s →
          Got ((amEntity cfg).handleEvent st (.input e)).1.st.rx.buf s x.so x.data.length) := by
    intro e h1 h2
    rcases amHandle_live cfg hcfg ⟨st.timers, st.now⟩ st.st (.input e) ⟨h1, h2⟩ hs hp with
      ⟨d', hd'⟩ | h
    · exact .inl ⟨d', mem_envOuts_of hd'⟩
    · exact .inr h
  match i with
  | .inl bs =>
    rcases hin (.pdu bs) (by intro h; cases h) (by intro h; cases h) with h | ⟨h1, h2, h3⟩
    · exact .inl h
    · exact .inr ⟨h1, h2, fun bs' x hb hx hxs => by cases hb; exact h3 bs x rfl hx hxs⟩
  | .inr (.input (.pdu _)) =>
    exact .inr ⟨hp, fun so len hg => hg, fun _ _ h => by cases h⟩
  | .inr (.input .reestablish) => exact absurd rfl hi.1
  | .inr (.input .release) => exact absurd rfl hi.2
  | .inr (.input (.sdu id d)) =>
    rcases hin (.sdu id d) (by intro h; cases h) (by intro h; cases h) with h | ⟨h1, h2, _⟩
    · exact .inl h
    · exact .inr ⟨h1, h2, fun _ _ h => by cases h⟩
  | .inr (.input (.discard id)) =>
    rcases hin (.discard id) (by intro h; cases h) (by intro h; cases h) with h | ⟨h1, h2, _⟩
    · exact .inl h
    · exact .inr ⟨h1, h2, fun _ _ h => by cases h⟩
  | .inr (.input (.txOpp g)) =>
    rcases hin (.txOpp g) (by intro h; cases h) (by intro h; cases h) with h | ⟨h1, h2, _⟩
    · exact .inl h
    · exact .inr ⟨h1, h2, fun _ _ h => by cases h⟩
  | .inr (.input .pollInd) =>
    rcases hin .pollInd (by intro h; cases h) (by intro h; cases h) with h | ⟨h1, h2, _⟩
    · exact .inl h
    · exact .inr ⟨h1, h2, fun _ _ h => by cases h⟩
  | .inr (.input (.retxInd id)) =>
    rcases hin (.retxInd id) (by intro h; cases h) (by intro h; cases h) with h | ⟨h1, h2, _⟩
    · exact .inl h
    · exact .inr ⟨h1, h2, fun _ _ h => by cases h⟩
  | .inr .tick =>
    right
    let P : TState AmState AmTimer → Prop := fun t => PeerInv cfg.snLen t.st ∧
      Pend cfg.snLen s t.st ∧ ∀ so len, Got st.st.rx.buf s so len → Got t.st.rx.buf s so len
    have hP : ∀ t e, P t → P ((amEntity cfg).handleEvent t (.expiry e)).1 := by
      intro t e ⟨q1, q2, q3⟩
      refine ⟨(amHandle_tx cfg _ t.st (.expiry e) q1).1, ?_⟩
      rcases amHandle_live cfg hcfg ⟨t.timers, t.now⟩ t.st (.expiry e)
          ⟨(by intro h; cases h), (by intro h; cases h)⟩ hs q2 with ⟨d', hd'⟩ | ⟨h1, h2, _⟩
      · exact absurd hd' (amHandle_expiry_no_deliver cfg _ t.st e q1 s d')
      · exact ⟨h1, fun so len hg => h2 so len (q3 so len hg)⟩
    let TS : TState AmState AmTimer :=
      { st with timers := (st.timers.tick ord st.now).1, now := st.now + 1 }
    have := TimedMachine.handleExpiries_preserve (m := amEntity cfg) (P := P) hP
      (st.timers.tick ord st.now).2 TS ⟨hpi, hp, fun so len hg => hg⟩
    exact ⟨this.2.1, this.2.2, fun _ _ h => by cases h⟩

end FiveGLean.TS38322
