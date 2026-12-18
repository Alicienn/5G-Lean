/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38322.AmTxProofs
import FiveGLean.Core.Channel

namespace FiveGLean.TS38322

open FiveGLean.Core
open FiveGLean.Core.Bytes

/-! ## STATUS PDUs are never taken for AMD PDUs -/

theorem rawItems_fst (rb : RxBuf) {m : Nat} (hm : 0 < m) :
    ∀ (f sn0 : Nat), ∀ p ∈ AmRxState.rawItems rb m f sn0, p.1 < m
  | 0, _ => by simp [AmRxState.rawItems]
  | f + 1, sn0 => by
    intro p hp
    unfold AmRxState.rawItems at hp
    dsimp only at hp
    split at hp
    · exact rawItems_fst rb hm f _ p hp
    · rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨g, _, rfl⟩ := List.mem_map.mp hp
        exact Nat.mod_lt _ hm
      · exact rawItems_fst rb hm f _ p hp
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact Nat.mod_lt _ hm
      · exact rawItems_fst rb hm f _ p hp

theorem mergeAbs_fst (m : Nat) (L : List (Nat × Nack)) :
    ∀ p ∈ AmRxState.mergeAbs m L, ∃ q ∈ L, q.1 = p.1 := by
  fun_induction AmRxState.mergeAbs m L with
  | case1 a b rest ra hc ih =>
    intro p hp
    obtain ⟨q, hq, he⟩ := ih p hp
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨a, List.mem_cons_self, he⟩
    · exact ⟨q, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq), he⟩
  | case2 a b rest ra hc ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨p, List.mem_cons_self, rfl⟩
    · obtain ⟨q, hq, he⟩ := ih p hp
      exact ⟨q, List.mem_cons_of_mem _ hq, he⟩
  | case3 l h =>
    intro p hp; exact ⟨p, hp, rfl⟩

theorem takeFit_snd (l : AmSn) (g : Nat) :
    ∀ (L : List (Nat × Nack)) (used s : Nat), (AmRxState.takeFit l g L used).2 = some s →
      ∃ q ∈ L, q.1 = s
  | [], _, _, h => by simp [AmRxState.takeFit] at h
  | (s', nk) :: rest, used, s, h => by
    unfold AmRxState.takeFit at h
    split at h
    · obtain ⟨q, hq, he⟩ := takeFit_snd l g rest _ s h
      exact ⟨q, List.mem_cons_of_mem _ hq, he⟩
    · simp at h; exact ⟨_, List.mem_cons_self, h⟩

/-- The `ACK_SN` of a STATUS PDU built by the receiving side is inside the SN space. -/
theorem buildStatus_ack_lt (l : AmSn) (rx : AmRxState) (g : Nat) (st : Status)
    (hrx : rx.vars.rxHighestStatus < l.modulus) (h : AmRxState.buildStatus l rx g = some st) :
    st.ackSn < l.modulus := by
  unfold AmRxState.buildStatus at h
  split at h
  · simp at h
  · dsimp only at h
    split at h
    · simp at h; rw [← h]; exact hrx
    · rename_i s hs
      simp at h; rw [← h]
      obtain ⟨q, hq, he⟩ := takeFit_snd l g _ _ s hs
      obtain ⟨q', hq', he'⟩ := mergeAbs_fst _ _ q hq
      rw [← he, ← he']
      exact rawItems_fst _ l.modulus_pos _ _ q' hq'

/-- An encoded STATUS PDU whose `ACK_SN` is in the SN space never decodes as an AMD PDU. -/
theorem decode_status_ne_data (l : AmSn) (s : Status) (h : s.ackSn < l.modulus) (x : Amd) :
    decodeAmPdu l (s.encode l) ≠ .ok (.data x) := by
  cases l
  · simp only [AmSn.modulus, AmSn.bits] at h
    have hb : bit (octet (s.ackSn / 256)) 8 = false := by
      simp only [bit, field, toNat_octet (by omega : s.ackSn / 256 < 256)]
      simp; omega
    simp only [Status.encode, decodeAmPdu, hb]
    cases decodeStatus .twelve _ <;> simp [Except.map]
  · simp only [AmSn.modulus, AmSn.bits] at h
    have hb : bit (octet (s.ackSn / 16384)) 8 = false := by
      simp only [bit, field, toNat_octet (by omega : s.ackSn / 16384 < 256)]
      simp; omega
    simp only [Status.encode, decodeAmPdu, hb]
    cases decodeStatus .eighteen _ <;> simp [Except.map]

/-! ## The receiving side reassembles faithfully -/

/-- The decoded AMD PDU `x` is a slice of the SDU `D x.sn` (`D` maps an SN to the SDU the
transmitting side gave this SN), and its SI says "last segment" exactly when the slice ends the
SDU. -/
def SliceD (D : Nat → Option Bytes) (x : Amd) : Prop :=
  ∃ d, D x.sn = some d ∧ SduBuf.Valid d x.so x.data ∧
    (x.si.isLastSeg = true ↔ x.so + x.data.length = d.length)

/-- Every partly received SDU of the reception buffer holds slices of the SDU `D` gives its
SN. -/
def BufFaith (D : Nat → Option Bytes) (rb : RxBuf) : Prop :=
  ∀ s b, rb.get s = some (.part b) → ∃ d, D s = some d ∧ SduBuf.Consistent d b

namespace RxBuf

theorem get_set_self (rb : RxBuf) (sn : Nat) (e : RxEntry) : (rb.set sn e).get sn = some e := by
  simp [get, set]

theorem get_set_ne (rb : RxBuf) {sn s : Nat} (h : s ≠ sn) (e : RxEntry) :
    (rb.set sn e).get s = rb.get s := by
  have : (s == sn) = false := by simpa using h
  simp only [get, set, List.lookup, this]
  have := lookup_filter rb (fun k => k != sn) s
  rw [this]; simp [h]

theorem get_keep (rb : RxBuf) (f : Nat → Bool) (s : Nat) :
    (rb.keep f).get s = if f s then rb.get s else none := lookup_filter rb f s

end RxBuf

theorem bufFaith_keep {D : Nat → Option Bytes} {rb : RxBuf} (h : BufFaith D rb) (f : Nat → Bool) :
    BufFaith D (rb.keep f) := by
  intro s b hb
  rw [RxBuf.get_keep] at hb
  split at hb
  · exact h s b hb
  · simp at hb

theorem bufFaith_nil (D : Nat → Option Bytes) : BufFaith D [] := by
  intro s b hb; simp [RxBuf.get, List.lookup] at hb

theorem bufFaith_commit {D : Nat → Option Bytes} {rb : RxBuf} (h : BufFaith D rb) {sn : Nat}
    {b : SduBuf} {d : Bytes} (hd : D sn = some d) (hc : SduBuf.Consistent d b) :
    BufFaith D (rb.commit sn b).1 ∧ ∀ d', (rb.commit sn b).2 = some d' → D sn = some d' := by
  unfold RxBuf.commit
  split
  · rename_i hcomp
    refine ⟨?_, ?_⟩
    · intro s b' hb'
      by_cases hs : s = sn
      · subst hs; rw [RxBuf.get_set_self] at hb'; simp at hb'
      · rw [RxBuf.get_set_ne _ hs] at hb'; exact h s b' hb'
    · intro d' hd'
      simp at hd'
      rw [← hd', SduBuf.reassemble_eq hc hcomp]; exact hd
  · refine ⟨?_, by simp⟩
    intro s b' hb'
    by_cases hs : s = sn
    · subst hs; rw [RxBuf.get_set_self] at hb'; simp at hb'; subst hb'; exact ⟨d, hd, hc⟩
    · rw [RxBuf.get_set_ne _ hs] at hb'; exact h s b' hb'

theorem bufFaith_receive {D : Nat → Option Bytes} {rb : RxBuf} (h : BufFaith D rb) {x : Amd}
    (hx : SliceD D x) :
    BufFaith D (rb.receive x.sn x.so x.data x.si.isLastSeg).1 ∧
      ∀ d', (rb.receive x.sn x.so x.data x.si.isLastSeg).2 = some d' → D x.sn = some d' := by
  obtain ⟨d, hd, hv, hl⟩ := hx
  unfold RxBuf.receive
  split
  · exact ⟨h, by simp⟩
  · rename_i b hb
    obtain ⟨d0, hd0, hc⟩ := h _ b hb
    rw [hd] at hd0; cases hd0
    exact bufFaith_commit h hd (SduBuf.consistent_insert hc hv hl.mp)
  · exact bufFaith_commit h hd (SduBuf.consistent_insert (SduBuf.consistent_empty d) hv hl.mp)

/-- **Faithful reassembly of one AMD PDU.** If the reception buffer is faithful to `D` and the
received AMD PDU is a slice of the SDU `D` gives its SN, the buffer stays faithful and every SDU
delivered to the upper layer is the SDU `D` gives its SN. -/
@[req "REQ-38322-4.2.1.3.3-004" "REQ-38322-5.2.3.2.3-003"]
theorem handleAmd_faithful (cfg : AmConfig) (rRun dRun : Bool) {D : Nat → Option Bytes}
    {st : AmRxState} (h : BufFaith D st.buf) {x : Amd} (hx : SliceD D x) :
    BufFaith D (AmRxState.handleAmd cfg rRun dRun st x).1.buf ∧
      ∀ sn d, AmOut.deliver sn d ∈ (AmRxState.handleAmd cfg rRun dRun st x).2.2 → D sn = some d := by
  by_cases hd : (!(st.vars.inRxWindow cfg.snLen x.sn) || st.isDup x) = true
  · obtain ⟨h1, h2, _⟩ := AmRxState.handleAmd_discard cfg rRun dRun st x hd
    rw [h1, h2]; exact ⟨h, by simp⟩
  · have hd' : (!(st.vars.inRxWindow cfg.snLen x.sn) || st.isDup x) = false := by simpa using hd
    obtain ⟨rb, out, hr, ho, _, hb⟩ := AmRxState.handleAmd_accept cfg rRun dRun st x hd'
    obtain ⟨f1, f2⟩ := bufFaith_receive h hx
    rw [hr] at f1 f2
    rw [hb, ho]
    refine ⟨bufFaith_keep f1 _, ?_⟩
    intro sn d hm
    cases out with
    | none => simp at hm
    | some d0 =>
      simp at hm
      obtain ⟨rfl, rfl⟩ := hm
      exact f2 _ rfl

theorem expireReass_faithful (cfg : AmConfig) {D : Nat → Option Bytes} {st : AmRxState}
    (h : BufFaith D st.buf) : BufFaith D (AmRxState.expireReass cfg st).1.buf := by
  rw [(expireReass_frame cfg st).2]; exact h

theorem expireDiscard_faithful (cfg : AmConfig) (d : Nat) {D : Nat → Option Bytes}
    {st : AmRxState} (h : BufFaith D st.buf) :
    BufFaith D (AmRxState.expireDiscard cfg d st).1.buf := by
  rw [(expireDiscard_frame cfg d st).2]; exact bufFaith_keep (bufFaith_keep h _) _

/-! ## The AM entity as a receiver -/

/-- A PDU of the channel is faithful to `D`: if it decodes as an AMD PDU, that PDU is a slice
of the SDU `D` gives its SN. -/
def ChanOk (l : AmSn) (D : Nat → Option Bytes) (bs : Bytes) : Prop :=
  ∀ x, decodeAmPdu l bs = .ok (.data x) → SliceD D x

theorem isInd_not_deliver {o : AmOut} (h : o.isInd = true) (sn : Nat) (d : Bytes) :
    o ≠ .deliver sn d := by
  intro e; subst e; simp [AmOut.isInd] at h

/-- The receiving side of an AM entity, for any event and any timer state: the reception
buffer stays faithful to `D` and every delivered SDU is the SDU `D` gives its SN, provided the
received PDU (if any) is faithful. -/
theorem amHandle_rx (cfg : AmConfig) (ctx : TCtx AmTimer) (s : AmState)
    (ev : TEvent AmIn AmTimer) {D : Nat → Option Bytes} (ht : TxInv cfg.snLen s.tx)
    (h : BufFaith D s.rx.buf)
    (hev : ∀ bs, ev = .input (.pdu bs) → ChanOk cfg.snLen D bs) :
    BufFaith D (amHandle cfg ctx s ev).1.rx.buf ∧
      ∀ sn d, AmOut.deliver sn d ∈ (amHandle cfg ctx s ev).2.2 → D sn = some d := by
  by_cases hrel : s.released = true
  · simp only [amHandle, hrel, ite_true]; exact ⟨h, by simp⟩
  have hrel' : s.released = false := by simpa using hrel
  have ind : ∀ (o : AmOut), o.isInd = true → ∀ sn d, o = .deliver sn d → False :=
    fun o ho sn d he => isInd_not_deliver ho sn d he
  cases ev with
  | input i =>
    cases i with
    | sdu id d =>
      simp only [amHandle, hrel', Bool.false_eq_true, ite_false]; split <;> exact ⟨h, by simp⟩
    | discard id =>
      simp only [amHandle, hrel', Bool.false_eq_true, ite_false]
      split
      · exact ⟨h, by simp⟩
      · split
        · split <;> exact ⟨h, by simp⟩
        · exact ⟨h, by simp⟩
    | pdu bs =>
      simp only [amHandle, hrel', Bool.false_eq_true, ite_false]
      split
      · exact ⟨h, by simp⟩
      · rename_i x hx
        exact handleAmd_faithful cfg _ _ h (hev bs rfl x hx)
      · rename_i st _
        refine ⟨h, fun sn d hm => (ind _ ((AmTxState.handleStatus_inv cfg _ ht st).2 _ hm) sn d rfl).elim⟩
    | txOpp g =>
      simp only [amHandle, hrel', Bool.false_eq_true, ite_false]
      refine ⟨?_, ?_⟩
      · split
        · split <;> exact h
        · exact h
      · intro sn d hm
        simp only [List.mem_append, List.mem_map] at hm
        rcases hm with hm | ⟨_, _, hm⟩
        · split at hm
          · split at hm <;> simp at hm
          · simp at hm
        · cases hm
    | pollInd => simp only [amHandle, hrel', Bool.false_eq_true, ite_false]; exact ⟨h, by simp⟩
    | retxInd id =>
      simp only [amHandle, hrel', Bool.false_eq_true, ite_false]
      split
      · refine ⟨h, fun sn d hm => (ind _ ((AmTxState.considerAll_inv cfg ht _ _).2 _ hm) sn d rfl).elim⟩
      · exact ⟨h, by simp⟩
    | reestablish =>
      simp only [amHandle, hrel', Bool.false_eq_true, ite_false]; exact ⟨bufFaith_nil D, by simp⟩
    | release =>
      simp only [amHandle, hrel', Bool.false_eq_true, ite_false]; exact ⟨bufFaith_nil D, by simp⟩
  | expiry t =>
    cases t with
    | pollRetransmit =>
      simp only [amHandle, hrel', Bool.false_eq_true, ite_false]
      split
      · refine ⟨h, fun sn d hm => ?_⟩
        split at hm
        · exact (ind _ ((AmTxState.considerAll_inv cfg ht _ _).2 _ hm) sn d rfl).elim
        · simp at hm
      · exact ⟨h, by simp⟩
    | reassembly =>
      simp only [amHandle, hrel', Bool.false_eq_true, ite_false]
      exact ⟨expireReass_faithful cfg h, by simp⟩
    | statusProhibit =>
      simp only [amHandle, hrel', Bool.false_eq_true, ite_false]; exact ⟨h, by simp⟩
    | rxDiscard =>
      simp only [amHandle, hrel', Bool.false_eq_true, ite_false]
      split
      · exact ⟨expireDiscard_faithful cfg _ h, by simp⟩
      · exact ⟨h, by simp⟩

/-! ## The AM entity as a transmitter -/

theorem skipDone_lt (rb : RxBuf) {m : Nat} (hm : 0 < m) (f sn : Nat) : rb.skipDone m f sn < m :=
  Nat.mod_lt _ hm

theorem newVars_hs (l : AmSn) {v : AmRxVars} (hv : v.rxHighestStatus < l.modulus) (sn : Nat)
    (rb : RxBuf) (done : Bool) : (AmRxState.newVars l v sn rb done).rxHighestStatus < l.modulus := by
  unfold AmRxState.newVars
  dsimp only
  have := skipDone_lt rb l.modulus_pos
  split <;> (try split) <;> (try split) <;> (try split) <;> simp_all

theorem reassTimer_hs (cfg : AmConfig) (r : Bool) (st : AmRxState) :
    (AmRxState.reassTimer cfg r st).1.vars.rxHighestStatus = st.vars.rxHighestStatus := by
  unfold AmRxState.reassTimer; dsimp only; split <;> rfl

theorem discardTimer_hs (cfg : AmConfig) (r : Bool) (st : AmRxState) :
    (AmRxState.discardTimer cfg r st).1.vars.rxHighestStatus = st.vars.rxHighestStatus := by
  unfold AmRxState.discardTimer; split
  · rfl
  · dsimp only; split <;> rfl

theorem handleAmd_hs (cfg : AmConfig) (rRun dRun : Bool) {st : AmRxState}
    (h : st.vars.rxHighestStatus < cfg.snLen.modulus) (x : Amd) :
    (AmRxState.handleAmd cfg rRun dRun st x).1.vars.rxHighestStatus < cfg.snLen.modulus := by
  unfold AmRxState.handleAmd
  split
  · exact h
  · dsimp only
    unfold AmRxState.accept
    dsimp only
    rw [(AmRxState.releasePoll_frame _ _).1]
    split
    · simp only [discardTimer_hs, reassTimer_hs]; exact newVars_hs _ h _ _ _
    · simp only [discardTimer_hs, reassTimer_hs]; exact newVars_hs _ h _ _ _

theorem expireReass_hs (cfg : AmConfig) (st : AmRxState) :
    (AmRxState.expireReass cfg st).1.vars.rxHighestStatus < cfg.snLen.modulus := by
  unfold AmRxState.expireReass
  dsimp only
  have := skipDone_lt st.buf cfg.snLen.modulus_pos
  split <;> simp [this]

theorem expireDiscard_hs (cfg : AmConfig) (d : Nat) {st : AmRxState}
    (h : st.vars.rxHighestStatus < cfg.snLen.modulus) :
    (AmRxState.expireDiscard cfg d st).1.vars.rxHighestStatus < cfg.snLen.modulus := by
  unfold AmRxState.expireDiscard
  dsimp only
  have := fun rb : RxBuf => skipDone_lt rb cfg.snLen.modulus_pos
  split <;> split <;> simp_all

theorem handleAmd_no_pdu (cfg : AmConfig) (rRun dRun : Bool) (st : AmRxState) (x : Amd)
    (bs : Bytes) (h : AmOut.pdu bs ∈ (AmRxState.handleAmd cfg rRun dRun st x).2.2) : False := by
  by_cases hd : (!(st.vars.inRxWindow cfg.snLen x.sn) || st.isDup x) = true
  · rw [(AmRxState.handleAmd_discard cfg rRun dRun st x hd).1] at h; simp at h
  · obtain ⟨rb, out, _, ho, _⟩ := AmRxState.handleAmd_accept cfg rRun dRun st x (by simpa using hd)
    rw [ho] at h
    cases out <;> simp at h

/-- The invariant of an AM entity used by the end-to-end theorems: the transmitting window
invariant and `RX_Highest_Status` inside the SN space. -/
def PeerInv (l : AmSn) (s : AmState) : Prop :=
  TxInv l s.tx ∧ s.rx.vars.rxHighestStatus < l.modulus

theorem peerInv_init (l : AmSn) : PeerInv l {} := ⟨txInv_init l, l.modulus_pos⟩

theorem mem_removePending {id : Nat} : ∀ {L : List (Nat × Bytes)} {p : Nat × Bytes},
    p ∈ removePending id L → p ∈ L
  | [], _, h => by simp [removePending] at h
  | q :: L, p, h => by
    unfold removePending at h
    split at h
    · exact List.mem_cons_of_mem _ h
    · rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_removePending h)

/-- The AM entity as a transmitter, for any event and any timer state: `PeerInv` is preserved,
and every PDU it submits to the lower layer that decodes as an AMD PDU is a slice of an SDU of
its transmitting window (after the event). -/
theorem amHandle_tx (cfg : AmConfig) (ctx : TCtx AmTimer) (s : AmState)
    (ev : TEvent AmIn AmTimer) (h : PeerInv cfg.snLen s) :
    PeerInv cfg.snLen (amHandle cfg ctx s ev).1 ∧
      ∀ bs, AmOut.pdu bs ∈ (amHandle cfg ctx s ev).2.2 → ∀ x,
        decodeAmPdu cfg.snLen bs = .ok (.data x) →
          ∃ u ∈ (amHandle cfg ctx s ev).1.tx.sdus, AmTxState.SliceOf cfg.snLen u x := by
  obtain ⟨ht, hr⟩ := h
  by_cases hrel : s.released = true
  · simp only [amHandle, hrel, ite_true]; exact ⟨⟨ht, hr⟩, by simp⟩
  have hrel' : s.released = false := by simpa using hrel
  have ind : ∀ (o : AmOut), o.isInd = true → ∀ bs, o = .pdu bs → False := by
    intro o ho bs he; subst he; simp [AmOut.isInd] at ho
  cases ev with
  | input i =>
    cases i with
    | sdu id d =>
      simp only [amHandle, hrel', Bool.false_eq_true, ite_false]
      split
      · rename_i hd
        refine ⟨⟨ht.frame rfl rfl rfl ht.sdus_ok ?_, hr⟩, by simp⟩
        intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · exact ht.pending_ok p hp
        · simp at hp; subst hp; exact hd
      · exact ⟨⟨ht, hr⟩, by simp⟩
    | discard id =>
      simp only [amHandle, hrel', Bool.false_eq_true, ite_false]
      split
      · exact ⟨⟨ht.frame rfl rfl rfl ht.sdus_ok
          (fun p hp => ht.pending_ok p (mem_removePending hp)), hr⟩, by simp⟩
      · split
        · split
          · rename_i u hu
            have hmem := List.mem_of_find?_eq_some hu
            have h1 := AmTxState.TxInv_update ht (u := { u with stopped := true })
              (ht.sdus_ok u hmem)
            exact ⟨⟨h1.frame rfl rfl rfl h1.sdus_ok h1.pending_ok, hr⟩, by simp⟩
          · exact ⟨⟨ht, hr⟩, by simp⟩
        · exact ⟨⟨ht, hr⟩, by simp⟩
    | pdu bs =>
      simp only [amHandle, hrel', Bool.false_eq_true, ite_false]
      split
      · exact ⟨⟨ht, hr⟩, by simp⟩
      · refine ⟨⟨ht, handleAmd_hs cfg _ _ hr _⟩, ?_⟩
        intro bs' hm
        exact (handleAmd_no_pdu cfg _ _ s.rx _ bs' hm).elim
      · rename_i st _
        obtain ⟨h1, h2⟩ := AmTxState.handleStatus_inv cfg (ctx.timers.isRunning .pollRetransmit) ht st
        exact ⟨⟨h1, hr⟩, fun bs hm => (ind _ (h2 _ hm) bs rfl).elim⟩
    | txOpp g =>
      simp only [amHandle, hrel', Bool.false_eq_true, ite_false]
      have key := fun g' => AmTxState.fill_slices cfg g' s.tx g' ht
      refine ⟨⟨(key _).1, ?_⟩, ?_⟩
      · split
        · split <;> exact hr
        · exact hr
      · intro bs hm x hx
        simp only [List.mem_append, List.mem_map] at hm
        rcases hm with hm | ⟨p, hp, he⟩
        · split at hm
          · split at hm
            · rename_i stp hb
              simp only [List.mem_singleton, AmOut.pdu.injEq] at hm
              subst hm
              exact (decode_status_ne_data _ _ (buildStatus_ack_lt _ _ _ _ hr hb) x hx).elim
            · simp at hm
          · simp at hm
        · simp only [AmOut.pdu.injEq] at he
          subst he
          obtain ⟨u, hu, hs⟩ := (key _).2.2 p hp
          have hd := decodeAmPdu_encode cfg.snLen (.data p) hs.2.1
          simp only [AmPdu.encode] at hd
          rw [hd] at hx
          simp only [Except.ok.injEq, AmPdu.data.injEq] at hx
          subst hx
          exact ⟨u, hu, hs⟩
    | pollInd =>
      simp only [amHandle, hrel', Bool.false_eq_true, ite_false]
      exact ⟨⟨ht.frame rfl rfl rfl ht.sdus_ok ht.pending_ok, hr⟩, by simp⟩
    | retxInd id =>
      simp only [amHandle, hrel', Bool.false_eq_true, ite_false]
      split
      · rename_i u _
        obtain ⟨h1, h2⟩ := AmTxState.considerAll_inv cfg ht [] u.sn
        exact ⟨⟨h1, hr⟩, fun bs hm => (ind _ (h2 _ hm) bs rfl).elim⟩
      · exact ⟨⟨ht, hr⟩, by simp⟩
    | reestablish =>
      simp only [amHandle, hrel', Bool.false_eq_true, ite_false]
      exact ⟨peerInv_init _, by simp⟩
    | release =>
      simp only [amHandle, hrel', Bool.false_eq_true, ite_false]
      exact ⟨⟨txInv_init _, cfg.snLen.modulus_pos⟩, by simp⟩
  | expiry t =>
    cases t with
    | pollRetransmit =>
      simp only [amHandle, hrel', Bool.false_eq_true, ite_false]
      split
      · refine ⟨⟨?_, hr⟩, fun bs hm => ?_⟩
        · split
          · rename_i u _
            have h1 := (AmTxState.considerAll_inv cfg ht [] u.sn).1
            exact h1.frame rfl rfl rfl h1.sdus_ok h1.pending_ok
          · exact ht.frame rfl rfl rfl ht.sdus_ok ht.pending_ok
        · split at hm
          · exact (ind _ ((AmTxState.considerAll_inv cfg ht _ _).2 _ hm) bs rfl).elim
          · simp at hm
      · exact ⟨⟨ht, hr⟩, by simp⟩
    | reassembly =>
      simp only [amHandle, hrel', Bool.false_eq_true, ite_false]
      exact ⟨⟨ht, expireReass_hs cfg _⟩, by simp⟩
    | statusProhibit =>
      simp only [amHandle, hrel', Bool.false_eq_true, ite_false]; exact ⟨⟨ht, hr⟩, by simp⟩
    | rxDiscard =>
      simp only [amHandle, hrel', Bool.false_eq_true, ite_false]
      split
      · exact ⟨⟨ht, expireDiscard_hs cfg _ hr⟩, by simp⟩
      · exact ⟨⟨ht, hr⟩, by simp⟩

end FiveGLean.TS38322
