/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38322.AmTxProofs
import FiveGLean.Core.Channel

/-!
# TS 38.322: content faithfulness of AM over an unreliable channel (N3)

Two complete AM RLC entities (`amEntity`, with their real timers through
`TimedMachine.toMachine`) are composed with `Machine.connectBag`: every RLC PDU ever sent stays
available and the schedule delivers any of them, at any time, any number of times, or never.
So the channel loses, duplicates, reorders and delays PDUs, in both directions, and the
schedule also chooses the ticks of each entity and the inputs of its upper layer.

* `amHandle_tx`: for any event and timer state, an AM entity keeps its transmitting window
  invariant (`TxInv`, see `AmTxProofs.lean`) and every PDU it submits that decodes as an AMD
  PDU is a well-formed slice of an SDU of its window. STATUS PDUs never decode as AMD PDUs
  (`decode_status_ne_data`).
* `amHandle_rx`: for any event and timer state, if every received AMD PDU is a slice of the SDU
  `D` gives its SN, the reception buffer stays faithful (`BufFaith`) and every delivered SDU is
  `D sn` (reassembly uses `SduBuf.reassemble_eq`, which holds whatever the order and duplication
  of the segments).
* `am_link_faithful`: over every schedule, every SDU delivered by `b` with SN `sn` is exactly
  the SDU to which `a` gave the SN `sn`, for every map `D` consistent with `a`'s transmitting
  window along the run.

Modelling choices. The channel carries bytes: the receiving entity decodes what the
transmitting entity encoded (the AMD codec round trip `decodeAmPdu_encode` is used). The
environment of an entity cannot inject lower-layer PDUs (`amPeer` ignores them): PDUs come only
from the peer. Timer states are the real ones; ticks of the two entities are independent.
-/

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

/-- While the length of the SDU `d` is unknown, no received segment reaches its last byte. -/
def SduBuf.Short (d : Bytes) (b : SduBuf) : Prop :=
  b.total = none → ∀ p ∈ b.pieces, p.1 + p.2.length < d.length

theorem SduBuf.short_empty (d : Bytes) : SduBuf.Short d {} := by
  intro _ p hp; simp at hp

theorem SduBuf.short_insert {d : Bytes} {b : SduBuf} (h : SduBuf.Short d b) {so : Nat}
    {data : Bytes} {last : Bool} (hv : SduBuf.Valid d so data)
    (hl : last = true ↔ so + data.length = d.length) : SduBuf.Short d (b.insert so data last) := by
  intro ht p hp
  simp only [SduBuf.insert] at ht hp
  cases last
  · simp only [Bool.false_eq_true, ite_false] at ht
    rcases List.mem_cons.mp hp with rfl | hp
    · have h1 := hv.1
      have h2 : ¬ (so + data.length = d.length) := fun e => by simpa using hl.mpr e
      simp only; omega
    · exact h ht p hp
  · simp at ht

/-- Every partly received SDU of the reception buffer holds slices of the SDU `D` gives its SN,
is not complete, and no segment reaching its last byte was received while its length is
unknown. -/
def BufFaith (D : Nat → Option Bytes) (rb : RxBuf) : Prop :=
  ∀ s b, rb.get s = some (.part b) → ∃ d, D s = some d ∧ SduBuf.Consistent d b ∧
    SduBuf.Short d b ∧ b.complete = false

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
    {b : SduBuf} {d : Bytes} (hd : D sn = some d) (hc : SduBuf.Consistent d b)
    (hs : SduBuf.Short d b) :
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
    by_cases hs' : s = sn
    · subst hs'; rw [RxBuf.get_set_self] at hb'; simp at hb'; subst hb'
      rename_i hcomp
      exact ⟨d, hd, hc, hs, by simpa using hcomp⟩
    · rw [RxBuf.get_set_ne _ hs'] at hb'; exact h s b' hb'

theorem bufFaith_receive {D : Nat → Option Bytes} {rb : RxBuf} (h : BufFaith D rb) {x : Amd}
    (hx : SliceD D x) :
    BufFaith D (rb.receive x.sn x.so x.data x.si.isLastSeg).1 ∧
      ∀ d', (rb.receive x.sn x.so x.data x.si.isLastSeg).2 = some d' → D x.sn = some d' := by
  obtain ⟨d, hd, hv, hl⟩ := hx
  unfold RxBuf.receive
  split
  · exact ⟨h, by simp⟩
  · rename_i b hb
    obtain ⟨d0, hd0, hc, hs, _⟩ := h _ b hb
    rw [hd] at hd0; cases hd0
    exact bufFaith_commit h hd (SduBuf.consistent_insert hc hv hl.mp) (SduBuf.short_insert hs hv hl)
  · exact bufFaith_commit h hd (SduBuf.consistent_insert (SduBuf.consistent_empty d) hv hl.mp)
      (SduBuf.short_insert (SduBuf.short_empty d) hv hl)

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

set_option linter.unusedTactic false in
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

/-! ## Two AM entities over an unordered channel -/

/-- Routes the outputs of an AM entity: RLC PDUs go to the peer (through the lower layers),
everything else to the upper layer. -/
def amOutSplit : AmOut → Bytes ⊕ AmOut
  | .pdu bs => .inl bs
  | o => .inr o

/-- An AM entity as a peer of `Machine.connectBag`, with its real timers (`toMachine`): RLC
PDUs from the peer arrive as `.inl`; the environment gives ticks and upper-layer inputs. A
lower-layer PDU injected by the environment is ignored (lower-layer PDUs come only from the
peer). -/
def amPeer (cfg : AmConfig) (ord : ExpiryOrder AmTimer) :
    Machine (TState AmState AmTimer) (Bytes ⊕ TInput AmIn) (Bytes ⊕ AmOut) where
  init := ((amEntity cfg).toMachine ord).init
  step s i :=
    match i with
    | .inl bs =>
      let r := ((amEntity cfg).toMachine ord).step s (.input (.pdu bs))
      (r.1, r.2.map amOutSplit)
    | .inr (.input (.pdu _)) => (s, [])
    | .inr j =>
      let r := ((amEntity cfg).toMachine ord).step s j
      (r.1, r.2.map amOutSplit)

/-- Two AM entities (both complete, with both sides) linked by a channel that may lose,
duplicate, reorder and delay RLC PDUs in both directions. -/
def amLink (cfg : AmConfig) (ord : ExpiryOrder AmTimer) :=
  Machine.connectBag (amPeer cfg ord) (amPeer cfg ord)

theorem mem_peerMsgs_split {L : List AmOut} {bs : Bytes} (h : bs ∈ peerMsgs (L.map amOutSplit)) :
    AmOut.pdu bs ∈ L := by
  unfold peerMsgs at h
  obtain ⟨y, hy, he⟩ := List.mem_filterMap.mp h
  obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hy
  cases o <;> simp [amOutSplit] at he
  subst he; exact ho

theorem mem_envOuts_split {L : List AmOut} {o : AmOut} (h : o ∈ envOuts (L.map amOutSplit)) :
    o ∈ L := by
  unfold envOuts at h
  obtain ⟨y, hy, he⟩ := List.mem_filterMap.mp h
  obtain ⟨o', ho, rfl⟩ := List.mem_map.mp hy
  cases o' <;> simp [amOutSplit] at he <;> (subst he; exact ho)

theorem amHandle_expiry_no_pdu (cfg : AmConfig) (ctx : TCtx AmTimer) (s : AmState) (t : AmTimer)
    (h : PeerInv cfg.snLen s) (bs : Bytes) :
    AmOut.pdu bs ∉ (amHandle cfg ctx s (.expiry t)).2.2 := by
  intro hm
  by_cases hrel : s.released = true
  · simp [amHandle, hrel] at hm
  have hrel' : s.released = false := by simpa using hrel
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

theorem handleEvent_st (cfg : AmConfig) (s : TState AmState AmTimer) (e : TEvent AmIn AmTimer) :
    ((amEntity cfg).handleEvent s e).1.st = (amHandle cfg ⟨s.timers, s.now⟩ s.st e).1 ∧
      ((amEntity cfg).handleEvent s e).2 = (amHandle cfg ⟨s.timers, s.now⟩ s.st e).2.2 :=
  ⟨rfl, rfl⟩

/-- An AM peer as a transmitter: `PeerInv` is preserved, and every PDU it sends that decodes
as an AMD PDU is a slice of an SDU of its window after the step. -/
theorem amPeer_tx (cfg : AmConfig) (ord : ExpiryOrder AmTimer) (s : TState AmState AmTimer)
    (i : Bytes ⊕ TInput AmIn) (h : PeerInv cfg.snLen s.st) :
    PeerInv cfg.snLen ((amPeer cfg ord).step s i).1.st ∧
      ∀ bs ∈ peerMsgs ((amPeer cfg ord).step s i).2, ∀ x,
        decodeAmPdu cfg.snLen bs = .ok (.data x) →
          ∃ u ∈ ((amPeer cfg ord).step s i).1.st.tx.sdus, AmTxState.SliceOf cfg.snLen u x := by
  have hin : ∀ e, PeerInv cfg.snLen ((amEntity cfg).handleEvent s (.input e)).1.st ∧
      ∀ bs ∈ peerMsgs (((amEntity cfg).handleEvent s (.input e)).2.map amOutSplit), ∀ x,
        decodeAmPdu cfg.snLen bs = .ok (.data x) →
          ∃ u ∈ ((amEntity cfg).handleEvent s (.input e)).1.st.tx.sdus,
            AmTxState.SliceOf cfg.snLen u x := by
    intro e
    obtain ⟨h1, h2⟩ := amHandle_tx cfg ⟨s.timers, s.now⟩ s.st (.input e) h
    exact ⟨h1, fun bs hbs => h2 bs (mem_peerMsgs_split hbs)⟩
  have htick : PeerInv cfg.snLen (((amEntity cfg).toMachine ord).step s .tick).1.st ∧
      ∀ bs ∈ peerMsgs ((((amEntity cfg).toMachine ord).step s .tick).2.map amOutSplit), False := by
    simp only [TimedMachine.toMachine]
    let TS : TState AmState AmTimer :=
      { s with timers := (s.timers.tick ord s.now).1, now := s.now + 1 }
    refine ⟨TimedMachine.handleExpiries_preserve (m := amEntity cfg) (P := fun s => PeerInv cfg.snLen s.st)
      (fun s t hs => (amHandle_tx cfg _ s.st (.expiry t) hs).1) _ TS h, ?_⟩
    intro bs hbs
    exact TimedMachine.handleExpiries_outputs (m := amEntity cfg) (P := fun s => PeerInv cfg.snLen s.st)
      (Q := fun o => o ≠ .pdu bs)
      (fun s t hs => (amHandle_tx cfg _ s.st (.expiry t) hs).1)
      (fun s t hs o ho he => amHandle_expiry_no_pdu cfg _ s.st t hs bs (he ▸ ho)) _ TS h
      _ (mem_peerMsgs_split hbs) rfl
  match i with
  | .inl bs => exact hin (.pdu bs)
  | .inr (.input (.pdu _)) => exact ⟨h, by simp [amPeer, peerMsgs]⟩
  | .inr (.input (.sdu id d)) => exact hin _
  | .inr (.input (.discard id)) => exact hin _
  | .inr (.input (.txOpp g)) => exact hin _
  | .inr (.input .pollInd) => exact hin _
  | .inr (.input (.retxInd id)) => exact hin _
  | .inr (.input .reestablish) => exact hin _
  | .inr (.input .release) => exact hin _
  | .inr .tick => exact ⟨htick.1, fun bs hbs => (htick.2 bs hbs).elim⟩

/-- An AM peer as a receiver: its reception buffer stays faithful to `D` and every SDU it
delivers is the SDU `D` gives its SN, provided the PDU it receives from the peer (if any) is
faithful. -/
theorem amPeer_rx (cfg : AmConfig) (ord : ExpiryOrder AmTimer) (s : TState AmState AmTimer)
    (i : Bytes ⊕ TInput AmIn) {D : Nat → Option Bytes} (hp : PeerInv cfg.snLen s.st)
    (h : BufFaith D s.st.rx.buf) (hi : ∀ bs, i = .inl bs → ChanOk cfg.snLen D bs) :
    BufFaith D ((amPeer cfg ord).step s i).1.st.rx.buf ∧
      ∀ sn d, AmOut.deliver sn d ∈ envOuts ((amPeer cfg ord).step s i).2 → D sn = some d := by
  have hin : ∀ e, (∀ bs, e = .pdu bs → ChanOk cfg.snLen D bs) →
      BufFaith D ((amEntity cfg).handleEvent s (.input e)).1.st.rx.buf ∧
      ∀ sn d, AmOut.deliver sn d ∈ envOuts (((amEntity cfg).handleEvent s (.input e)).2.map
        amOutSplit) → D sn = some d := by
    intro e he
    obtain ⟨h1, h2⟩ := amHandle_rx cfg ⟨s.timers, s.now⟩ s.st (.input e) hp.1 h
      (fun bs hbs => he bs (by cases hbs; rfl))
    exact ⟨h1, fun sn d hm => h2 sn d (mem_envOuts_split hm)⟩
  have htick : BufFaith D (((amEntity cfg).toMachine ord).step s .tick).1.st.rx.buf ∧
      ∀ sn d, AmOut.deliver sn d ∈ envOuts ((((amEntity cfg).toMachine ord).step s .tick).2.map
        amOutSplit) → D sn = some d := by
    simp only [TimedMachine.toMachine]
    let TS : TState AmState AmTimer :=
      { s with timers := (s.timers.tick ord s.now).1, now := s.now + 1 }
    let P : TState AmState AmTimer → Prop := fun s => PeerInv cfg.snLen s.st ∧ BufFaith D s.st.rx.buf
    have hP : ∀ s t, P s → P ((amEntity cfg).handleEvent s (.expiry t)).1 := fun s t hs =>
      ⟨(amHandle_tx cfg _ s.st (.expiry t) hs.1).1,
        (amHandle_rx cfg _ s.st (.expiry t) hs.1.1 hs.2 (by intro bs hbs; cases hbs)).1⟩
    refine ⟨(TimedMachine.handleExpiries_preserve (m := amEntity cfg) (P := P) hP _ TS ⟨hp, h⟩).2, ?_⟩
    intro sn d hm
    exact TimedMachine.handleExpiries_outputs (m := amEntity cfg) (P := P)
      (Q := fun o => ∀ sn d, o = .deliver sn d → D sn = some d) hP
      (fun s t hs o ho sn d he => (amHandle_rx cfg _ s.st (.expiry t) hs.1.1 hs.2
        (by intro bs hbs; cases hbs)).2 sn d (he ▸ ho)) _ TS ⟨hp, h⟩
      _ (mem_envOuts_split hm) sn d rfl
  match i with
  | .inl bs => exact hin (.pdu bs) (fun bs' he => by cases he; exact hi bs rfl)
  | .inr (.input (.pdu _)) => exact ⟨h, by simp [amPeer, envOuts]⟩
  | .inr (.input (.sdu id d)) => exact hin _ (by intro _ h; cases h)
  | .inr (.input (.discard id)) => exact hin _ (by intro _ h; cases h)
  | .inr (.input (.txOpp g)) => exact hin _ (by intro _ h; cases h)
  | .inr (.input .pollInd) => exact hin _ (by intro _ h; cases h)
  | .inr (.input (.retxInd id)) => exact hin _ (by intro _ h; cases h)
  | .inr (.input .reestablish) => exact hin _ (by intro _ h; cases h)
  | .inr (.input .release) => exact hin _ (by intro _ h; cases h)
  | .inr .tick => exact htick

/-! ## Content faithfulness over every schedule -/

/-- `D` gives every SDU of the transmitting window its data: `D sn` is the SDU to which the
transmitting side gave the SN `sn`. -/
def TxConsistent (D : Nat → Option Bytes) (tx : AmTxState) : Prop :=
  ∀ u ∈ tx.sdus, D u.sn = some u.data

theorem sliceD_of {l : AmSn} {D : Nat → Option Bytes} {tx : AmTxState} (hD : TxConsistent D tx)
    {u : TxSdu} (hu : u ∈ tx.sdus) {x : Amd} (hs : AmTxState.SliceOf l u x) : SliceD D x := by
  obtain ⟨h1, _, h3, h4⟩ := hs
  exact ⟨u.data, by rw [h1]; exact hD u hu, h3, h4⟩

/-- The invariant of the link, for the direction from `a` to `b`. -/
structure LinkInv (l : AmSn) (D : Nat → Option Bytes)
    (n : BagNet (TState AmState AmTimer) (TState AmState AmTimer) Bytes Bytes) : Prop where
  a : PeerInv l n.a.st
  b : PeerInv l n.b.st
  bbuf : BufFaith D n.b.st.rx.buf
  chan : ∀ bs ∈ n.sentAB, ChanOk l D bs

theorem linkInv_init (cfg : AmConfig) (ord : ExpiryOrder AmTimer) (D : Nat → Option Bytes) :
    LinkInv cfg.snLen D (amLink cfg ord).init :=
  ⟨peerInv_init _, peerInv_init _, bufFaith_nil D, by simp [amLink, Machine.connectBag]⟩

theorem link_step (cfg : AmConfig) (ord : ExpiryOrder AmTimer) {D : Nat → Option Bytes}
    {n : BagNet (TState AmState AmTimer) (TState AmState AmTimer) Bytes Bytes}
    (i : BagInput (TInput AmIn) (TInput AmIn)) (h : LinkInv cfg.snLen D n)
    (hD : TxConsistent D ((amLink cfg ord).step n i).1.a.st.tx) :
    LinkInv cfg.snLen D ((amLink cfg ord).step n i).1 ∧
      ∀ sn d, .inr (AmOut.deliver sn d) ∈ ((amLink cfg ord).step n i).2 → D sn = some d := by
  cases i with
  | envA j =>
    obtain ⟨ha, hs⟩ := amPeer_tx cfg ord n.a (.inr j) h.a
    refine ⟨⟨ha, h.b, h.bbuf, ?_⟩, by simp [amLink, Machine.connectBag]⟩
    intro bs hbs
    rcases List.mem_append.mp hbs with hbs | hbs
    · exact h.chan bs hbs
    · intro x hx
      obtain ⟨u, hu, hsl⟩ := hs bs hbs x hx
      exact sliceD_of hD hu hsl
  | envB j =>
    obtain ⟨hb, _⟩ := amPeer_tx cfg ord n.b (.inr j) h.b
    obtain ⟨hf, hd⟩ := amPeer_rx cfg ord n.b (.inr j) h.b h.bbuf (by intro bs hbs; cases hbs)
    refine ⟨⟨h.a, hb, hf, h.chan⟩, ?_⟩
    intro sn d hm
    simp only [amLink, Machine.connectBag, List.mem_map, Sum.inr.injEq] at hm
    obtain ⟨o, ho, rfl⟩ := hm
    exact hd sn d ho
  | deliverAB k =>
    simp only [amLink, Machine.connectBag] at hD ⊢
    cases hk : n.sentAB[k]? with
    | none => exact ⟨h, by simp⟩
    | some x =>
      have hx := h.chan x (List.mem_of_getElem? hk)
      obtain ⟨hb, _⟩ := amPeer_tx cfg ord n.b (.inl x) h.b
      obtain ⟨hf, hd⟩ := amPeer_rx cfg ord n.b (.inl x) h.b h.bbuf
        (by intro bs hbs; cases hbs; exact hx)
      refine ⟨⟨h.a, hb, hf, h.chan⟩, ?_⟩
      intro sn d hm
      simp only [List.mem_map, Sum.inr.injEq] at hm
      obtain ⟨o, ho, rfl⟩ := hm
      exact hd sn d ho
  | deliverBA k =>
    simp only [amLink, Machine.connectBag] at hD ⊢
    cases hk : n.sentBA[k]? with
    | none => exact ⟨h, by simp⟩
    | some x =>
      rw [hk] at hD
      obtain ⟨ha, hs⟩ := amPeer_tx cfg ord n.a (.inl x) h.a
      refine ⟨⟨ha, h.b, h.bbuf, ?_⟩, by simp⟩
      intro bs hbs
      rcases List.mem_append.mp hbs with hbs | hbs
      · exact h.chan bs hbs
      · intro y hy
        obtain ⟨u, hu, hsl⟩ := hs bs hbs y hy
        exact sliceD_of hD hu hsl

theorem link_run (cfg : AmConfig) (ord : ExpiryOrder AmTimer) (D : Nat → Option Bytes) :
    ∀ (is : List (BagInput (TInput AmIn) (TInput AmIn))) n, LinkInv cfg.snLen D n →
      (∀ k, 0 < k → TxConsistent D ((amLink cfg ord).run n (is.take k)).1.a.st.tx) →
      LinkInv cfg.snLen D ((amLink cfg ord).run n is).1 ∧
        ∀ sn d, .inr (AmOut.deliver sn d) ∈ ((amLink cfg ord).run n is).2 → D sn = some d
  | [], n, h, _ => ⟨h, by simp [Machine.run]⟩
  | i :: is, n, h, hD => by
    have h1 := hD 1 (by omega)
    simp only [List.take, Machine.run_cons, Machine.run] at h1
    obtain ⟨i1, o1⟩ := link_step cfg ord i h h1
    obtain ⟨i2, o2⟩ := link_run cfg ord D is _ i1 (fun k hk => by
      have := hD (k + 1) (by omega)
      simpa only [List.take, Machine.run_cons] using this)
    refine ⟨by simpa only [Machine.run_cons] using i2, ?_⟩
    intro sn d hm
    rw [Machine.run_cons] at hm
    rcases List.mem_append.mp hm with hm | hm
    · exact o1 sn d hm
    · exact o2 sn d hm

/-- **Content faithfulness of AM.** Two AM entities `a` and `b` (complete entities with real
timers, any configuration, any expiry order) are linked by a channel that may lose, duplicate,
reorder and delay RLC PDUs in both directions (`Machine.connectBag`). For every schedule `is`
(environment inputs and ticks of either entity, deliveries of any copy of any PDU ever sent),
and every map `D` from SNs to SDUs that agrees with the transmitting window of `a` at every
point of the run (`D sn` is the SDU to which `a` gave the SN `sn`), every SDU that `b` delivers
to its upper layer with SN `sn` is exactly `D sn`.

Such a `D` exists exactly when, along the run, `a` never holds two different SDUs with the same
SN: this excludes the reuse of an SN while old PDUs carrying it are still in the channel (SN
wrap-around with unbounded delays, or a re-establishment of `a` while old PDUs are in flight);
NR relies on the lower layers bounding the delay for this. -/
@[req "REQ-38322-4.2.1.3.2-001" "REQ-38322-4.2.1.3.2-002" "REQ-38322-4.2.1.3.3-004"
  "REQ-38322-5.2.3.1.1-001" "REQ-38322-5.2.3.1.1-002" "REQ-38322-5.2.3.2.3-003"]
theorem am_link_faithful (cfg : AmConfig) (ord : ExpiryOrder AmTimer) (D : Nat → Option Bytes)
    (is : List (BagInput (TInput AmIn) (TInput AmIn)))
    (hD : ∀ k, TxConsistent D ((amLink cfg ord).run (amLink cfg ord).init (is.take k)).1.a.st.tx) :
    ∀ sn d, .inr (AmOut.deliver sn d) ∈ ((amLink cfg ord).run (amLink cfg ord).init is).2 →
      D sn = some d :=
  (link_run cfg ord D is _ (linkInv_init cfg ord D) (fun k _ => hD k)).2

end FiveGLean.TS38322
