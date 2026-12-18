/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38322.AmProofs
import Mathlib.Data.List.Nodup

/-!
# TS 38.322: invariants of the AM transmitting side (N3)

Proved for every configuration, every timer state and every input (including arbitrary, even
malformed, STATUS PDUs from the peer):

* `TxInv`: the SDUs with an SN in the transmitting window have the consecutive SNs
  `TX_Next_Ack, TX_Next_Ack + 1, ...` (modulo the SN space), there are at most
  `AM_Window_Size` of them, `TX_Next` follows the last one, and every SDU has an acceptable size
  (clause 5.2.3.1.1). In particular two SDUs of the window never share an SN (`TxInv.uniq`).
* `TxInv` is preserved by `consider` (clause 5.3.2), `handleStatus` (clauses 5.2.3.1.1,
  5.3.2), `buildPdu` and `fill` (clauses 5.2.3.1.1, 5.3.3.2).
* `fill_slices`: every AMD PDU submitted to the lower layer is a well-formed slice of the SDU
  that carries its SN: the SN, the SO and the Data field cut the bytes `[SO, SO + length)` of
  that SDU, and the SI says "last segment" exactly when the slice ends at the last byte
  (clauses 4.2.1.3.2, 5.2.3.1.1, 6.2.3.4).
-/

namespace FiveGLean.TS38322

open FiveGLean.Core

/-! ## Consecutive SNs -/

/-- The SNs `a, a + 1, ..., a + n - 1` modulo `m`. -/
def consec (m : Nat) : Nat → Nat → List Nat
  | _, 0 => []
  | a, n + 1 => a % m :: consec m (a + 1) n

theorem consec_length (m a n : Nat) : (consec m a n).length = n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp [consec, ih]

theorem consec_mod (m a n : Nat) : consec m (a % m) n = consec m a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [consec, Nat.mod_mod]
    congr 1
    rw [← ih (a + 1), ← ih (a % m + 1), Nat.add_mod (a % m), Nat.mod_mod, ← Nat.add_mod]

theorem consec_mod_succ (m a n : Nat) : consec m (a % m + 1) n = consec m (a + 1) n := by
  rw [← consec_mod m (a % m + 1), Nat.mod_add_mod, consec_mod]

theorem consec_succ (m a n : Nat) : consec m a (n + 1) = consec m a n ++ [(a + n) % m] := by
  induction n generalizing a with
  | zero => simp [consec]
  | succ n ih =>
    rw [consec, ih (a + 1), consec]
    simp only [List.cons_append]
    rw [show a + 1 + n = a + (n + 1) by omega]

theorem mem_consec {m a n x : Nat} : x ∈ consec m a n ↔ ∃ i, i < n ∧ x = (a + i) % m := by
  induction n generalizing a with
  | zero => simp [consec]
  | succ n ih =>
    simp only [consec, List.mem_cons, ih]
    constructor
    · rintro (h | ⟨i, hi, h⟩)
      · exact ⟨0, by omega, by simpa using h⟩
      · exact ⟨i + 1, by omega, by rw [h]; congr 1; omega⟩
    · rintro ⟨i, hi, h⟩
      cases i with
      | zero => left; simpa using h
      | succ i => right; exact ⟨i, by omega, by rw [h]; congr 1; omega⟩

theorem mod_add_ne {m a k : Nat} (hk : 0 < k) (hkm : k < m) : (a + k) % m ≠ a % m := by
  intro h
  have h1 : (a + k - a) % m = 0 := Nat.sub_mod_eq_zero_of_mod_eq h
  rw [Nat.add_sub_cancel_left, Nat.mod_eq_of_lt hkm] at h1
  omega

theorem consec_nodup {m : Nat} (a n : Nat) (h : n ≤ m) : (consec m a n).Nodup := by
  induction n generalizing a with
  | zero => simp [consec]
  | succ n ih =>
    simp only [consec, List.nodup_cons]
    refine ⟨?_, ih _ (by omega)⟩
    intro hm
    obtain ⟨i, hi, hx⟩ := mem_consec.mp hm
    exact mod_add_ne (m := m) (a := a) (k := 1 + i) (by omega) (by omega)
      (by rw [show a + (1 + i) = a + 1 + i by omega]; exact hx.symm)

/-- `dropWhile` on a list with consecutive keys leaves consecutive keys. -/
theorem consec_dropWhile {α : Type} (key : α → Nat) (p : α → Bool) (m : Nat) :
    ∀ (L : List α) (a : Nat), L.map key = consec m a L.length →
      ∃ j, (L.dropWhile p).map key = consec m (a + j) (L.dropWhile p).length ∧
        j + (L.dropWhile p).length = L.length
  | [], a, _ => ⟨0, by simp [consec], by simp⟩
  | x :: L, a, h => by
    simp only [List.map_cons, List.length_cons, consec, List.cons.injEq] at h
    by_cases hp : p x = true
    · obtain ⟨j, h1, h2⟩ := consec_dropWhile key p m L (a + 1) h.2
      refine ⟨j + 1, ?_, ?_⟩
      · rw [List.dropWhile_cons_of_pos hp, h1]; congr 1; omega
      · rw [List.dropWhile_cons_of_pos hp]; simp; omega
    · refine ⟨0, ?_, by simp [List.dropWhile_cons_of_neg hp]⟩
      rw [List.dropWhile_cons_of_neg hp]
      simp [consec, h.1, h.2]

/-! ## The invariant -/

/-- An SDU of the transmitting window has an acceptable size and `newOff` is inside it. -/
def TxSdu.ok (u : TxSdu) : Prop := sduOk u.data = true ∧ u.newOff ≤ u.data.length

/-- The invariant of the transmitting side. -/
structure TxInv (l : AmSn) (tx : AmTxState) : Prop where
  ack_lt : tx.vars.txNextAck < l.modulus
  len_le : tx.sdus.length ≤ l.windowSize
  next_eq : tx.vars.txNext = (tx.vars.txNextAck + tx.sdus.length) % l.modulus
  sns : tx.sdus.map (·.sn) = consec l.modulus tx.vars.txNextAck tx.sdus.length
  sdus_ok : ∀ u ∈ tx.sdus, u.ok
  pending_ok : ∀ p ∈ tx.pending, sduOk p.2 = true

theorem txInv_init (l : AmSn) : TxInv l {} :=
  ⟨l.modulus_pos, by simp, by simp, by simp [consec], by simp, by simp⟩

theorem AmSn.windowSize_lt (l : AmSn) : l.windowSize < l.modulus := by
  have := l.windowSize_mul_two; have := l.windowSize_pos; omega

/-- A change that keeps the SNs, `TX_Next_Ack` and `TX_Next` preserves the invariant. -/
theorem TxInv.frame {l : AmSn} {tx tx' : AmTxState} (h : TxInv l tx)
    (hack : tx'.vars.txNextAck = tx.vars.txNextAck) (hnext : tx'.vars.txNext = tx.vars.txNext)
    (hsn : tx'.sdus.map (·.sn) = tx.sdus.map (·.sn)) (hok : ∀ u ∈ tx'.sdus, u.ok)
    (hp : ∀ p ∈ tx'.pending, sduOk p.2 = true) : TxInv l tx' := by
  have hlen : tx'.sdus.length = tx.sdus.length := by
    simpa using congrArg List.length hsn
  exact ⟨hack ▸ h.ack_lt, hlen ▸ h.len_le, by rw [hnext, hack, hlen, h.next_eq],
    by rw [hsn, hack, hlen, h.sns], hok, hp⟩

theorem TxInv.nodup {l : AmSn} {tx : AmTxState} (h : TxInv l tx) :
    (tx.sdus.map (·.sn)).Nodup := by
  rw [h.sns]
  exact consec_nodup _ _ (by have := h.len_le; have := l.windowSize_lt; omega)

/-- Two SDUs of the window with the same SN are the same. -/
theorem TxInv.uniq {l : AmSn} {tx : AmTxState} (h : TxInv l tx) {u v : TxSdu}
    (hu : u ∈ tx.sdus) (hv : v ∈ tx.sdus) (he : u.sn = v.sn) : u = v :=
  List.inj_on_of_nodup_map h.nodup hu hv he

theorem TxInv.sn_lt {l : AmSn} {tx : AmTxState} (h : TxInv l tx) {u : TxSdu}
    (hu : u ∈ tx.sdus) : u.sn < l.modulus := by
  have : u.sn ∈ tx.sdus.map (·.sn) := List.mem_map_of_mem hu
  rw [h.sns] at this
  obtain ⟨i, _, hx⟩ := mem_consec.mp this
  rw [hx]; exact Nat.mod_lt _ l.modulus_pos

namespace AmTxState

theorem find_mem {tx : AmTxState} {sn : Nat} {u : TxSdu} (h : tx.find sn = some u) :
    u ∈ tx.sdus ∧ u.sn = sn := by
  unfold find at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem update_sns (tx : AmTxState) (u : TxSdu) :
    (tx.update u).sdus.map (·.sn) = tx.sdus.map (·.sn) := by
  unfold update
  simp only [List.map_map]
  apply List.map_congr_left
  intro v _
  by_cases h : v.sn = u.sn <;> simp [h]

theorem mem_update {tx : AmTxState} {u v : TxSdu} (h : v ∈ (tx.update u).sdus) :
    v = u ∨ v ∈ tx.sdus := by
  unfold update at h
  obtain ⟨w, hw, he⟩ := List.mem_map.mp h
  by_cases hs : w.sn = u.sn
  · left; simp [hs] at he; exact he.symm
  · right; simp [hs] at he; exact he ▸ hw

theorem TxInv_update {l : AmSn} {tx : AmTxState} (h : TxInv l tx) {u : TxSdu} (hu : u.ok) :
    TxInv l (tx.update u) :=
  h.frame rfl rfl (update_sns tx u)
    (fun v hv => (mem_update hv).elim (fun e => e ▸ hu) (h.sdus_ok v)) h.pending_ok

/-- In the window, `update` keeps the SN and the data of every SDU when the new record has the
data of the SDU with its SN. -/
theorem update_pairs {l : AmSn} {tx : AmTxState} (h : TxInv l tx) {w u : TxSdu}
    (hw : w ∈ tx.sdus) (hsn : u.sn = w.sn) (hd : u.data = w.data) :
    ∀ v ∈ tx.sdus, ∃ v' ∈ (tx.update u).sdus, v'.sn = v.sn ∧ v'.data = v.data := by
  intro v hv
  unfold update
  by_cases hs : v.sn = u.sn
  · have := h.uniq hv hw (hs.trans hsn)
    subst this
    exact ⟨u, List.mem_map.mpr ⟨v, hv, by simp [hs]⟩, hsn, hd⟩
  · exact ⟨v, List.mem_map.mpr ⟨v, hv, by simp [hs]⟩, rfl, rfl⟩

/-- Indications to the upper layer that are neither PDUs nor delivered SDUs. -/
def _root_.FiveGLean.TS38322.AmOut.isInd : AmOut → Bool
  | .acked _ => true
  | .maxRetx _ => true
  | _ => false

theorem consider_inv {l : AmSn} (cfg : AmConfig) {tx : AmTxState}
    (h : TxInv l tx) (inc : List Nat) (sn a e : Nat) :
    TxInv l (tx.consider cfg inc sn a e).1 ∧ ∀ o ∈ (tx.consider cfg inc sn a e).2.2, o.isInd := by
  unfold consider
  split
  · exact ⟨h, by simp⟩
  · rename_i u hu
    obtain ⟨hmem, _⟩ := find_mem hu
    have hok := h.sdus_ok u hmem
    dsimp only
    split
    · exact ⟨h, by simp⟩
    · have h1 := TxInv_update h (u := { u with retx := some (match u.retx with
        | none => 0
        | some c => if (u.retx.isSome && !(tx.retxQ.any fun r => r.1 == sn && r.2.1 ≤ a &&
            min e u.newOff ≤ r.2.2) && !inc.contains sn) = true then c + 1 else c) }) hok
      refine ⟨?_, ?_⟩
      · split
        · exact h1
        · exact h1.frame rfl rfl rfl (fun v hv => h1.sdus_ok v hv) h1.pending_ok
      · intro o ho
        split at ho <;> simp at ho <;> rw [ho.2] <;> rfl

theorem considerAll_inv {l : AmSn} (cfg : AmConfig) {tx : AmTxState}
    (h : TxInv l tx) (inc : List Nat) (sn : Nat) :
    TxInv l (tx.considerAll cfg inc sn).1 ∧ ∀ o ∈ (tx.considerAll cfg inc sn).2.2, o.isInd := by
  unfold considerAll
  split
  · exact ⟨h, by simp⟩
  · exact consider_inv cfg h _ _ _ _

theorem cleanRetx_inv {l : AmSn} {tx : AmTxState} (h : TxInv l tx) : TxInv l tx.cleanRetx :=
  h.frame rfl rfl rfl h.sdus_ok h.pending_ok

theorem advance_inv {l : AmSn} {tx : AmTxState} (h : TxInv l tx) : TxInv l tx.advance := by
  unfold advance
  apply cleanRetx_inv
  set m := l.modulus
  obtain ⟨j, h1, h2⟩ := consec_dropWhile (·.sn) (·.acked) m tx.sdus tx.vars.txNextAck
    (by rw [h.sns])
  have hm := l.modulus_pos
  have hsub : ∀ u ∈ tx.sdus.dropWhile (·.acked), u ∈ tx.sdus :=
    fun u hu => (List.dropWhile_sublist _).subset hu
  cases hd : tx.sdus.dropWhile (·.acked) with
  | nil =>
    rw [hd] at h2
    refine ⟨?_, by simp, ?_, by simp [consec], by simp, h.pending_ok⟩
    · rw [h.next_eq]; exact Nat.mod_lt _ hm
    · simp [h.next_eq]
  | cons u rest =>
    rw [hd] at h1 h2 hsub
    simp only [List.length_cons] at h2
    simp only [List.map_cons, List.length_cons, consec, List.cons.injEq] at h1
    refine ⟨?_, ?_, ?_, ?_, fun v hv => h.sdus_ok v (hsub v hv), h.pending_ok⟩
    · simp only; rw [h1.1]; exact Nat.mod_lt _ hm
    · simp only [List.length_cons]; have := h.len_le; omega
    · simp only [List.length_cons]
      rw [h.next_eq, h1.1, Nat.mod_add_mod]; congr 1; omega
    · simp only [List.map_cons, List.length_cons, consec, h1.1]
      rw [h1.2, consec_mod_succ, show m = l.modulus from rfl, Nat.mod_mod]

/-- An invariant of the accumulator of a fold. -/
theorem foldl_inv {α β : Type} (P : β → Prop) (f : β → α → β) (hf : ∀ b a, P b → P (f b a)) :
    ∀ (L : List α) (b : β), P b → P (L.foldl f b)
  | [], _, hb => hb
  | a :: L, b, hb => foldl_inv P f hf L (f b a) (hf b a hb)

theorem handleStatus_inv {l : AmSn} (cfg : AmConfig) (running : Bool)
    {tx : AmTxState} (h : TxInv l tx) (st : Status) :
    TxInv l (tx.handleStatus cfg running st).1 ∧
      ∀ o ∈ (tx.handleStatus cfg running st).2.2, o.isInd := by
  unfold handleStatus
  dsimp only
  split
  · exact ⟨h, by simp⟩
  · set m := cfg.snLen.modulus
    set newly := fun (u : TxSdu) => Modular.sub m u.sn tx.vars.txNextAck <
      Modular.sub m st.ackSn tx.vars.txNextAck && !u.acked &&
      !(st.nacks.flatMap fun n => (List.range (n.range.getD 1)).map fun k => (n.sn + k) % m).contains u.sn
    have h1 : TxInv l { tx with sdus := tx.sdus.map fun u => if newly u then { u with acked := true } else u } := by
      refine h.frame rfl rfl ?_ ?_ h.pending_ok
      · simp only [List.map_map]
        apply List.map_congr_left
        intro v _
        by_cases hv : newly v <;> simp [hv]
      · intro v hv
        obtain ⟨w, hw, he⟩ := List.mem_map.mp hv
        have := h.sdus_ok w hw
        by_cases hn : newly w <;> simp [hn] at he <;> subst he <;> exact this
    let P : AmTxState × List Nat × List AmOut → Prop := fun acc =>
      TxInv l acc.1 ∧ ∀ o ∈ acc.2.2, o.isInd
    have key : ∀ (L : List Nack) (acc : AmTxState × List Nat × List AmOut), P acc →
        P (L.foldl (fun (acc : AmTxState × List Nat × List AmOut) n =>
          (nackItems m n).foldl
            (fun (acc2 : AmTxState × List Nat × List AmOut) it =>
              match acc2.1.find it.1 with
              | none => acc2
              | some u =>
                let r := acc2.1.consider cfg acc2.2.1 it.1 it.2.1 (it.2.2.getD u.data.length)
                (r.1, r.2.1, acc2.2.2 ++ r.2.2))
            acc) acc) := by
      intro L
      apply foldl_inv
      intro acc n hacc
      apply foldl_inv _ _ _ _ _ hacc
      intro acc2 it hacc2
      split
      · exact hacc2
      · obtain ⟨c1, c2⟩ := consider_inv cfg hacc2.1 acc2.2.1 it.1 it.2.1 (it.2.2.getD _)
        refine ⟨c1, ?_⟩
        intro o ho
        rcases List.mem_append.mp ho with ho | ho
        · exact hacc2.2 o ho
        · exact c2 o ho
    have hP := key st.nacks _ (show P (_, [], []) from ⟨h1, by simp⟩)
    refine ⟨advance_inv hP.1, ?_⟩
    intro o ho
    rcases List.mem_append.mp ho with ho | ho
    · simp only [List.mem_map] at ho
      obtain ⟨_, _, rfl⟩ := ho; rfl
    · exact hP.2 o ho

/-! ## Submitted AMD PDUs are slices of their SDU -/

/-- Pairs `(SN, data)` of the window that survive a change of state. -/
def Keeps (tx tx' : AmTxState) : Prop :=
  ∀ v ∈ tx.sdus, ∃ v' ∈ tx'.sdus, v'.sn = v.sn ∧ v'.data = v.data

theorem Keeps.refl (tx : AmTxState) : Keeps tx tx := fun v hv => ⟨v, hv, rfl, rfl⟩

theorem Keeps.trans {a b c : AmTxState} (h₁ : Keeps a b) (h₂ : Keeps b c) : Keeps a c := by
  intro v hv
  obtain ⟨v1, hv1, e1, d1⟩ := h₁ v hv
  obtain ⟨v2, hv2, e2, d2⟩ := h₂ v1 hv1
  exact ⟨v2, hv2, e2.trans e1, d2.trans d1⟩

theorem valid_take_drop {d : Bytes} {a : Nat} (n : Nat) (h : a ≤ d.length) :
    SduBuf.Valid d a ((d.drop a).take n) := by
  refine ⟨by simp; omega, ?_⟩
  intro k hk
  have hk' : k < n ∧ k < d.length - a := by simp at hk; omega
  simp [List.getElem?_drop, hk'.1]

/-- `x` is a well-formed AMD PDU carrying the bytes `[SO, SO + length)` of the SDU `u`, with
the SN of `u`, and its SI says "last segment" exactly when these bytes end the SDU. -/
def SliceOf (l : AmSn) (u : TxSdu) (x : Amd) : Prop :=
  x.sn = u.sn ∧ x.wf l ∧ SduBuf.Valid u.data x.so x.data ∧
    (x.si.isLastSeg = true ↔ x.so + x.data.length = u.data.length)

theorem SliceOf.congr {l : AmSn} {u u' : TxSdu} {x : Amd} (h : SliceOf l u x)
    (hs : u'.sn = u.sn) (hd : u'.data = u.data) : SliceOf l u' x := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨h1.trans hs.symm, h2, hd ▸ h3, hd ▸ h4⟩

theorem emit_slice {l : AmSn} {h grant : Nat} {u : TxSdu} {a e e' : Nat} {p : Amd}
    (he : emit h grant u a e = some (e', p)) (ha : a < u.data.length) (hel : e ≤ u.data.length)
    (hsn : u.sn < l.modulus) (hlen : u.data.length < 65536) :
    SliceOf l u p ∧ a < e' ∧ e' ≤ e := by
  unfold emit at he
  obtain ⟨e2, hc, hp⟩ := Option.map_eq_some_iff.mp he
  simp only [Prod.mk.injEq] at hp
  obtain ⟨rfl, rfl⟩ := hp
  obtain ⟨h1, h2⟩ := cutRange_spec hc
  have hlen' : ((u.data.drop a).take (e2 - a)).length = e2 - a := by simp; omega
  refine ⟨⟨rfl, ⟨?_, hsn, show a < 65536 by omega, ?_⟩, valid_take_drop (a := a) _ (by omega), ?_⟩, h1, h2⟩
  · simp only
    intro hn
    have := congrArg List.length hn
    rw [hlen'] at this; simp at this; omega
  · simp only
    intro hs
    unfold SI.ofRange at hs
    by_contra hne
    have : (a == 0) = false := by simpa using hne
    rw [this] at hs
    split at hs <;> simp_all [SI.hasSo]
  · simp only [isLastSeg_ofRange, hlen', decide_eq_true_eq]
    omega

theorem mem_update_self {tx : AmTxState} {w u : TxSdu} (hw : w ∈ tx.sdus) (hs : w.sn = u.sn) :
    u ∈ (tx.update u).sdus := by
  unfold update
  exact List.mem_map.mpr ⟨w, hw, by simp [hs]⟩

/-- The retransmission requests are well-formed (the result of `cleanRetx`). -/
def RetxOk (tx : AmTxState) : Prop :=
  ∀ r ∈ tx.retxQ, ∀ u, tx.find r.1 = some u → r.2.1 < r.2.2 ∧ r.2.2 ≤ u.newOff

theorem cleanRetx_ok (tx : AmTxState) : RetxOk tx.cleanRetx := by
  intro r hr u hu
  have hf : tx.cleanRetx.find r.1 = tx.find r.1 := rfl
  unfold cleanRetx at hr
  rw [List.mem_filter] at hr
  rw [hf] at hu
  rw [hu] at hr
  simp at hr
  omega

theorem choose_slice {cfg : AmConfig} {tx tx' : AmTxState} {g : Nat} {p : Amd} {nb : Nat}
    (h : TxInv cfg.snLen tx) (hr : RetxOk tx) (hc : choose cfg tx g = some (tx', p, nb)) :
    TxInv cfg.snLen tx' ∧ (∃ u ∈ tx'.sdus, SliceOf cfg.snLen u p) ∧ Keeps tx tx' := by
  unfold choose at hc
  split at hc
  · -- retransmission
    rename_i sn a e rq hq
    split at hc
    · simp at hc
    · rename_i u hu
      obtain ⟨e2, he, hp⟩ := Option.map_eq_some_iff.mp hc
      obtain ⟨e', p'⟩ := e2
      simp only [Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl, rfl⟩ := hp
      obtain ⟨hmem, hsn⟩ := find_mem hu
      have hro := hr (sn, a, e) (by rw [hq]; exact List.mem_cons_self) u hu
      have hok := h.sdus_ok u hmem
      have hsd : sduOk u.data = true := hok.1
      simp only [sduOk, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
        decide_eq_true_eq] at hsd
      obtain ⟨hs, _, _⟩ := emit_slice (l := cfg.snLen) he (by simp at hro; have := hok.2; omega)
        (by simp at hro; have := hok.2; omega) (h.sn_lt hmem) hsd.2
      exact ⟨h.frame rfl rfl rfl h.sdus_ok h.pending_ok, ⟨u, hmem, hs⟩, Keeps.refl _⟩
  · split at hc
    · -- new bytes of a numbered SDU
      rename_i u hu
      obtain ⟨e2, he, hp⟩ := Option.map_eq_some_iff.mp hc
      obtain ⟨e', p'⟩ := e2
      simp only [Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl, rfl⟩ := hp
      have hmem := List.mem_of_find?_eq_some hu
      have hpr := List.find?_some hu
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hpr
      have hok := h.sdus_ok u hmem
      have hsd : sduOk u.data = true := hok.1
      simp only [sduOk, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
        decide_eq_true_eq] at hsd
      obtain ⟨hs, _, he2⟩ := emit_slice (l := cfg.snLen) he hpr.2 (Nat.le_refl _)
        (h.sn_lt hmem) hsd.2
      refine ⟨TxInv_update h ⟨hok.1, he2⟩, ⟨_, mem_update_self hmem rfl, hs.congr rfl rfl⟩,
        update_pairs h hmem rfl rfl⟩
    · split at hc
      · rename_i id d pq hpq
        split at hc
        · rename_i hw
          obtain ⟨e2, he, hp⟩ := Option.map_eq_some_iff.mp hc
          obtain ⟨e', p'⟩ := e2
          simp only [Prod.mk.injEq] at hp
          obtain ⟨rfl, rfl, rfl⟩ := hp
          have hdok : sduOk d = true := h.pending_ok (id, d) (by rw [hpq]; exact List.mem_cons_self)
          have hsd := hdok
          simp only [sduOk, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
            decide_eq_true_eq] at hsd
          have hm := cfg.snLen.modulus_pos
          have hnlt : tx.vars.txNext < cfg.snLen.modulus := by
            rw [h.next_eq]; exact Nat.mod_lt _ hm
          have hdpos : 0 < d.length := List.length_pos_iff.mpr hsd.1
          obtain ⟨hs, _, he2⟩ := emit_slice (l := cfg.snLen)
            (u := { sn := tx.vars.txNext, id := id, data := d }) he hdpos (Nat.le_refl _) hnlt hsd.2
          -- the window is open: fewer than AM_Window_Size SDUs
          have hwin : tx.sdus.length < cfg.snLen.windowSize := by
            unfold windowOpen AmTxVars.inTxWindow Modular.inWindow at hw
            simp only [decide_eq_true_eq] at hw
            rw [h.next_eq, Modular.sub_mod_left, Modular.sub_add_left hm,
              Nat.mod_eq_of_lt (by have := h.len_le; have := cfg.snLen.windowSize_lt; omega)] at hw
            exact hw
          refine ⟨⟨h.ack_lt, ?_, ?_, ?_, ?_, ?_⟩, ⟨_, List.mem_append_right _ List.mem_cons_self,
            hs.congr rfl rfl⟩, fun v hv => ⟨v, List.mem_append_left _ hv, rfl, rfl⟩⟩
          · simp only [List.length_append, List.length_cons, List.length_nil]; omega
          · simp only [List.length_append, List.length_cons, List.length_nil]
            rw [h.next_eq, Nat.mod_add_mod]; congr 1
          · simp only [List.map_append, List.map_cons, List.map_nil, List.length_append,
              List.length_cons, List.length_nil, h.sns, consec_succ]
            rw [h.next_eq]
          · intro v hv
            rcases List.mem_append.mp hv with hv | hv
            · exact h.sdus_ok v hv
            · simp at hv; subst hv; exact ⟨hdok, he2⟩
          · intro q hq
            exact h.pending_ok q (by rw [hpq]; exact List.mem_cons_of_mem _ hq)
        · simp at hc
      · simp at hc

theorem buildPdu_slice {cfg : AmConfig} {tx tx' : AmTxState} {g : Nat}
    {cmds : List (TimerCmd AmTimer)} {p : Amd} (h : TxInv cfg.snLen tx)
    (hb : buildPdu cfg tx g = some (tx', cmds, p)) :
    TxInv cfg.snLen tx' ∧ (∃ u ∈ tx'.sdus, SliceOf cfg.snLen u p) ∧ Keeps tx tx' := by
  unfold buildPdu at hb
  obtain ⟨⟨t1, p1, nb⟩, hc, hp⟩ := Option.map_eq_some_iff.mp hb
  obtain ⟨i1, ⟨u, hu, hs⟩, k1⟩ := choose_slice (cleanRetx_inv h) (cleanRetx_ok tx) hc
  have k0 : Keeps tx tx.cleanRetx := Keeps.refl tx
  dsimp only at hp
  split_ifs at hp <;>
  · simp only [Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl, rfl⟩ := hp
    exact ⟨i1.frame rfl rfl rfl i1.sdus_ok i1.pending_ok,
      ⟨u, hu, ⟨hs.1, hs.2.1, hs.2.2⟩⟩, k0.trans k1⟩

/-- **Submitted AMD PDUs are slices.** Every AMD PDU built for a transmission opportunity is a
well-formed slice of an SDU of the window (after the opportunity), and no pair `(SN, data)` of
the window is lost. -/
@[req "REQ-38322-4.2.1.3.2-001" "REQ-38322-4.2.1.3.2-002" "REQ-38322-5.2.3.1.1-001"
  "REQ-38322-5.2.3.1.1-002"]
theorem fill_slices (cfg : AmConfig) :
    ∀ (f : Nat) (tx : AmTxState) (g : Nat), TxInv cfg.snLen tx →
      TxInv cfg.snLen (fill cfg tx g f).1 ∧ Keeps tx (fill cfg tx g f).1 ∧
        ∀ p ∈ (fill cfg tx g f).2.2, ∃ u ∈ (fill cfg tx g f).1.sdus, SliceOf cfg.snLen u p
  | 0, tx, g, h => ⟨h, Keeps.refl _, by simp [fill]⟩
  | f + 1, tx, g, h => by
    unfold fill
    split
    · exact ⟨h, Keeps.refl _, by simp⟩
    · rename_i tx' cmds p hb
      obtain ⟨i1, ⟨u, hu, hs⟩, k1⟩ := buildPdu_slice h hb
      obtain ⟨i2, k2, hps⟩ := fill_slices cfg f tx' (g - (p.encode cfg.snLen).length) i1
      refine ⟨i2, k1.trans k2, ?_⟩
      intro q hq
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · obtain ⟨u', hu', e1, e2⟩ := k2 u hu
        exact ⟨u', hu', hs.congr e1 e2⟩
      · exact hps q hq

end AmTxState

end FiveGLean.TS38322
