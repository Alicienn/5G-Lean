/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38413.Composition.Table

/-!
# Invariants of each node relative to the logs of the messages it received or sent

`GInv st R`: the NG-RAN node in state `st`, which has received the messages `R` from the AMF.
`AInv st Rq S`: the AMF in state `st`, which has received `Rq` from the NG-RAN node and sent `S`.
Both are preserved by every step of the node, for every configuration, when the logs grow
accordingly. The end-to-end invariant (`Invariant.lean`) is the conjunction of both and the
channel facts.
-/

namespace FiveGLean.TS38413.Composition

open FiveGLean.Core FiveGLean.TS38413 FiveGLean.TS38413.Iface

/-- Invariant of the NG-RAN node; `R` is the log of the messages it received. -/
structure GInv (st : GnbState) (R : List NgMsg) : Prop where
  /-- Phase `up` is reached only by receiving an NG SETUP RESPONSE. -/
  s1 : st.phase = .up → ∃ m ∈ R, IsSetupResp m
  /-- A local RAN UE NGAP ID identifies at most one connection. -/
  cons : Consistent st.conns
  /-- The IDs in the table are those already allocated. -/
  fresh : Fresh st.conns st.nextRan
  /-- A complete pair comes from a DOWNLINK NAS TRANSPORT received. -/
  prov : ∀ c ∈ st.conns, ∀ r a, c = ⟨some r, some a⟩ → ∃ m ∈ R, DlIds a r m

theorem GInv.init : GInv ({} : GnbState) [] where
  s1 h := by simp at h
  cons := by intro c hc; simp at hc
  fresh := by intro c hc; simp at hc
  prov := by intro c hc; simp at hc

theorem GInv.mono {st : GnbState} {R R' : List NgMsg} (h : GInv st R) (hR : ∀ m ∈ R, m ∈ R') :
    GInv st R' where
  s1 hp := let ⟨m, hm, hs⟩ := h.s1 hp; ⟨m, hR m hm, hs⟩
  cons := h.cons
  fresh := h.fresh
  prov c hc r a he := let ⟨m, hm, hd⟩ := h.prov c hc r a he; ⟨m, hR m hm, hd⟩

/-- One step of the NG-RAN node preserves the invariant, and a UE-associated message is sent only
after an NG SETUP RESPONSE was received. -/
theorem GInv.step (cfg : GnbCfg) {st : GnbState} {R R' : List NgMsg} (h : GInv st R)
    (hR : ∀ m ∈ R, m ∈ R') (x : NgMsg ⊕ GnbEnv) (hx : ∀ m, x = .inl m → m ∈ R') :
    GInv ((gnb cfg).step st x).1 R' ∧
      ((∃ m ∈ peerMsgs ((gnb cfg).step st x).2, UeAssoc m) → ∃ m ∈ R', IsSetupResp m) := by
  obtain ⟨h1, h2, h3⟩ := g_step cfg st x
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro hp
    rcases h1 hp with hp | ⟨m, hxm, hs⟩
    · obtain ⟨m, hm, hs⟩ := h.s1 hp
      exact ⟨m, hR m hm, hs⟩
    · exact ⟨m, hx m hxm, hs⟩
  · rcases h3 with ⟨hc, hn⟩ | ⟨hc, hn⟩ | ⟨m, a, rn, hxm, hep, hA, hR', hn, hc⟩
    · exact consistent_sublist h.cons hc
    · rw [hc]; exact consistent_append h.cons h.fresh none
    · rw [hc]; exact consistent_map_fill h.cons rn a
  · rcases h3 with ⟨hc, hn⟩ | ⟨hc, hn⟩ | ⟨m, a, rn, hxm, hep, hA, hR', hn, hc⟩
    · rw [hn]; exact fresh_sublist h.fresh hc
    · rw [hc, hn]; exact fresh_append h.fresh none
    · rw [hc, hn]; exact fresh_map_fill h.fresh rn a
  · intro c hc r a hca
    rcases h3 with ⟨hs, hn⟩ | ⟨hs, hn⟩ | ⟨m, a', rn, hxm, hep, hA, hR', hn, hs⟩
    · obtain ⟨m, hm, hd⟩ := h.prov c (hs.subset hc) r a hca
      exact ⟨m, hR m hm, hd⟩
    · rw [hs] at hc
      simp only [List.mem_append, List.mem_singleton] at hc
      rcases hc with hc | rfl
      · obtain ⟨m, hm, hd⟩ := h.prov c hc r a hca
        exact ⟨m, hR m hm, hd⟩
      · simp at hca
    · rw [hs] at hc
      simp only [List.mem_map] at hc
      obtain ⟨d, hd, rfl⟩ := hc
      by_cases hm : d.loc == some rn && d.rem.isNone
      · have hl : d.loc = some rn := by simpa using (Bool.and_eq_true_iff.mp hm).1
        simp only [fillRem, hm, ite_true, Conn.mk.injEq] at hca
        obtain ⟨hr, ha⟩ := hca
        have : r = rn := by rw [hl] at hr; simpa using hr.symm
        subst this
        have : a = a' := by simpa using ha.symm
        subst this
        exact ⟨m, hx m hxm, hep, hA, hR'⟩
      · have hd' : fillRem rn a' d = d := by simp [fillRem, hm]
        rw [hd'] at hca
        obtain ⟨m, hm', hd''⟩ := h.prov d hd r a hca
        exact ⟨m, hR m hm', hd''⟩
  · rintro ⟨m, hm, hu⟩
    have hp := h2 m hm hu
    obtain ⟨m, hm, hs⟩ := h.s1 hp
    exact ⟨m, hR m hm, hs⟩

/-- Invariant of the AMF; `Rq` is the log of the messages it received, `S` of those it sent. -/
structure AInv (st : AmfState) (Rq S : List NgMsg) : Prop where
  /-- Phase `up` is reached only by accepting an NG SETUP REQUEST, answered by an NG SETUP
  RESPONSE. -/
  s2 : st.phase = .up → (∃ m ∈ Rq, IsSetupReq m) ∧ ∃ o ∈ S, IsSetupResp o
  /-- An NG SETUP RESPONSE is sent only in reply to an NG SETUP REQUEST. -/
  s3 : (∃ o ∈ S, IsSetupResp o) → ∃ m ∈ Rq, IsSetupReq m
  /-- A UE-associated message is sent only after an NG Setup was accepted. -/
  s5 : (∃ m ∈ S, UeAssoc m) → (∃ q ∈ Rq, IsSetupReq q) ∧ ∃ o ∈ S, IsSetupResp o
  cons : Consistent st.conns
  fresh : Fresh st.conns st.nextAmf
  loc : ∀ c ∈ st.conns, c.loc.isSome = true
  pend : PendOk st
  /-- A connection announced to the NG-RAN node in a DOWNLINK NAS TRANSPORT is still in the AMF
  table, or the AMF has sent, after that message, a message that releases connections. -/
  dl : ∀ a r, (∃ m ∈ S, DlIds a r m) →
    (⟨some a, some r⟩ : Conn) ∈ st.conns ∨ RelAfter (DlIds a r) RelMsg S

theorem AInv.init : AInv ({} : AmfState) [] [] where
  s2 h := by simp at h
  s3 h := by simp at h
  s5 h := by simp at h
  cons := by intro c hc; simp at hc
  fresh := by intro c hc; simp at hc
  loc := by intro c hc; simp at hc
  pend := by intro p hp; simp at hp
  dl a r h := by simp at h

theorem AInv.mono {st : AmfState} {Rq Rq' S : List NgMsg} (h : AInv st Rq S)
    (hR : ∀ m ∈ Rq, m ∈ Rq') : AInv st Rq' S where
  s2 hp := let ⟨⟨m, hm, hs⟩, o⟩ := h.s2 hp; ⟨⟨m, hR m hm, hs⟩, o⟩
  s3 ho := let ⟨m, hm, hs⟩ := h.s3 ho; ⟨m, hR m hm, hs⟩
  s5 hu := let ⟨⟨m, hm, hs⟩, o⟩ := h.s5 hu; ⟨⟨m, hR m hm, hs⟩, o⟩
  cons := h.cons
  fresh := h.fresh
  loc := h.loc
  pend := h.pend
  dl := h.dl

/-- One step of the AMF preserves the invariant when the logs grow accordingly. -/
theorem AInv.step (cfg : AmfCfg) {st : AmfState} {Rq Rq' S : List NgMsg} (h : AInv st Rq S)
    (hR : ∀ m ∈ Rq, m ∈ Rq') (x : NgMsg ⊕ AmfEnv) (hx : ∀ m, x = .inl m → m ∈ Rq') :
    AInv ((amf cfg).step st x).1 Rq' (S ++ peerMsgs ((amf cfg).step st x).2) := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := a_step cfg st h.loc h.pend x
  have hSsub : ∀ m ∈ S, m ∈ S ++ peerMsgs ((amf cfg).step st x).2 := fun m hm => List.mem_append_left _ hm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hp
    rcases a1 hp with hp | ⟨m, hxm, hs, o, ho, hos⟩
    · obtain ⟨⟨m, hm, hs⟩, o, ho, hos⟩ := h.s2 hp
      exact ⟨⟨m, hR m hm, hs⟩, o, hSsub o ho, hos⟩
    · exact ⟨⟨m, hx m hxm, hs⟩, o, List.mem_append_right _ ho, hos⟩
  · rintro ⟨o, ho, hos⟩
    rcases List.mem_append.mp ho with ho | ho
    · obtain ⟨m, hm, hs⟩ := h.s3 ⟨o, ho, hos⟩
      exact ⟨m, hR m hm, hs⟩
    · obtain ⟨m0, hxm, hs⟩ := a3 o ho hos
      exact ⟨m0, hx m0 hxm, hs⟩
  · rintro ⟨m, hm, hu⟩
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨⟨q, hq, hqs⟩, o, ho, hos⟩ := h.s5 ⟨m, hm, hu⟩
      exact ⟨⟨q, hR q hq, hqs⟩, o, hSsub o ho, hos⟩
    · have hp := (a2 m hm hu).1
      obtain ⟨⟨q, hq, hqs⟩, o, ho, hos⟩ := h.s2 hp
      exact ⟨⟨q, hR q hq, hqs⟩, o, hSsub o ho, hos⟩
  · rcases a5 with ⟨hc, hn⟩ | ⟨rn, hc, hn⟩
    · exact consistent_sublist h.cons hc
    · rw [hc]; exact consistent_append h.cons h.fresh _
  · rcases a5 with ⟨hc, hn⟩ | ⟨rn, hc, hn⟩
    · rw [hn]; exact fresh_sublist h.fresh hc
    · rw [hc, hn]; exact fresh_append h.fresh _
  · intro c hc
    rcases a5 with ⟨hs, hn⟩ | ⟨rn, hs, hn⟩
    · exact h.loc c (hs.subset hc)
    · rw [hs] at hc
      simp only [List.mem_append, List.mem_singleton] at hc
      rcases hc with hc | rfl
      · exact h.loc c hc
      · rfl
  · intro p hp
    rcases a6 p hp with hp | hp
    · exact h.pend p hp
    · exact hp
  · intro a r ⟨m, hm, hd⟩
    rcases List.mem_append.mp hm with hm | hm
    · rcases h.dl a r ⟨m, hm, hd⟩ with hpair | hrel
      · rcases a4 _ hpair with hpair' | ⟨q, hq, hqr⟩
        · exact Or.inl hpair'
        · exact Or.inr (relAfter_of ⟨m, hm, hd⟩ ⟨q, hq, hqr⟩)
      · exact Or.inr (relAfter_append_left hrel _)
    · obtain ⟨hu, hv⟩ := a2 m hm (Or.inr (Or.inr (Or.inl hd.1)))
      obtain ⟨a', rn, hA, hR', hmem⟩ := hv hd.1
      have e1 : a' = a := by have := hd.2.1; rw [hA] at this; exact Option.some.inj this
      have e2 : rn = r := by have := hd.2.2; rw [hR'] at this; exact Option.some.inj this
      subst e1; subst e2
      exact Or.inl hmem

end FiveGLean.TS38413.Composition
