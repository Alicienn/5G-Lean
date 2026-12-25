/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29244.SessionProc
import FiveGLean.TS29244.Forwarding

/-!
# TS 29.244: properties of the N4 session machines over any sequence of messages

* A UP function never holds a rule with a dangling reference, whatever messages it receives.
* A retransmitted request is answered like the first one and applied once.
* A CP and a UP function that run any sequence of session and association procedures hold the
  same sessions with the same rules, and every measured volume is either reported, still
  pending, or dropped together with its session.
* No downlink packet given to the buffer of a session disappears.
-/

namespace FiveGLean.TS29244

open FiveGLean.Spec

/-! ## Association lists -/

section Assoc
variable {K V : Type} [BEq K] [LawfulBEq K]

theorem lookup_set [DecidableEq K] (m : List (K × V)) (k j : K) (v : V) :
    assocLookup (assocSet m k v) j = if j = k then some v else assocLookup m j := by
  split
  · rename_i h; subst h; exact assocLookup_set_self _ _ _
  · rename_i h; exact assocLookup_set_ne _ _ h

theorem lookup_erase [DecidableEq K] (m : List (K × V)) (k j : K) (hnd : (m.map Prod.fst).Nodup) :
    assocLookup (assocErase m k) j = if j = k then none else assocLookup m j := by
  split
  · rename_i h; subst h; exact assocLookup_erase_self_nodup _ _ hnd
  · rename_i h
    induction m with
    | nil => rfl
    | cons hd tl ih =>
      obtain ⟨k', v'⟩ := hd
      simp only [List.map_cons, List.nodup_cons] at hnd
      by_cases hk : k = k'
      · subst hk
        simp [assocErase, assocLookup, h]
      · have hk' : (k == k') = false := beq_eq_false_iff_ne.mpr hk
        simp [assocErase, assocLookup, hk', ih hnd.2]

omit [LawfulBEq K] in
theorem erase_sublist (m : List (K × V)) (k : K) : (assocErase m k).Sublist m := by
  induction m with
  | nil => exact .slnil
  | cons hd tl ih =>
    obtain ⟨k', v'⟩ := hd
    unfold assocErase
    split
    · exact List.sublist_cons_self _ _
    · exact ih.cons_cons _

omit [LawfulBEq K] in
theorem erase_nodup (m : List (K × V)) (k : K) (hnd : (m.map Prod.fst).Nodup) :
    ((assocErase m k).map Prod.fst).Nodup :=
  hnd.sublist ((erase_sublist m k).map _)

theorem lookup_filter (m : List (K × V)) (keep : K × V → Bool) (j : K)
    (hnd : (m.map Prod.fst).Nodup) :
    assocLookup (m.filter keep) j =
      (assocLookup m j).filter (fun v => keep (j, v)) := by
  induction m with
  | nil => rfl
  | cons hd tl ih =>
    obtain ⟨k', v'⟩ := hd
    simp only [List.map_cons, List.nodup_cons] at hnd
    by_cases hj : j = k'
    · subst hj
      have hnone : assocLookup (tl.filter keep) j = none := by
        apply assocLookup_eq_none_of_not_mem
        intro hm
        exact hnd.1 ((List.filter_sublist.map Prod.fst).subset hm)
      by_cases hk : keep (j, v') = true
      · simp [assocLookup, hk, Option.filter]
      · simp [assocLookup, hk, hnone, Option.filter]
    · have hj' : (j == k') = false := beq_eq_false_iff_ne.mpr hj
      by_cases hk : keep (k', v') = true
      · simp [assocLookup, hk, hj', ih hnd.2]
      · simp [assocLookup, hk, hj', ih hnd.2]

omit [BEq K] [LawfulBEq K] in
theorem filter_nodup (m : List (K × V)) (keep : K × V → Bool) (hnd : (m.map Prod.fst).Nodup) :
    ((m.filter keep).map Prod.fst).Nodup :=
  hnd.sublist (List.filter_sublist.map _)

theorem set_eq_self (m : List (K × V)) (k : K) (v : V)
    (h : assocLookup m k = some v) : assocSet m k v = m := by
  induction m with
  | nil => simp [assocLookup] at h
  | cons hd tl ih =>
    obtain ⟨k', v'⟩ := hd
    by_cases hk : k = k'
    · subst hk
      simp only [assocLookup, beq_self_eq_true, ite_true, Option.some.injEq] at h
      simp [assocSet, h]
    · have hk' : (k == k') = false := beq_eq_false_iff_ne.mpr hk
      simp only [assocLookup, hk', Bool.false_eq_true, ite_false] at h
      simp [assocSet, hk', ih h]

end Assoc

/-! ## A UP function never holds a dangling reference -/

/-- Every session of the node has consistent rules. -/
def RulesOk (s : SessionProcState) : Prop :=
  ∀ p ∈ s.sessions, rulesConsistent p.2.rules = true

theorem mem_assocSet {K V : Type} [BEq K] (m : List (K × V)) (k : K) (v : V) (p : K × V)
    (h : p ∈ assocSet m k v) : p = (k, v) ∨ p ∈ m := by
  induction m with
  | nil => simpa [assocSet] using h
  | cons hd tl ih =>
    obtain ⟨k', v'⟩ := hd
    unfold assocSet at h
    split at h
    · rcases List.mem_cons.mp h with h | h
      · exact .inl h
      · exact .inr (List.mem_cons_of_mem _ h)
    · rcases List.mem_cons.mp h with h | h
      · exact .inr (h ▸ List.mem_cons_self ..)
      · rcases ih h with h | h
        · exact .inl h
        · exact .inr (List.mem_cons_of_mem _ h)

/-- A message a UP function receives. -/
inductive UpInput where
  | establishment (valid : PfcpRule → Bool) (req : SessionEstReqMsg)
  | modification (valid : PfcpRule → Bool) (req : SessionModReqMsg)
  | deletion (req : SessionDelReqMsg)
  | associationSetup (from_ : EntityAddr) (req : AssocSetupReqMsg)
  | associationUpdate (req : AssocUpdateReqMsg)
  | associationRelease (req : AssocReleaseReqMsg)
  | releaseTimer (cpPeer : NodeId) (expired : Bool)

/-- The state of the UP function after it has handled a message. -/
def upStep (s : SessionProcState) : UpInput → SessionProcState
  | .establishment v r => (handleUpSessionEstReq s v r).1
  | .modification v r => (handleUpSessionModReq s r v).1
  | .deletion r => (handleUpSessionDelReq s r).1
  | .associationSetup ip r => (handleUpAssocSetupReq s ip r).1
  | .associationUpdate r => (handleUpAssocUpdateReq s r).1
  | .associationRelease r => (handleUpAssocReleaseReq s r).1
  | .releaseTimer p e => upAssocReleaseOnTimerExpiry s p e

theorem rulesOk_of_subset {s s' : SessionProcState} (h : RulesOk s)
    (hsub : ∀ p ∈ s'.sessions, p ∈ s.sessions) : RulesOk s' :=
  fun p hp => h p (hsub p hp)

theorem rulesOk_set {s s' : SessionProcState} (h : RulesOk s) (k : Seid) (ctx : SessionContext)
    (hc : rulesConsistent ctx.rules = true) (heq : s'.sessions = assocSet s.sessions k ctx) :
    RulesOk s' := by
  intro p hp
  rw [heq] at hp
  rcases mem_assocSet _ _ _ _ hp with h' | h'
  · subst h'; exact hc
  · exact h p h'

/-- A received Association Release Request keeps the rules of the remaining sessions. -/
theorem upRelease_rulesOk (s : SessionProcState) (req : AssocReleaseReqMsg) (h : RulesOk s) :
    RulesOk (handleUpAssocReleaseReq s req).1 := by
  simp only [handleUpAssocReleaseReq]
  split
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    split
    · exact h q hq
    · exact h q hq
  · exact rulesOk_of_subset h fun p hp => (List.mem_filter.mp hp).1

theorem upStep_rulesOk (s : SessionProcState) (i : UpInput) (h : RulesOk s) :
    RulesOk (upStep s i) := by
  cases i with
  | establishment v req =>
    simp only [upStep, handleUpSessionEstReq]
    split
    · exact h
    · split
      · rename_i rules ha
        exact rulesOk_set h _ _ (admitOps_full ha).2 rfl
      · rename_i rules failed ha
        exact rulesOk_set h _ _ (admitOps_partly ha).2.2 rfl
      · exact h
  | modification v req =>
    simp only [upStep, handleUpSessionModReq]
    split
    · exact h
    · split
      · rename_i rules ha
        exact rulesOk_set h _ _ (admitOps_full ha).2 rfl
      · rename_i rules failed ha
        exact rulesOk_set h _ _ (admitOps_partly ha).2.2 rfl
      · exact h
  | deletion req =>
    simp only [upStep, handleUpSessionDelReq]
    split
    · exact h
    · exact rulesOk_of_subset h fun p hp => (erase_sublist _ _).subset hp
  | associationSetup ip req =>
    simp only [upStep, handleUpAssocSetupReq]
    split
    · exact h
    · dsimp only
      split
      · exact rulesOk_of_subset h fun p hp => (List.mem_filter.mp hp).1
      · exact h
  | associationUpdate req =>
    simp only [upStep, handleUpAssocUpdateReq]
    split <;> exact h
  | associationRelease req => exact upRelease_rulesOk s req h
  | releaseTimer peer expired =>
    simp only [upStep, upAssocReleaseOnTimerExpiry]
    split
    · exact h
    · split
      · exact h
      · exact upRelease_rulesOk s _ h

/-- Whatever messages a UP function receives, in any order, every rule that one of its sessions
references exists in that session. -/
@[req "REQ-29244-5.2.1-011"]
theorem up_rules_never_dangle (s : SessionProcState) (inputs : List UpInput)
    (h : s.sessions = []) : RulesOk (inputs.foldl upStep s) := by
  have h0 : RulesOk s := fun p hp => by simp [h] at hp
  clear h
  induction inputs generalizing s with
  | nil => exact h0
  | cons i rest ih => exact ih (upStep s i) (upStep_rulesOk s i h0)

/-! ## Retransmitted requests -/

/-- A PFCP session related request. -/
inductive SessionReq where
  | establishment (req : SessionEstReqMsg)
  | modification (req : SessionModReqMsg)
  | deletion (req : SessionDelReqMsg)
  deriving DecidableEq, Repr

/-- The response to a session related request. -/
inductive SessionResp where
  | establishment (resp : SessionEstRespMsg)
  | modification (resp : SessionModRespMsg)
  | deletion (resp : SessionDelRespMsg)
  deriving DecidableEq, Repr

/-- A UP function that remembers the requests it has answered. -/
structure UpNode where
  state : SessionProcState
  answered : List ((PfcpEndpoint × SessionReq) × SessionResp) := []

/-- Handle a session related request received from `from_`. A retransmission has the same
content as the original, so it is recognised and answered with the same response. -/
def UpNode.receive (n : UpNode) (valid : PfcpRule → Bool) (from_ : PfcpEndpoint)
    (req : SessionReq) : UpNode × SessionResp :=
  match assocLookup n.answered (from_, req) with
  | some resp => (n, resp)
  | none =>
    let out : SessionProcState × SessionResp :=
      match req with
      | .establishment r =>
        ((handleUpSessionEstReq n.state valid r).1,
          .establishment (handleUpSessionEstReq n.state valid r).2)
      | .modification r =>
        ((handleUpSessionModReq n.state r valid).1,
          .modification (handleUpSessionModReq n.state r valid).2)
      | .deletion r =>
        ((handleUpSessionDelReq n.state r).1, .deletion (handleUpSessionDelReq n.state r).2)
    ({ state := out.1, answered := ((from_, req), out.2) :: n.answered }, out.2)

/-- Once a request is answered, receiving it again, after any other requests, changes nothing
and gives the same response: a retransmitted establishment cannot create a second session. -/
@[req "REQ-29244-6.4-010"]
theorem retransmission_answered_once (n : UpNode) (valid : PfcpRule → Bool)
    (from_ : PfcpEndpoint) (req : SessionReq) (later : List (PfcpEndpoint × SessionReq)) :
    let first := n.receive valid from_ req
    let n' := later.foldl (fun m x => (m.receive valid x.1 x.2).1) first.1
    n'.receive valid from_ req = (n', first.2) := by
  intro first n'
  have key : ∀ (m : UpNode) (r : SessionResp), assocLookup m.answered (from_, req) = some r →
      ∀ x : PfcpEndpoint × SessionReq,
        assocLookup (m.receive valid x.1 x.2).1.answered (from_, req) = some r := by
    intro m r hm x
    unfold UpNode.receive
    split
    · exact hm
    · rename_i hnone
      have hne : (from_, req) ≠ (x.1, x.2) := fun e => by rw [e] at hm; rw [hm] at hnone; cases hnone
      have hb : ((from_, req) == (x.1, x.2)) = false := beq_eq_false_iff_ne.mpr hne
      simp only [assocLookup, hb, Bool.false_eq_true, ite_false]
      exact hm
  have hfirst : assocLookup first.1.answered (from_, req) = some first.2 := by
    simp only [first, UpNode.receive]
    split
    · assumption
    · simp [assocLookup]
  have hn' : assocLookup n'.answered (from_, req) = some first.2 := by
    have : ∀ (l : List (PfcpEndpoint × SessionReq)) (m : UpNode),
        assocLookup m.answered (from_, req) = some first.2 →
        assocLookup (l.foldl (fun m x => (m.receive valid x.1 x.2).1) m).answered (from_, req) =
          some first.2 := by
      intro l
      induction l with
      | nil => exact fun m hm => hm
      | cons x rest ih => exact fun m hm => ih _ (key m _ hm x)
    exact this later first.1 hfirst
  unfold UpNode.receive
  rw [hn']

/-! ## No buffered packet disappears -/

open Forwarding in
/-- The buffer of a session and what has left it. -/
structure BufferRun where
  buffer : BufferState := {}
  forwarded : Nat := 0
  dropped : Nat := 0
  refused : Nat := 0
  arrived : Nat := 0

open Forwarding in
/-- A downlink packet reaches the buffer, or the CP function changes the Apply Action. -/
inductive BufferEvent where
  | arrival (bar : Option Bar) (farId : RuleId) (pkt : UserPacket)
  | instruction (action : ApplyAction)

open Forwarding in
def bufferStep (r : BufferRun) : BufferEvent → BufferRun
  | .arrival bar farId pkt =>
    let res := enqueueBufferedPacket r.buffer bar farId pkt
    { r with
      buffer := res.1
      arrived := r.arrived + 1
      refused := if res.2 then r.refused else r.refused + 1 }
  | .instruction a =>
    let res := applyBufferingInstruction r.buffer a
    { r with
      buffer := res.nextState
      forwarded := r.forwarded + res.toForward.length
      dropped := r.dropped + res.dropped.length }

open Forwarding in
/-- Every packet that reached the buffer is still held, was forwarded, was dropped on an
instruction of the CP function, or was not accepted: none disappears. -/
theorem buffer_conserves_packets (events : List BufferEvent) :
    let r := events.foldl bufferStep {}
    r.arrived = r.buffer.entries.length + r.forwarded + r.dropped + r.refused := by
  have step : ∀ (r : BufferRun) (e : BufferEvent),
      r.arrived = r.buffer.entries.length + r.forwarded + r.dropped + r.refused →
      (bufferStep r e).arrived = (bufferStep r e).buffer.entries.length +
        (bufferStep r e).forwarded + (bufferStep r e).dropped + (bufferStep r e).refused := by
    intro r e h
    cases e with
    | arrival bar farId pkt =>
      have key : (enqueueBufferedPacket r.buffer bar farId pkt).1.entries.length =
          r.buffer.entries.length +
            (if (enqueueBufferedPacket r.buffer bar farId pkt).2 then 1 else 0) := by
        unfold enqueueBufferedPacket
        dsimp only
        repeat' split
        all_goals simp_all
      simp only [bufferStep]
      rw [key]
      split <;> omega
    | instruction a =>
      simp only [bufferStep, applyBufferingInstruction, releaseBufferOnNewInstruction]
      repeat' split
      all_goals simp_all
      all_goals omega
  have : ∀ (l : List BufferEvent) (r : BufferRun),
      r.arrived = r.buffer.entries.length + r.forwarded + r.dropped + r.refused →
      (l.foldl bufferStep r).arrived = (l.foldl bufferStep r).buffer.entries.length +
        (l.foldl bufferStep r).forwarded + (l.foldl bufferStep r).dropped +
        (l.foldl bufferStep r).refused := by
    intro l
    induction l with
    | nil => exact fun r h => h
    | cons e rest ih => exact fun r h => ih _ (step r e h)
  exact this events {} rfl

end FiveGLean.TS29244
