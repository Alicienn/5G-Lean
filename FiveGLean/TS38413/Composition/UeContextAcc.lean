/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38413.Composition.UeContextAgree

/-!
# Responses are preceded by exactly one matching request (clause 8.3), end to end

For each class 1 procedure of clause 8.3 answered by a node, over every schedule of the connected
NG-RAN node and AMF (reliable or lossy link, every environment input, every tick of the timed node,
every expiry order), at every prefix of the schedule:

    responses sent  +  (a request is being processed)  ≤  requests delivered  ≤  requests sent

so every response consumes its own request (it is preceded by one, and no request is answered
twice).
-/

namespace FiveGLean.TS38413.Composition.UeCtx

open FiveGLean.ASN1 FiveGLean.Spec FiveGLean.Core FiveGLean.TS38413 FiveGLean.TS38413.UeContext

section Generic

variable {σa σb ιa ιb οa οb mab mba : Type}

theorem sum_peerMsgs {os : List (mab ⊕ οa)} (f : mab → Nat) (g : mab ⊕ οa → Nat)
    (h1 : ∀ x, g (.inl x) = f x) (h2 : ∀ o, g (.inr o) = 0) :
    ((peerMsgs os).map f).sum = (os.map g).sum := by
  induction os with
  | nil => simp [peerMsgs]
  | cons o os ih =>
    cases o with
    | inl x =>
      simp only [peerMsgs, List.filterMap_cons, List.map_cons, List.sum_cons, h1] at ih ⊢
      rw [ih]
    | inr o =>
      simp only [peerMsgs, List.filterMap_cons, List.map_cons, List.sum_cons, h2] at ih ⊢
      rw [ih]; omega

/-- Accounting of the responses of peer `a` in the connected machine. -/
theorem connect_acc_A (kind : LinkKind) (A : Machine σa (mba ⊕ ιa) (mab ⊕ οa))
    (B : Machine σb (mab ⊕ ιb) (mba ⊕ οb)) (pend : σa → Nat) (respMsg : mab → Nat)
    (reqMsg : mba → Nat) (resp : mab ⊕ οa → Nat) (isReq : mba ⊕ ιa → Nat)
    (h1 : ∀ x, resp (.inl x) = respMsg x) (h2 : ∀ o, resp (.inr o) = 0)
    (h3 : ∀ x, isReq (.inl x) = reqMsg x) (h4 : ∀ e, isReq (.inr e) = 0)
    (hA : ∀ s i, ((A.step s i).2.map resp).sum + pend (A.step s i).1 ≤ pend s + isReq i) :
    (Machine.connect kind A B).Stable
      (fun n => (n.sentAB.map respMsg).sum + pend n.a ≤ (n.recvBA.map reqMsg).sum) := by
  intro n i hn
  cases i with
  | envA e =>
    have := hA n.a (.inr e)
    have h5 := sum_peerMsgs respMsg resp h1 h2 (os := (A.step n.a (.inr e)).2)
    simp only [Machine.connect, List.map_append, List.sum_append, h5]
    simp only [h4] at this
    omega
  | envB e => simpa [Machine.connect] using hn
  | deliverAB =>
    simp only [Machine.connect]
    cases hab : n.ab with
    | nil => simpa [hab] using hn
    | cons x rest => simpa [hab] using hn
  | deliverBA =>
    simp only [Machine.connect]
    cases hba : n.ba with
    | nil => simpa [hba] using hn
    | cons x rest =>
      simp only [hba]
      have := hA n.a (.inl x)
      have h5 := sum_peerMsgs respMsg resp h1 h2 (os := (A.step n.a (.inl x)).2)
      simp only [List.map_append, List.sum_append, h5, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil]
      simp only [h3] at this
      omega
  | loseAB =>
    simp only [Machine.connect]
    cases kind <;> simpa using hn
  | loseBA =>
    simp only [Machine.connect]
    cases kind <;> simpa using hn

/-- Accounting of the responses of peer `b` in the connected machine. -/
theorem connect_acc_B (kind : LinkKind) (A : Machine σa (mba ⊕ ιa) (mab ⊕ οa))
    (B : Machine σb (mab ⊕ ιb) (mba ⊕ οb)) (pend : σb → Nat) (respMsg : mba → Nat)
    (reqMsg : mab → Nat) (resp : mba ⊕ οb → Nat) (isReq : mab ⊕ ιb → Nat)
    (h1 : ∀ x, resp (.inl x) = respMsg x) (h2 : ∀ o, resp (.inr o) = 0)
    (h3 : ∀ x, isReq (.inl x) = reqMsg x) (h4 : ∀ e, isReq (.inr e) = 0)
    (hB : ∀ s i, ((B.step s i).2.map resp).sum + pend (B.step s i).1 ≤ pend s + isReq i) :
    (Machine.connect kind A B).Stable
      (fun n => (n.sentBA.map respMsg).sum + pend n.b ≤ (n.recvAB.map reqMsg).sum) := by
  intro n i hn
  cases i with
  | envA e => simpa [Machine.connect] using hn
  | envB e =>
    have := hB n.b (.inr e)
    have h5 := sum_peerMsgs respMsg resp h1 h2 (os := (B.step n.b (.inr e)).2)
    simp only [Machine.connect, List.map_append, List.sum_append, h5]
    simp only [h4] at this
    omega
  | deliverAB =>
    simp only [Machine.connect]
    cases hab : n.ab with
    | nil => simpa [hab] using hn
    | cons x rest =>
      simp only [hab]
      have := hB n.b (.inl x)
      have h5 := sum_peerMsgs respMsg resp h1 h2 (os := (B.step n.b (.inl x)).2)
      simp only [List.map_append, List.sum_append, h5, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil]
      simp only [h3] at this
      omega
  | deliverBA =>
    simp only [Machine.connect]
    cases hba : n.ba with
    | nil => simpa [hba] using hn
    | cons x rest => simpa [hba] using hn
  | loseAB =>
    simp only [Machine.connect]
    cases kind <;> simpa using hn
  | loseBA =>
    simp only [Machine.connect]
    cases kind <;> simpa using hn

end Generic

theorem sum_map_le_of_sublist {α : Type} {l1 l2 : List α} (h : l1.Sublist l2) (f : α → Nat) :
    (l1.map f).sum ≤ (l2.map f).sum := by
  induction h with
  | slnil => simp
  | cons a h ih => simp only [List.map_cons, List.sum_cons]; omega
  | cons_cons a h ih => simp only [List.map_cons, List.sum_cons]; omega

/-- 1 when the message is a response (successful or unsuccessful outcome) of `ep`. -/
def respN (ep : EP) (m : NgMsg) : Nat := if m.ep = ep ∧ m.kind ≠ .initiating then 1 else 0

/-- 1 when the message is a request (initiating message) of `ep`. -/
def reqN (ep : EP) (m : NgMsg) : Nat := if m.ep = ep ∧ m.kind = .initiating then 1 else 0

/-- Received messages are a subsequence of the sent ones, for both link kinds. -/
theorem recv_sublist (kind : LinkKind) (cg : GnbCfg) (ord : ExpiryOrder Tm) (ca : Params)
    (is : List UIn) :
    let n := ((ueLink kind cg ord ca).run (ueLink kind cg ord ca).init is).1
    n.recvAB.Sublist n.sentAB ∧ n.recvBA.Sublist n.sentBA := by
  cases kind with
  | reliable =>
    have h := Machine.reliable_recv_prefix (gnb cg ord) (amf ca) is
    exact ⟨h.1.sublist, h.2.sublist⟩
  | lossy => exact Machine.lossy_recv_sublist (gnb cg ord) (amf ca) is

/-- The NG-RAN node answers a procedure initiated by the AMF. -/
theorem net_gnb_acc (kind : LinkKind) (cg : GnbCfg) (ord : ExpiryOrder Tm) (ca : Params) (ep : EP)
    (pend : GnbState → Nat) (h0 : pend {} = 0)
    (hA : ∀ s i, (((gnb cg ord).step s i).2.map (respG ep)).sum + pend ((gnb cg ord).step s i).1.st ≤
      pend s.st + reqG ep i) (is : List UIn) :
    let n := ((ueLink kind cg ord ca).run (ueLink kind cg ord ca).init is).1
    (n.sentAB.map (respN ep)).sum ≤ (n.recvBA.map (reqN ep)).sum ∧
    (n.recvBA.map (reqN ep)).sum ≤ (n.sentBA.map (reqN ep)).sum := by
  have hst := connect_acc_A kind (gnb cg ord) (amf ca) (fun s => pend s.st) (respN ep) (reqN ep)
    (respG ep) (reqG ep) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hA
  have hinv := Machine.invariant (m := ueLink kind cg ord ca)
    (P := fun n => (n.sentAB.map (respN ep)).sum + pend n.a.st ≤ (n.recvBA.map (reqN ep)).sum)
    (by simp [ueLink, Machine.connect, h0, gnb, Machine.comap, TimedMachine.toMachine, gnbTimed])
    hst is
  have hs := (recv_sublist kind cg ord ca is).2
  have := sum_map_le_of_sublist hs (reqN ep)
  simp only at hinv hs this ⊢
  omega

/-- The AMF answers a procedure initiated by the NG-RAN node. -/
theorem net_amf_acc (kind : LinkKind) (cg : GnbCfg) (ord : ExpiryOrder Tm) (ca : Params) (ep : EP)
    (pend : AmfState → Nat) (h0 : pend {} = 0)
    (hB : ∀ s i, (((amf ca).step s i).2.map (respA ep)).sum + pend ((amf ca).step s i).1 ≤
      pend s + reqA ep i) (is : List UIn) :
    let n := ((ueLink kind cg ord ca).run (ueLink kind cg ord ca).init is).1
    (n.sentBA.map (respN ep)).sum ≤ (n.recvAB.map (reqN ep)).sum ∧
    (n.recvAB.map (reqN ep)).sum ≤ (n.sentAB.map (reqN ep)).sum := by
  have hst := connect_acc_B kind (gnb cg ord) (amf ca) pend (respN ep) (reqN ep)
    (respA ep) (reqA ep) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hB
  have hinv := Machine.invariant (m := ueLink kind cg ord ca)
    (P := fun n => (n.sentBA.map (respN ep)).sum + pend n.b ≤ (n.recvAB.map (reqN ep)).sum)
    (by simp [ueLink, Machine.connect, h0, amf]) hst is
  have hs := (recv_sublist kind cg ord ca is).1
  have := sum_map_le_of_sublist hs (reqN ep)
  simp only at hinv hs this ⊢
  omega

/-- Step level accounting of the node machine from the accounting of its handler. -/
theorem gnb_step_acc (cfg : GnbCfg) (ord : ExpiryOrder Tm) (pend : GnbState → Nat)
    (resp : NgMsg ⊕ GnbOut → Nat) (isReq : NgMsg ⊕ GnbEnv → Nat)
    (hin : ∀ tc s i, (((gnbTimed cfg).handle tc s (.input i)).2.2.map resp).sum +
      pend ((gnbTimed cfg).handle tc s (.input i)).1 ≤ pend s + isReq i)
    (hexp : ∀ tc s t, (((gnbTimed cfg).handle tc s (.expiry t)).2.2.map resp).sum = 0 ∧
      pend ((gnbTimed cfg).handle tc s (.expiry t)).1 = pend s)
    (htick : isReq (.inr .tick) = 0) (s : TState GnbState Tm) (i : NgMsg ⊕ GnbEnv) :
    (((gnb cfg ord).step s i).2.map resp).sum + pend ((gnb cfg ord).step s i).1.st ≤
      pend s.st + isReq i := by
  have hb := toMachine_step_bound (gnbTimed cfg) ord pend isReq resp hin hexp s (gnbInput i)
  simp only [gnb, Machine.comap]
  cases i with
  | inl m => simpa [gnbInput] using hb
  | inr e =>
    cases e <;> first
      | (simp only [gnbInput] at hb; simpa using hb)
      | (simp only [gnbInput, htick] at hb ⊢; simpa using hb)

/-- INITIAL CONTEXT SETUP: at every prefix of every schedule, the NG-RAN node has sent at most as
many responses as requests it received, and it received at most as many as the AMF sent. -/
@[req "REQ-38413-8.3.1.2-009" "REQ-38413-8.3.1.3-001" "REQ-38413-8.3.1.3-003"]
theorem net_ics (kind : LinkKind) (cg : GnbCfg) (ord : ExpiryOrder Tm) (ca : Params)
    (is : List UIn) :
    let n := ((ueLink kind cg ord ca).run (ueLink kind cg ord ca).init is).1
    (n.sentAB.map (respN .initialContextSetup)).sum ≤ (n.recvBA.map (reqN .initialContextSetup)).sum ∧
    (n.recvBA.map (reqN .initialContextSetup)).sum ≤ (n.sentBA.map (reqN .initialContextSetup)).sum :=
  net_gnb_acc kind cg ord ca .initialContextSetup pendIcs rfl
    (fun s i => gnb_step_acc cg ord pendIcs _ _
      (fun tc s i => by
        cases i with
        | inl m => simpa [gnbTimed] using gnbRecv_ics_acc cg s m
        | inr e => simpa [gnbTimed] using gnbEnv_ics_acc cg tc s e)
      (fun tc s t => by
        cases t
        have h1 := relocExpiry_acc cg s .initialContextSetup (by decide)
        have h2 := relocExpiry_state cg s
        simp [gnbTimed, h1, pendIcs, h2.1])
      (by simp [reqG]) s i) is

/-- UE CONTEXT MODIFICATION: as `net_ics`. -/
@[req "REQ-38413-8.3.4.3-001" "REQ-38413-8.3.4.4-001"]
theorem net_mod (kind : LinkKind) (cg : GnbCfg) (ord : ExpiryOrder Tm) (ca : Params)
    (is : List UIn) :
    let n := ((ueLink kind cg ord ca).run (ueLink kind cg ord ca).init is).1
    (n.sentAB.map (respN .ueContextModification)).sum ≤ (n.recvBA.map (reqN .ueContextModification)).sum ∧
    (n.recvBA.map (reqN .ueContextModification)).sum ≤ (n.sentBA.map (reqN .ueContextModification)).sum :=
  net_gnb_acc kind cg ord ca .ueContextModification pendMod rfl
    (fun s i => gnb_step_acc cg ord pendMod _ _
      (fun tc s i => by
        cases i with
        | inl m => simpa [gnbTimed] using gnbRecv_mod_acc cg s m
        | inr e => simpa [gnbTimed] using gnbEnv_mod_acc cg tc s e)
      (fun tc s t => by
        cases t
        have h1 := relocExpiry_acc cg s .ueContextModification (by decide)
        have h2 := relocExpiry_state cg s
        simp [gnbTimed, h1, pendMod, h2.2.1])
      (by simp [reqG]) s i) is

/-- UE CONTEXT RELEASE: UE CONTEXT RELEASE COMPLETE only after a UE CONTEXT RELEASE COMMAND, once. -/
@[req "REQ-38413-8.3.3.2-001" "REQ-38413-8.3.3.2-002"]
theorem net_release (kind : LinkKind) (cg : GnbCfg) (ord : ExpiryOrder Tm) (ca : Params)
    (is : List UIn) :
    let n := ((ueLink kind cg ord ca).run (ueLink kind cg ord ca).init is).1
    (n.sentAB.map (respN .ueContextRelease)).sum ≤ (n.recvBA.map (reqN .ueContextRelease)).sum ∧
    (n.recvBA.map (reqN .ueContextRelease)).sum ≤ (n.sentBA.map (reqN .ueContextRelease)).sum :=
  net_gnb_acc kind cg ord ca .ueContextRelease pendRel rfl
    (fun s i => gnb_step_acc cg ord pendRel _ _
      (fun tc s i => by
        cases i with
        | inl m => simpa [gnbTimed] using gnbRecv_rel_acc cg s m
        | inr e => simpa [gnbTimed] using gnbEnv_rel_acc cg tc s e)
      (fun tc s t => by
        cases t
        have h1 := relocExpiry_acc cg s .ueContextRelease (by decide)
        have h2 := relocExpiry_state cg s
        simp [gnbTimed, h1, pendRel, h2.2.2])
      (by simp [reqG]) s i) is

/-- UE CONTEXT SUSPEND (answered by the AMF). -/
@[req "REQ-38413-8.3.11.2-002" "REQ-38413-8.3.11.3-001"]
theorem net_suspend (kind : LinkKind) (cg : GnbCfg) (ord : ExpiryOrder Tm) (ca : Params)
    (is : List UIn) :
    let n := ((ueLink kind cg ord ca).run (ueLink kind cg ord ca).init is).1
    (n.sentBA.map (respN .ueContextSuspend)).sum ≤ (n.recvAB.map (reqN .ueContextSuspend)).sum ∧
    (n.recvAB.map (reqN .ueContextSuspend)).sum ≤ (n.sentAB.map (reqN .ueContextSuspend)).sum :=
  net_amf_acc kind cg ord ca .ueContextSuspend pendSusp rfl
    (fun s i => by
      cases i with
      | inl m => simpa [amf] using amfRecv_susp_acc ca s m
      | inr e => simpa [amf] using amfEnv_susp_acc s e) is

/-- UE CONTEXT RESUME (answered by the AMF). -/
@[req "REQ-38413-8.3.12.2-003" "REQ-38413-8.3.12.2-004" "REQ-38413-8.3.12.3-001"]
theorem net_resume (kind : LinkKind) (cg : GnbCfg) (ord : ExpiryOrder Tm) (ca : Params)
    (is : List UIn) :
    let n := ((ueLink kind cg ord ca).run (ueLink kind cg ord ca).init is).1
    (n.sentBA.map (respN .ueContextResume)).sum ≤ (n.recvAB.map (reqN .ueContextResume)).sum ∧
    (n.recvAB.map (reqN .ueContextResume)).sum ≤ (n.sentAB.map (reqN .ueContextResume)).sum :=
  net_amf_acc kind cg ord ca .ueContextResume pendRes rfl
    (fun s i => by
      cases i with
      | inl m => simpa [amf] using amfRecv_res_acc ca s m
      | inr e => simpa [amf] using amfEnv_res_acc s e) is

/-- MT COMMUNICATION HANDLING (answered by the AMF). -/
@[req "REQ-38413-8.3.13.3-001"]
theorem net_mt (kind : LinkKind) (cg : GnbCfg) (ord : ExpiryOrder Tm) (ca : Params)
    (is : List UIn) :
    let n := ((ueLink kind cg ord ca).run (ueLink kind cg ord ca).init is).1
    (n.sentBA.map (respN .mtCommunicationHandling)).sum ≤ (n.recvAB.map (reqN .mtCommunicationHandling)).sum ∧
    (n.recvAB.map (reqN .mtCommunicationHandling)).sum ≤ (n.sentAB.map (reqN .mtCommunicationHandling)).sum :=
  net_amf_acc kind cg ord ca .mtCommunicationHandling pendMt rfl
    (fun s i => by
      cases i with
      | inl m => simpa [amf] using amfRecv_mt_acc ca s m
      | inr e => simpa [amf] using amfEnv_mt_acc s e) is

end FiveGLean.TS38413.Composition.UeCtx
