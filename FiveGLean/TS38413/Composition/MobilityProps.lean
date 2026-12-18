/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38413.Composition.Mobility

/-!
# End-to-end properties of the connected mobility machines

* `acc_run`: over every schedule, the number of answers accepted by the source NG-RAN node
  (HANDOVER COMMAND or HANDOVER PREPARATION FAILURE) plus the number of preparations still waiting
  for the answer is at most the number of HANDOVER REQUIRED messages sent. So an answer is accepted
  at most once per request, and never without a request. The timers are covered: the expiry of
  `TNGRELOCprep` moves the source role from `preparing` to `cancelling`
  (`prepExpiry_cancelling`), where answers are ignored (`srcCommand_cancelling`,
  `srcPrepFailure_cancelling`), and a clock tick never accepts an answer (`expiries_acc`).
-/

namespace FiveGLean.TS38413.Composition.Mob

open FiveGLean.Core FiveGLean.TS38413 FiveGLean.TS38413.Mobility

/-- An output of the NG-RAN node to its environment that accepts an answer of the AMF. -/
def isAccOut : GnbOut ⊕ AmfOut → Bool
  | .inl (.handoverCommand ..) => true
  | .inl (.preparationFailed ..) => true
  | _ => false

def accOutCnt (os : List (GnbOut ⊕ AmfOut)) : Nat := os.countP isAccOut

theorem accOutCnt_nil : accOutCnt [] = 0 := rfl

theorem accOutCnt_append (a b : List (GnbOut ⊕ AmfOut)) :
    accOutCnt (a ++ b) = accOutCnt a + accOutCnt b := by
  simp [accOutCnt, List.countP_append]

theorem accOutCnt_inl (os : List (NgMsg ⊕ GnbOut)) :
    accOutCnt ((envOuts os).map .inl) = accCnt os := by
  induction os with
  | nil => rfl
  | cons x xs ih =>
    rcases x with m | o
    · simpa [envOuts, accCnt_cons, isAcc] using ih
    · simp only [envOuts, List.filterMap_cons] at ih ⊢
      simp only [List.map_cons, accOutCnt, List.countP_cons] at ih ⊢
      rw [accCnt_cons]
      cases o <;> simp_all [isAcc, isAccOut] <;> omega

theorem accOutCnt_inr (os : List (NgMsg ⊕ AmfOut)) :
    accOutCnt ((envOuts os).map .inr) = 0 := by
  unfold accOutCnt
  apply List.countP_eq_zero.mpr
  intro x hx
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
  simp [isAccOut]

theorem gPeer_acc (cfg : Cfg) (A R : Nat) (ord : ExpiryOrder GTimer) (st : TState GnbState GTimer)
    (i : NgMsg ⊕ TInput GnbEnv) :
    GAcc st.st ((gPeer cfg A R ord).step st i).1.st ((gPeer cfg A R ord).step st i).2 := by
  rcases i with m | e
  · have := onMsg_acc cfg st.st m
    simp only [gPeer, Machine.comap, gnb, gnbInput, TimedMachine.toMachine, TimedMachine.handleEvent,
      TimedMachine.react, gnbT, gnbHandle]
    exact this
  · rcases e with e | _
    · have := onEnv_acc cfg st.st e
      simp only [gPeer, Machine.comap, gnb, gnbInput, TimedMachine.toMachine, TimedMachine.handleEvent,
        TimedMachine.react, gnbT, gnbHandle]
      exact this
    · have h := expiries_acc cfg A R (st.timers.tick ord st.now).2
        { st with timers := (st.timers.tick ord st.now).1, now := st.now + 1 } []
      simp only [gPeer, Machine.comap, gnb, gnbInput, TimedMachine.toMachine,
        TimedMachine.handleExpiries]
      exact h.gacc

/-- One step: accepted answers, plus the preparations still waiting, are paid by the HANDOVER
REQUIRED sent. -/
theorem acc_step (kind : LinkKind) (cg ca : Cfg) (A R P : Nat) (ord : ExpiryOrder GTimer)
    (n : MobNet) (i : MobInput) :
    let r := (mobLink kind cg ca A R P ord).step n i
    accOutCnt r.2 + gPrep r.1.a.st.src + cnt qReq n.sentAB ≤
      gPrep n.a.st.src + cnt qReq r.1.sentAB := by
  intro r
  cases i with
  | envA e =>
    have g := (gPeer_acc cg A R ord n.a (.inr e)).pot
    simp only [r, mobLink, Machine.connect, accOutCnt_inl, cnt, List.countP_append, peerMsgs_eq]
    simp only [cnt] at g
    omega
  | envB e =>
    simp only [r, mobLink, Machine.connect, accOutCnt_inr, cnt]
    omega
  | deliverAB =>
    simp only [r, mobLink, Machine.connect]
    cases n.ab <;> simp [accOutCnt_inr, accOutCnt_nil, cnt, List.countP_append]
  | deliverBA =>
    simp only [r, mobLink, Machine.connect]
    cases hb : n.ba with
    | nil => simp [accOutCnt_nil, cnt]
    | cons x rest =>
      have g := (gPeer_acc cg A R ord n.a (.inl x)).pot
      simp only [accOutCnt_inl, cnt, List.countP_append, peerMsgs_eq]
      simp only [cnt] at g
      omega
  | loseAB => cases kind <;> simp [r, mobLink, Machine.connect, accOutCnt_nil, cnt]
  | loseBA => cases kind <;> simp [r, mobLink, Machine.connect, accOutCnt_nil, cnt]

theorem acc_run (kind : LinkKind) (cg ca : Cfg) (A R P : Nat) (ord : ExpiryOrder GTimer)
    (is : List MobInput) (n : MobNet) :
    let r := (mobLink kind cg ca A R P ord).run n is
    accOutCnt r.2 + gPrep r.1.a.st.src + cnt qReq n.sentAB ≤
      gPrep n.a.st.src + cnt qReq r.1.sentAB := by
  induction is generalizing n with
  | nil => simp [Machine.run, accOutCnt_nil]
  | cons i is ih =>
    simp only [Machine.run, accOutCnt_append]
    have h1 := acc_step kind cg ca A R P ord n i
    have h2 := ih ((mobLink kind cg ca A R P ord).step n i).1
    simp only at h1 h2 ⊢
    omega

/-- Over every schedule, ticks and timer expiry orders included: the number of answers accepted by
the source NG-RAN node is at most the number of HANDOVER REQUIRED messages it sent. -/
theorem accepted_le_required (kind : LinkKind) (cg ca : Cfg) (A R P : Nat)
    (ord : ExpiryOrder GTimer) (is : List MobInput) :
    accOutCnt ((mobLink kind cg ca A R P ord).run (mobLink kind cg ca A R P ord).init is).2 ≤
      cnt qReq ((mobLink kind cg ca A R P ord).run (mobLink kind cg ca A R P ord).init is).1.sentAB := by
  have := acc_run kind cg ca A R P ord is (mobLink kind cg ca A R P ord).init
  simp only at this
  have h0 : gPrep (mobLink kind cg ca A R P ord).init.a.st.src = 0 := rfl
  have h1 : cnt qReq (mobLink kind cg ca A R P ord).init.sentAB = 0 := rfl
  omega

/-! ### Pair consistency and request/response matching (corollaries of `MobInv`) -/

/-- **UE NGAP ID pair consistency.** After every schedule (reliable or lossy link, all environment
inputs, ticks and expiry orders), every message of the source connection (HANDOVER REQUIRED,
CANCEL, UPLINK RAN STATUS TRANSFER, HANDOVER NOTIFY... of the source; HANDOVER COMMAND, PREPARATION
FAILURE, CANCEL ACKNOWLEDGE, DOWNLINK status transfer of the source) that is in flight or was
delivered, in either direction, carries the pair `(A, R)` of the connection; the pair stored at the
AMF and at the NG-RAN node for the source role are `(A, R)`; the target and the path switch pair
known to the AMF are known to the NG-RAN node (the converse is false while the acknowledge is in
flight or lost, see `Composition/MobilityTests`). -/
theorem pair_consistency (kind : LinkKind) (cg ca : Cfg) (A R P : Nat) (ord : ExpiryOrder GTimer)
    (is : List MobInput) :
    let n := ((mobLink kind cg ca A R P ord).run (mobLink kind cg ca A R P ord).init is).1
    (∀ m ∈ n.ab ++ n.recvAB, qSrc m = true → HasIds A R m) ∧
    (∀ m ∈ n.ba ++ n.recvBA, pSrc m = true → HasIds A R m) ∧
    (n.a.st.srcAmf = A ∧ n.a.st.srcRan = R ∧ n.b.amf = A ∧ n.b.ran = R) ∧
    (∀ x r, (n.b.tgt = .acked x r ∨ n.b.tgt = .notified x r) →
      ∃ f, n.a.st.tgt.prepared? = some (x, r, f)) ∧
    (∀ x r, n.a.st.ps = .done x r → n.b.ps = .done x r) := by
  intro n
  have h := mobInv_run kind cg ca A R P ord is
  refine ⟨?_, ?_, h.inv.ids, h.inv.agreeT, h.inv.agreeP⟩
  · intro m hm hq
    rcases List.mem_append.mp hm with hm | hm
    · exact h.inv.srcAB m (h.abSent m hm) hq
    · exact h.inv.srcAB m (h.inv.recvAB m hm) hq
  · intro m hm hq
    rcases List.mem_append.mp hm with hm | hm
    · exact h.inv.srcBA m (h.baSent m hm) hq
    · exact h.inv.srcBA m (h.inv.recvBA m hm) hq

/-- **Requests precede responses, exactly once.** After every schedule, the HANDOVER COMMANDs and
HANDOVER PREPARATION FAILUREs the AMF sent do not outnumber the HANDOVER REQUIREDs of the
connection it received; the HANDOVER CANCEL ACKNOWLEDGEs do not outnumber the HANDOVER CANCELs
received; the path switch answers do not outnumber the PATH SWITCH REQUESTs received; and the
HANDOVER REQUEST ACKNOWLEDGE/FAILURE sent by the target do not outnumber the HANDOVER REQUESTs
it received. -/
theorem responses_le_requests (kind : LinkKind) (cg ca : Cfg) (A R P : Nat)
    (ord : ExpiryOrder GTimer) (is : List MobInput) :
    let n := ((mobLink kind cg ca A R P ord).run (mobLink kind cg ca A R P ord).init is).1
    cnt pCmdPf n.sentBA ≤ cnt (reqIds A R) n.recvAB ∧
    cnt pCancelAck n.sentBA ≤ cnt (cancelIds A R) n.recvAB ∧
    cnt pPsResp n.sentBA ≤ cnt qPsReq n.recvAB ∧
    cnt qResp n.sentAB ≤ cnt pHR n.recvBA := by
  intro n
  simp only [n]
  have h := (mobInv_run kind cg ca A R P ord is).inv
  refine ⟨?_, h.c3, ?_, ?_⟩
  · have := h.c2; omega
  · have := h.c4; omega
  · have := h.c1; omega

/-- Existence form: a HANDOVER COMMAND or HANDOVER PREPARATION FAILURE of the AMF is preceded by a
delivered HANDOVER REQUIRED of the connection. -/
theorem response_has_request (kind : LinkKind) (cg ca : Cfg) (A R P : Nat)
    (ord : ExpiryOrder GTimer) (is : List MobInput) :
    let n := ((mobLink kind cg ca A R P ord).run (mobLink kind cg ca A R P ord).init is).1
    ∀ m ∈ n.sentBA, pCmdPf m = true → ∃ q ∈ n.recvAB, reqIds A R q = true := by
  intro n m hm hp
  have := (responses_le_requests kind cg ca A R P ord is).1
  have hpos : 0 < cnt pCmdPf n.sentBA := List.countP_pos_iff.mpr ⟨m, hm, hp⟩
  have := List.countP_pos_iff.mp (Nat.lt_of_lt_of_le hpos this)
  obtain ⟨q, hq, hq2⟩ := this
  exact ⟨q, hq, hq2⟩

end FiveGLean.TS38413.Composition.Mob
