/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38413.Mobility.Theorems

/-!
# One step of the mobility machines, as facts for the composition proofs

The NG-RAN node (`Mobility.gnb`) and the AMF (`Mobility.amf`) of the mobility group are analysed
one handler at a time. For each reaction the lemmas of this file state what the end-to-end
invariant of `Composition/Mobility.lean` needs: the classes of the messages the step emits, the
UE NGAP ID pairs they carry, how the roles move, and how many answers a step may emit per request
consumed. Everything is proved on the real handlers, for every configuration.
-/

namespace FiveGLean.TS38413.Composition.Mob

open FiveGLean.Core FiveGLean.ASN1 FiveGLean.TS38413 FiveGLean.TS38413.Mobility

/-! ## Message classes -/

/-- The message belongs to the elementary procedure `ep` and has kind `k`. -/
def Cls (ep : EP) (k : MsgKind) (m : NgMsg) : Bool := decide (m.ep = ep ∧ m.kind = k)

/-- HANDOVER REQUIRED. -/
def qReq := Cls .handoverPreparation .initiating
/-- HANDOVER CANCEL. -/
def qCancel := Cls .handoverCancel .initiating
/-- UPLINK RAN STATUS TRANSFER or UPLINK RAN EARLY STATUS TRANSFER. -/
def qUl (m : NgMsg) : Bool :=
  Cls .uplinkRANStatusTransfer .initiating m || Cls .uplinkRANEarlyStatusTransfer .initiating m
/-- Messages of the source connection sent by the NG-RAN node. -/
def qSrc (m : NgMsg) : Bool := qReq m || qCancel m || qUl m
/-- HANDOVER REQUEST ACKNOWLEDGE. -/
def qAck := Cls .handoverResourceAllocation .successful
/-- HANDOVER FAILURE. -/
def qFail := Cls .handoverResourceAllocation .unsuccessful
/-- The answers of the target to a HANDOVER REQUEST. -/
def qResp (m : NgMsg) : Bool := qAck m || qFail m
/-- HANDOVER NOTIFY. -/
def qNotify := Cls .handoverNotification .initiating
/-- PATH SWITCH REQUEST. -/
def qPsReq := Cls .pathSwitchRequest .initiating
/-- RRC INACTIVE TRANSITION REPORT. -/
def qRep := Cls .rrcInactiveTransitionReport .initiating

/-- HANDOVER COMMAND or HANDOVER PREPARATION FAILURE. -/
def pCmdPf (m : NgMsg) : Bool :=
  Cls .handoverPreparation .successful m || Cls .handoverPreparation .unsuccessful m
/-- HANDOVER CANCEL ACKNOWLEDGE. -/
def pCancelAck := Cls .handoverCancel .successful
/-- HANDOVER SUCCESS. -/
def pSuccess := Cls .handoverSuccess .initiating
/-- Messages of the source connection sent by the AMF. -/
def pSrc (m : NgMsg) : Bool := pCmdPf m || pCancelAck m || pSuccess m
/-- HANDOVER REQUEST. -/
def pHR := Cls .handoverResourceAllocation .initiating
/-- DOWNLINK RAN STATUS TRANSFER or DOWNLINK RAN EARLY STATUS TRANSFER. -/
def pDl (m : NgMsg) : Bool :=
  Cls .downlinkRANStatusTransfer .initiating m || Cls .downlinkRANEarlyStatusTransfer .initiating m
/-- PATH SWITCH REQUEST ACKNOWLEDGE. -/
def pPsAck := Cls .pathSwitchRequest .successful
/-- PATH SWITCH REQUEST FAILURE. -/
def pPsFail := Cls .pathSwitchRequest .unsuccessful
/-- The answers to a PATH SWITCH REQUEST. -/
def pPsResp (m : NgMsg) : Bool := pPsAck m || pPsFail m

theorem Cls_mkMsg (ep : EP) (k : MsgKind) (ies : List NgIE) : Cls ep k (mkMsg ep k ies) = true := by
  simp [Cls, mkMsg]

theorem Cls_ne {ep ep' : EP} {k k' : MsgKind} (m : NgMsg) (h : Cls ep k m = true)
    (hne : ep ≠ ep' ∨ k ≠ k') : Cls ep' k' m = false := by
  simp only [Cls, decide_eq_true_eq] at h
  simp only [Cls, decide_eq_false_iff_not]
  rintro ⟨h1, h2⟩
  rcases hne with hne | hne
  · exact hne (h.1.symm.trans h1)
  · exact hne (h.2.symm.trans h2)

/-- Number of elements of a list satisfying a predicate, as used for the counts of the logs. -/
abbrev cnt (p : NgMsg → Bool) (l : List NgMsg) : Nat := l.countP p

/-- `1` when the AMF is in `required` state. -/
def aReq : ASrc → Nat
  | .required _ => 1
  | _ => 0

/-- `1` when the AMF is in `switching` state. -/
def aSw : APs → Nat
  | .switching .. => 1
  | _ => 0

/-- `1` when the NG-RAN node is in `allocating` state. -/
def gAlloc : TgtSt → Nat
  | .allocating .. => 1
  | _ => 0

/-- The indicator of a Boolean. -/
def ind (b : Bool) : Nat := if b then 1 else 0

/-! ## The AMF -/

/-- What the composition needs to know about one reaction of the AMF to an input `x`, which sent
the messages `ms` and moved from `s` to `s'`. -/
structure AFacts (s s' : AmfState) (x : NgMsg ⊕ AmfEnv) (ms : List NgMsg) : Prop where
  /-- The identifiers of the source connection never change. -/
  ids : s'.amf = s.amf ∧ s'.ran = s.ran
  /-- Messages of the source connection carry its pair. -/
  src : ∀ o ∈ ms, pSrc o = true → HasIds s.amf s.ran o
  /-- A downlink status transfer carries the pair of the prepared target connection. -/
  dl : ∀ o ∈ ms, pDl o = true → ∃ a r, (s.tgt = .acked a r ∨ s.tgt = .notified a r) ∧ HasIds a r o
  /-- A path switch acknowledge carries the pair that the AMF records. -/
  psAck : ∀ o ∈ ms, pPsAck o = true → ∃ a r, s'.ps = .done a r ∧ HasIds a r o
  /-- The target connection is only created by an acknowledge carrying its pair, and kept. -/
  tgtNew : ∀ a r, (s'.tgt = .acked a r ∨ s'.tgt = .notified a r) →
    (s.tgt = .acked a r ∨ s.tgt = .notified a r) ∨ ∃ m, x = .inl m ∧ qAck m = true ∧ HasIds a r m
  tgtKeep : ∀ a r, (s.tgt = .acked a r ∨ s.tgt = .notified a r) →
    (s'.tgt = .acked a r ∨ s'.tgt = .notified a r)
  /-- The path switch connection is kept. -/
  psKeep : ∀ a r, s.ps = .done a r → s'.ps = .done a r
  /-- At most one answer to a HANDOVER REQUIRED per request consumed. -/
  c2 : cnt pCmdPf ms + aReq s'.src ≤ aReq s.src +
    (match x with | .inl m => ind (qReq m && s.srcIds m) | .inr _ => 0)
  /-- At most one acknowledge per HANDOVER CANCEL received. -/
  c3 : cnt pCancelAck ms ≤ (match x with | .inl m => ind (qCancel m && s.srcIds m) | .inr _ => 0)
  /-- At most one answer to a PATH SWITCH REQUEST per request consumed. -/
  c4 : cnt pPsResp ms + aSw s'.ps ≤ aSw s.ps +
    (match x with | .inl m => ind (qPsReq m) | .inr _ => 0)
  /-- The AMF sends a HANDOVER REQUEST only from its environment and in `idle` target state. -/
  hr : ∀ o ∈ ms, pHR o = true → (∃ e, x = .inr e) ∧ s.tgt = .idle


/-! ## The messages built by the handlers: procedure, kind and identifiers -/

section Builders

attribute [local simp] HasIds mkMsg idIes ie idAMFUENGAPID idRANUENGAPID Val.nat?

@[simp] theorem ep_cancelAck (a r) : (mkHandoverCancelAcknowledge a r).ep = .handoverCancel := rfl
@[simp] theorem kind_cancelAck (a r) : (mkHandoverCancelAcknowledge a r).kind = .successful := rfl
theorem ids_cancelAck (a r) : HasIds a r (mkHandoverCancelAcknowledge a r) := by
  simp [mkHandoverCancelAcknowledge]

@[simp] theorem ep_success (a r) : (mkHandoverSuccess a r).ep = .handoverSuccess := rfl
@[simp] theorem kind_success (a r) : (mkHandoverSuccess a r).kind = .initiating := rfl
theorem ids_success (a r) : HasIds a r (mkHandoverSuccess a r) := by simp [mkHandoverSuccess]

@[simp] theorem ep_command (a r t n h l c d) :
    (mkHandoverCommand a r t n h l c d).ep = .handoverPreparation := rfl
@[simp] theorem kind_command (a r t n h l c d) :
    (mkHandoverCommand a r t n h l c d).kind = .successful := rfl

@[simp] theorem ep_prepFail (a r c k) : (mkHandoverPreparationFailure a r c k).ep = .handoverPreparation := rfl
@[simp] theorem kind_prepFail (a r c k) : (mkHandoverPreparationFailure a r c k).kind = .unsuccessful := rfl

@[simp] theorem ep_dlStatus (a r c) : (mkDownlinkRANStatusTransfer a r c).ep = .downlinkRANStatusTransfer := rfl
@[simp] theorem kind_dlStatus (a r c) : (mkDownlinkRANStatusTransfer a r c).kind = .initiating := rfl
theorem ids_dlStatus (a r c) : HasIds a r (mkDownlinkRANStatusTransfer a r c) := by
  simp [mkDownlinkRANStatusTransfer]
@[simp] theorem ep_dlEarly (a r c) :
    (mkDownlinkRANEarlyStatusTransfer a r c).ep = .downlinkRANEarlyStatusTransfer := rfl
@[simp] theorem kind_dlEarly (a r c) : (mkDownlinkRANEarlyStatusTransfer a r c).kind = .initiating := rfl
theorem ids_dlEarly (a r c) : HasIds a r (mkDownlinkRANEarlyStatusTransfer a r c) := by
  simp [mkDownlinkRANEarlyStatusTransfer]

@[simp] theorem ep_request (a c) : (mkHandoverRequest a c).ep = .handoverResourceAllocation := rfl
@[simp] theorem kind_request (a c) : (mkHandoverRequest a c).kind = .initiating := rfl
theorem amf_request (a c) : (mkHandoverRequest a c).amfUeId = some a := by
  simp [mkHandoverRequest, mkMsg, inSetOrder, handoverRequestOrder, ie, idAMFUENGAPID, idHandoverType,
    idCause, Val.nat?, List.filter_cons]

@[simp] theorem ep_psAck (a r s n sw rl e) :
    (mkPathSwitchRequestAcknowledge a r s n sw rl e).ep = .pathSwitchRequest := rfl
@[simp] theorem kind_psAck (a r s n sw rl e) :
    (mkPathSwitchRequestAcknowledge a r s n sw rl e).kind = .successful := rfl
theorem ids_psAck (a r s n sw rl e) : HasIds a r (mkPathSwitchRequestAcknowledge a r s n sw rl e) := by
  simp only [mkPathSwitchRequestAcknowledge, List.append_assoc]; exact mkMsg_ordered_idIes _ _ _ _ _ _
@[simp] theorem ep_psFail (a r rl) : (mkPathSwitchRequestFailure a r rl).ep = .pathSwitchRequest := rfl
@[simp] theorem kind_psFail (a r rl) : (mkPathSwitchRequestFailure a r rl).kind = .unsuccessful := rfl
theorem ids_psFail (a r rl) : HasIds a r (mkPathSwitchRequestFailure a r rl) := by
  simp [mkPathSwitchRequestFailure]

theorem ids_command (a r t n h l c d) : HasIds a r (mkHandoverCommand a r t n h l c d) := by
  simp only [mkHandoverCommand, List.append_assoc]; exact mkMsg_idIes _ _ _ _ _ _
theorem ids_prepFail (a r c k) : HasIds a r (mkHandoverPreparationFailure a r c k) := by
  simp only [mkHandoverPreparationFailure, List.append_assoc]; exact mkMsg_idIes _ _ _ _ _ _

end Builders

/-- Close the goals of an `AFacts` for a concrete reaction. -/
macro "afacts" : tactic =>
  `(tactic| (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp_all [msgsOf, aign, Cls, pSrc, pCmdPf, pCancelAck, pSuccess, pDl, pPsAck, pPsFail, pPsResp,
      pHR, qReq, qCancel, qPsReq, qAck, ind, aReq, aSw, cnt, List.countP_cons,
      ids_cancelAck, ids_success, ids_dlStatus, ids_dlEarly, ids_psAck, ids_psFail, ids_command,
      ids_prepFail]))

theorem msgsOf_map_inr {α β : Type} (f : α → β) (l : List α) :
    msgsOf (l.map fun d => (Sum.inr (f d) : NgMsg ⊕ β)) = [] := by
  simp [msgsOf, List.filterMap_map, Function.comp_def]

theorem aRequired_msgs (cfg : Cfg) (s : AmfState) (m : NgMsg) : msgsOf (aRequired cfg s m).2 = [] := by
  unfold aRequired
  split <;> (try split) <;> (try split) <;>
    simp only [aign, msgsOf, coreDirs, amfDirs, List.filterMap_append, List.filterMap_cons, List.filterMap_nil] <;>
    (try split) <;>
    simp [List.filterMap_append, List.filterMap_map, Function.comp_def]

theorem aCancel_facts (s : AmfState) (m : NgMsg) (hq : qCancel m = true) :
    AFacts s (aCancel s m).1 (.inl m) (msgsOf (aCancel s m).2) := by
  simp only [qCancel, Cls, decide_eq_true_eq] at hq
  obtain ⟨h1, h2⟩ := hq
  unfold aCancel
  by_cases h : s.srcIds m = true
  · rcases hs : s.src with _ | _ | _ <;> simp only [h, aign] <;> afacts
  · simp only [h, aign]; afacts

theorem aRequired_facts (cfg : Cfg) (s : AmfState) (m : NgMsg) (hq : qReq m = true) :
    AFacts s (aRequired cfg s m).1 (.inl m) (msgsOf (aRequired cfg s m).2) := by
  simp only [qReq, Cls, decide_eq_true_eq] at hq
  obtain ⟨h1, h2⟩ := hq
  rw [aRequired_msgs]
  unfold aRequired
  by_cases h : s.srcIds m = true
  · rcases hs : s.src with _ | _ | _ <;> simp only [Bool.not_eq_true', h, aign] <;> afacts
  · simp only [Bool.not_eq_true', h, aign]; afacts

theorem aPrepared_facts (s : AmfState) (c : HoCmd) (e : AmfEnv) :
    AFacts s (aPrepared s c).1 (.inr e) (msgsOf (aPrepared s c).2) := by
  unfold aPrepared
  rcases hs : s.src with _ | _ | _ <;> simp only [aign] <;> afacts

theorem aPrepareFailed_facts (s : AmfState) (c : Cause) (k : Option (List UInt8)) (e : AmfEnv) :
    AFacts s (aPrepareFailed s c k).1 (.inr e) (msgsOf (aPrepareFailed s c k).2) := by
  unfold aPrepareFailed
  rcases hs : s.src with _ | _ | _ <;> simp only [aign] <;> afacts

theorem aSendSuccess_facts (s : AmfState) (e : AmfEnv) :
    AFacts s (aSendSuccess s).1 (.inr e) (msgsOf (aSendSuccess s).2) := by
  unfold aSendSuccess
  rcases hs : s.src with _ | _ | _ <;> simp only [aign] <;> afacts

theorem aRequest_facts (s : AmfState) (a : Nat) (c : HoRequestContent) (e : AmfEnv) :
    AFacts s (aRequest s a c).1 (.inr e) (msgsOf (aRequest s a c).2) := by
  unfold aRequest
  rcases hs : s.tgt with _ | _ | _ | _ <;> simp only [aign] <;> afacts

theorem aSendStatus_facts (s : AmfState) (c : Val) (early : Bool) (e : AmfEnv) :
    AFacts s (aSendStatus s c early).1 (.inr e) (msgsOf (aSendStatus s c early).2) := by
  unfold aSendStatus
  rcases hs : s.tgt with _ | _ | ⟨a, r⟩ | ⟨a, r⟩ <;> simp only [aign] <;> cases early <;> afacts <;> first | exact ⟨_, _, ⟨rfl, rfl⟩, ids_dlStatus _ _ _⟩ | exact ⟨_, _, ⟨rfl, rfl⟩, ids_dlEarly _ _ _⟩

theorem aPsResult_facts (s : AmfState) (r : PsResult) (e : AmfEnv) :
    AFacts s (aPsResult s r).1 (.inr e) (msgsOf (aPsResult s r).2) := by
  unfold aPsResult
  rcases hs : s.ps with _ | ⟨ran, n⟩ | _ <;> simp only [aign] <;> (try split) <;> afacts <;>
    exact ⟨_, _, ⟨rfl, rfl⟩, ids_psAck _ _ _ _ _ _ _⟩

theorem aStatus_facts (s : AmfState) (m : NgMsg) (early : Bool) :
    AFacts s (aStatus s m early).1 (.inl m) (msgsOf (aStatus s m early).2) := by
  have h1 : (aStatus s m early).1 = s := by
    unfold aStatus; split <;> (try split) <;> simp [aign]
  have h2 : msgsOf (aStatus s m early).2 = [] := by
    unfold aStatus; split <;> (try split) <;> simp [aign, msgsOf]
  rw [h1, h2]; afacts

theorem aAck_facts (cfg : Cfg) (s : AmfState) (m : NgMsg) (hq : qAck m = true) :
    AFacts s (aAck cfg s m).1 (.inl m) (msgsOf (aAck cfg s m).2) := by
  have hmsgs : msgsOf (aAck cfg s m).2 = [] := by
    unfold aAck
    split <;> (try split) <;> simp [aign, msgsOf, coreDirs] <;> (try split) <;> simp <;>
      (try (intro a ha; rcases ha with ⟨x, _, rfl⟩ | ⟨x, _, rfl⟩ <;> rfl)) <;>
      (intro a ha; simp only [amfDirs, List.mem_map] at ha; obtain ⟨x, _, rfl⟩ := ha; rfl)
  rw [hmsgs]
  simp only [qAck, Cls, decide_eq_true_eq] at hq
  obtain ⟨h1, h2⟩ := hq
  unfold aAck
  split <;> (try split) <;> simp only [aign] <;> afacts <;> exact ⟨by assumption, by assumption⟩

theorem aFailure_facts (s : AmfState) (m : NgMsg) :
    AFacts s (aFailure s m).1 (.inl m) (msgsOf (aFailure s m).2) := by
  unfold aFailure
  rcases hs : s.tgt with _ | _ | _ | _ <;> simp only [aign] <;> (try split) <;> afacts

theorem aNotify_facts (cfg : Cfg) (s : AmfState) (m : NgMsg) :
    AFacts s (aNotify cfg s m).1 (.inl m) (msgsOf (aNotify cfg s m).2) := by
  have hm : msgsOf (aNotify cfg s m).2 = [] := by
    unfold aNotify
    split <;> (try split) <;> simp [aign, msgsOf] <;> (try split) <;> (try simp) <;> (try (intro a _ _ h; subst h; rfl))
  rw [hm]
  unfold aNotify
  rcases hs : s.tgt with _ | _ | _ | _ <;> simp only [aign] <;> (try split) <;> afacts

theorem aPathSwitch_facts (cfg : Cfg) (s : AmfState) (m : NgMsg) (hq : qPsReq m = true) :
    AFacts s (aPathSwitch cfg s m).1 (.inl m) (msgsOf (aPathSwitch cfg s m).2) := by
  simp only [qPsReq, Cls, decide_eq_true_eq] at hq
  obtain ⟨h1, h2⟩ := hq
  unfold aPathSwitch
  split
  · dsimp only
    split
    · simp only [msgsOf]; afacts
    · have hm : ∀ (a : List (NgMsg ⊕ AmfOut)), (∀ x ∈ a, ∃ o, x = Sum.inr o) → msgsOf a = [] := by
        intro a ha
        apply List.filterMap_eq_nil_iff.mpr
        intro x hx
        obtain ⟨o, rfl⟩ := ha x hx
        rfl
      have hmm : msgsOf (([Sum.inr (AmfOut.pathSwitchRequested m)] ++
          (if (((List.map (fun x ↦ x.fst) (m.pduList idPDUSessionResourceToBeSwitchedDLList)).contains noPduSessionId &&
                  cfg.ueIsIabMt && cfg.supports "psIabNoPdu") = true) then [Sum.inr AmfOut.noPduSession]
           else [Sum.inr (AmfOut.transferToSmf (List.map (fun x ↦ x.fst) (m.pduList idPDUSessionResourceToBeSwitchedDLList)))])) ++
          [Sum.inr AmfOut.deactivateMtCommunication] ++
          (if (((List.map (fun x ↦ x.fst) (m.pduList idPDUSessionResourceToBeSwitchedDLList)).contains noPduSessionId &&
                  cfg.ueIsIabMt && cfg.supports "psIabNoPdu") = true) then amfDirs cfg pathSwitchRequestRules m
           else coreDirs cfg pathSwitchRequestRules m) : List (NgMsg ⊕ AmfOut)) = [] := by
        apply hm
        intro x hx
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with ((hx | hx) | hx) | hx
        · exact ⟨_, hx⟩
        · split at hx
          · simp at hx; exact ⟨_, hx⟩
          · simp at hx; exact ⟨_, hx⟩
        · exact ⟨_, hx⟩
        · split at hx
          · simp [amfDirs] at hx; obtain ⟨d, _, rfl⟩ := hx; exact ⟨_, rfl⟩
          · simp [coreDirs] at hx
            rcases hx with ⟨d, _, rfl⟩ | ⟨d, _, rfl⟩ <;> exact ⟨_, rfl⟩
      simp only [msgsOf] at hmm ⊢
      rw [hmm]
      afacts
  · simp only [aign]; afacts

theorem aOnMsg_facts (cfg : Cfg) (s : AmfState) (m : NgMsg) :
    AFacts s (aOnMsg cfg s m).1 (.inl m) (msgsOf (aOnMsg cfg s m).2) := by
  unfold aOnMsg
  split
  · exact aRequired_facts cfg s m (by simp [qReq, Cls, *])
  · exact aCancel_facts s m (by simp [qCancel, Cls, *])
  · exact aStatus_facts s m false
  · exact aStatus_facts s m true
  · exact aAck_facts cfg s m (by simp [qAck, Cls, *])
  · exact aFailure_facts s m
  · exact aNotify_facts cfg s m
  · exact aPathSwitch_facts cfg s m (by simp [qPsReq, Cls, *])
  · simp only [aign]; afacts

theorem aOnEnv_facts (s : AmfState) (e : AmfEnv) :
    AFacts s (aOnEnv s e).1 (.inr e) (msgsOf (aOnEnv s e).2) := by
  cases e with
  | handoverPrepared c => exact aPrepared_facts s c _
  | handoverPrepareFailed c k => exact aPrepareFailed_facts s c k _
  | requestHandover a c => exact aRequest_facts s a c _
  | sendDlStatus c => exact aSendStatus_facts s c false _
  | sendDlEarlyStatus c => exact aSendStatus_facts s c true _
  | sendHandoverSuccess => exact aSendSuccess_facts s _
  | pathSwitchResult r => exact aPsResult_facts s r _
  | noop => simp only [aOnEnv]; afacts

/-! ## The NG-RAN node -/

section GBuilders

attribute [local simp] HasIds mkMsg idIes ie idAMFUENGAPID idRANUENGAPID Val.nat?

@[simp] theorem ep_required (a r t c ti d s k) :
    (mkHandoverRequired a r t c ti d s k).ep = .handoverPreparation := rfl
@[simp] theorem kind_required (a r t c ti d s k) :
    (mkHandoverRequired a r t c ti d s k).kind = .initiating := rfl
theorem ids_required (a r t c ti d s k) : HasIds a r (mkHandoverRequired a r t c ti d s k) := by
  simp only [mkHandoverRequired, List.append_assoc]; exact mkMsg_idIes _ _ _ _ _ _

@[simp] theorem ep_cancel (a r c) : (mkHandoverCancel a r c).ep = .handoverCancel := rfl
@[simp] theorem kind_cancel (a r c) : (mkHandoverCancel a r c).kind = .initiating := rfl
theorem ids_cancel (a r c) : HasIds a r (mkHandoverCancel a r c) := by simp [mkHandoverCancel]

@[simp] theorem ep_ulStatus (a r c) : (mkUplinkRANStatusTransfer a r c).ep = .uplinkRANStatusTransfer := rfl
@[simp] theorem kind_ulStatus (a r c) : (mkUplinkRANStatusTransfer a r c).kind = .initiating := rfl
theorem ids_ulStatus (a r c) : HasIds a r (mkUplinkRANStatusTransfer a r c) := by
  simp [mkUplinkRANStatusTransfer]
@[simp] theorem ep_ulEarly (a r c) :
    (mkUplinkRANEarlyStatusTransfer a r c).ep = .uplinkRANEarlyStatusTransfer := rfl
@[simp] theorem kind_ulEarly (a r c) : (mkUplinkRANEarlyStatusTransfer a r c).kind = .initiating := rfl
theorem ids_ulEarly (a r c) : HasIds a r (mkUplinkRANEarlyStatusTransfer a r c) := by
  simp [mkUplinkRANEarlyStatusTransfer]

@[simp] theorem ep_hoAck (a r ad f c e) :
    (mkHandoverRequestAcknowledge a r ad f c e).ep = .handoverResourceAllocation := rfl
@[simp] theorem kind_hoAck (a r ad f c e) :
    (mkHandoverRequestAcknowledge a r ad f c e).kind = .successful := rfl
theorem ids_hoAck (a r ad f c e) : HasIds a r (mkHandoverRequestAcknowledge a r ad f c e) := by
  simp only [mkHandoverRequestAcknowledge, List.append_assoc]; exact mkMsg_idIes _ _ _ _ _ _

@[simp] theorem ep_hoFail (a c k) : (mkHandoverFailure a c k).ep = .handoverResourceAllocation := rfl
@[simp] theorem kind_hoFail (a c k) : (mkHandoverFailure a c k).kind = .unsuccessful := rfl
theorem amf_hoFail (a c k) : (mkHandoverFailure a c k).amfUeId = some a := by
  simp [mkHandoverFailure]

@[simp] theorem ep_notify (a r u n) : (mkHandoverNotify a r u n).ep = .handoverNotification := rfl
@[simp] theorem kind_notify (a r u n) : (mkHandoverNotify a r u n).kind = .initiating := rfl
theorem ids_notify (a r u n) : HasIds a r (mkHandoverNotify a r u n) := by
  simp only [mkHandoverNotify, List.append_assoc]; exact mkMsg_idIes _ _ _ _ _ _

@[simp] theorem ep_psReq (r a u c s f e) : (mkPathSwitchRequest r a u c s f e).ep = .pathSwitchRequest := rfl
@[simp] theorem kind_psReq (r a u c s f e) : (mkPathSwitchRequest r a u c s f e).kind = .initiating := rfl

@[simp] theorem ep_rep (a r i u) :
    (mkRrcInactiveTransitionReport a r i u).ep = .rrcInactiveTransitionReport := rfl
@[simp] theorem kind_rep (a r i u) : (mkRrcInactiveTransitionReport a r i u).kind = .initiating := rfl
theorem ids_rep (a r i u) : HasIds a r (mkRrcInactiveTransitionReport a r i u) := by
  simp only [mkRrcInactiveTransitionReport]; exact mkMsg_idIes _ _ _ _ _ _

end GBuilders

/-- The AMF UE NGAP ID of the target role, if the role is not idle. -/
def _root_.FiveGLean.TS38413.Mobility.TgtSt.amf? : TgtSt → Option Nat
  | .idle => none
  | .allocating a .. => some a
  | .prepared a .. => some a
  | .notified a .. => some a

/-- `1` when the request message is a HANDOVER REQUEST. -/
def dHR : Option NgMsg → Nat
  | some m => ind (pHR m)
  | none => 0

/-- What the composition needs to know about one reaction of the NG-RAN node, which received the
message `inm` (if it is a delivery), sent the messages `ms` and moved from `s` to `s'`. -/
structure GFacts (s s' : GnbState) (inm : Option NgMsg) (ms : List NgMsg) : Prop where
  ids : s'.srcAmf = s.srcAmf ∧ s'.srcRan = s.srcRan
  /-- Messages of the source connection carry its pair. -/
  src : ∀ o ∈ ms, qSrc o = true → HasIds s.srcAmf s.srcRan o
  /-- The acknowledge and the notification carry the pair of the prepared handover. -/
  ackNot : ∀ o ∈ ms, (qAck o = true ∨ qNotify o = true) →
    ∃ a r f, s'.tgt.prepared? = some (a, r, f) ∧ HasIds a r o
  /-- A prepared handover keeps its pair. -/
  tgtKeep : ∀ a r f, s.tgt.prepared? = some (a, r, f) → ∃ f', s'.tgt.prepared? = some (a, r, f')
  /-- The AMF UE NGAP ID of the target role comes from a HANDOVER REQUEST. -/
  tgtAmf : ∀ a, s'.tgt.amf? = some a →
    s.tgt.amf? = some a ∨ ∃ m, inm = some m ∧ pHR m = true ∧ m.amfUeId = some a
  /-- A HANDOVER FAILURE answers the request of its AMF UE NGAP ID. -/
  fail : ∀ o ∈ ms, qFail o = true → ∃ a, o.amfUeId = some a ∧
    (s.tgt.amf? = some a ∨ ∃ m, inm = some m ∧ pHR m = true ∧ m.amfUeId = some a)
  /-- A path switch connection is created by an acknowledge of the AMF with its pair, and kept. -/
  psNew : ∀ a r, s'.ps = .done a r →
    s.ps = .done a r ∨ ∃ m, inm = some m ∧ pPsAck m = true ∧ HasIds a r m
  psKeep : ∀ a r, s.ps = .done a r → s'.ps = .done a r
  /-- RRC INACTIVE TRANSITION REPORTs carry the pair of the connection. -/
  rep : ∀ o ∈ ms, qRep o = true →
    ∃ a r f, (s'.ps = .done a r ∨ s'.tgt.prepared? = some (a, r, f)) ∧ HasIds a r o
  /-- At most one answer to a HANDOVER REQUEST per request consumed. -/
  c1 : cnt qResp ms + gAlloc s'.tgt ≤ gAlloc s.tgt + dHR inm

theorem msgsOf_ranDirs (cfg : Cfg) (rules : List Rule) (m : NgMsg) : msgsOf (ranDirs cfg rules m) = [] := by
  simp [msgsOf, ranDirs, List.filterMap_map, Function.comp_def]

theorem msgsOf_psDirs (cfg : Cfg) (rules : List Rule) (m : NgMsg) : msgsOf (psDirs cfg rules m) = [] := by
  simp [msgsOf, psDirs, List.filterMap_map, Function.comp_def]

theorem msgsOf_ite {α : Type} (c : Prop) [Decidable c] (a b : List (NgMsg ⊕ α)) :
    msgsOf (if c then a else b) = if c then msgsOf a else msgsOf b := by split <;> rfl

theorem countP_ite' (p : NgMsg → Bool) (c : Prop) [Decidable c] (a b : List NgMsg) :
    List.countP p (if c then a else b) = if c then List.countP p a else List.countP p b := by
  split <;> rfl

theorem msgsOf_append' {α : Type} (a : List (NgMsg ⊕ α)) (b : List (NgMsg ⊕ α)) :
    msgsOf (a ++ b) = msgsOf a ++ msgsOf b := msgsOf_append a b

theorem msgsOf_nil' {α : Type} : msgsOf ([] : List (NgMsg ⊕ α)) = [] := rfl

/-- Close the goals of a `GFacts` for a concrete reaction. -/
macro "gfacts" : tactic =>
  `(tactic| (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try split) <;>
    simp_all [countP_ite', msgsOf_ite, msgsOf_append, msgsOf_cons_inr, msgsOf_cons_inl, msgsOf_ranDirs, msgsOf_nil', ign,
      Cls, qSrc, qReq, qCancel, qUl, qResp, qAck, qFail, qNotify, qRep,
      qPsReq, pHR, pPsAck, ind, gAlloc, dHR, cnt, List.countP_cons, List.countP_append,
      TgtSt.prepared?, TgtSt.amf?, ids_required, ids_cancel, ids_ulStatus, ids_ulEarly, ids_hoAck,
      amf_hoFail, ids_notify, ids_rep, rrcReportMsg]))

theorem srcStart_facts (cfg : Cfg) (s : GnbState) (h : HoStart) :
    GFacts s (srcStart cfg s h).1 none (msgsOf (srcStart cfg s h).2.2) := by
  unfold srcStart
  rcases hs : s.src with _ | _ | _ | _ <;> simp only [] <;> gfacts

theorem srcCancel_facts (s : GnbState) (c : Cause) (r : Bool) :
    GFacts s (srcCancel s c r).1 none (msgsOf (srcCancel s c r).2.2) := by
  unfold srcCancel
  rcases hs : s.src with _ | _ | _ | _ <;> simp only [] <;> gfacts

theorem srcCancelDone_facts (s : GnbState) :
    GFacts s (srcCancelDone s).1 none (msgsOf (srcCancelDone s).2.2) := by
  unfold srcCancelDone
  rcases hs : s.src with _ | _ | _ | _ <;> simp only [] <;> gfacts

theorem srcPduMgmt_facts (cfg : Cfg) (s : GnbState) (c : PduMgmtChoice) :
    GFacts s (srcPduMgmt cfg s c).1 none (msgsOf (srcPduMgmt cfg s c).2.2) := by
  cases c with
  | cancelFirst cause =>
    simp only [srcPduMgmt]
    rcases hs : s.src with _ | _ | _ | _ <;> simp only [] <;> first | gfacts | exact srcCancel_facts s cause true
  | terminate cause =>
    simp only [srcPduMgmt]
    rcases hs : s.src with _ | _ | _ | _ <;> simp only [] <;> gfacts

theorem srcUlStatus_facts (cfg : Cfg) (s : GnbState) (d : List DrbStatus) :
    GFacts s (srcUlStatus cfg s d).1 none (msgsOf (srcUlStatus cfg s d).2.2) := by
  unfold srcUlStatus
  rcases hs : s.src with _ | _ | _ | _ <;> simp only [] <;> gfacts

theorem srcUlEarlyStatus_facts (cfg : Cfg) (s : GnbState) (d : List DrbStatus) :
    GFacts s (srcUlEarlyStatus cfg s d).1 none (msgsOf (srcUlEarlyStatus cfg s d).2.2) := by
  unfold srcUlEarlyStatus
  rcases hs : s.src with _ | _ | _ | _ <;> simp only [] <;> gfacts

theorem srcCommand_facts (cfg : Cfg) (s : GnbState) (m : NgMsg) :
    GFacts s (srcCommand cfg s m).1 (some m) (msgsOf (srcCommand cfg s m).2.2) := by
  unfold srcCommand
  split
  · simp only [ign]; gfacts
  · rcases hs : s.src with _ | _ | _ | _ <;> simp only [] <;> (try split) <;> simp only [ign] <;> gfacts

theorem srcPrepFailure_facts (cfg : Cfg) (s : GnbState) (m : NgMsg) :
    GFacts s (srcPrepFailure cfg s m).1 (some m) (msgsOf (srcPrepFailure cfg s m).2.2) := by
  unfold srcPrepFailure
  split
  · simp only [ign]; gfacts
  · rcases hs : s.src with _ | _ | _ | _ <;> simp only [ign] <;> gfacts

theorem srcSuccess_facts (s : GnbState) (m : NgMsg) :
    GFacts s (srcSuccess s m).1 (some m) (msgsOf (srcSuccess s m).2.2) := by
  unfold srcSuccess
  split
  · simp only [ign]; gfacts
  · rcases hs : s.src with _ | _ | _ | _ <;> simp only [ign] <;> gfacts

theorem tgtNotify_facts (s : GnbState) (uli : Val) (n : Bool) :
    GFacts s (tgtNotify s uli n).1 none (msgsOf (tgtNotify s uli n).2.2) := by
  unfold tgtNotify
  rcases hs : s.tgt with _ | _ | _ | _ <;> simp only [] <;> gfacts <;>
    exact ⟨_, _, ⟨rfl, rfl⟩, ids_notify _ _ _ _⟩

theorem tgtStatus_facts (cfg : Cfg) (s : GnbState) (m : NgMsg) :
    GFacts s (tgtStatus cfg s m).1 (some m) (msgsOf (tgtStatus cfg s m).2.2) := by
  unfold tgtStatus
  rcases hs : s.tgt.prepared? with _ | ⟨a, r, f⟩ <;> simp only [] <;> (try split) <;> (try split) <;> gfacts

theorem tgtEarlyStatus_facts (cfg : Cfg) (s : GnbState) (m : NgMsg) :
    GFacts s (tgtEarlyStatus cfg s m).1 (some m) (msgsOf (tgtEarlyStatus cfg s m).2.2) := by
  unfold tgtEarlyStatus
  rcases hs : s.tgt.prepared? with _ | ⟨a, r, f⟩ <;> simp only [] <;> (try split) <;> gfacts

theorem psQosFailure_facts (cfg : Cfg) (s : GnbState) (ids : List Nat) :
    GFacts s (psQosFailure cfg s ids).1 none (msgsOf (psQosFailure cfg s ids).2.2) := by
  unfold psQosFailure
  rcases hs : s.ps with _ | _ | _ <;> simp only [] <;> (try split) <;> gfacts

theorem conn_spec (s : GnbState) (a r : Nat) (h : s.conn? = some (a, r)) :
    s.ps = .done a r ∨ ∃ f, s.tgt.prepared? = some (a, r, f) := by
  unfold GnbState.conn? at h
  rcases hp : s.ps with _ | _ | ⟨a', r'⟩
  all_goals simp only [hp] at h
  · rcases ht : s.tgt.prepared? with _ | ⟨a', r', f⟩ <;> simp [ht] at h
    obtain ⟨rfl, rfl⟩ := h; exact Or.inr ⟨f, rfl⟩
  · rcases ht : s.tgt.prepared? with _ | ⟨a', r', f⟩ <;> simp [ht] at h
    obtain ⟨rfl, rfl⟩ := h; exact Or.inr ⟨f, rfl⟩
  · simp at h; left; rw [h.1, h.2]

theorem rrcStateChange_facts (s : GnbState) (inactive : Bool) (uli : Val) :
    GFacts s (rrcStateChange s inactive uli).1 none (msgsOf (rrcStateChange s inactive uli).2.2) := by
  unfold rrcStateChange
  rcases hc : s.conn? with _ | ⟨a, r⟩
  · simp only []; gfacts
  · have hsp := conn_spec s a r hc
    simp only []
    rcases hsp with hf | ⟨f, hf⟩ <;>
    · split
      · gfacts
      · rcases hr : s.report with _ | _ | _ <;> simp only [] <;> (try split) <;> gfacts <;>
          exact ⟨a, r, by first | (cases f <;> simp_all) | simp_all, ids_rep _ _ _ _⟩

theorem msgsOf_hoDirs (cfg : Cfg) (m : NgMsg) : msgsOf (hoDirs cfg m) = [] := by
  simp [msgsOf, hoDirs, List.filterMap_map, Function.comp_def]

theorem psFailure_facts (s : GnbState) (m : NgMsg) :
    GFacts s (psFailure s m).1 (some m) (msgsOf (psFailure s m).2.2) := by
  unfold psFailure
  rcases hs : s.ps with _ | _ | _ <;> simp only [] <;> (try split) <;> simp only [ign] <;> gfacts

theorem psStart_facts (cfg : Cfg) (s : GnbState) (p : PsStart) :
    GFacts s (psStart cfg s p).1 none (msgsOf (psStart cfg s p).2.2) := by
  unfold psStart
  rcases hs : s.ps with _ | _ | _ <;> simp only [] <;> (try split) <;> simp only [ign] <;> gfacts

theorem tgtRequest_facts (cfg : Cfg) (s : GnbState) (m : NgMsg) (hq : pHR m = true) :
    GFacts s (tgtRequest cfg s m).1 (some m) (msgsOf (tgtRequest cfg s m).2.2) := by
  unfold tgtRequest
  rcases hs : s.tgt with _ | _ | _ | _ <;> rcases ha : m.amfUeId with _ | a <;> simp only [] <;>
    (try split) <;> simp only [ign, msgsOf_append, msgsOf_hoDirs] <;> gfacts

theorem tgtAllocation_facts (cfg : Cfg) (s : GnbState) (r : AllocResult) :
    GFacts s (tgtAllocation cfg s r).1 none (msgsOf (tgtAllocation cfg s r).2.2) := by
  unfold tgtAllocation
  split
  · dsimp only
    split <;> (try split) <;> (try split) <;> (try simp only) <;> gfacts <;> exact ⟨_, _, ⟨rfl, rfl⟩, ids_hoAck _ _ _ _ _ _⟩
  · simp only [ign]; gfacts

theorem psAck_facts (cfg : Cfg) (s : GnbState) (m : NgMsg) (hq : pPsAck m = true) :
    GFacts s (psAck cfg s m).1 (some m) (msgsOf (psAck cfg s m).2.2) := by
  unfold psAck
  rcases hs : s.ps with _ | ⟨ran, n⟩ | _ <;> rcases ha : m.amfUeId with _ | a <;> simp only [] <;>
    (try split) <;> (try split) <;> simp only [ign, msgsOf_append, msgsOf_psDirs, msgsOf_cons_inr, msgsOf_ite, msgsOf_nil'] <;>
    gfacts <;>
    first | exact ⟨ha, ‹_›⟩ | (intro _; exact ⟨a, ran, by simp, ids_rep _ _ _ _⟩)

/-! ### Clock ticks: only the source role changes -/

/-- A reaction that only touches the source role: it keeps the target and path switch roles and the
identifiers, and sends only HANDOVER CANCEL messages of the source connection. -/
structure TickRes (s s' : GnbState) (ms : List NgMsg) : Prop where
  tgt : s'.tgt = s.tgt
  ps : s'.ps = s.ps
  ids : s'.srcAmf = s.srcAmf ∧ s'.srcRan = s.srcRan
  msgs : ∀ o ∈ ms, qCancel o = true ∧ HasIds s.srcAmf s.srcRan o

theorem TickRes.refl (s : GnbState) : TickRes s s [] :=
  ⟨rfl, rfl, ⟨rfl, rfl⟩, by simp⟩

theorem TickRes.trans {s s1 s2 : GnbState} {m1 m2 : List NgMsg} (h1 : TickRes s s1 m1)
    (h2 : TickRes s1 s2 m2) : TickRes s s2 (m1 ++ m2) where
  tgt := h2.tgt.trans h1.tgt
  ps := h2.ps.trans h1.ps
  ids := ⟨h2.ids.1.trans h1.ids.1, h2.ids.2.trans h1.ids.2⟩
  msgs o ho := by
    rcases List.mem_append.mp ho with ho | ho
    · exact h1.msgs o ho
    · obtain ⟨hq, hi⟩ := h2.msgs o ho
      refine ⟨hq, ?_⟩
      rw [← h1.ids.1, ← h1.ids.2]; exact hi

theorem expiry_tick (cfg : Cfg) (ctx : TCtx GTimer) (s : GnbState) (t : GTimer) :
    TickRes s (gnbHandle cfg ctx s (.expiry t)).1 (msgsOf (gnbHandle cfg ctx s (.expiry t)).2.2) := by
  cases t <;> simp only [gnbHandle, srcPrepExpiry, srcOverallExpiry, srcCancel, ign] <;>
    rcases hs : s.src with _ | _ | _ | _ <;> simp only [] <;>
    first
    | exact TickRes.refl s
    | exact ⟨rfl, rfl, ⟨rfl, rfl⟩, by simp [msgsOf, qCancel, Cls, ids_cancel]⟩

theorem expiries_tick (cfg : Cfg) (A R : Nat) (ts : List GTimer)
    (s : TState GnbState GTimer) (c : List GTimer) :
    TickRes s.st ((gnbT cfg A R).handleExpiriesAux s c ts).1.st
      (msgsOf ((gnbT cfg A R).handleExpiriesAux s c ts).2) := by
  induction ts generalizing s c with
  | nil => exact TickRes.refl _
  | cons t ts ih =>
    simp only [TimedMachine.handleExpiriesAux]
    split
    · exact ih s c
    · have h1 := expiry_tick cfg ⟨s.timers, s.now⟩ s.st t
      simp only [msgsOf_append', TimedMachine.handleEvent, TimedMachine.react, gnbT]
      exact h1.trans (ih ⟨(gnbHandle cfg ⟨s.timers, s.now⟩ s.st (.expiry t)).1,
        s.timers.applyAll (gnbHandle cfg ⟨s.timers, s.now⟩ s.st (.expiry t)).2.1, s.now⟩ _)

theorem GFacts.tick {s s' : GnbState} {ms : List NgMsg} (h : TickRes s s' ms) (inm : Option NgMsg) :
    GFacts s s' inm ms := by
  have hc : ∀ o ∈ ms, qCancel o = true := fun o ho => (h.msgs o ho).1
  have hne : ∀ o ∈ ms, qSrc o = true ∧ qAck o = false ∧ qNotify o = false ∧ qFail o = false ∧
      qRep o = false ∧ qResp o = false := by
    intro o ho
    have := hc o ho
    simp only [qCancel, Cls, decide_eq_true_eq] at this
    simp [qSrc, qAck, qNotify, qFail, qRep, qResp, qReq, qUl, Cls, this.1, this.2, qCancel]
  refine ⟨h.ids, fun o ho _ => (h.msgs o ho).2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro o ho hq
    have := hne o ho
    rcases hq with hq | hq <;> simp_all
  · intro a r f hp; exact ⟨f, by rw [h.tgt]; exact hp⟩
  · intro a ha; left; rw [← h.tgt]; exact ha
  · intro o ho hq; have := hne o ho; simp_all
  · intro a r hp; left; rw [← h.ps]; exact hp
  · intro a r hp; rw [h.ps]; exact hp
  · intro o ho hq; have := hne o ho; simp_all
  · have : cnt qResp ms = 0 := by
      apply List.countP_eq_zero.mpr
      intro o ho; have := hne o ho; simp [this.2.2.2.2.2]
    rw [this, h.tgt]; omega

theorem GFacts.someOf {s s' : GnbState} {ms : List NgMsg} (h : GFacts s s' none ms) (m : NgMsg) :
    GFacts s s' (some m) ms := by
  refine ⟨h.ids, h.src, h.ackNot, h.tgtKeep, ?_, ?_, ?_, h.psKeep, h.rep, ?_⟩
  · intro a ha
    rcases h.tgtAmf a ha with h1 | ⟨m', h1, _⟩
    · exact Or.inl h1
    · cases h1
  · intro o ho hq
    obtain ⟨a, h1, h2 | ⟨m', h3, _⟩⟩ := h.fail o ho hq
    · exact ⟨a, h1, Or.inl h2⟩
    · cases h3
  · intro a r hp
    rcases h.psNew a r hp with h1 | ⟨m', h1, _⟩
    · exact Or.inl h1
    · cases h1
  · have := h.c1
    simp only [dHR] at this ⊢
    omega

theorem onMsg_facts (cfg : Cfg) (s : GnbState) (m : NgMsg) :
    GFacts s (onMsg cfg s m).1 (some m) (msgsOf (onMsg cfg s m).2.2) := by
  unfold onMsg
  split
  · exact srcCommand_facts cfg s m
  · exact srcPrepFailure_facts cfg s m
  · split
    · exact (srcCancelDone_facts s).someOf m
    · simp only [ign]; gfacts
  · exact srcSuccess_facts s m
  · exact tgtRequest_facts cfg s m (by simp [pHR, Cls, *])
  · exact tgtStatus_facts cfg s m
  · exact tgtEarlyStatus_facts cfg s m
  · exact psAck_facts cfg s m (by simp [pPsAck, Cls, *])
  · exact psFailure_facts s m
  · simp only [ign]; gfacts

theorem onEnv_facts (cfg : Cfg) (s : GnbState) (e : GnbEnv) :
    GFacts s (onEnv cfg s e).1 none (msgsOf (onEnv cfg s e).2.2) := by
  cases e with
  | startHandover h => exact srcStart_facts cfg s h
  | cancelHandover c => exact srcCancel_facts s c false
  | amfPduMgmt ch => exact srcPduMgmt_facts cfg s ch
  | cancelAckMissing => exact srcCancelDone_facts s
  | sendUlStatus d => exact srcUlStatus_facts cfg s d
  | sendUlEarlyStatus d => exact srcUlEarlyStatus_facts cfg s d
  | allocation r => exact tgtAllocation_facts cfg s r
  | ueArrived uli n => exact tgtNotify_facts s uli n
  | startPathSwitch p => exact psStart_facts cfg s p
  | qosParamsNotApplicable ids => exact psQosFailure_facts cfg s ids
  | rrcStateChange inactive uli => exact rrcStateChange_facts s inactive uli

/-! ### Acceptance of the answers to a HANDOVER REQUIRED (timers included) -/

/-- `1` when the source role is in `preparing` state (TNGRELOCprep running). -/
def gPrep : SrcSt → Nat
  | .preparing _ => 1
  | _ => 0

/-- The output is the acceptance of an answer of the AMF to the HANDOVER REQUIRED (the command, or
the failure of the preparation). -/
def isAcc : NgMsg ⊕ GnbOut → Bool
  | .inr (.handoverCommand ..) => true
  | .inr (.preparationFailed ..) => true
  | _ => false

/-- Number of acceptances among the outputs. -/
def accCnt (os : List (NgMsg ⊕ GnbOut)) : Nat := os.countP isAcc

/-- One reaction of the NG-RAN node: an answer is accepted only in `preparing` state, which it
leaves, and `preparing` is entered only by sending a HANDOVER REQUIRED. -/
structure GAcc (s s' : GnbState) (outs : List (NgMsg ⊕ GnbOut)) : Prop where
  only : accCnt outs ≤ gPrep s.src
  pot : accCnt outs + gPrep s'.src ≤ gPrep s.src + cnt qReq (msgsOf outs)

theorem accCnt_inr_dirs (_l : List GnbOut) (f : Directive → GnbOut) (ds : List Directive)
    (hf : ∀ d, isAcc (.inr (f d)) = false) :
    accCnt (ds.map fun d => (Sum.inr (f d) : NgMsg ⊕ GnbOut)) = 0 := by
  simp only [accCnt]
  apply List.countP_eq_zero.mpr
  intro x hx
  obtain ⟨d, _, rfl⟩ := List.mem_map.mp hx
  simp [hf]

theorem accCnt_ranDirs (cfg : Cfg) (rules : List Rule) (m : NgMsg) : accCnt (ranDirs cfg rules m) = 0 := by
  unfold ranDirs
  exact accCnt_inr_dirs [] (fun d => .directive d) _ (fun _ => rfl)

theorem accCnt_psDirs (cfg : Cfg) (rules : List Rule) (m : NgMsg) : accCnt (psDirs cfg rules m) = 0 := by
  unfold psDirs
  exact accCnt_inr_dirs [] (fun d => .directive (markIgnored (ceModeBIgnoredKeys m) d)) _ (fun _ => rfl)

theorem accCnt_hoDirs (cfg : Cfg) (m : NgMsg) : accCnt (hoDirs cfg m) = 0 := by
  unfold hoDirs
  simp only [accCnt]
  apply List.countP_eq_zero.mpr
  intro x hx
  obtain ⟨d, _, rfl⟩ := List.mem_map.mp hx
  simp [isAcc]

theorem accCnt_append (a b : List (NgMsg ⊕ GnbOut)) : accCnt (a ++ b) = accCnt a + accCnt b := by
  simp [accCnt, List.countP_append]

theorem accCnt_ite (c : Prop) [Decidable c] (a b : List (NgMsg ⊕ GnbOut)) :
    accCnt (if c then a else b) = if c then accCnt a else accCnt b := by split <;> rfl

theorem accCnt_nil : accCnt [] = 0 := rfl
theorem accCnt_cons (x : NgMsg ⊕ GnbOut) (l : List (NgMsg ⊕ GnbOut)) :
    accCnt (x :: l) = (if isAcc x then 1 else 0) + accCnt l := by
  simp [accCnt, List.countP_cons]; omega

/-- Close the goals of a `GAcc`. -/
macro "gacc" : tactic =>
  `(tactic| (refine ⟨?_, ?_⟩ <;> (try split) <;>
    simp_all [accCnt_append, accCnt_ite, accCnt_ranDirs, accCnt_psDirs, accCnt_hoDirs, countP_ite', msgsOf_ite,
      msgsOf_append, msgsOf_cons_inr, msgsOf_cons_inl, msgsOf_ranDirs, msgsOf_psDirs, msgsOf_nil', msgsOf_hoDirs,
      List.countP_append, List.countP_cons, accCnt_nil, accCnt_cons, isAcc, ign, gPrep, cnt, qReq, Cls]))

theorem srcStart_acc (cfg : Cfg) (s : GnbState) (h : HoStart) :
    GAcc s (srcStart cfg s h).1 (srcStart cfg s h).2.2 := by
  unfold srcStart
  rcases hs : s.src with _ | _ | _ | _ <;> simp only [] <;> gacc

theorem srcCancel_acc (s : GnbState) (c : Cause) (r : Bool) :
    GAcc s (srcCancel s c r).1 (srcCancel s c r).2.2 := by
  unfold srcCancel
  rcases hs : s.src with _ | _ | _ | _ <;> simp only [] <;> gacc

theorem srcCancelDone_acc (s : GnbState) :
    GAcc s (srcCancelDone s).1 (srcCancelDone s).2.2 := by
  unfold srcCancelDone
  rcases hs : s.src with _ | _ | _ | _ <;> simp only [] <;> gacc

theorem srcPduMgmt_acc (cfg : Cfg) (s : GnbState) (c : PduMgmtChoice) :
    GAcc s (srcPduMgmt cfg s c).1 (srcPduMgmt cfg s c).2.2 := by
  cases c with
  | cancelFirst cause =>
    simp only [srcPduMgmt]
    rcases hs : s.src with _ | _ | _ | _ <;> simp only [] <;> first | exact srcCancel_acc s cause true | gacc
  | terminate cause =>
    simp only [srcPduMgmt]
    rcases hs : s.src with _ | _ | _ | _ <;> simp only [] <;> gacc

theorem srcUlStatus_acc (cfg : Cfg) (s : GnbState) (d : List DrbStatus) :
    GAcc s (srcUlStatus cfg s d).1 (srcUlStatus cfg s d).2.2 := by
  unfold srcUlStatus
  rcases hs : s.src with _ | _ | _ | _ <;> simp only [] <;> gacc

theorem srcUlEarlyStatus_acc (cfg : Cfg) (s : GnbState) (d : List DrbStatus) :
    GAcc s (srcUlEarlyStatus cfg s d).1 (srcUlEarlyStatus cfg s d).2.2 := by
  unfold srcUlEarlyStatus
  rcases hs : s.src with _ | _ | _ | _ <;> simp only [] <;> gacc

theorem srcCommand_acc (cfg : Cfg) (s : GnbState) (m : NgMsg) :
    GAcc s (srcCommand cfg s m).1 (srcCommand cfg s m).2.2 := by
  unfold srcCommand
  split
  · simp only [ign]; gacc
  · rcases hs : s.src with _ | _ | _ | _ <;> simp only [] <;> (try split) <;> simp only [ign] <;> gacc

theorem srcPrepFailure_acc (cfg : Cfg) (s : GnbState) (m : NgMsg) :
    GAcc s (srcPrepFailure cfg s m).1 (srcPrepFailure cfg s m).2.2 := by
  unfold srcPrepFailure
  split
  · simp only [ign]; gacc
  · rcases hs : s.src with _ | _ | _ | _ <;> simp only [ign] <;> gacc

theorem srcSuccess_acc (s : GnbState) (m : NgMsg) :
    GAcc s (srcSuccess s m).1 (srcSuccess s m).2.2 := by
  unfold srcSuccess
  split
  · simp only [ign]; gacc
  · rcases hs : s.src with _ | _ | _ | _ <;> simp only [ign] <;> gacc

theorem tgtRequest_acc (cfg : Cfg) (s : GnbState) (m : NgMsg) :
    GAcc s (tgtRequest cfg s m).1 (tgtRequest cfg s m).2.2 := by
  unfold tgtRequest
  split <;> (try split) <;> (try split) <;> simp only [ign] <;> gacc

theorem tgtAllocation_acc (cfg : Cfg) (s : GnbState) (r : AllocResult) :
    GAcc s (tgtAllocation cfg s r).1 (tgtAllocation cfg s r).2.2 := by
  unfold tgtAllocation
  split <;> (try split) <;> (try split) <;> (try split) <;> simp only [ign] <;> gacc

theorem tgtNotify_acc (s : GnbState) (u : Val) (n : Bool) :
    GAcc s (tgtNotify s u n).1 (tgtNotify s u n).2.2 := by
  unfold tgtNotify
  split <;> (try split) <;> simp only [ign] <;> gacc

theorem tgtStatus_acc (cfg : Cfg) (s : GnbState) (m : NgMsg) :
    GAcc s (tgtStatus cfg s m).1 (tgtStatus cfg s m).2.2 := by
  unfold tgtStatus
  split <;> (try split) <;> (try split) <;> simp only [ign] <;> gacc

theorem tgtEarlyStatus_acc (cfg : Cfg) (s : GnbState) (m : NgMsg) :
    GAcc s (tgtEarlyStatus cfg s m).1 (tgtEarlyStatus cfg s m).2.2 := by
  unfold tgtEarlyStatus
  split <;> (try split) <;> (try split) <;> simp only [ign] <;> gacc

theorem psStart_acc (cfg : Cfg) (s : GnbState) (p : PsStart) :
    GAcc s (psStart cfg s p).1 (psStart cfg s p).2.2 := by
  unfold psStart
  split <;> (try split) <;> (try split) <;> simp only [ign] <;> gacc

theorem psAck_acc (cfg : Cfg) (s : GnbState) (m : NgMsg) :
    GAcc s (psAck cfg s m).1 (psAck cfg s m).2.2 := by
  unfold psAck
  split <;> (try split) <;> (try split) <;> (try split) <;> simp only [ign] <;> gacc

theorem psFailure_acc (s : GnbState) (m : NgMsg) :
    GAcc s (psFailure s m).1 (psFailure s m).2.2 := by
  unfold psFailure
  split <;> (try split) <;> (try split) <;> simp only [ign] <;> gacc

theorem psQosFailure_acc (cfg : Cfg) (s : GnbState) (ids : List Nat) :
    GAcc s (psQosFailure cfg s ids).1 (psQosFailure cfg s ids).2.2 := by
  unfold psQosFailure
  split <;> (try split) <;> (try split) <;> simp only [ign] <;> gacc

theorem rrcStateChange_acc (s : GnbState) (i : Bool) (u : Val) :
    GAcc s (rrcStateChange s i u).1 (rrcStateChange s i u).2.2 := by
  unfold rrcStateChange
  split <;> (try split) <;> (try split) <;> simp only <;> gacc

theorem onMsg_acc (cfg : Cfg) (s : GnbState) (m : NgMsg) :
    GAcc s (onMsg cfg s m).1 (onMsg cfg s m).2.2 := by
  unfold onMsg
  split
  · exact srcCommand_acc cfg s m
  · exact srcPrepFailure_acc cfg s m
  · split
    · exact srcCancelDone_acc s
    · simp only [ign]; gacc
  · exact srcSuccess_acc s m
  · exact tgtRequest_acc cfg s m
  · exact tgtStatus_acc cfg s m
  · exact tgtEarlyStatus_acc cfg s m
  · exact psAck_acc cfg s m
  · exact psFailure_acc s m
  · simp only [ign]; gacc

theorem onEnv_acc (cfg : Cfg) (s : GnbState) (e : GnbEnv) :
    GAcc s (onEnv cfg s e).1 (onEnv cfg s e).2.2 := by
  cases e with
  | startHandover h => exact srcStart_acc cfg s h
  | cancelHandover c => exact srcCancel_acc s c false
  | amfPduMgmt ch => exact srcPduMgmt_acc cfg s ch
  | cancelAckMissing => exact srcCancelDone_acc s
  | sendUlStatus d => exact srcUlStatus_acc cfg s d
  | sendUlEarlyStatus d => exact srcUlEarlyStatus_acc cfg s d
  | allocation r => exact tgtAllocation_acc cfg s r
  | ueArrived uli n => exact tgtNotify_acc s uli n
  | startPathSwitch p => exact psStart_acc cfg s p
  | qosParamsNotApplicable ids => exact psQosFailure_acc cfg s ids
  | rrcStateChange inactive uli => exact rrcStateChange_acc s inactive uli

/-- A clock tick never accepts an answer and never enters `preparing`. -/
structure TickAcc (s s' : GnbState) (outs : List (NgMsg ⊕ GnbOut)) : Prop where
  none : accCnt outs = 0
  le : gPrep s'.src ≤ gPrep s.src

theorem TickAcc.refl (s : GnbState) : TickAcc s s [] := ⟨rfl, Nat.le_refl _⟩

theorem TickAcc.trans {s s1 s2 : GnbState} {o1 o2 : List (NgMsg ⊕ GnbOut)} (h1 : TickAcc s s1 o1)
    (h2 : TickAcc s1 s2 o2) : TickAcc s s2 (o1 ++ o2) :=
  ⟨by rw [accCnt_append, h1.none, h2.none], Nat.le_trans h2.le h1.le⟩

theorem TickAcc.gacc {s s' : GnbState} {o : List (NgMsg ⊕ GnbOut)} (h : TickAcc s s' o) :
    GAcc s s' o :=
  ⟨by rw [h.none]; exact Nat.zero_le _, by have := h.le; rw [h.none]; omega⟩

theorem expiry_acc (cfg : Cfg) (ctx : TCtx GTimer) (s : GnbState) (t : GTimer) :
    TickAcc s (gnbHandle cfg ctx s (.expiry t)).1 (gnbHandle cfg ctx s (.expiry t)).2.2 := by
  cases t <;> simp only [gnbHandle, srcPrepExpiry, srcOverallExpiry, srcCancel, ign] <;>
    rcases hs : s.src with _ | _ | _ | _ <;> simp only [] <;>
    first
    | exact TickAcc.refl s
    | exact ⟨by simp [accCnt_cons, isAcc, accCnt_nil], by simp [gPrep, hs]⟩

theorem expiries_acc (cfg : Cfg) (A R : Nat) (ts : List GTimer)
    (s : TState GnbState GTimer) (c : List GTimer) :
    TickAcc s.st ((gnbT cfg A R).handleExpiriesAux s c ts).1.st
      ((gnbT cfg A R).handleExpiriesAux s c ts).2 := by
  induction ts generalizing s c with
  | nil => exact TickAcc.refl _
  | cons t ts ih =>
    simp only [TimedMachine.handleExpiriesAux]
    split
    · exact ih s c
    · have h1 := expiry_acc cfg ⟨s.timers, s.now⟩ s.st t
      simp only [TimedMachine.handleEvent, TimedMachine.react, gnbT]
      exact h1.trans (ih ⟨(gnbHandle cfg ⟨s.timers, s.now⟩ s.st (.expiry t)).1,
        s.timers.applyAll (gnbHandle cfg ⟨s.timers, s.now⟩ s.st (.expiry t)).2.1, s.now⟩ _)

/-- Timer statements. The expiry of `TNGRELOCprep` in `preparing` leaves the source role in
`cancelling`; a late answer of the AMF in `cancelling` is ignored (no state change, no
acceptance). -/
theorem prepExpiry_cancelling (cfg : Cfg) (s : GnbState) (ht : _) (h : s.src = .preparing ht) :
    ∃ r, (srcPrepExpiry cfg s).1.src = .cancelling r := by
  simp [srcPrepExpiry, srcCancel, h]

theorem srcCommand_cancelling (cfg : Cfg) (s : GnbState) (m : NgMsg) (r : Bool)
    (h : s.src = .cancelling r) :
    (srcCommand cfg s m).1 = s ∧ accCnt (srcCommand cfg s m).2.2 = 0 := by
  unfold srcCommand
  split
  · simp [ign, accCnt_cons, isAcc, accCnt_nil]
  · simp [h, ign, accCnt_cons, isAcc, accCnt_nil]

theorem srcPrepFailure_cancelling (cfg : Cfg) (s : GnbState) (m : NgMsg) (r : Bool)
    (h : s.src = .cancelling r) :
    (srcPrepFailure cfg s m).1 = s ∧ accCnt (srcPrepFailure cfg s m).2.2 = 0 := by
  unfold srcPrepFailure
  split
  · simp [ign, accCnt_cons, isAcc, accCnt_nil]
  · simp [h, ign, accCnt_cons, isAcc, accCnt_nil]

end FiveGLean.TS38413.Composition.Mob
