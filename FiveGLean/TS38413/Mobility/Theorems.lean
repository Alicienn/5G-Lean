/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38413.Mobility.Amf

/-!
# Properties of the mobility machines (TS 38.413 clause 8.4)

Proved for every configuration (`Cfg`), every input and every state:

* (a) *a response is sent only after the matching request, and once*: the answering step of
  each procedure is enabled by exactly one state (the one the request leads to) and leaves
  that state, so a second answer is impossible (`srcCommand_once`, `aPrepared_once`, ...);
* (b) *final states are clean*: when a procedure terminates, the role is back to idle
  (`srcPrepFailure_idle`, `srcCancelDone_idle`, ...);
* (c) *UE NGAP ID pairs stay equal to the established ones*: every message sent by a UE
  associated step carries the pair of the connection (`srcStart_ids`, `srcCancel_ids`, ...), and a
  received message with another pair changes nothing (`srcCommand_idMismatch`);
* the PDU sessions of a HANDOVER REQUEST ACKNOWLEDGE are a partition of the requested ones
  (`sessionLists_partition`).
-/

namespace FiveGLean.TS38413.Mobility

open FiveGLean.Core FiveGLean.ASN1 FiveGLean.TS38413

/-! ## Helpers -/

/-- The NGAP messages among the outputs. -/
def msgsOf {α : Type} (os : List (NgMsg ⊕ α)) : List NgMsg :=
  os.filterMap fun | .inl m => some m | .inr _ => none

/-- The environment outputs among the outputs. -/
def envOf {α : Type} (os : List (NgMsg ⊕ α)) : List α :=
  os.filterMap fun | .inl _ => none | .inr o => some o

theorem msgsOf_cons_inr {α : Type} (o : α) (os : List (NgMsg ⊕ α)) :
    msgsOf (.inr o :: os) = msgsOf os := rfl

theorem msgsOf_cons_inl {α : Type} (m : NgMsg) (os : List (NgMsg ⊕ α)) :
    msgsOf (.inl m :: os) = m :: msgsOf os := rfl

theorem msgsOf_append {α : Type} (a b : List (NgMsg ⊕ α)) :
    msgsOf (a ++ b) = msgsOf a ++ msgsOf b := by
  simp [msgsOf, List.filterMap_append]

/-- A message carries the UE NGAP ID pair `(a, r)`. -/
def HasIds (a r : Nat) (m : NgMsg) : Prop := m.amfUeId = some a ∧ m.ranUeId = some r

/-- `mkMsg` with the two UE NGAP ID IEs first carries the pair. -/
theorem mkMsg_idIes (ep : EP) (k : MsgKind) (c : Criticality) (a r : Nat) (rest : List NgIE) :
    HasIds a r (mkMsg ep k (idIes c a r ++ rest)) := by
  simp [HasIds, mkMsg, idIes, ie, idAMFUENGAPID, idRANUENGAPID, Val.nat?]

/-- The builders put the pair first, with any association of the appended lists. -/
theorem mkMsg_idIes2 (ep : EP) (k : MsgKind) (c : Criticality) (a r : Nat) (x y : List NgIE) :
    HasIds a r (mkMsg ep k (idIes c a r ++ x ++ y)) := by
  rw [List.append_assoc]; exact mkMsg_idIes _ _ _ _ _ _

theorem mkMsg_idIes3 (ep : EP) (k : MsgKind) (c : Criticality) (a r : Nat) (x y z : List NgIE) :
    HasIds a r (mkMsg ep k (idIes c a r ++ x ++ y ++ z)) := by
  rw [List.append_assoc, List.append_assoc]; exact mkMsg_idIes _ _ _ _ _ _

theorem mkMsg_idIes4 (ep : EP) (k : MsgKind) (c : Criticality) (a r : Nat) (x y z w : List NgIE) :
    HasIds a r (mkMsg ep k (idIes c a r ++ x ++ y ++ z ++ w)) := by
  rw [List.append_assoc, List.append_assoc, List.append_assoc]; exact mkMsg_idIes _ _ _ _ _ _

/-- Putting the IEs in the order of the ASN.1 keeps the pair of identifiers. -/
theorem mkMsg_ordered_idIes (ep : EP) (k : MsgKind) (c : Criticality) (a r : Nat)
    (rest : List NgIE) :
    HasIds a r (mkMsg ep k (inSetOrder pathSwitchAckOrder (idIes c a r ++ rest))) := by
  have h : (rest.filter (·.id == 10)).find? (·.id == 85) = none := by
    rw [List.find?_eq_none]
    intro x hx
    simp_all [List.mem_filter]
  simp [HasIds, mkMsg, inSetOrder, pathSwitchAckOrder, idIes, ie, idAMFUENGAPID, idRANUENGAPID,
    Val.nat?, List.filter_cons, List.find?_append, h]

/-! ## Source NG-RAN node -/

section Source

variable (cfg : Cfg)

/-- (c) HANDOVER REQUIRED carries the pair of the source connection. -/
theorem srcStart_ids (s : GnbState) (h : HoStart) :
    ∀ m ∈ msgsOf (srcStart cfg s h).2.2, HasIds s.srcAmf s.srcRan m := by
  intro m hm
  unfold srcStart at hm
  split at hm <;> simp [msgsOf, ign] at hm <;> (try (subst hm; first | exact mkMsg_idIes _ _ _ _ _ _ | exact mkMsg_idIes2 _ _ _ _ _ _ _))

/-- (c) HANDOVER CANCEL carries the pair of the source connection. -/
theorem srcCancel_ids (s : GnbState) (c : Cause) (resume : Bool) :
    ∀ m ∈ msgsOf (srcCancel s c resume).2.2, HasIds s.srcAmf s.srcRan m := by
  intro m hm
  unfold srcCancel at hm
  split at hm <;> simp [msgsOf, ign] at hm <;> (try (subst hm; first | exact mkMsg_idIes _ _ _ _ _ _ | exact mkMsg_idIes2 _ _ _ _ _ _ _))

/-- (c) UPLINK RAN STATUS TRANSFER carries the pair of the source connection. -/
theorem srcUlStatus_ids (s : GnbState) (d : List DrbStatus) :
    ∀ m ∈ msgsOf (srcUlStatus cfg s d).2.2, HasIds s.srcAmf s.srcRan m := by
  intro m hm
  unfold srcUlStatus at hm
  split at hm <;> simp [msgsOf, ign] at hm <;> (try (subst hm; first | exact mkMsg_idIes _ _ _ _ _ _ | exact mkMsg_idIes2 _ _ _ _ _ _ _))

/-- (c) UPLINK RAN EARLY STATUS TRANSFER carries the pair of the source connection. -/
theorem srcUlEarlyStatus_ids (s : GnbState) (d : List DrbStatus) :
    ∀ m ∈ msgsOf (srcUlEarlyStatus cfg s d).2.2, HasIds s.srcAmf s.srcRan m := by
  intro m hm
  unfold srcUlEarlyStatus at hm
  split at hm <;> simp [msgsOf, ign] at hm <;> (try (subst hm; first | exact mkMsg_idIes _ _ _ _ _ _ | exact mkMsg_idIes2 _ _ _ _ _ _ _))

/-- Whether an output is the handover command. -/
def GnbOut.isCommand : GnbOut → Bool
  | .handoverCommand .. => true
  | _ => false

/-- (a) The command is accepted only in the preparation, and the role then leaves it. -/
theorem srcCommand_enabled (s : GnbState) (m : NgMsg)
    (h : ∃ o ∈ envOf (srcCommand cfg s m).2.2, o.isCommand = true) :
    (∃ ht, s.src = .preparing ht) ∧ ∃ ht, (srcCommand cfg s m).1.src = .prepared ht := by
  obtain ⟨o, ho, hc⟩ := h
  by_cases hid : s.srcIds m = true
  · rcases hs : s.src with _ | ht | ht | r <;> by_cases hi : invalidTunnel cfg.codec m = true <;>
      simp [srcCommand, hid, hs, hi, ign, envOf] at ho ⊢ <;>
      (subst ho; simp [GnbOut.isCommand] at hc)
  · simp [srcCommand, hid, ign, envOf] at ho
    simp [ho, GnbOut.isCommand] at hc

/-- A message with another UE NGAP ID pair than the source connection is not acted on. -/
theorem srcCommand_idMismatch (s : GnbState) (m : NgMsg) (h : s.srcIds m = false) :
    srcCommand cfg s m = ign s .idMismatch := by
  simp [srcCommand, h]

/-- (a) After a command, the role is in `prepared`, which ignores commands: a second command is
never produced. -/
theorem srcCommand_ignored_prepared (s : GnbState) (ht : Nat) (hs : s.src = .prepared ht)
    (m : NgMsg) : ∀ o ∈ envOf (srcCommand cfg s m).2.2, o.isCommand = false := by
  intro o ho
  by_cases hid : s.srcIds m = true
  · simp [srcCommand, hid, hs, ign, envOf] at ho
    subst ho; rfl
  · simp [srcCommand, hid, ign, envOf] at ho
    subst ho; rfl

/-- (a) A HANDOVER COMMAND is produced at most once per HANDOVER REQUIRED. -/
theorem srcCommand_once (s : GnbState) (m m' : NgMsg)
    (h : ∃ o ∈ envOf (srcCommand cfg s m).2.2, o.isCommand = true) :
    ∀ o ∈ envOf (srcCommand cfg (srcCommand cfg s m).1 m').2.2, o.isCommand = false := by
  obtain ⟨_, ht, hp⟩ := srcCommand_enabled cfg s m h
  exact srcCommand_ignored_prepared cfg _ ht hp m'

/-- Whether an output is the failure of the preparation. -/
def GnbOut.isPrepFail : GnbOut → Bool
  | .preparationFailed .. => true
  | _ => false

/-- (a)(b) The failure is accepted only in the preparation, which it ends (idle, timer stopped). -/
theorem srcPrepFailure_enabled (s : GnbState) (m : NgMsg)
    (h : ∃ o ∈ envOf (srcPrepFailure cfg s m).2.2, o.isPrepFail = true) :
    (∃ ht, s.src = .preparing ht) ∧ (srcPrepFailure cfg s m).1.src = .idle ∧
      (srcPrepFailure cfg s m).2.1 = [.stop .prep] := by
  obtain ⟨o, ho, hc⟩ := h
  by_cases hid : s.srcIds m = true
  · rcases hs : s.src with _ | ht | ht | r <;>
      simp [srcPrepFailure, hid, hs, ign, envOf, ranDirs] at ho ⊢ <;>
      (try (subst ho; simp [GnbOut.isPrepFail] at hc)) <;> done
  · simp [srcPrepFailure, hid, ign, envOf] at ho
    subst ho; simp [GnbOut.isPrepFail] at hc

/-- After the source node initiated the Handover Cancel procedure, a HANDOVER COMMAND and a
HANDOVER PREPARATION FAILURE for this UE are both ignored: no state change and no message. -/
theorem ignored_after_cancel (cfg : Cfg) (s : GnbState) (m : NgMsg) (r : Bool)
    (hs : s.src = .cancelling r) (hi : s.srcIds m = true) :
    srcCommand cfg s m = ign s .afterCancel ∧ srcPrepFailure cfg s m = ign s .afterCancel := by
  simp [srcCommand, srcPrepFailure, hs, hi]

/-- From the initiation of the Handover Cancel procedure on, while the cancellation is pending
and once it has completed, a HANDOVER COMMAND and a HANDOVER PREPARATION FAILURE for this UE
are ignored. -/
@[req "REQ-38413-8.4.1.3-004"]
theorem late_command_and_failure_ignored (cfg : Cfg) (s : GnbState) (m : NgMsg)
    (cause : Cause) (resume : Bool) (ht : _)
    (hs : s.src = .preparing ht ∨ s.src = .prepared ht) (hi : s.srcIds m = true) :
    let pending := (srcCancel s cause resume).1
    let done := (srcCancelDone pending).1
    srcCommand cfg pending m = ign pending .afterCancel ∧
      srcPrepFailure cfg pending m = ign pending .afterCancel ∧
      srcCommand cfg done m = ign done .noContext ∧
      srcPrepFailure cfg done m = ign done .noContext := by
  have hp : (srcCancel s cause resume).1 = { s with src := .cancelling resume } := by
    rcases hs with hs | hs <;> simp [srcCancel, hs]
  have hd : (srcCancelDone { s with src := .cancelling resume }).1 = { s with src := .idle } := by
    simp [srcCancelDone]
  have h1 : ({ s with src := .cancelling resume } : GnbState).srcIds m = true := hi
  have h2 : ({ s with src := .idle } : GnbState).srcIds m = true := hi
  simp only [hp, hd]
  simp [srcCommand, srcPrepFailure, h1, h2]

/-- (b) The cancellation ends in `idle`. -/
theorem srcCancelDone_idle (s : GnbState) (r : Bool) (h : s.src = .cancelling r) :
    (srcCancelDone s).1.src = .idle := by
  simp [srcCancelDone, h]

/-- The cancellation completes only when it was initiated. -/
theorem srcCancelDone_other (s : GnbState) (h : ∀ r, s.src ≠ .cancelling r) :
    srcCancelDone s = ign s .noContext := by
  unfold srcCancelDone
  rcases hs : s.src with _ | ht | ht | r
  · rfl
  · rfl
  · rfl
  · exact absurd hs (h r)

/-- (b) HANDOVER SUCCESS ends the source role. -/
theorem srcSuccess_idle (s : GnbState) (m : NgMsg) (ht : Nat) (hs : s.src = .prepared ht)
    (hid : s.srcIds m = true) : (srcSuccess s m).1.src = .idle := by
  simp [srcSuccess, hs, hid]

/-- The Handover Preparation starts `TNGRELOCprep` and no other timer. -/
theorem srcStart_timers (s : GnbState) (h : HoStart) (hs : s.src = .idle) :
    (srcStart cfg s h).2.1 = [.start .prep cfg.tPrep] := by
  simp [srcStart, hs]

/-- The command stops `TNGRELOCprep` and starts `TNGRELOCoverall`. -/
theorem srcCommand_timers (s : GnbState) (m : NgMsg) (ht : Nat) (hs : s.src = .preparing ht)
    (hid : s.srcIds m = true) (hv : invalidTunnel cfg.codec m = false) :
    (srcCommand cfg s m).2.1 = [.stop .prep, .start .overall cfg.tOverall] := by
  simp [srcCommand, hs, hid, hv]

/-- The cancellation stops both timers. -/
theorem srcCancel_timers (s : GnbState) (c : Cause) (resume : Bool) (ht : Nat)
    (hs : s.src = .preparing ht ∨ s.src = .prepared ht) :
    (srcCancel s c resume).2.1 = [.stop .prep, .stop .overall] := by
  rcases hs with hs | hs <;> simp [srcCancel, hs]

/-- The expiry of `TNGRELOCprep` in the preparation starts the cancellation. -/
theorem srcPrepExpiry_cancels (s : GnbState) (ht : Nat) (hs : s.src = .preparing ht) :
    (srcPrepExpiry cfg s).1.src = .cancelling false := by
  simp [srcPrepExpiry, hs, srcCancel]

end Source

/-! ## Target NG-RAN node -/

section Target

variable (cfg : Cfg)

/-- (a) The admission result is used once: the role leaves `allocating`. -/
theorem tgtAllocation_leaves (s : GnbState) (r : AllocResult) (a : Nat) (ids : List Nat)
    (n : Bool) (q : NgMsg) (hs : s.tgt = .allocating a ids n q) :
    ∀ a' ids' n' q', (tgtAllocation cfg s r).1.tgt ≠ .allocating a' ids' n' q' := by
  intro a' ids' n' q'
  unfold tgtAllocation
  simp only [hs]
  split
  · simp
  · split <;> simp <;> split <;> simp

/-- (a) Without a request in admission, the result is ignored. -/
theorem tgtAllocation_ignored (s : GnbState) (r : AllocResult)
    (h : ∀ a ids n q, s.tgt ≠ .allocating a ids n q) : tgtAllocation cfg s r = ign s .noContext := by
  unfold tgtAllocation
  rcases hs : s.tgt with _ | ⟨a, ids, n, q⟩ | ⟨a, r', f⟩ | ⟨a, r', f⟩
  · rfl
  · exact absurd hs (h a ids n q)
  · rfl
  · rfl

/-- (c) HANDOVER NOTIFY carries the pair of the prepared handover. -/
theorem tgtNotify_ids (s : GnbState) (uli : Val) (n : Bool) (a r : Nat) (f : Bool)
    (hs : s.tgt = .prepared a r f) :
    ∀ m ∈ msgsOf (tgtNotify s uli n).2.2, HasIds a r m := by
  intro m hm
  simp [tgtNotify, hs, msgsOf] at hm
  subst hm
  exact mkMsg_idIes2 _ _ _ _ _ _ _

/-- (b) HANDOVER NOTIFY is sent once: the role then is `notified`. -/
theorem tgtNotify_once (s : GnbState) (uli : Val) (n : Bool) (a r : Nat) (f : Bool)
    (hs : s.tgt = .prepared a r f) :
    (tgtNotify s uli n).1.tgt = .notified a r f ∧
    ∀ uli' n', msgsOf (tgtNotify (tgtNotify s uli n).1 uli' n').2.2 = [] := by
  refine ⟨by simp [tgtNotify, hs], ?_⟩
  intro uli' n'
  simp [tgtNotify, hs, msgsOf, ign]

/-- The target never reports as admitted a session whose Handover Request Acknowledge Transfer
lacks the required content (`ackTransferOk`). -/
theorem checkAdmitted_conform (cfg : Cfg) (req : NgMsg) (fwd : FwdChoice)
    (res : List (Nat × SessionResult)) :
    ∀ p ∈ checkAdmitted cfg req fwd res, ∀ t, p.2 = .admitted t →
      ackTransferOk cfg req fwd p.1 t = true := by
  intro p hp t ht
  unfold checkAdmitted at hp
  obtain ⟨⟨i, r⟩, hr, rfl⟩ := List.mem_map.mp hp
  cases r with
  | admitted t' =>
    by_cases h : ackTransferOk cfg req fwd i t' = true
    · simp [h] at ht ⊢
      subst ht; exact h
    · simp [h] at ht
  | failed t' => simp at ht

/-- With every contested sentence read as relaxed, `fwdOk` checks nothing. -/
theorem fwdOk_relaxed (cfg : Cfg) (req : NgMsg) (fwd : FwdChoice) (i : Nat) (v : Val)
    (h1 : cfg.readings.dataFwdAccepted = .relaxed) (h2 : cfg.readings.securityResult = .relaxed)
    (h3 : cfg.readings.secondaryNode = .relaxed) (h4 : cfg.readings.dlFwdTnl = .relaxed)
    (h5 : cfg.readings.ulFwdTnl = .relaxed) (h6 : cfg.readings.drbFwdTnl = .relaxed)
    (h7 : cfg.readings.interSysFwdTnl = .relaxed) :
    fwdOk cfg req fwd i v = true := by
  unfold fwdOk
  have hr : (Reading.relaxed == Reading.relaxed) = true := by decide
  simp [h1, h2, h3, h4, h5, h6, h7, hr]

/-- For every value of the readings, a session reported as admitted has a transfer IE that
decodes and satisfies `fwdOk` for the readings in force (the strict readings are enforced). -/
theorem checkAdmitted_fwd_conform (cfg : Cfg) (req : NgMsg) (fwd : FwdChoice)
    (res : List (Nat × SessionResult)) :
    ∀ p ∈ checkAdmitted cfg req fwd res, ∀ t, p.2 = .admitted t →
      ∃ v, cfg.codec.dec "HandoverRequestAcknowledgeTransfer" t = some v ∧
        fwdOk cfg req fwd p.1 v = true := by
  intro p hp t ht
  have h := checkAdmitted_conform cfg req fwd res p hp t ht
  unfold ackTransferOk at h
  cases hd : cfg.codec.dec "HandoverRequestAcknowledgeTransfer" t with
  | none => simp [hd] at h
  | some v =>
    refine ⟨v, rfl, ?_⟩
    simp only [hd, Bool.and_eq_true] at h
    exact h.1.2

theorem sessionLists_adm (ids : List Nat) (res : List (Nat × SessionResult)) (d : List UInt8) :
    (sessionLists ids res d).1.map (·.1) = ids.filter (admittedIn res) ∧
    (sessionLists ids res d).2.map (·.1) = ids.filter (fun i => !admittedIn res i) := by
  simp [sessionLists, List.map_map, Function.comp_def]

/-- The per-session reports: the admitted and the failed sessions are the requested sessions
split by whether an admission result exists for them, each requested session exactly once. -/
theorem sessionLists_partition (ids : List Nat) (res : List (Nat × SessionResult)) (d : List UInt8) :
    ((sessionLists ids res d).1.map (·.1) ++ (sessionLists ids res d).2.map (·.1)).Perm ids := by
  obtain ⟨h1, h2⟩ := sessionLists_adm ids res d
  rw [h1, h2]
  exact List.filter_append_perm _ _

/-- The PDU sessions of the acknowledge are among the requested ones. -/
theorem sessionLists_subset (ids : List Nat) (res : List (Nat × SessionResult)) (d : List UInt8) :
    ∀ i ∈ (sessionLists ids res d).1.map (·.1) ++ (sessionLists ids res d).2.map (·.1), i ∈ ids :=
  fun _ hi => (sessionLists_partition ids res d).subset hi

end Target

/-! ## Path switch of the NG-RAN node -/

section PathSwitch

variable (cfg : Cfg)

/-- (c) PATH SWITCH REQUEST is the first message of a new connection: it carries the new RAN UE
NGAP ID. -/
theorem psStart_ran (s : GnbState) (p : PsStart) :
    ∀ m ∈ msgsOf (psStart cfg s p).2.2, m.ranUeId = some p.ran := by
  intro m hm
  unfold psStart at hm
  repeat' split at hm
  all_goals simp [msgsOf, ign] at hm
  all_goals subst hm
  all_goals simp [mkPathSwitchRequest, mkMsg, idRANUENGAPID, ie, Val.nat?]

/-- (a)(b) A path switch request is answered once: the acknowledge or failure leaves the
`requested` state. -/
theorem psAck_leaves (s : GnbState) (m : NgMsg) (ran a : Nat) (noPdu : Bool)
    (hs : s.ps = .requested ran noPdu) (hr : m.ranUeId = some ran) (ha : m.amfUeId = some a) :
    (psAck cfg s m).1.ps = .idle ∨ (psAck cfg s m).1.ps = .done a ran := by
  simp only [psAck, hs, ha, hr]
  simp
  split <;> simp

end PathSwitch

/-! ## AMF -/

section Amf

variable (cfg : Cfg)

/-- (a) The command or failure of the preparation is sent only after the HANDOVER REQUIRED
(state `required`), and once. -/
theorem aPrepared_enabled (s : AmfState) (c : HoCmd) (h : msgsOf (aPrepared s c).2 ≠ []) :
    (∃ ids, s.src = .required ids) ∧ (aPrepared s c).1.src = .commanded := by
  unfold aPrepared at h ⊢
  rcases hs : s.src with _ | ids | _ <;> simp [hs, aign, msgsOf] at h ⊢

theorem aPrepared_commanded (s : AmfState) (hs : s.src = .commanded) (c : HoCmd)
    (cause : Cause) (k : Option (List UInt8)) :
    msgsOf (aPrepared s c).2 = [] ∧ msgsOf (aPrepareFailed s cause k).2 = [] := by
  simp [aPrepared, aPrepareFailed, hs, aign, msgsOf]

theorem aPrepared_once (s : AmfState) (c c' : HoCmd) (cause : Cause) (k : Option (List UInt8))
    (h : msgsOf (aPrepared s c).2 ≠ []) :
    msgsOf (aPrepared (aPrepared s c).1 c').2 = [] ∧
    msgsOf (aPrepareFailed (aPrepared s c).1 cause k).2 = [] :=
  aPrepared_commanded _ (aPrepared_enabled s c h).2 c' cause k

/-- (c) Messages of the source connection carry the pair of the connection. -/
theorem aCancel_ids (s : AmfState) (m : NgMsg) :
    ∀ x ∈ msgsOf (aCancel s m).2, HasIds s.amf s.ran x := by
  intro x hx
  unfold aCancel at hx
  split at hx <;> (try split at hx) <;> simp [msgsOf, aign] at hx <;>
    (try (subst hx; simp only [mkHandoverCancelAcknowledge]; exact mkMsg_idIes _ _ _ _ _ _))

theorem aPrepared_ids (s : AmfState) (c : HoCmd) :
    ∀ x ∈ msgsOf (aPrepared s c).2, HasIds s.amf s.ran x := by
  intro x hx
  unfold aPrepared at hx
  split at hx <;> simp [msgsOf, aign] at hx <;>
    (try (subst hx; simp only [mkHandoverCommand, List.append_assoc]; exact mkMsg_idIes _ _ _ _ _ _))

theorem aPrepareFailed_ids (s : AmfState) (cause : Cause) (k : Option (List UInt8)) :
    ∀ x ∈ msgsOf (aPrepareFailed s cause k).2, HasIds s.amf s.ran x := by
  intro x hx
  unfold aPrepareFailed at hx
  split at hx <;> simp [msgsOf, aign] at hx <;>
    (try (subst hx; simp only [mkHandoverPreparationFailure, List.append_assoc]; exact mkMsg_idIes _ _ _ _ _ _))

theorem aSendSuccess_ids (s : AmfState) :
    ∀ x ∈ msgsOf (aSendSuccess s).2, HasIds s.amf s.ran x := by
  intro x hx
  unfold aSendSuccess at hx
  split at hx <;> simp [msgsOf, aign] at hx <;>
    (try (subst hx; simp only [mkHandoverSuccess]; exact mkMsg_idIes _ _ _ _ _ _))

/-- (c) Path switch answers carry the new RAN UE NGAP ID and the AMF UE NGAP ID of the new
connection. -/
theorem aPsResult_ids (s : AmfState) (r : PsResult) (ran : Nat) (noPdu : Bool)
    (hs : s.ps = .switching ran noPdu) :
    ∀ x ∈ msgsOf (aPsResult s r).2, HasIds r.amf ran x := by
  intro x hx
  simp only [aPsResult, hs] at hx
  split at hx <;> simp [msgsOf] at hx <;> subst hx <;>
    simp only [mkPathSwitchRequestAcknowledge, mkPathSwitchRequestFailure, List.append_assoc] <;>
    first
      | exact mkMsg_ordered_idIes _ _ _ _ _ _
      | exact mkMsg_idIes _ _ _ _ _ _

/-- (b) The cancellation always leaves the source role idle. -/
theorem aCancel_idle (s : AmfState) (m : NgMsg) (h : s.srcIds m = true) :
    (aCancel s m).1.src = .idle := by
  rcases hs : s.src with _ | ids | _ <;> simp [aCancel, h, hs]

/-- (b)(a) The path switch answer leaves the `switching` state: one answer per request. -/
theorem aPsResult_leaves (s : AmfState) (r : PsResult) (ran : Nat) (noPdu : Bool)
    (hs : s.ps = .switching ran noPdu) :
    ∀ ran' n', (aPsResult s r).1.ps ≠ .switching ran' n' := by
  intro ran' n'
  simp only [aPsResult, hs]
  split <;> simp

/-- An AMF in `idle` source state sends no command. -/
theorem aPrepared_idle (s : AmfState) (hs : s.src = .idle) (c : HoCmd) :
    msgsOf (aPrepared s c).2 = [] := by
  simp [aPrepared, hs, aign, msgsOf]

end Amf

/-! ## Machine level -/

section Machines

variable (cfg : Cfg)

/-- The identifiers of the source connection are never changed by a message. -/
theorem onMsg_ids (s : GnbState) (m : NgMsg) :
    (onMsg cfg s m).1.srcAmf = s.srcAmf ∧ (onMsg cfg s m).1.srcRan = s.srcRan := by
  unfold onMsg srcCommand srcPrepFailure srcCancelDone srcSuccess tgtRequest tgtStatus
    tgtEarlyStatus psAck psFailure ign
  split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;>
    simp_all

/-- ... nor by an input of the environment. -/
theorem onEnv_ids (s : GnbState) (e : GnbEnv) :
    (onEnv cfg s e).1.srcAmf = s.srcAmf ∧ (onEnv cfg s e).1.srcRan = s.srcRan := by
  cases e <;>
  unfold onEnv srcStart srcCancel srcPduMgmt srcCancelDone srcUlStatus srcUlEarlyStatus
    tgtAllocation tgtNotify psStart psQosFailure rrcStateChange ign srcCancel <;>
  (repeat' split) <;> simp_all

/-- ... nor by the expiry of a timer. -/
theorem gnbHandle_expiry_ids (ctx : TCtx GTimer) (s : GnbState) (t : GTimer) :
    (gnbHandle cfg ctx s (.expiry t)).1.srcAmf = s.srcAmf ∧
    (gnbHandle cfg ctx s (.expiry t)).1.srcRan = s.srcRan := by
  cases t <;> unfold gnbHandle srcPrepExpiry srcOverallExpiry srcCancel ign <;>
  (repeat' split) <;> simp_all

/-- (c) The UE NGAP ID pair of the source connection of the NG-RAN node never changes, for every
input sequence, configuration and order of simultaneous expiries. -/
theorem gnb_srcIds_invariant (A R : Nat) (ord : ExpiryOrder GTimer)
    (is : List (TInput (NgMsg ⊕ GnbEnv))) :
    let s := ((gnb cfg A R ord).run (gnb cfg A R ord).init is).1.st
    s.srcAmf = A ∧ s.srcRan = R := by
  intro s
  have key : (gnb cfg A R ord).Stable (fun (s : TState GnbState GTimer) => s.st.srcAmf = A ∧ s.st.srcRan = R) := by
    intro s i h
    cases i with
    | input x =>
      cases x with
      | inl m =>
        simp only [gnb, TimedMachine.toMachine, TimedMachine.handleEvent, TimedMachine.react, gnbT,
          gnbHandle]
        exact ⟨(onMsg_ids cfg s.st m).1.trans h.1, (onMsg_ids cfg s.st m).2.trans h.2⟩
      | inr e =>
        simp only [gnb, TimedMachine.toMachine, TimedMachine.handleEvent, TimedMachine.react, gnbT,
          gnbHandle]
        exact ⟨(onEnv_ids cfg s.st e).1.trans h.1, (onEnv_ids cfg s.st e).2.trans h.2⟩
    | tick =>
      simp only [gnb, TimedMachine.toMachine]
      exact TimedMachine.handleExpiries_preserve (P := fun (s : TState GnbState GTimer) => s.st.srcAmf = A ∧ s.st.srcRan = R)
        (fun s' t hs => by
          simp only [TimedMachine.handleEvent, TimedMachine.react, gnbT]
          exact ⟨(gnbHandle_expiry_ids cfg _ s'.st t).1.trans hs.1,
                 (gnbHandle_expiry_ids cfg _ s'.st t).2.trans hs.2⟩) _ _ h
  exact Machine.invariant (P := fun (s : TState GnbState GTimer) => s.st.srcAmf = A ∧ s.st.srcRan = R) ⟨rfl, rfl⟩ key is

end Machines

/-! ## NGAP IE Support Information of the target -/

/-- When the target accepts a HANDOVER REQUEST that asks for NGAP IE support information, it
sends the information of `supportInfoOf` with the HANDOVER REQUEST ACKNOWLEDGE. -/
@[req "REQ-38413-8.4.2.2-111"]
theorem tgtAllocation_accept_reports_ie_support (cfg : Cfg) (s : GnbState) (res : AllocResult)
    (a : Nat) (ids : List Nat) (noPdu : Bool) (req : NgMsg)
    (hs : s.tgt = .allocating a ids noPdu req) (hreq : supportInfoOf cfg req ≠ [])
    (hacc : (tgtAllocation cfg s res).1.tgt ≠ .idle) :
    ∃ adm fail container extra, (tgtAllocation cfg s res).2.2 =
      [.inl (mkHandoverRequestAcknowledge a res.ran adm fail container extra),
       .inr (.supportInfo (supportInfoOf cfg req))] := by
  unfold tgtAllocation at hacc ⊢
  simp only [hs] at hacc ⊢
  cases ho : res.outcome with
  | failure cause cont =>
    simp only [ho] at hacc
    exact absurd rfl hacc
  | done results container extra =>
    simp only [ho] at hacc ⊢
    split at hacc
    · exact absurd rfl hacc
    · rename_i h
      rw [ite_eq_right h]
      exact ⟨_, _, _, _, rfl⟩

/-- When the target does not accept a HANDOVER REQUEST that asks for NGAP IE support
information, whether on arrival or after admission control, it sends the information of
`supportInfoOf` with the HANDOVER FAILURE. -/
@[req "REQ-38413-8.4.2.3-002"]
theorem tgt_reject_reports_ie_support (cfg : Cfg) :
    (∀ (s : GnbState) (res : AllocResult) (a : Nat) (ids : List Nat) (noPdu : Bool) (req : NgMsg),
      s.tgt = .allocating a ids noPdu req → supportInfoOf cfg req ≠ [] →
      (tgtAllocation cfg s res).1.tgt = .idle →
      ∃ cause container, (tgtAllocation cfg s res).2.2 =
        [.inl (mkHandoverFailure a cause container),
         .inr (.supportInfo (supportInfoOf cfg req))]) ∧
    (∀ (s : GnbState) (m : NgMsg) (a : Nat) (r : FailReason),
      s.tgt = .idle → m.amfUeId = some a → rejectReason? cfg m = some r →
      supportInfoOf cfg m ≠ [] →
      (tgtRequest cfg s m).2.2 =
        [.inl (mkHandoverFailure a (cfg.cause r) none), .inr (.requestRejected r),
         .inr (.supportInfo (supportInfoOf cfg m))]) := by
  refine ⟨fun s res a ids noPdu req hs hreq hrej => ?_, fun s m a r hs ha hr hreq => ?_⟩
  · unfold tgtAllocation at hrej ⊢
    simp only [hs] at hrej ⊢
    cases ho : res.outcome with
    | failure cause cont => exact ⟨cause, cont, rfl⟩
    | done results container extra =>
      simp only [ho] at hrej ⊢
      split at hrej
      · rename_i h
        rw [ite_eq_left h]
        exact ⟨_, _, rfl⟩
      · exact TgtSt.noConfusion hrej
  · unfold tgtRequest
    simp only [hs, ha, hr]
    rfl

/-! ## RRC Inactive Transition Report requested at the path switch (8.4.4.2) -/

section InactiveReport

variable (cfg : Cfg)

/-- "Single RRC connected state report" received while the UE is in RRC_INACTIVE: one report is
sent on the acknowledgement and one more when the UE returns to RRC_CONNECTED, after which no
report is pending. -/
@[req "REQ-38413-8.4.4.2-106"]
theorem single_report_while_inactive (s : GnbState) (m : NgMsg) (ran a : Nat) (noPdu : Bool)
    (uli : Val) (hs : s.ps = .requested ran noPdu) (ha : m.amfUeId = some a)
    (hr : m.ranUeId = some ran) (hn : nssaiInconsistent m = false)
    (hv : (m.find? idRRCInactiveTransitionReportRequest).bind Val.enum? = some 1)
    (hsup : cfg.supports "psRrcInactiveReport" = true) (hi : s.rrcInactive = true) :
    .inl (rrcReportMsg a ran true s.uli) ∈ (psAck cfg s m).2.2 ∧
      (rrcStateChange (psAck cfg s m).1 false uli).2.2 = [.inl (rrcReportMsg a ran false uli)] ∧
      (rrcStateChange (psAck cfg s m).1 false uli).1.report = .none := by
  have hh : m.has idRRCInactiveTransitionReportRequest = true := by
    unfold NgMsg.has
    cases h : m.find? idRRCInactiveTransitionReportRequest <;> simp [h] at hv ⊢
  have h1 : (psAck cfg s m).1.ps = .done a ran := by simp [psAck, hs, ha, hr, hn]
  have h2 : (psAck cfg s m).1.report = .singleOnConnected := by
    simp [psAck, hs, ha, hr, hn, hv, hsup, hi, hh, psReportInit]
  have h3 : (psAck cfg s m).1.rrcInactive = true := by simp [psAck, hs, ha, hr, hn, hi]
  refine ⟨?_, ?_, ?_⟩
  · simp [psAck, hs, ha, hr, hn, hv, hsup, hi, psReportInit]
  · simp [rrcStateChange, GnbState.conn?, h1, h2, h3]
  · simp [rrcStateChange, GnbState.conn?, h1, h2, h3]

/-- "Subsequent state transition report": one report is sent on the acknowledgement, then one
at each entry into or exit from RRC_INACTIVE, and the reporting stays in force. -/
@[req "REQ-38413-8.4.4.2-107"]
theorem subsequent_reports_from_path_switch (s : GnbState) (m : NgMsg) (ran a : Nat)
    (noPdu : Bool) (hs : s.ps = .requested ran noPdu) (ha : m.amfUeId = some a)
    (hr : m.ranUeId = some ran) (hn : nssaiInconsistent m = false)
    (hv : (m.find? idRRCInactiveTransitionReportRequest).bind Val.enum? = some 0)
    (hsup : cfg.supports "psRrcInactiveReport" = true) :
    .inl (rrcReportMsg a ran s.rrcInactive s.uli) ∈ (psAck cfg s m).2.2 ∧
      (psAck cfg s m).1.report = .subsequent ∧ (psAck cfg s m).1.conn? = some (a, ran) ∧
      ∀ (t : GnbState) (x y : Nat) (inactive : Bool) (uli : Val),
        t.report = .subsequent → t.conn? = some (x, y) → inactive ≠ t.rrcInactive →
          (rrcStateChange t inactive uli).2.2 = [.inl (rrcReportMsg x y inactive uli)] ∧
            (rrcStateChange t inactive uli).1.report = .subsequent := by
  have hh : m.has idRRCInactiveTransitionReportRequest = true := by
    unfold NgMsg.has
    cases h : m.find? idRRCInactiveTransitionReportRequest <;> simp [h] at hv ⊢
  have h1 : (psAck cfg s m).1.ps = .done a ran := by simp [psAck, hs, ha, hr, hn]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [psAck, hs, ha, hr, hn, hv, hsup, psReportInit]
  · simp [psAck, hs, ha, hr, hn, hv, hsup, hh, psReportInit]
  · simp [GnbState.conn?, h1]
  · intro t x y inactive uli ht hc hne
    simp [rrcStateChange, hc, ht, hne]

end InactiveReport

end FiveGLean.TS38413.Mobility
