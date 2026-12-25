/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38331.PagingRest
import FiveGLean.TS38331.SidelinkRelayMsg

/-!
# TS 38.331 clause 5.3.2.3: what the reception of paging does, case by case

Statements about `record` and `groupPaging` that spell out the conditions under
which each cause is set and each action on the multicast sessions is taken, and
the Uu message transfers a relay UE starts.
-/

namespace FiveGLean.TS38331.PagingRest

open FiveGLean.Spec

/-! ## A record with the I-RNTI of an inactive UE -/

/-- Access Identity 1. -/
@[req "REQ-38331-5.3.2.3-004"]
theorem inactive_identity_1_resumes_mps (u : Ue) (c a m : Bool) (g : GroupList) (i : Nat)
    (h : u.inactive = true) (k : i = u.iRnti) (one : u.accessIdentities.contains 1 = true) :
    record u c a m g (.fullIRnti i) = [.resume "mps-PriorityAccess"] := by
  simp only [record, resumeCause, priorityCause, h, k, one, BEq.rfl, Bool.and_self, ↓reduceIte]

/-- Access Identity 2, without Access Identity 1. -/
@[req "REQ-38331-5.3.2.3-005"]
theorem inactive_identity_2_resumes_mcs (u : Ue) (c a m : Bool) (g : GroupList) (i : Nat)
    (h : u.inactive = true) (k : i = u.iRnti) (one : u.accessIdentities.contains 1 = false)
    (two : u.accessIdentities.contains 2 = true) :
    record u c a m g (.fullIRnti i) = [.resume "mcs-PriorityAccess"] := by
  simp only [record, resumeCause, priorityCause, h, k, one, two, BEq.rfl, Bool.and_self,
    Bool.false_eq_true, ↓reduceIte]

/-- An Access Identity from 11 to 15, without Access Identities 1 and 2. -/
@[req "REQ-38331-5.3.2.3-006"]
theorem inactive_identity_11_to_15_resumes_high (u : Ue) (c a m : Bool) (g : GroupList) (i : Nat)
    (h : u.inactive = true) (k : i = u.iRnti) (one : u.accessIdentities.contains 1 = false)
    (two : u.accessIdentities.contains 2 = false)
    (high : (u.accessIdentities.any fun j => 11 ≤ j && j ≤ 15) = true) :
    record u c a m g (.fullIRnti i) = [.resume "highPriorityAccess"] := by
  simp only [record, resumeCause, priorityCause, h, k, one, two, high, BEq.rfl, Bool.and_self,
    Bool.false_eq_true, ↓reduceIte]

/-- No Access Identity that sets the cause, `mt-SDT` indicated, the SDT
conditions fulfilled and no joined session that requires connected mode. -/
@[req "REQ-38331-5.3.2.3-007"]
theorem inactive_mt_sdt_resumes (u : Ue) (c a : Bool) (g : GroupList) (i : Nat)
    (h : u.inactive = true) (k : i = u.iRnti) (none : priorityCause u.accessIdentities = .none)
    (sdt : u.sdtPossible = true)
    (group : g.present = false ∨ g.joined = false ∨ g.allReceivableInactive = true) :
    record u c a true g (.fullIRnti i) = [.resume "mt-SDT"] := by
  have gr : (!g.present || !g.joined || g.allReceivableInactive) = true := by
    rcases group with x | x | x <;> simp [x]
  simp [record, resumeCause, h, k, none, sdt, gr]

/-- The same, but a joined session of `pagingGroupList` requires connected
mode: the cause is `mt-Access`. -/
@[req "REQ-38331-5.3.2.3-008"]
theorem inactive_mt_sdt_group_resumes_access (u : Ue) (c a : Bool) (g : GroupList) (i : Nat)
    (h : u.inactive = true) (k : i = u.iRnti) (none : priorityCause u.accessIdentities = .none)
    (listed : g.present = true) (joined : g.joined = true)
    (connected : g.allReceivableInactive = false) :
    record u c a true g (.fullIRnti i) = [.resume "mt-Access"] := by
  simp [record, resumeCause, h, k, none, listed, joined, connected]

/-- Without the `mt-SDT` indication or without the SDT conditions, and with no
Access Identity that sets the cause, the cause is `mt-Access`. -/
@[req "REQ-38331-5.3.2.3-009"]
theorem inactive_without_mt_sdt_resumes_access (u : Ue) (c a m : Bool) (g : GroupList) (i : Nat)
    (h : u.inactive = true) (k : i = u.iRnti) (none : priorityCause u.accessIdentities = .none)
    (no : m = false ∨ u.sdtPossible = false) :
    record u c a m g (.fullIRnti i) = [.resume "mt-Access"] := by
  rcases no with x | x <;> simp [record, resumeCause, h, k, none, x]

/-! ## Group paging of an inactive UE that no record names -/

/-- A joined session is not received in inactive: the UE resumes, with the cause
set by its Access Identities. -/
theorem group_resume (c : GroupCtx) (l : List Session) (h : c.inactive = true)
    (a : c.addressed = none) (s : Session) (hs : s ∈ joinedSessions l)
    (r : s.receivedInactive = false) :
    groupPaging c l = [.resume (groupResumeCause c.accessIdentities)] := by
  have ne : (joinedSessions l).isEmpty = false := by
    cases e : joinedSessions l with
    | nil => rw [e] at hs; cases hs
    | cons => rfl
  have some : ((joinedSessions l).any fun s => !s.receivedInactive) = true :=
    List.any_eq_true.mpr ⟨s, hs, by simp [r]⟩
  simp only [groupPaging, ne, h, a, some, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

/-- Access Identity 1. -/
@[req "REQ-38331-5.3.2.3-015"]
theorem group_resume_identity_1 (c : GroupCtx) (l : List Session) (h : c.inactive = true)
    (a : c.addressed = none) (s : Session) (hs : s ∈ joinedSessions l)
    (r : s.receivedInactive = false) (one : c.accessIdentities.contains 1 = true) :
    groupPaging c l = [.resume "mps-PriorityAccess"] := by
  rw [group_resume c l h a s hs r]
  simp only [groupResumeCause, priorityCause, one, ↓reduceIte, Option.getD_some]

/-- Access Identity 2, without Access Identity 1. -/
@[req "REQ-38331-5.3.2.3-016"]
theorem group_resume_identity_2 (c : GroupCtx) (l : List Session) (h : c.inactive = true)
    (a : c.addressed = none) (s : Session) (hs : s ∈ joinedSessions l)
    (r : s.receivedInactive = false) (one : c.accessIdentities.contains 1 = false)
    (two : c.accessIdentities.contains 2 = true) :
    groupPaging c l = [.resume "mcs-PriorityAccess"] := by
  rw [group_resume c l h a s hs r]
  simp only [groupResumeCause, priorityCause, one, two, Bool.false_eq_true, ↓reduceIte,
    Option.getD_some]

/-- An Access Identity from 11 to 15, without Access Identities 1 and 2. -/
@[req "REQ-38331-5.3.2.3-017"]
theorem group_resume_identity_11_to_15 (c : GroupCtx) (l : List Session) (h : c.inactive = true)
    (a : c.addressed = none) (s : Session) (hs : s ∈ joinedSessions l)
    (r : s.receivedInactive = false) (one : c.accessIdentities.contains 1 = false)
    (two : c.accessIdentities.contains 2 = false)
    (high : (c.accessIdentities.any fun j => 11 ≤ j && j ≤ 15) = true) :
    groupPaging c l = [.resume "highPriorityAccess"] := by
  rw [group_resume c l h a s hs r]
  simp only [groupResumeCause, priorityCause, one, two, high, Bool.false_eq_true, ↓reduceIte,
    Option.getD_some]

/-- No Access Identity that sets the cause. -/
@[req "REQ-38331-5.3.2.3-018"]
theorem group_resume_access (c : GroupCtx) (l : List Session) (h : c.inactive = true)
    (a : c.addressed = none) (s : Session) (hs : s ∈ joinedSessions l)
    (r : s.receivedInactive = false) (none : priorityCause c.accessIdentities = .none) :
    groupPaging c l = [.resume "mt-Access"] := by
  rw [group_resume c l h a s hs r]
  simp only [groupResumeCause, none, Option.getD_none]

/-- Every joined session is received in inactive with reception allowed: the UE
stays in inactive. -/
theorem group_stays (c : GroupCtx) (l : List Session) (h : c.inactive = true)
    (a : c.addressed = none) (ne : joinedSessions l ≠ [])
    (r : ∀ s ∈ joinedSessions l, s.receivedInactive = true)
    (al : ∀ s ∈ joinedSessions l, s.inactiveAllowed = true) :
    groupPaging c l = stayInactive c (joinedSessions l) := by
  have e : (joinedSessions l).isEmpty = false := by
    cases x : joinedSessions l with
    | nil => exact absurd x ne
    | cons => rfl
  have x : ((joinedSessions l).any fun s => !s.receivedInactive) = false :=
    List.any_eq_false.mpr fun s hs => by simp [r s hs]
  have y : ((joinedSessions l).any fun s => !s.inactiveAllowed) = false :=
    List.any_eq_false.mpr fun s hs => by simp [al s hs]
  simp only [groupPaging, e, h, a, x, y, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

/-- The UE then monitors the G-RNTI of each joined session that has one. -/
@[req "REQ-38331-5.3.2.3-020"]
theorem staying_monitors_g_rnti (c : GroupCtx) (l : List Session) (h : c.inactive = true)
    (a : c.addressed = none) (r : ∀ s ∈ joinedSessions l, s.receivedInactive = true)
    (al : ∀ s ∈ joinedSessions l, s.inactiveAllowed = true) (s : Session)
    (hs : s ∈ joinedSessions l) (k : s.gRntiConfigured = true) :
    .monitorGRnti s.tmgi ∈ groupPaging c l := by
  have ne : joinedSessions l ≠ [] := by
    intro x; rw [x] at hs; cases hs
  rw [group_stays c l h a ne r al]
  exact List.mem_append_left _ (List.mem_map.mpr ⟨s, List.mem_filter.mpr ⟨hs, k⟩, rfl⟩)

/-- Told to stop for every joined session: the PTM configuration of
`RRCRelease` applies and, when multicast MCCH is present, the UE monitors its
RNTI and acquires `MBSMulticastConfiguration`. -/
@[req "REQ-38331-5.3.2.3-021" "REQ-38331-5.3.2.3-022" "REQ-38331-5.3.2.3-023"]
theorem staying_all_stopped (c : GroupCtx) (l : List Session) (h : c.inactive = true)
    (a : c.addressed = none) (ne : joinedSessions l ≠ [])
    (r : ∀ s ∈ joinedSessions l, s.receivedInactive = true)
    (al : ∀ s ∈ joinedSessions l, s.inactiveAllowed = true)
    (stopped : ∀ s ∈ joinedSessions l, s.stoppedMonitoring = true) :
    .applyReleasePtm ∈ groupPaging c l ∧
      (c.mcch = true →
        .monitorMcch ∈ groupPaging c l ∧ .acquireConfiguration ∈ groupPaging c l) := by
  have x : ((joinedSessions l).all fun s => s.stoppedMonitoring) = true :=
    List.all_eq_true.mpr stopped
  rw [group_stays c l h a ne r al]
  simp only [stayInactive, x, ↓reduceIte, allStoppedActs]
  refine ⟨List.mem_append_right _ (List.mem_cons_self ..), fun m => ?_⟩
  simp [m]

/-- Told to stop for a session whose PTM configuration `RRCRelease` did not
have, but not for every joined session: that configuration applies and
`MBSMulticastConfiguration` is acquired. -/
@[req "REQ-38331-5.3.2.3-024" "REQ-38331-5.3.2.3-025"]
theorem staying_some_stopped (c : GroupCtx) (l : List Session) (h : c.inactive = true)
    (a : c.addressed = none) (r : ∀ s ∈ joinedSessions l, s.receivedInactive = true)
    (al : ∀ s ∈ joinedSessions l, s.inactiveAllowed = true)
    (notAll : ∃ s ∈ joinedSessions l, s.stoppedMonitoring = false) (s : Session)
    (hs : s ∈ joinedSessions l) (k : s.stoppedMonitoring = true) (p : s.ptmInRelease = false) :
    .applyReleasePtm ∈ groupPaging c l ∧ .acquireConfiguration ∈ groupPaging c l := by
  have ne : joinedSessions l ≠ [] := by
    intro x; rw [x] at hs; cases hs
  have x : ((joinedSessions l).all fun s => s.stoppedMonitoring) = false := by
    obtain ⟨t, ht, f⟩ := notAll
    exact List.all_eq_false.mpr ⟨t, ht, by simp [f]⟩
  have y : ((joinedSessions l).any fun s => s.stoppedMonitoring && !s.ptmInRelease) = true :=
    List.any_eq_true.mpr ⟨s, hs, by simp [k, p]⟩
  rw [group_stays c l h a ne r al]
  simp only [stayInactive, x, y, Bool.false_eq_true, ↓reduceIte, someStoppedActs]
  exact ⟨List.mem_append_right _ (by simp), List.mem_append_right _ (by simp)⟩

/-! ## Relaying paging -/

open FiveGLean.TS38331.SlRelayMsg in
/-- The Uu message transfers started on a `Paging` message: a UE acting as
single-hop or last L2 U2N Relay UE sends one to each UE whose paging identity a
record matches. -/
@[req "REQ-38331-5.3.2.3-027"]
def relayOnPaging (singleHopOrLastRelay : Bool) (remotes : List (Nat × Nat)) (paged : List Nat) :
    List (Nat × UuMessageTransfer) :=
  if singleHopOrLastRelay then
    (relayTargets remotes paged).map fun ue => (ue, transfer { pagedIdentity := true })
  else []

#guard relayOnPaging true [(1, 10), (2, 20)] [20] = [(2, ⟨true, false, false⟩)]
#guard relayOnPaging false [(1, 10), (2, 20)] [20] = []

end FiveGLean.TS38331.PagingRest
