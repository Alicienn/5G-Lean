/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 5.3.2.3: reaction to Paging

Unicast paging records in idle and inactive, the group (TMGI) list, and the
relaying of paging to remote UEs.
-/

namespace FiveGLean.TS38331.PagingRest

open FiveGLean.Spec

inductive Identity where
  | upperLayer (id : Nat)
  | fullIRnti (id : Nat)
  deriving Repr, DecidableEq

structure Ue where
  inactive : Bool := false
  upperId : Nat
  iRnti : Nat := 0
  accessIdentities : List Nat := []
  sdtPossible : Bool := false
  deriving Repr, DecidableEq

/-- The cause set by the access identities. -/
@[req "REQ-38331-5.3.2.3-004" "REQ-38331-5.3.2.3-005" "REQ-38331-5.3.2.3-006"]
def priorityCause (ids : List Nat) : Option String :=
  if ids.contains 1 then some "mps-PriorityAccess"
  else if ids.contains 2 then some "mcs-PriorityAccess"
  else if ids.any fun i => 11 ≤ i && i ≤ 15 then some "highPriorityAccess"
  else none

structure GroupList where
  present : Bool := false
  /-- The UE joined some of the listed sessions. -/
  joined : Bool := false
  /-- All joined ones are received in inactive, with reception allowed. -/
  allReceivableInactive : Bool := false
  deriving Repr, DecidableEq

/-- Paged with its I-RNTI, an inactive UE resumes; `mt-SDT` needs the SDT
conditions and no joined session that requires connected mode. -/
@[req "REQ-38331-5.3.2.3-007" "REQ-38331-5.3.2.3-008" "REQ-38331-5.3.2.3-009"]
def resumeCause (u : Ue) (mtSdtIndicated : Bool) (g : GroupList) : String :=
  match priorityCause u.accessIdentities with
  | some c => c
  | none =>
    if mtSdtIndicated && u.sdtPossible
        && (!g.present || !g.joined || g.allReceivableInactive) then "mt-SDT"
    else "mt-Access"

theorem terminating_access_by_default (u : Ue) (g : GroupList)
    (h : priorityCause u.accessIdentities = none) : resumeCause u false g = "mt-Access" := by
  simp [resumeCause, h]

inductive Outcome where
  | forward (ueIdentity : Nat) (accessType pagingCause : Bool)
  | resume (cause : String)
  | goIdle (releaseCause : String)
  | ignore
  deriving Repr, DecidableEq

/-- One paging record. A UE in inactive paged with its upper layer identity
goes to idle. -/
@[req "REQ-38331-5.3.2.3-010" "REQ-38331-5.3.2.3-011" "REQ-38331-5.3.2.3-012"]
def record (u : Ue) (causeSupported accessType mtSdt : Bool) (g : GroupList) (id : Identity) :
    List Outcome :=
  match id with
  | .upperLayer i =>
    if i == u.upperId then
      .forward i accessType causeSupported :: if u.inactive then [.goIdle "other"] else []
    else [.ignore]
  | .fullIRnti i =>
    if u.inactive && i == u.iRnti then [.resume (resumeCause u mtSdt g)] else [.ignore]

theorem idle_ue_ignores_i_rnti (u : Ue) (c a m : Bool) (g : GroupList) (i : Nat)
    (h : u.inactive = false) : record u c a m g (.fullIRnti i) = [.ignore] := by
  simp [record, h]

/-! ## Group paging -/

structure Session where
  tmgi : Nat
  joined : Bool := true
  receivedInactive : Bool := false
  inactiveAllowed : Bool := false
  stoppedMonitoring : Bool := false
  gRntiConfigured : Bool := true
  ptmInRelease : Bool := false
  deriving Repr, DecidableEq

structure GroupCtx where
  inactive : Bool := false
  /-- A record of the message already names this UE. -/
  addressed : Option Identity := none
  accessIdentities : List Nat := []
  mcch : Bool := false
  deriving Repr, DecidableEq

inductive GroupAct where
  | forwardTmgi (tmgi : Nat)
  | resume (cause : String)
  | resumeForMulticast
  | monitorGRnti (tmgi : Nat)
  | applyReleasePtm
  | monitorMcch
  | acquireConfiguration
  deriving Repr, DecidableEq

/-- Told to stop for every joined session: the PTM configuration of
`RRCRelease` applies again, and the multicast MCCH is read when present. -/
@[req "REQ-38331-5.3.2.3-021" "REQ-38331-5.3.2.3-022" "REQ-38331-5.3.2.3-023"]
def allStoppedActs (mcch : Bool) : List GroupAct :=
  .applyReleasePtm :: (if mcch then [.monitorMcch, .acquireConfiguration] else [])

/-- Told to stop for a session whose PTM configuration `RRCRelease` did not
have: that configuration applies and the multicast MCCH is read. -/
@[req "REQ-38331-5.3.2.3-024" "REQ-38331-5.3.2.3-025"]
def someStoppedActs : List GroupAct := [.applyReleasePtm, .acquireConfiguration]

/-- Sessions that can be monitored without leaving inactive. -/
@[req "REQ-38331-5.3.2.3-020"]
def stayInactive (c : GroupCtx) (ss : List Session) : List GroupAct :=
  (ss.filter (·.gRntiConfigured)).map (.monitorGRnti ·.tmgi) ++
    if ss.all (·.stoppedMonitoring) then allStoppedActs c.mcch
    else if ss.any fun s => s.stoppedMonitoring && !s.ptmInRelease then someStoppedActs
    else []

theorem stopped_session_reconfigures (c : GroupCtx) (ss : List Session) (s : Session) (h : s ∈ ss)
    (k : s.stoppedMonitoring = true) (p : s.ptmInRelease = false) :
    .applyReleasePtm ∈ stayInactive c ss := by
  have a : (ss.any fun s => s.stoppedMonitoring && !s.ptmInRelease) = true :=
    List.any_eq_true.mpr ⟨s, h, by simp [k, p]⟩
  unfold stayInactive allStoppedActs someStoppedActs
  rw [a]
  split <;> simp

def joinedSessions (listed : List Session) : List Session := listed.filter (·.joined)

/-- The resume cause of group paging. -/
@[req "REQ-38331-5.3.2.3-015" "REQ-38331-5.3.2.3-016" "REQ-38331-5.3.2.3-017"
  "REQ-38331-5.3.2.3-018"]
def groupResumeCause (ids : List Nat) : String := (priorityCause ids).getD "mt-Access"

/-- Group paging of a UE: in idle the TMGIs go up; in inactive the UE resumes
when some session needs it, else stays and monitors. -/
@[req "REQ-38331-5.3.2.3-013" "REQ-38331-5.3.2.3-014" "REQ-38331-5.3.2.3-019"
  "REQ-38331-5.3.2.3-026"]
def groupPaging (c : GroupCtx) (listed : List Session) : List GroupAct :=
  let ss := joinedSessions listed
  if ss.isEmpty then []
  else if !c.inactive then ss.map (.forwardTmgi ·.tmgi)
  else match c.addressed with
    | some (.upperLayer _) => ss.map (.forwardTmgi ·.tmgi)
    | some (.fullIRnti _) => []
    | none =>
      if ss.any (!·.receivedInactive) then
        [.resume (groupResumeCause c.accessIdentities)]
      else if ss.any (!·.inactiveAllowed) then [.resumeForMulticast]
      else stayInactive c ss

theorem unjoined_sessions_ignored (c : GroupCtx) (l : List Session)
    (h : ∀ s ∈ l, s.joined = false) : groupPaging c l = [] := by
  have k : joinedSessions l = [] := by
    refine List.filter_eq_nil_iff.mpr fun s hs => ?_
    simp [h s hs]
  simp [groupPaging, k]

/-! ## Relaying paging -/

/-- A relay sends on the records naming one of its remote UEs. -/
@[req "REQ-38331-5.3.2.3-027"]
def relayTargets (remotes : List (Nat × Nat)) (paged : List Nat) : List Nat :=
  (remotes.filter fun r => paged.contains r.2).map (·.1)

/-! ## Examples -/

#guard resumeCause { inactive := true, upperId := 1, sdtPossible := true } true {} = "mt-SDT"
#guard groupPaging { inactive := true } [{ tmgi := 7 }] = [.resume "mt-Access"]
#guard relayTargets [(1, 10), (2, 20)] [20] = [2]

end FiveGLean.TS38331.PagingRest
