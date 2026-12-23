/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36300.Radio
import FiveGLean.TS36300.Rrc

/-!
# TS 36.300 clauses 11 and 13: scheduling, activation, congestion marking and bearer QoS
-/

namespace FiveGLean.TS36300

open FiveGLean.Spec

/-! ## Scheduler (11.1) -/

structure SchedUe where
  id : Nat
  queued : Nat
  qosWeight : Nat
  channelQuality : Nat
  deriving DecidableEq, Repr

/-- The scheduler weighs the traffic volume, the QoS requirements and the radio conditions. -/
def schedMetric (u : SchedUe) : Nat := min u.queued 1 * (u.qosWeight * u.channelQuality)

/-- The UE with the best metric gets the resources; a UE with nothing queued has metric 0. -/
@[req "REQ-36300-11.1-001" "REQ-36300-11.1-002"]
def scheduleOne (ues : List SchedUe) : Option SchedUe :=
  ues.foldl (fun best u => match best with
    | none => some u
    | some b => if schedMetric b < schedMetric u then some u else some b) none

theorem empty_queue_metric (u : SchedUe) (h : u.queued = 0) : schedMetric u = 0 := by
  simp [schedMetric, h]

/-- With CA a UE may be scheduled on several serving cells at once, but has at most one random
access procedure ongoing. -/
structure CaUe where
  scheduledCells : List Nat := []
  raOngoing : Option Nat := none
  deriving Repr

@[req "REQ-36300-11.1-003"]
def CaUe.startRa (u : CaUe) (cell : Nat) : Option CaUe :=
  match u.raOngoing with
  | some _ => none
  | none => some { u with raOngoing := some cell }

theorem one_ra_at_a_time (u v : CaUe) (a b : Nat) (h : u.startRa a = some v) :
    v.startRa b = none := by
  unfold CaUe.startRa at h
  split at h
  · simp at h
  · simp only [Option.some.injEq] at h
    subst h
    rfl

/-- Cross carrier scheduling with short processing times needs both cells configured with it. -/
@[req "REQ-36300-11.1-004"]
def sptCrossScheduling (schedulingCellSpt scheduledCellSpt : Bool) : Bool :=
  schedulingCellSpt && scheduledCellSpt

/-! ## Activation and deactivation (11.2) -/

/-- The UE receives PDSCH (and PDCCH where monitored) on an active SCell and can report
CQI. -/
@[req "REQ-36300-11.2-001"]
def sCellDuties (state : SCellState) (monitorsPdcch : Bool) : List String :=
  match state with
  | .activated => ["PDSCH"] ++ (if monitorsPdcch then ["PDCCH"] else []) ++ ["CQI"]
  | _ => []

/-- While the PUCCH SCell is deactivated, the other SCells of its PUCCH group are neither
activated nor dormant. -/
@[req "REQ-36300-11.2-002"]
def secondaryGroupOk (pucchSCell : SCellState) (others : List SCellState) : Bool :=
  pucchSCell != .deactivated || others.all (· == .deactivated)

theorem deactivated_pucch_group (o : List SCellState) (h : secondaryGroupOk .deactivated o = true) :
    ∀ s ∈ o, s = .deactivated := by
  intro s hs
  simp only [secondaryGroupOk, bne_self_eq_false, Bool.false_or, List.all_eq_true,
    beq_iff_eq] at h
  exact h s hs

/-! ## Measurements for scheduling (11.3) and uplink rate control (11.4) -/

/-- For a bearer that uses WLAN and LTE only the data that may go over LTE counts for BSR. -/
@[req "REQ-36300-11.3-001"]
def bsrVolume (buffered sentOverWlan decidedForWlan : Nat) : Nat :=
  buffered - sentOverWlan - decidedForWlan

/-- The prioritised bit rates signalled over the radio interface need not be those of S1. -/
@[req "REQ-36300-11.4.2-001"]
def radioBitRate (_s1Rate configured : Nat) : Nat := configured

/-- Radio bearers of equal priority are served equally: the share is split evenly. -/
@[req "REQ-36300-11.4.2-002"]
def shareEqually (grant : Nat) (bearers : List Nat) : List (Nat × Nat) :=
  bearers.map fun b => (b, grant / bearers.length)

theorem equal_shares (g : Nat) (l : List Nat) (x y : Nat × Nat)
    (hx : x ∈ shareEqually g l) (hy : y ∈ shareEqually g l) : x.2 = y.2 := by
  simp only [shareEqually, List.mem_map] at hx hy
  obtain ⟨_, _, rfl⟩ := hx
  obtain ⟨_, _, rfl⟩ := hy
  rfl

/-! ## Explicit Congestion Notification (11.6) -/

/-- The ECN field of the IP header. -/
inductive Ecn where | notEct | ect0 | ect1 | ce
  deriving DecidableEq, Repr

def Ecn.capable : Ecn → Bool
  | .ect0 | .ect1 => true
  | _ => false

/-- Under congestion the eNB sets CE on the SDUs, in each direction, that have an ECT
codepoint; it leaves the others alone. -/
@[req "REQ-36300-11.6-001" "REQ-36300-11.6-002" "REQ-36300-11.6-003"]
def markEcn (congested : Bool) (e : Ecn) : Ecn :=
  if congested && e.capable then .ce else e

theorem mark_only_capable (c : Bool) (e : Ecn) (h : markEcn c e ≠ e) :
    c = true ∧ e.capable = true ∧ markEcn c e = .ce := by
  unfold markEcn at h ⊢
  cases c <;> cases e <;> simp_all [Ecn.capable]

theorem non_ect_untouched (c : Bool) : markEcn c .notEct = .notEct := by
  cases c <;> rfl

theorem marking_idempotent (c : Bool) (e : Ecn) : markEcn c (markEcn c e) = markEcn c e := by
  cases c <;> cases e <;> rfl

/-! ## Bearers and QoS (13) -/

inductive BearerKind where | defaultBearer | dedicated
  deriving DecidableEq, Repr

inductive ResourceType where | gbr | nonGbr
  deriving DecidableEq, Repr

/-- A dedicated bearer can be GBR or non-GBR, the default bearer is non-GBR. -/
@[req "REQ-36300-13.0-001"]
def bearerAllowed : BearerKind → ResourceType → Bool
  | .defaultBearer, .gbr => false
  | _, _ => true

theorem default_is_non_gbr (r : ResourceType) (h : bearerAllowed .defaultBearer r = true) :
    r = .nonGbr := by
  cases r <;> simp_all [bearerAllowed]

/-- At a hybrid cell the MME tells the eNB whether the UE is a member of the cell's CSG. -/
@[req "REQ-36300-13.3-001"]
def membershipIndication (hybridCell ueMember : Bool) : Option Bool :=
  if hybridCell then some ueMember else none

/-- The eNB of a hybrid cell may treat members and non-members differently when it decides on
handover, admission and deactivation of GBR bearers, and scheduling of non-GBR bearers. -/
structure HybridPolicy where
  memberMaxGbr : Nat
  nonMemberMaxGbr : Nat
  nonMemberReducedQos : Bool
  deriving Repr

@[req "REQ-36300-13.3-002" "REQ-36300-13.3-003" "REQ-36300-13.3-004"]
def admittedGbr (p : HybridPolicy) (member : Option Bool) (requested : Nat) : Nat :=
  match member with
  | some false => min requested p.nonMemberMaxGbr
  | _ => min requested p.memberMaxGbr

theorem admitted_le_requested (p : HybridPolicy) (m : Option Bool) (r : Nat) :
    admittedGbr p m r ≤ r := by
  unfold admittedGbr
  split <;> exact Nat.min_le_left _ _

end FiveGLean.TS36300
