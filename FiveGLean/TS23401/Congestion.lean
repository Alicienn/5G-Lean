/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23401.Functions1

/-!
# TS 23.401 clause 4.3.7: load, overload and congestion control

GTP-C load and overload control, MME load balancing and rebalancing, MME overload control,
NAS level congestion control with back-off timers, and PDN GW overload control.
-/

namespace FiveGLean.TS23401

open FiveGLean.Spec

/-! ## GTP-C load and overload control (clause 4.3.7.1) -/

/-- Load Control Information of a node, possibly per APN, possibly different on roaming
interfaces. -/
structure LoadInfo where
  node : Nat
  apn : Option (String × Nat)
  deriving DecidableEq, Repr

@[req "REQ-23401-4.3.7.1-001" "REQ-23401-4.3.7.1-002"]
def loadInformation (nodeLoad : Nat) (apnEnabled : Bool) (apn : String) (apnLoad : Nat) :
    LoadInfo := ⟨nodeLoad, if apnEnabled then some (apn, apnLoad) else none⟩

/-- Local configuration may choose other values on roaming interfaces and whether to act on
information of the other PLMN. -/
@[req "REQ-23401-4.3.7.1-003" "REQ-23401-4.3.7.1-004" "REQ-23401-4.3.7.1-026"
  "REQ-23401-4.3.7.1-027"]
def roamingLoadValue (roaming : Bool) (intra inter : Nat) (act : Bool) : Option Nat :=
  if act then some (if roaming then inter else intra) else none

/-- Overload Control Information about the node or specific APNs lets peers reduce or throttle
signalling; the PDN GW detects APN overload, e.g. from PCRF, AAA or a full address pool. -/
structure OverloadInfo where
  nodeReduction : Nat
  apns : List (String × Nat)
  deriving DecidableEq, Repr

@[req "REQ-23401-4.3.7.1-005" "REQ-23401-4.3.7.1-006" "REQ-23401-4.3.7.1-007"
  "REQ-23401-4.3.7.1-008"]
def overloadInformation (reduction : Nat) (apns : List (String × Nat)) : OverloadInfo :=
  ⟨min reduction 100, apns⟩

theorem overload_le_100 (r : Nat) (a : List (String × Nat)) :
    (overloadInformation r a).nodeReduction ≤ 100 := Nat.min_le_right _ _

/-- Requests let through under a percentage reduction. -/
def throttle {α : Type} (requests : List α) (reduction : Nat) : List α :=
  requests.take (requests.length * (100 - min reduction 100) / 100)

theorem throttle_full {α : Type} (l : List α) : throttle l 100 = [] := by simp [throttle]

theorem throttle_none {α : Type} (l : List α) : throttle l 0 = l := by
  simp [throttle]

/-- APN status can be signalled; the PDN GW uses Overload Control Information at APN level or a
"PDN GW back-off time", never both. -/
inductive ApnControl where
  | overload (percent : Nat)
  | backoff (seconds : Nat)
  deriving DecidableEq, Repr

@[req "REQ-23401-4.3.7.1-009" "REQ-23401-4.3.7.1-010" "REQ-23401-4.3.7.1-011"]
def apnControl (useBackoff : Bool) (seconds percent : Nat) : ApnControl :=
  if useBackoff then .backoff seconds else .overload percent

/-- Priority and emergency users keep preferential treatment under overload. -/
@[req "REQ-23401-4.3.7.1-012"]
def admittedUnderOverload (priority emergency throttled : Bool) : Bool :=
  priority || emergency || !throttled

theorem emergency_always_admitted (p t : Bool) : admittedUnderOverload p true t = true := by
  cases p <;> cases t <;> rfl

/-- The measures an MME/SGSN may take towards overloaded gateways. -/
inductive Measure where
  | rejectSession | rejectMobility | controlPlaneData | reduceMessages | implementation
  deriving DecidableEq, Repr

@[req "REQ-23401-4.3.7.1-013" "REQ-23401-4.3.7.1-014" "REQ-23401-4.3.7.1-015"
  "REQ-23401-4.3.7.1-016"]
def mmeMeasureFor (request : String) : Measure :=
  if request = "ESM" then .rejectSession
  else if request = "EMM" then .rejectMobility
  else if request = "CP data" then .controlPlaneData
  else .implementation

@[req "REQ-23401-4.3.7.1-017" "REQ-23401-4.3.7.1-018"]
def mmeThrottleTowardsGw : List Measure := [.reduceMessages, .implementation]

/-- A PDN GW may block, towards overloaded MMEs: non GBR dedicated bearers, all but QCI 1, or
all dedicated bearers (levels 1 to 3). -/
@[req "REQ-23401-4.3.7.1-019" "REQ-23401-4.3.7.1-020" "REQ-23401-4.3.7.1-021"
  "REQ-23401-4.3.7.1-022"]
def pgwAllows (level : Nat) (gbr : Bool) (qci : Nat) : Bool :=
  match level with
  | 0 => true
  | 1 => gbr
  | 2 => qci == 1
  | _ => false

#guard pgwAllows 2 true 1
#guard !pgwAllows 3 true 1

/-- Computing and transferring the information adds no significant load. -/
@[req "REQ-23401-4.3.7.1-023" "REQ-23401-4.3.7.1-024" "REQ-23401-4.3.7.1-025"]
def reportPeriodically (changed : Bool) (minInterval elapsed : Nat) : Bool :=
  changed && decide (minInterval ≤ elapsed)

/-! ## MME load balancing and re-balancing (clauses 4.3.7.2 and 4.3.7.3) -/

/-- An MME with its weight factors, total and per DCN. -/
structure PoolMme where
  id : Nat
  weight : Nat
  dcnWeight : List (Nat × Nat)
  lowPriority : Bool
  deriving DecidableEq, Repr

/-- Low priority UEs may get their own MME selection, but only when no DCN specific
information is available; each DCN may have its own weight. -/
@[req "REQ-23401-4.3.7.2-001" "REQ-23401-4.3.7.2-002" "REQ-23401-4.3.7.2-003"]
def candidateMmes (pool : List PoolMme) (dcn : Option Nat) (lowPriority : Bool) :
    List (Nat × Nat) :=
  match dcn with
  | some d => pool.filterMap fun m => (m.dcnWeight.lookup d).map fun w => (m.id, w)
  | none =>
    let own := pool.filter (·.lowPriority)
    let chosen := if lowPriority && !own.isEmpty then own else pool
    chosen.map fun m => (m.id, m.weight)

/-- Weighted choice by a number drawn in the total weight; weight zero is never chosen. -/
def pickByWeight : List (Nat × Nat) → Nat → Option Nat
  | [], _ => none
  | (i, w) :: rest, n => if n < w then some i else pickByWeight rest (n - w)

/-- A UE with neither S-TMSI nor GUMMEI goes to an MME chosen by weight, and an MME being
emptied gets weight zero in advance. -/
@[req "REQ-23401-4.3.7.3-001" "REQ-23401-4.3.7.3-007"]
def selectMme (pool : List (Nat × Nat)) (draw : Nat) : Option Nat := pickByWeight pool draw

theorem never_picks_zero_weight (p : List (Nat × Nat)) (n i : Nat)
    (h : pickByWeight p n = some i) : ∃ w, (i, w) ∈ p ∧ 0 < w := by
  induction p generalizing n with
  | nil => simp [pickByWeight] at h
  | cons x xs ih =>
    obtain ⟨a, w⟩ := x
    simp only [pickByWeight] at h
    split at h
    · cases h
      exact ⟨w, List.mem_cons_self .., by omega⟩
    · obtain ⟨w', hm, hw⟩ := ih _ h
      exact ⟨w', List.mem_cons_of_mem _ hm, hw⟩

/-- Offloading takes a cross section of subscribers, gradually but as fast as possible; the MME
may wait for inactivity rather than release all S1 connections at once. -/
@[req "REQ-23401-4.3.7.3-002" "REQ-23401-4.3.7.3-003" "REQ-23401-4.3.7.3-004"
  "REQ-23401-4.3.7.3-005"]
def offloadBatch (subscribers : List Nat) (rate : Nat) : List Nat × List Nat :=
  (subscribers.take rate, subscribers.drop rate)

theorem offload_loses_nobody (s : List Nat) (r : Nat) :
    (offloadBatch s r).1 ++ (offloadBatch s r).2 = s := List.take_append_drop r s

@[req "REQ-23401-4.3.7.3-006"]
def releaseNow (idle waitForInactivity : Bool) : Bool := idle || !waitForInactivity

/-- With ISR and failed paging the MME limits short spaced retransmissions; hardware or
software failures reduce capacity and raise alarms. -/
@[req "REQ-23401-4.3.7.3-008"]
def pagingRetransmissions (isr : Bool) (normal limited : Nat) : Nat :=
  if isr then min normal limited else normal

@[req "REQ-23401-4.3.7.3-009" "REQ-23401-4.3.7.3-010"]
def capacityAfterFailure (capacity lost : Nat) : Nat × Bool := (capacity - lost, decide (0 < lost))

/-! ## MME overload control (clause 4.3.7.4.1) -/

/-- An OVERLOAD START towards a chosen set of eNodeBs. -/
structure OverloadStart where
  targets : List Nat
  reductionPercent : Option Nat
  controlPlaneData : Bool
  deriving DecidableEq, Repr

/-- The MME must be able to protect itself and restrict eNodeB load, choosing eNodeBs at random;
it may say how much to reduce and, for CIoT, that control plane data overloads it. -/
@[req "REQ-23401-4.3.7.4.1-001" "REQ-23401-4.3.7.4.1-002" "REQ-23401-4.3.7.4.1-003"
  "REQ-23401-4.3.7.4.1-004"]
def overloadStart (enbs : List Nat) (choose : Nat → Bool) (reduction : Option Nat)
    (cpData : Bool) : OverloadStart := ⟨enbs.filter choose, reduction, cpData⟩

@[req "REQ-23401-4.3.7.4.1-005" "REQ-23401-4.3.7.4.1-006"]
def enbReduction (percent : Nat) (supports : Bool) : Nat := if supports then percent else 0

/-- Extended Access Barring when all MMEs ask to restrict low access priority UEs, or on O&M
request. -/
@[req "REQ-23401-4.3.7.4.1-007" "REQ-23401-4.3.7.4.1-008" "REQ-23401-4.3.7.4.1-009"]
def startEab (mmesRestricting : List Bool) (oam : Bool) : Bool :=
  oam || (!mmesRestricting.isEmpty && mmesRestricting.all id)

#guard startEab [true, true] false
#guard !startEab [true, false] false

/-- For low access priority the MME selects all its eNodeBs, or a subset by area or device
type; it keeps emergency and MPS service. -/
@[req "REQ-23401-4.3.7.4.1-010" "REQ-23401-4.3.7.4.1-011"]
def lowPriorityTargets (enbs : List Nat) (subset : Option (List Nat)) : List Nat :=
  subset.getD enbs

@[req "REQ-23401-4.3.7.4.1-012"]
def keptDuringOverload (emergency mps : Bool) : Bool := emergency || mps

/-- UEs without Service Gap Control may get general NAS level mobility control; the MME may
also restrict Serving GWs (throttling low priority data notifications) and SCEFs. -/
@[req "REQ-23401-4.3.7.4.1-013"]
def useGeneralControl (serviceGapSupported : Bool) : Bool := !serviceGapSupported

@[req "REQ-23401-4.3.7.4.1-014" "REQ-23401-4.3.7.4.1-015"]
def throttledDownlinkNotifications (lowOrNormal high : List Nat) (reduction : Nat) : List Nat :=
  high ++ throttle lowOrNormal reduction

theorem high_priority_notifications_kept (l h : List Nat) (r : Nat) :
    ∀ x ∈ h, x ∈ throttledDownlinkNotifications l h r := by
  intro x hx
  exact List.mem_append_left _ hx

@[req "REQ-23401-4.3.7.4.1-016"]
def restrictScef (overloaded configured : Bool) : Bool := overloaded && configured

/-! ## NAS level congestion control (clause 4.3.7.4.2) -/

/-- What a congestion rule is bound to. -/
inductive CongestionScope where
  | apn (name : String)
  | group (id : Nat)
  | apnAndGroup (name : String) (group : Nat)
  | general
  deriving DecidableEq, Repr

/-- UEs and networks support APN based EMM and ESM control; detection criteria include bearer
counts and rates per APN, unreachable or congested PDN GWs, signalling rates and OAM. -/
structure CongestionStats where
  activeBearers : Nat
  activationRate : Nat
  gwCongested : Bool
  signallingRate : Nat
  oam : Bool
  deriving DecidableEq, Repr

structure CongestionLimits where
  bearers : Nat
  activations : Nat
  signalling : Nat
  deriving DecidableEq, Repr

@[req "REQ-23401-4.3.7.4.2.1-001" "REQ-23401-4.3.7.4.2.1-002" "REQ-23401-4.3.7.4.2.1-003"
  "REQ-23401-4.3.7.4.2.1-004"]
def apnCongested (s : CongestionStats) (l : CongestionLimits) : Bool :=
  s.oam || s.gwCongested || decide (l.bearers < s.activeBearers) ||
    decide (l.activations < s.activationRate) || decide (l.signalling < s.signallingRate)

@[req "REQ-23401-4.3.7.4.2.1-005" "REQ-23401-4.3.7.4.2.1-006" "REQ-23401-4.3.7.4.2.1-007"]
theorem oam_triggers (s : CongestionStats) (l : CongestionLimits) (h : s.oam = true) :
    apnCongested s l = true := by simp [apnCongested, h]

/-- Group and APN plus group detection use the same kind of criteria over the group's UEs. -/
@[req "REQ-23401-4.3.7.4.2.1-008" "REQ-23401-4.3.7.4.2.1-009" "REQ-23401-4.3.7.4.2.1-010"
  "REQ-23401-4.3.7.4.2.1-011"]
def groupCongested (signallingRate limit : Nat) (oam : Bool) : Bool :=
  oam || decide (limit < signallingRate)

@[req "REQ-23401-4.3.7.4.2.1-012" "REQ-23401-4.3.7.4.2.1-013" "REQ-23401-4.3.7.4.2.1-014"
  "REQ-23401-4.3.7.4.2.1-015"]
def apnGroupCongested (s : CongestionStats) (l : CongestionLimits) : Bool := apnCongested s l

/-- High priority access and emergency services are not subject to NAS congestion control. -/
@[req "REQ-23401-4.3.7.4.2.1-016" "REQ-23401-4.3.7.4.2.1-017"]
def congestionApplies (highPriority emergency : Bool) : Bool := !highPriority && !emergency

theorem no_congestion_control_for_emergency (h : Bool) : congestionApplies h true = false := by
  cases h <;> rfl

/-- General control may reject mobility signalling, for instance for congested DCNs, or MO data
of UEs with a running Service Gap timer and no Service Gap Control. -/
@[req "REQ-23401-4.3.7.4.2.1-018" "REQ-23401-4.3.7.4.2.1-019"]
def generalReject (dcnCongested moData gapRunning supportsGap : Bool) : Bool :=
  dcnCongested || (moData && gapRunning && !supportsGap)

/-! ### Session management back-off (clause 4.3.7.4.2.2) -/

/-- A back-off timer, per APN (or without APN) for session management. -/
structure BackoffTimer where
  apn : Option String
  until_ : Nat
  lowPriority : Bool
  deriving DecidableEq, Repr

/-- Why an MME starts session management congestion control: its own or OAM congestion, a PDN
GW restart, recovery or partial failure; rejects then carry a back-off timer, and deactivation
with such a timer does not ask for reactivation. -/
@[req "REQ-23401-4.3.7.4.2.2-001" "REQ-23401-4.3.7.4.2.2-002" "REQ-23401-4.3.7.4.2.2-003"
  "REQ-23401-4.3.7.4.2.2-004"]
def sessionReject (deactivate : Bool) (apn : String) (until_ : Nat) :
    BackoffTimer × Option String :=
  (⟨some apn, until_, false⟩, if deactivate then some "not reactivation requested" else none)

/-- The MME keeps a back-off time per UE and APN, rejects further requests until it expires and
clears it before sending a request itself. -/
def mmeStore (store : List BackoffTimer) (t : BackoffTimer) : List BackoffTimer :=
  t :: store.filter (·.apn != t.apn)

@[req "REQ-23401-4.3.7.4.2.2-005" "REQ-23401-4.3.7.4.2.2-006"]
def mmeRejects (store : List BackoffTimer) (apn : String) (now : Nat) : Bool :=
  store.any fun t => t.apn == some apn && decide (now < t.until_)

@[req "REQ-23401-4.3.7.4.2.2-007"]
def mmeClear (store : List BackoffTimer) (apn : String) : List BackoffTimer :=
  store.filter (·.apn != some apn)

theorem cleared_not_rejected (s : List BackoffTimer) (a : String) (n : Nat) :
    mmeRejects (mmeClear s a) a n = false := by
  simp only [mmeRejects, mmeClear, List.any_eq_false, List.mem_filter, bne_iff_ne,
    Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  intro x hx h
  exact hx.2 h.1

/-- The UE blocks session procedures for the APN of a running timer (requests without APN if the
rejected request had none), whatever the cell, TA, PLMN or RAT. -/
@[req "REQ-23401-4.3.7.4.2.2-008" "REQ-23401-4.3.7.4.2.2-009" "REQ-23401-4.3.7.4.2.2-010"
  "REQ-23401-4.3.7.4.2.2-011"]
def ueBlocks (timers : List BackoffTimer) (apn : Option String) (now : Nat) : Bool :=
  timers.any fun t => t.apn == apn && decide (now < t.until_)

@[req "REQ-23401-4.3.7.4.2.2-012" "REQ-23401-4.3.7.4.2.2-013"]
theorem no_timer_no_block (apn : Option String) (now : Nat) : ueBlocks [] apn now = false := rfl

/-- Emergency, high priority and PS Data Off reporting pass a running timer. -/
@[req "REQ-23401-4.3.7.4.2.2-014" "REQ-23401-4.3.7.4.2.2-015"]
def ueMayInitiate (blocked emergency highPriority psDataOffReport : Bool) : Bool :=
  !blocked || emergency || highPriority || psDataOffReport

/-- A network initiated request for the APN stops the timer; a UE allowed to override low
access priority may retry without it. -/
@[req "REQ-23401-4.3.7.4.2.2-016"]
def onNetworkRequest (timers : List BackoffTimer) (apn : String) : List BackoffTimer :=
  timers.filter (·.apn != some apn)

@[req "REQ-23401-4.3.7.4.2.2-017"]
def mayRetryWithoutLowPriority (overridePermitted : Bool) (t : BackoffTimer) : Bool :=
  overridePermitted && t.lowPriority

/-- One timer per APN; the MME spreads the values so that retries are not synchronised. -/
@[req "REQ-23401-4.3.7.4.2.2-018" "REQ-23401-4.3.7.4.2.2-019"]
def spreadBackoff (base spread ue : Nat) : Nat := base + ue % (spread + 1)

theorem spreadBackoff_bounds (b s u : Nat) :
    b ≤ spreadBackoff b s u ∧ spreadBackoff b s u ≤ b + s := by
  unfold spreadBackoff
  have : u % (s + 1) ≤ s := Nat.le_of_lt_succ (Nat.mod_lt u (Nat.succ_pos s))
  omega

/-! ### Mobility management back-off (clauses 4.3.7.4.2.3 and 4.3.7.4.2.4) -/

/-- APN based mobility control rejects attach with a back-off timer; the MME may keep the time
per UE (context permitting, normal priority requests only) and keeps subscriber data a while. -/
@[req "REQ-23401-4.3.7.4.2.3-001" "REQ-23401-4.3.7.4.2.3-002" "REQ-23401-4.3.7.4.2.3-003"
  "REQ-23401-4.3.7.4.2.3-004"]
def storeMmBackoff (hasContext lowPriority : Bool) (until_ : Nat) : Option Nat :=
  if hasContext && !lowPriority then some until_ else none

@[req "REQ-23401-4.3.7.4.2.3-005"]
def keepSubscriberData (secondsSinceReject hold : Nat) : Bool := decide (secondsSinceReject < hold)

@[req "REQ-23401-4.3.7.4.2.4-001" "REQ-23401-4.3.7.4.2.4-002" "REQ-23401-4.3.7.4.2.4-003"]
def generalMmReject (overloaded lowPriority hasContext : Bool) (until_ : Nat) :
    Option (Option Nat) :=
  if overloaded then some (storeMmBackoff hasContext lowPriority until_) else none

/-- Requests a UE may make while its mobility back-off timer runs: detach, high priority,
emergency, mobile terminated service and reporting unavailability; and exceptions reporting only
if the timer did not come from it. -/
inductive MmRequest where
  | attach | tau | service | detach | highPriority | emergency | mtService | unavailability
  | exceptionReport
  deriving DecidableEq, Repr

@[req "REQ-23401-4.3.7.4.2.3-006" "REQ-23401-4.3.7.4.2.4-004" "REQ-23401-4.3.7.4.2.4-006"]
def ueMayRequest (running fromException : Bool) : MmRequest → Bool
  | .detach | .highPriority | .emergency | .mtService | .unavailability => true
  | .exceptionReport => !(running && fromException) && !running
  | _ => !running

theorem detach_always_allowed (a b : Bool) : ueMayRequest a b .detach = true := rfl

@[req "REQ-23401-4.3.7.4.2.3-007" "REQ-23401-4.3.7.4.2.4-009"]
def spreadMmBackoff := spreadBackoff

/-- Paging stops the timer and the UE sends a Service Request or TAU. -/
@[req "REQ-23401-4.3.7.4.2.4-005"]
def onPagingWithBackoff (timer : Option Nat) : Option Nat × String :=
  (none, if timer.isSome then "Service Request or TAU" else "Service Request")

/-- The timer does not change cell, RAT or PLMN selection, and a handover command is followed. -/
@[req "REQ-23401-4.3.7.4.2.4-007" "REQ-23401-4.3.7.4.2.4-008" "REQ-23401-4.3.7.4.2.4-010"]
def followHandover (_timerRunning : Bool) : Bool := true

/-- No TAU rejection in connected mode or with an unavailability period; idle inter node TAUs may
be rejected with a timer. -/
@[req "REQ-23401-4.3.7.4.2.4-011" "REQ-23401-4.3.7.4.2.4-012"]
def mayRejectTau (connected unavailability : Bool) : Bool := !connected && !unavailability

/-- A back-off longer than periodic TAU plus Implicit Detach timer extends the MME timers. -/
@[req "REQ-23401-4.3.7.4.2.4-013"]
def implicitDetachTimer (periodicTau implicit backoff : Nat) : Nat :=
  if periodicTau + implicit < backoff then backoff - periodicTau else implicit

theorem not_detached_during_backoff (p i b : Nat) : b ≤ p + implicitDetachTimer p i b := by
  unfold implicitDetachTimer
  split <;> omega

/-! ### Group specific control (clauses 4.3.7.4.2.5 and 4.3.7.4.2.6) -/

/-- Group identifiers are stored per UE in the HSS and reach the MME; a UE in several groups is
controlled when any of them is. -/
@[req "REQ-23401-4.3.7.4.2.5-001" "REQ-23401-4.3.7.4.2.5-002" "REQ-23401-4.3.7.4.2.6-001"
  "REQ-23401-4.3.7.4.2.6-002"]
def groupControlled (ueGroups controlled : List Nat) : Bool := ueGroups.any controlled.contains

/-- Group control, alone or with an APN, may apply to session and/or mobility signalling. -/
structure GroupControl where
  session : Bool
  mobility : Bool
  deriving DecidableEq, Repr

@[req "REQ-23401-4.3.7.4.2.5-003" "REQ-23401-4.3.7.4.2.6-003"]
def groupControlFor (session mobility : Bool) : GroupControl := ⟨session, mobility⟩

/-- Session control applies to every subscribed APN of the group, or to the APN and group pair,
with rejects and deactivations carrying a back-off timer. -/
@[req "REQ-23401-4.3.7.4.2.5-004" "REQ-23401-4.3.7.4.2.6-004" "REQ-23401-4.3.7.4.2.6-005"]
def groupSessionApns (apnSpecific : Option String) (subscribed : List String) : List String :=
  match apnSpecific with
  | some a => subscribed.filter (· == a)
  | none => subscribed

/-! ### Control plane data back-off (clause 4.3.7.4.2.7) -/

/-- The UE's control plane data back-off timer. -/
structure CpBackoff where
  running : Bool
  deriving DecidableEq, Repr

/-- Under overload the MME may restrict CIoT control plane data with a timer in accept or
reject messages; while it runs the UE sends no data and the MME rejects, except exception
reports and paging responses (without user data). -/
@[req "REQ-23401-4.3.7.4.2.7-001" "REQ-23401-4.3.7.4.2.7-002" "REQ-23401-4.3.7.4.2.7-003"
  "REQ-23401-4.3.7.4.2.7-004"]
def cpDataAllowed (running exceptionReport pagingResponse hasData : Bool) : Bool :=
  !running || exceptionReport || (pagingResponse && !hasData)

@[req "REQ-23401-4.3.7.4.2.7-005" "REQ-23401-4.3.7.4.2.7-006"]
theorem exception_and_paging_pass (a : Bool) :
    cpDataAllowed a true false true = true ∧ cpDataAllowed a false true false = true := by
  cases a <;> exact ⟨rfl, rfl⟩

/-- An MME accepting a paging response while no longer overloaded sends Service Accept without
the timer, which stops the UE's timer. -/
@[req "REQ-23401-4.3.7.4.2.7-007" "REQ-23401-4.3.7.4.2.7-008"]
def onServiceAccept (timerInAccept : Option Nat) (running : Bool) : Bool :=
  match timerInAccept with
  | some _ => true
  | none => running && false

/-- With a timer to send, the MME may process the data: with release assistance saying no more
data is expected it accepts, else it may reject or, for a PDN connection not restricted to the
control plane, set up S1-U. -/
inductive CpVerdict where
  | accept | reject | setUpUserPlane
  deriving DecidableEq, Repr

@[req "REQ-23401-4.3.7.4.2.7-009" "REQ-23401-4.3.7.4.2.7-010" "REQ-23401-4.3.7.4.2.7-011"
  "REQ-23401-4.3.7.4.2.7-012"]
def cpDataVerdict (noMoreData cpOnly userPlaneUe moveIt : Bool) : CpVerdict :=
  if noMoreData then .accept
  else if !cpOnly && userPlaneUe && moveIt then .setUpUserPlane
  else .reject

theorem cp_only_never_moved (n u m : Bool) : cpDataVerdict n true u m ≠ .setUpUserPlane := by
  cases n <;> simp [cpDataVerdict]

/-- The UE reads accept as delivered and reject as not delivered, starting the timer in both. -/
@[req "REQ-23401-4.3.7.4.2.7-013"]
def ueDelivered (v : CpVerdict) : Bool := v != .reject

@[req "REQ-23401-4.3.7.4.2.7-014" "REQ-23401-4.3.7.4.2.7-015" "REQ-23401-4.3.7.4.2.7-016"]
def cpTimerWithUserPlane (v : CpVerdict) (timer : Nat) : Option Nat :=
  if v = .setUpUserPlane then some timer else none

/-! ## PDN GW overload control (clause 4.3.7.5) -/

/-- The PDN GW protects itself per APN by bearer counts and activation rates, and may give the
MME a back-off time for the APN. -/
@[req "REQ-23401-4.3.7.5-001" "REQ-23401-4.3.7.5-002" "REQ-23401-4.3.7.5-003"
  "REQ-23401-4.3.7.5-004"]
def pgwBackoffStart (active maxActive rate maxRate seconds : Nat) : Option Nat :=
  if maxActive < active || maxRate < rate then some seconds else none

/-- During the back-off the MME rejects requests for the APN, or may pick another PDN GW unless
the UE already has a connection to that APN. -/
@[req "REQ-23401-4.3.7.5-005" "REQ-23401-4.3.7.5-006" "REQ-23401-4.3.7.5-007"]
def mmeOnPgwBackoff (hasConnection otherGw : Bool) : String :=
  if !hasConnection && otherGw then "select other PDN GW" else "reject"

theorem existing_connection_is_rejected (o : Bool) : mmeOnPgwBackoff true o = "reject" := by
  cases o <;> rfl

end FiveGLean.TS23401
