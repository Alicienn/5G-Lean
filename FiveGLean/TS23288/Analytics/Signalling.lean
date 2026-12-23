/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23288.Analytics.Traffic

/-!
# TS 23.288 clauses 6.21 to 6.23: movement behaviour, signalling storm and QoS and
policy assistance
-/

namespace FiveGLean.TS23288

open FiveGLean.Spec

/-! ## Movement behaviour (clause 6.21) -/

/-- "Preferred orientation of location information". -/
@[req "REQ-23288-6.21.1-011"]
inductive Orientation where
  | horizontal
  | vertical
  | both
  deriving DecidableEq, Repr

/-- A request for "movement behaviour": any UE or a list of UEs in a target area. -/
structure MovementRequest extends Request where
  geographicalArea : Option String := none
  orientation : Option Orientation := none
  fineGranularity : Bool := false

/-- The target is any UE or a list of UEs. -/
@[req "REQ-23288-6.21.1-001" "REQ-23288-6.21.1-002" "REQ-23288-6.21.1-003"
  "REQ-23288-6.21.4-001"]
def MovementRequest.ok (r : MovementRequest) : Bool :=
  r.toRequest.common [] &&
    (match r.target with
     | .anyUe => true
     | .ues l => !l.isEmpty
     | _ => false)

/-- The area restricts the scope; it may be geographical, or a geopolitical name that the
NEF translates into cells or tracking areas. -/
@[req "REQ-23288-6.21.1-004" "REQ-23288-6.21.1-005" "REQ-23288-6.21.4-002"
  "REQ-23288-6.21.4-003"]
def movementArea (names : List (String × List String)) (r : MovementRequest) : List String :=
  r.areas ++ ((r.geographicalArea.bind (names.lookup ·)).getD [])

/-- The subsets, period, accuracy preferences, granularity, orientation and maximum
number of objects. -/
@[req "REQ-23288-6.21.1-006" "REQ-23288-6.21.1-007" "REQ-23288-6.21.1-008"
  "REQ-23288-6.21.1-009"]
def movementOutput (r : MovementRequest) (ues : List (String × Nat)) : List (String × Nat) :=
  limitObjects r.maxObjects ues

@[req "REQ-23288-6.21.1-010" "REQ-23288-6.21.1-012"]
theorem movementOutput_length (r : MovementRequest) (n : Nat) (l : List (String × Nat))
    (h : r.maxObjects = some n) : (movementOutput r l).length ≤ n := by
  simp only [movementOutput, h]
  exact limitObjects_length_le _ _

/-- The speed and direction from two locations of a UE, when the AMF location is
available. -/
@[req "REQ-23288-6.21.4-004"]
def movementOf (p q : Int × Int) : Int × Int := (q.1 - p.1, q.2 - p.2)

theorem movementOf_still (p : Int × Int) : movementOf p p = (0, 0) := by
  simp [movementOf]

/-- The location procedure by the target period: immediate 5GC-MT-LR for a period that
has started, deferred for a period in the future. -/
@[req "REQ-23288-6.21.4-005"]
def mtLrFor (now : Int) (p : Period) : String :=
  if p.start ≤ now then "immediate 5GC-MT-LR" else "deferred 5GC-MT-LR"

/-! ## Signalling storm (clause 6.22) -/

/-- "Target Cause ID": what the output should attribute the storm to. -/
inductive StormCause where
  | byUes
  | byNf
  | all
  deriving DecidableEq, Repr

/-- A request for "Signalling Storm": NF instances or sets that may suffer a storm, or
any NF for the whole network. -/
structure StormRequest where
  targetNfs : List String := []
  anyNf : Bool := false
  causes : List StormCause := []
  /-- NF instances or sets that may cause the storm. -/
  causingNfs : List String := []
  causingUes : List String := []
  causingGroups : List String := []
  areas : List String := []
  snssais : List String := []
  dnns : List String := []
  expectedReportTime : Option Nat := none
  period : Period
  accuracy : Option Nat := none
  subscription : Bool := false
  signallingThreshold : Option Nat := none
  ueNumberThreshold : Option Nat := none

/-- The target is a list of NFs or any NF; thresholds are for subscriptions only. -/
@[req "REQ-23288-6.22.1-002" "REQ-23288-6.22.1-003" "REQ-23288-6.22.1-004"
  "REQ-23288-6.22.1-012"]
def StormRequest.ok (r : StormRequest) : Bool :=
  (r.anyNf || !r.targetNfs.isEmpty) &&
    (r.subscription || (r.signallingThreshold.isNone && r.ueNumberThreshold.isNone))

/-- An abnormal growth of signalling compared with normal conditions may indicate a
storm. -/
@[req "REQ-23288-6.22.1-001"]
def signallingGrowth (normal margin observed : Nat) : Bool := decide (normal + margin < observed)

theorem signallingGrowth_normal (n m : Nat) : signallingGrowth n m n = false := by
  simp [signallingGrowth]

/-- The causes, the causing NFs, UEs and groups and the restriction of scope. -/
@[req "REQ-23288-6.22.1-005" "REQ-23288-6.22.1-006" "REQ-23288-6.22.1-007"
  "REQ-23288-6.22.1-008"]
def StormRequest.attributed (r : StormRequest) (cause : StormCause) : Bool :=
  r.causes.isEmpty || r.causes.contains .all || r.causes.contains cause

/-- The results must arrive within the Expected Report Time. -/
@[req "REQ-23288-6.22.1-009" "REQ-23288-6.22.1-010" "REQ-23288-6.22.1-011"]
def reportInTime (r : StormRequest) (elapsed : Nat) : Bool :=
  r.expectedReportTime.all (fun t => decide (elapsed ≤ t))

/-- The inputs: abnormal behaviour and dispersion analytics, possibly of another NWDAF,
the congested NFs and, by implementation, a subset of these. -/
@[req "REQ-23288-6.22.2-001" "REQ-23288-6.22.2-002" "REQ-23288-6.22.2-003"
  "REQ-23288-6.22.2-005"]
def stormInputs (available : List String) : List String :=
  available.filter (fun i =>
    ["abnormal behaviour", "UE dispersion", "congested NFs"].contains i)

theorem stormInputs_subset (a : List String) : (stormInputs a).Sublist a :=
  List.filter_sublist

/-- Mitigations of the consumers: the AMF assigns a slice and controls overload, the
source NF reselects and unsubscribes, the SCP warns the peers. -/
@[req "REQ-23288-6.22.3-001" "REQ-23288-6.22.3-002" "REQ-23288-6.22.3-003"
  "REQ-23288-6.22.4-007"]
def stormMitigations : Nf → List String
  | .amf => ["assign a specific slice to the UEs under storm", "slice overload control"]
  | .scp => ["notify the peers of the NF suffering a storm"]
  | _ => ["(re)select other NFs", "unsubscribe the NF with abnormal signalling"]

/-- The observations that make a consumer ask for signalling storm analytics: high NF
load (CPU above 80 %), a suspicion of DDoS or a transaction dispersion above its
threshold. -/
@[req "REQ-23288-6.22.4-001" "REQ-23288-6.22.4-002" "REQ-23288-6.22.4-003"
  "REQ-23288-6.22.4-004"]
def stormTrigger (cpuPercent : Nat) (ddosSuspected : Bool) (dispersion expected : Nat) : Bool :=
  decide (80 < cpuPercent) || ddosSuspected || decide (expected < dispersion)

/-- The NWDAF may then request more data, and the analytics of other NWDAFs by
subscription or one time request. -/
@[req "REQ-23288-6.22.4-005" "REQ-23288-6.22.4-006"]
def stormUpstream (oneTime : Bool) : String :=
  if oneTime then "Nnwdaf_AnalyticsInfo_Request" else "Nnwdaf_AnalyticsSubscription_Subscribe"

/-! ## QoS and policy assistance (clause 6.23) -/

/-- The parameters of a QoS parameter set: 5QI or QoS characteristics. -/
@[req "REQ-23288-6.23.1-006" "REQ-23288-6.23.1-007"]
inductive QosParameter where
  | fiveQi
  | resourceType
  | priorityLevel
  | pdb
  | per
  | averagingWindow
  | maxDataBurstVolume
  deriving DecidableEq, Repr

/-- A QoS parameter set: each parameter with its non-empty list of values. -/
abbrev QosSet := List (QosParameter × List String)

/-- A request: one or more sets of QoS parameters, for UEs or an application. -/
structure AssistanceRequest where
  sets : List QosSet
  supis : List String := []
  applicationId : Option String := none
  requestedQoe : Option Nat := none

/-- The PCF asks with one or more sets, every listed parameter having values, for a UE or
group or for an application. -/
@[req "REQ-23288-6.23.1-001" "REQ-23288-6.23.1-002" "REQ-23288-6.23.1-004"
  "REQ-23288-6.23.1-005"]
def AssistanceRequest.ok (r : AssistanceRequest) : Bool :=
  !r.sets.isEmpty && r.sets.all (fun s => s.all (fun p => !p.2.isEmpty)) &&
    (!r.supis.isEmpty || r.applicationId.isSome)

/-- The output only holds parameters and values that the consumer provided. -/
@[req "REQ-23288-6.23.1-003"]
def assistanceSet (requested : QosSet) (computed : List (QosParameter × String)) :
    List (QosParameter × String) :=
  computed.filter (fun c => requested.any (fun r => r.1 == c.1 && r.2.contains c.2))

theorem assistanceSet_provided (req : QosSet) (computed : List (QosParameter × String)) :
    ∀ c ∈ assistanceSet req computed, ∃ r ∈ req, r.1 = c.1 ∧ c.2 ∈ r.2 := by
  intro c hc
  have h := (List.mem_filter.mp hc).2
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
  exact h

/-- The predictions, sent to the PCF: the Packet Delay Budget bounds the delay between
the UE and the N6 termination point, and the averaging window is the duration over which
bit rates are computed. -/
@[req "REQ-23288-6.23.3-001" "REQ-23288-6.23.3-002" "REQ-23288-6.23.3-003"]
def withinBudget (pdb : Nat) (delays : List Nat) : Bool := delays.all (fun d => decide (d ≤ pdb))

theorem withinBudget_mono (a b : Nat) (h : a ≤ b) (l : List Nat) (hl : withinBudget a l = true) :
    withinBudget b l = true := by
  simp only [withinBudget, List.all_eq_true, decide_eq_true_eq] at hl ⊢
  exact fun d hd => Nat.le_trans (hl d hd) h

/-- The inputs: the AF, OAM and 5GC NFs, subscribed to, or the output of observed service
experience analytics. -/
@[req "REQ-23288-6.23.2-001" "REQ-23288-6.23.4-001" "REQ-23288-6.23.4-002"
  "REQ-23288-6.23.4-003"]
def assistanceSources : List (Nf × String) :=
  [(.amf, "UE location"), (.smf, "QoS parameter set data"), (.upf, "user plane data"),
    (.oam, "OAM data"), (.af, "QoS and Policy Assistance")]

/-- The NWDAF derives the analytics from its input data or from the observed service
experience analytics, by operator policy. -/
@[req "REQ-23288-6.23.4-004"]
def assistanceDerivation (useExperience : Bool) : String :=
  if useExperience then "observed service experience analytics" else "input data"

end FiveGLean.TS23288
