/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33401.Emergency
import FiveGLean.TS36300.HomeNodes
import FiveGLean.TS36300.Wlan

/-!
# TS 36.300 clauses 23.1 to 23.9, 23.12, 23.13, 23.15 and 23.18 to 23.20: services and
features

Emergency calls, tracing, public warning, in-device coexistence, TDD traffic adaptation, RAN
assistance for WLAN, low complexity UEs, network synchronisation and interference help, shared
network reporting, paging optimisation, MMTEL help, PDCP duplication and MUSIM.
-/

namespace FiveGLean.TS36300

open FiveGLean.Spec

/-! ## IMS emergency calls (23.1.1) -/

inductive EmergencyStart where | onCurrent | releaseAndReconnect | notPossible
  deriving DecidableEq, Repr

/-- A UE connected to a core network without IMS emergency support releases on its own and
starts over in a cell that can handle emergency calls. -/
@[req "REQ-36300-23.1.1-001" "REQ-36300-23.1.1-002"]
def startEmergency (connected cnSupports capableCellExists : Bool) : EmergencyStart :=
  if cnSupports then .onCurrent
  else if capableCellExists && connected then .releaseAndReconnect
  else .notPossible

theorem support_never_releases (c x : Bool) : startEmergency c true x = .onCurrent := rfl

/-- A limited service, unauthenticated UE uses the null algorithms. -/
@[req "REQ-36300-23.1.1-003"]
def limitedServiceAlgorithms (limited authenticated : Bool) :
    Option FiveGLean.TS33501.ChosenAlgs :=
  if limited && !authenticated then some FiveGLean.TS33401.nullAlgs else none

theorem authenticated_uses_no_null (l : Bool) : limitedServiceAlgorithms l true = none := by
  simp [limitedServiceAlgorithms]

/-! ## Tracing (23.2.1) -/

structure TraceState where
  active : Option Nat := none
  handoverPreparing : Bool := false
  deriving DecidableEq, Repr

inductive TraceEvent where
  | fromCore (id : Nat)
  | releaseCommand
  deriving DecidableEq, Repr

/-- Every trace is started by the core network, also when it runs in the radio network; the
release of a traced UE context ends the trace. -/
@[req "REQ-36300-23.2.1-001" "REQ-36300-23.2.1-002"]
def TraceState.apply (s : TraceState) : TraceEvent → TraceState
  | .fromCore i => { s with active := some i }
  | .releaseCommand => { s with active := none }

theorem release_stops_trace (s : TraceState) : (s.apply .releaseCommand).active = none := rfl

/-- Trace information received while no handover is being prepared is stored and passed to the
target of an X2 handover. -/
@[req "REQ-36300-23.2.1-003"]
def traceAtX2Handover (s : TraceState) : Option Nat :=
  if s.handoverPreparing then none else s.active

/-! ## Public warning (23.3) -/

/-- The E-UTRAN may cut a secondary notification into segments before sending it. -/
@[req "REQ-36300-23.3.0-001"]
def segmentWarning (size : Nat) (msg : List Nat) : List (List Nat) := fragment size msg

inductive UeClass where | ordinary | bandwidthReduced | enhancedCoverage | nbIot
  deriving DecidableEq, Repr

/-- Warning requirements may not be met for reduced, coverage enhanced and NB-IoT UEs. -/
@[req "REQ-36300-23.3.0-002"]
def pwsGuaranteed : UeClass → Bool
  | .ordinary => true
  | _ => false

/-! ## In-device coexistence (23.4) -/

structure IdcConfig where
  laaConfigured : Bool
  unavoidableRisk : Bool
  denialRate : Option Nat := none
  deriving DecidableEq, Repr

@[req "REQ-36300-23.4.1-003"]
def shouldConfigureIdc (c : IdcConfig) : Bool := c.laaConfigured && c.unavoidableRisk

inductive TdmPattern where | drx | scellDeactivation
  deriving DecidableEq, Repr

/-- DRX gives the time division pattern; the eNB keeps the unscheduled periods predictable,
by DRX or by deactivating the affected SCells. -/
@[req "REQ-36300-23.4.2-002" "REQ-36300-23.4.2-003"]
def tdmPatterns : List TdmPattern := [.drx, .scellDeactivation]

structure IdcIndication where
  lafWlanSharing : Bool
  tdmAssistance : Option (Nat × Nat)
  deriving DecidableEq, Repr

/-- When the cause is hardware shared between LAA and WLAN the UE may leave out the time
division assistance. -/
@[req "REQ-36300-23.4.2-004"]
def idcIndication (sharing : Bool) (assist : Nat × Nat) : IdcIndication :=
  { lafWlanSharing := sharing, tdmAssistance := if sharing then none else some assist }

theorem sharing_omits_assistance (a : Nat × Nat) : (idcIndication true a).tdmAssistance = none :=
  rfl

structure Measured where
  value : Int
  interfered : Bool
  deriving DecidableEq, Repr

/-- The measurements that count for RRM and RLM are free of in-device interference. -/
@[req "REQ-36300-23.4.2-005" "REQ-36300-23.4.2-006" "REQ-36300-23.4.2-007"
  "REQ-36300-23.4.2-008"]
def usableMeasurements (ms : List Measured) : List Measured := ms.filter fun m => !m.interfered

theorem usable_clean (ms : List Measured) : ∀ m ∈ usableMeasurements ms, m.interfered = false := by
  intro m hm
  simp [usableMeasurements] at hm
  exact hm.2

/-- Autonomous denial of LTE uplink transmissions is limited by a configured long term rate and,
without a configuration, is not done at all. -/
@[req "REQ-36300-23.4.2-009" "REQ-36300-23.4.2-010"]
def mayDeny (denialRate : Option Nat) (deniedSoFar window : Nat) : Bool :=
  match denialRate with
  | none => false
  | some r => decide (deniedSoFar * 100 < r * window)

theorem unconfigured_never_denies (d w : Nat) : mayDeny none d w = false := rfl

/-! ## TDD traffic adaptation (23.5) -/

inductive Subframe where | downlink | uplink | special
  deriving DecidableEq, Repr

/-- Downlink subframes of the reference configuration stay, only uplink and special subframes
may become downlink. -/
@[req "REQ-36300-23.5-001"]
def reconfigure (ref : List Subframe) (toDownlink : Nat → Bool) : List Subframe :=
  ref.mapIdx fun i s => if s = .downlink then .downlink
    else if toDownlink i then .downlink else s

theorem downlink_kept (ref : List Subframe) (f : Nat → Bool) (i : Nat)
    (h : ref[i]? = some .downlink) : (reconfigure ref f)[i]? = some .downlink := by
  simp [reconfigure, List.getElem?_mapIdx, h]

theorem no_new_uplink (ref : List Subframe) (f : Nat → Bool) (i : Nat)
    (h : (reconfigure ref f)[i]? = some .uplink) : ref[i]? = some .uplink := by
  simp only [reconfigure, List.getElem?_mapIdx, Option.map_eq_some_iff] at h
  obtain ⟨s, hs, hr⟩ := h
  rw [hs]
  cases s
  · simp at hr
  · rfl
  · cases hf : f i <;> simp [hf] at hr

/-- Two sets of subframes may be set per serving cell, one for channel measurement and one for
uplink power control with its own parameters; neighbour eNBs may exchange overload
indications per set. -/
structure SubframeSets (α : Type) where
  first : List Nat
  second : List Nat
  parameters : α × α

@[req "REQ-36300-23.5-002" "REQ-36300-23.5-003"]
def parametersOf {α : Type} (s : SubframeSets α) (subframe : Nat) : α :=
  if subframe ∈ s.second then s.parameters.2 else s.parameters.1

@[req "REQ-36300-23.5-004"]
def x2SubframeInfo (overload : List (Nat × Nat)) (config : Nat) : List (Nat × Nat) × Nat :=
  (overload, config)

/-! ## RAN assisted WLAN selection (23.6.1) -/

structure RanAssistance where
  eutranThreshold : Int
  wlanUtilization : Nat
  wlanBackhaul : Nat
  wlanSignal : Int
  offloadPreference : Nat
  deriving DecidableEq, Repr

inductive AssistanceUse where | toUpperLayers | accessSelectionRules
  deriving DecidableEq, Repr

@[req "REQ-36300-23.6.1-001" "REQ-36300-23.6.1-002"]
def assistanceUse (andsfProvisioned : Bool) : AssistanceUse :=
  if andsfProvisioned then .toUpperLayers else .accessSelectionRules

/-- A connected UE prefers the dedicated parameters of the serving cell to the broadcast ones. -/
@[req "REQ-36300-23.6.1-003"]
def connectedAssistance (dedicated : Option RanAssistance) (broadcast : RanAssistance) :
    RanAssistance := dedicated.getD broadcast

/-- An idle UE keeps the dedicated parameters until it leaves the cell or the timer since idle
entry expires, then applies the broadcast ones. -/
@[req "REQ-36300-23.6.1-004"]
def idleAssistance (dedicated : Option RanAssistance) (broadcast : RanAssistance)
    (sameCell : Bool) (elapsed timer : Nat) : RanAssistance :=
  match dedicated with
  | some d => if sameCell && decide (elapsed < timer) then d else broadcast
  | none => broadcast

theorem leaving_cell_uses_broadcast (d : Option RanAssistance) (b : RanAssistance) (e t : Nat) :
    idleAssistance d b false e t = b := by
  cases d <;> rfl

/-! ## Low complexity and coverage enhanced UEs (23.7) -/

structure CellIndications where
  sib1AllowsCat0 : Bool
  mibSchedulesSib1Br : Bool
  deriving DecidableEq, Repr

inductive AccessCapability where | cat0 | bandwidthReduced | coverageEnhanced | normal
  deriving DecidableEq, Repr

@[req "REQ-36300-23.7-001" "REQ-36300-23.7-002" "REQ-36300-23.7-003"]
def mayAccess (c : CellIndications) : AccessCapability → Bool
  | .cat0 => c.sib1AllowsCat0
  | .bandwidthReduced => c.mibSchedulesSib1Br
  | .coverageEnhanced => c.mibSchedulesSib1Br
  | .normal => true

theorem no_indication_no_bl : mayAccess ⟨true, false⟩ .bandwidthReduced = false := rfl

/-- The paging request may carry the coverage level and the cell it belongs to; without paging
capability information the UE may have to be paged on both control channels. -/
structure PagingInfo where
  coverageLevel : Option (Nat × Nat) := none
  radioCapabilityForPaging : Bool := false
  assistanceData : Bool := false
  deriving DecidableEq, Repr

inductive PagingChannel where | pdcch | mpdcch
  deriving DecidableEq, Repr

@[req "REQ-36300-23.7-004" "REQ-36300-23.7-005"]
def pagingChannels (i : PagingInfo) (indicated : List PagingChannel) : List PagingChannel :=
  if !i.radioCapabilityForPaging && !i.assistanceData then [.pdcch, .mpdcch] else indicated

/-- An UE prefers a cell of another frequency in normal coverage to one in enhanced coverage. -/
@[req "REQ-36300-23.7-006"]
def preferCell (a b : Nat × Bool) : Nat :=
  if a.2 && !b.2 then b.1 else a.1

theorem normal_preferred (n m : Nat) : preferCell (n, true) (m, false) = m := rfl

/-- The handover command towards a coverage enhanced target may carry SIB1-BR. -/
@[req "REQ-36300-23.7-007"]
def handoverSib1Br (targetEnhanced : Bool) (sib1Br : List UInt8) : Option (List UInt8) :=
  if targetEnhanced then some sib1Br else none

/-! ## Synchronisation and interference help (23.8, 23.9) -/

/-- O&M coordinates the reference signal used at each stratum level. -/
@[req "REQ-36300-23.8-001"]
def referenceSignalOfStratum (mapping : List (Nat × Nat)) (level : Nat) : Option Nat :=
  mapping.lookup level

@[req "REQ-36300-23.8-002"]
def requestMuting (hearable : Bool) (interferers : List Nat) : List Nat :=
  if hearable then [] else interferers

structure NaicsInfo where
  cell : Nat
  crsPorts : Nat
  deriving DecidableEq, Repr

/-- The UE may be told about the aggressor cells, and neighbour eNBs may exchange that
information over X2. -/
@[req "REQ-36300-23.9-001" "REQ-36300-23.9-002"]
def naicsForUe (neighbours : List NaicsInfo) (aggressors : List Nat) : List NaicsInfo :=
  neighbours.filter fun n => aggressors.contains n.cell

/-! ## Resource usage reporting in shared networks (23.12) -/

structure GbrRange where
  low : Nat
  high : Nat
  deriving DecidableEq, Repr

def GbrRange.Contains (r : GbrRange) (rate : Nat) : Prop := r.low ≤ rate ∧ rate ≤ r.high

instance (r : GbrRange) (n : Nat) : Decidable (r.Contains n) := by
  unfold GbrRange.Contains; infer_instance

structure UsageConfig where
  dlRanges : List GbrRange
  ulRanges : List GbrRange
  counterTypes : Nat
  counterInstances : Nat
  deriving Repr

def Disjoint5 (l : List GbrRange) : Prop :=
  l.length = 5 ∧ l.Pairwise fun a b => a.high < b.low

@[req "REQ-36300-23.12-003" "REQ-36300-23.12-005" "REQ-36300-23.12-006"]
def UsageConfig.Valid (c : UsageConfig) : Prop :=
  c.counterTypes ≤ 200 ∧ c.counterInstances ≤ 200 ∧ Disjoint5 c.dlRanges ∧ Disjoint5 c.ulRanges

/-- Data volumes are collected per PLMN identity of the sharing operators, with the same QoS
profile configuration everywhere. -/
@[req "REQ-36300-23.12-001" "REQ-36300-23.12-002"]
def volumePerPlmn (flows : List (Nat × Nat)) (plmn : Nat) : Nat :=
  ((flows.filter fun f => f.1 == plmn).map (·.2)).sum

@[req "REQ-36300-23.12-004"]
def rangeOf (ranges : List GbrRange) (rate : Nat) : Option GbrRange :=
  ranges.find? fun r => decide (r.Contains rate)

/-- With non overlapping ranges a rate falls in at most one of them. -/
theorem range_unique (l : List GbrRange) (h : l.Pairwise fun a b => a.high < b.low) (n : Nat)
    (a b : GbrRange) (ha : a ∈ l) (hb : b ∈ l) (ca : a.Contains n) (cb : b.Contains n) :
    a = b := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · have := h.1 b hb'
      unfold GbrRange.Contains at ca cb
      omega
    · have := h.1 a ha'
      unfold GbrRange.Contains at ca cb
      omega
    · exact ih h.2 ha' hb'

/-! ## Paging optimisation (23.13.1) -/

structure PagingAttempt where
  count : Nat
  intended : Nat
  nextScope : Option Nat := none
  recommendedEnbs : List Nat := []
  deriving DecidableEq, Repr

/-- The MME counts each new paging attempt; recommended eNBs come from the eNB. -/
@[req "REQ-36300-23.13.1-001" "REQ-36300-23.13.1-002" "REQ-36300-23.13.1-003"]
def PagingAttempt.next (p : PagingAttempt) : PagingAttempt := { p with count := p.count + 1 }

theorem count_grows_by_one (p : PagingAttempt) : p.next.count = p.count + 1 := rfl

/-! ## MMTEL help (23.15) -/

structure BitRateState where
  recommended : Option Nat := none
  current : Nat
  deriving DecidableEq, Repr

/-- The eNB may recommend a bit rate, which the UE may use to adapt end to end. -/
@[req "REQ-36300-23.15.1-001" "REQ-36300-23.15.1-002"]
def adaptRate (s : BitRateState) (recommendation : Nat) : BitRateState :=
  { recommended := some recommendation, current := min s.current recommendation }

theorem adapt_never_exceeds (s : BitRateState) (r : Nat) : (adaptRate s r).current ≤ r := by
  simp [adaptRate, Nat.min_le_right]

@[req "REQ-36300-23.15.1-003"]
def queryProvidable (capacity proposed : Nat) : Bool := decide (proposed ≤ capacity)

/-- In congestion an operator may give voice and video access priority. -/
@[req "REQ-36300-23.15.2-001"]
def accessPriority (congested mmtel : Bool) : Nat := if congested && mmtel then 1 else 0

/-- A UE in good coverage may ask for a shorter DRX cycle and later change its preference; the
network may also configure coverage enhancement. -/
inductive DelayPreference where | type1ShorterDrx | type2CoverageEnhancement
  deriving DecidableEq, Repr

@[req "REQ-36300-23.15.3-001" "REQ-36300-23.15.3-003"]
def drxAfterReport (cycle reduced : Nat) : DelayPreference → Nat
  | .type1ShorterDrx => min cycle reduced
  | .type2CoverageEnhancement => cycle

@[req "REQ-36300-23.15.3-002"]
def configuresCe (p : DelayPreference) : Bool := p == .type2CoverageEnhancement

/-! ## PDCP duplication (23.18) -/

structure DuplicationState where
  active : Bool
  /-- Serving cells that each logical channel of the DRB can use. -/
  channelCells : List (List Nat)
  activatedCells : List Nat
  deriving DecidableEq, Repr

def DuplicationState.covered (s : DuplicationState) : Bool :=
  s.channelCells.all fun cells => cells.any fun c => s.activatedCells.contains c

/-- Duplication is only kept while every logical channel has an activated serving cell. -/
@[req "REQ-36300-23.18-001"]
def DuplicationState.settle (s : DuplicationState) : DuplicationState :=
  { s with active := s.active && s.covered }

theorem active_implies_covered (s : DuplicationState) (h : s.settle.active = true) :
    s.settle.covered = true := by
  simp [DuplicationState.settle] at h
  simpa [DuplicationState.settle, DuplicationState.covered] using h.2

/-! ## Sidelink services and MUSIM (23.19, 23.20) -/

inductive SidelinkService where | v2x | other (kind : Nat)
  deriving DecidableEq, Repr

/-- NR sidelink may also serve services other than V2X, which V2X sidelink does not. -/
@[req "REQ-36300-23.19-001"]
def sidelinkCarriers : SidelinkService → List String
  | .v2x => ["V2X sidelink", "NR sidelink"]
  | .other _ => ["NR sidelink"]

theorem nr_serves_every_service (s : SidelinkService) : "NR sidelink" ∈ sidelinkCarriers s := by
  cases s <;> simp [sidelinkCarriers]

inductive MusimEnhancement where | pagingCollisionAvoidance | other (kind : Nat)
  deriving DecidableEq, Repr

@[req "REQ-36300-23.20.1-001" "REQ-36300-23.20.1-002"]
def musimSupported (supported : List MusimEnhancement) : Bool :=
  supported.contains .pagingCollisionAvoidance

/-- A MUSIM UE that predicts a paging collision on two networks may act to prevent it, on an
E-UTRA connected to the EPC or to the 5GC. -/
@[req "REQ-36300-23.20.2-001"]
def preventCollision (occasionA occasionB : Nat) : Bool := decide (occasionA = occasionB)

end FiveGLean.TS36300
