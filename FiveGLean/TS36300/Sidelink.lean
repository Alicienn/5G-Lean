/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36300.Services

/-!
# TS 36.300 clauses 23.10, 23.11 and 23.14: sidelink communication, discovery and V2X
-/

namespace FiveGLean.TS36300

open FiveGLean.Spec

/-! ## Sidelink communication (23.10) -/

/-- A UE out of coverage may be a synchronisation source by sending SBCCH and a
synchronisation signal. -/
@[req "REQ-36300-23.10.1-001"]
def syncSourceSignals (outOfCoverage : Bool) : List String :=
  if outOfCoverage then ["SBCCH", "synchronisation signal"] else []

/-- A UE may have several sidelink logical channels, and may select the resource pool again
after each sidelink control period. -/
structure SidelinkLink where
  logicalChannels : List Nat
  pool : Nat
  deriving DecidableEq, Repr

@[req "REQ-36300-23.10.2.1-001" "REQ-36300-23.10.3.0-001"]
def SidelinkLink.afterControlPeriod (l : SidelinkLink) (chosen : Nat) : SidelinkLink :=
  { l with pool := chosen }

inductive RrcMode where | idle | connected
  deriving DecidableEq, Repr

inductive Allocation where | scheduled | autonomous
  deriving DecidableEq, Repr

inductive PoolSource where | scheduledGrant | autonomousPool | exceptionalPool | preconfigured
  deriving DecidableEq, Repr

/-- The eNB tells the UE in coverage which mode to use; exceptional cases may use the
exceptional pool the eNB provides. -/
@[req "REQ-36300-23.10.3.0-004" "REQ-36300-23.10.3.0-005" "REQ-36300-23.10.3.0-006"]
def sidelinkResource (inCoverage exceptional : Bool) (configured : Allocation) : PoolSource :=
  if !inCoverage then .preconfigured
  else if exceptional then .exceptionalPool
  else match configured with
    | .scheduled => .scheduledGrant
    | .autonomous => .autonomousPool

theorem in_coverage_follows_eNB (a : Allocation) :
    sidelinkResource true false a =
      (match a with | .scheduled => .scheduledGrant | .autonomous => .autonomousPool) := by
  cases a <;> rfl

/-- A connected UE that becomes interested sends Sidelink UE Information, after which the eNB
may configure an SL-RNTI. -/
structure SidelinkUe where
  interested : Bool
  informed : Bool := false
  slRnti : Option Nat := none
  deriving DecidableEq, Repr

@[req "REQ-36300-23.10.3.0-002" "REQ-36300-23.10.3.0-003" "REQ-36300-23.10.3.0-010"]
def SidelinkUe.inform (u : SidelinkUe) (mode : RrcMode) (rnti : Nat) : SidelinkUe :=
  if u.interested && mode == .connected then { u with informed := true, slRnti := some rnti }
  else u

theorem idle_never_informs (u : SidelinkUe) (n : Nat) : u.inform .idle n = u := by
  simp [SidelinkUe.inform]

/-- Priority of the frequencies an idle UE reselects to. -/
inductive Priority where | normal | highest
  deriving DecidableEq, Repr

structure SidelinkFrequency where
  isProSeCarrier : Bool
  sidelinkOnlyWhenCamped : Bool
  inCoverage : Bool
  deriving DecidableEq, Repr

/-- A UE interested in sidelink on another carrier looks for cells there, and may give that
carrier, or one it must camp on, the highest priority. -/
@[req "REQ-36300-23.10.3.0-007" "REQ-36300-23.10.3.0-008" "REQ-36300-23.10.3.0-009"]
def sidelinkReselectionPriority (f : SidelinkFrequency) : Priority :=
  if f.inCoverage && (f.isProSeCarrier || f.sidelinkOnlyWhenCamped) then .highest else .normal

theorem out_of_coverage_is_normal (p s : Bool) :
    sidelinkReselectionPriority ⟨p, s, false⟩ = .normal := rfl

/-- The serving cell may measure the carrier; if it does not move the UE there, the UE may
still use the autonomous pools broadcast by the cell it detects there. -/
@[req "REQ-36300-23.10.3.0-011" "REQ-36300-23.10.3.0-012" "REQ-36300-23.10.3.0-013"]
def otherCarrierResource (handedOver : Bool) (broadcastPools : List Nat) : Option Nat :=
  if handedOver then none else broadcastPools.head?

/-- What a cell on the public safety carrier broadcasts in SIB18. -/
inductive Sib18 where
  /-- A pool for autonomous selection, usable in idle on this carrier or from another cell. -/
  | pool (id : Nat)
  /-- Support without resources: the UE has to connect, with perhaps an exceptional pool. -/
  | supportOnly (exceptional : Option Nat)
  deriving DecidableEq, Repr

@[req "REQ-36300-23.10.3.0-014" "REQ-36300-23.10.3.0-015" "REQ-36300-23.10.3.0-016"
  "REQ-36300-23.10.3.0-017"]
def idlePool (authorized : Bool) (s : Sib18) : Option Nat :=
  match s with
  | .pool i => if authorized then some i else none
  | .supportOnly _ => none

@[req "REQ-36300-23.10.3.0-018" "REQ-36300-23.10.3.0-019" "REQ-36300-23.10.3.0-020"]
def mustConnectToTransmit : Sib18 → Bool
  | .pool _ => false
  | .supportOnly _ => true

theorem must_connect_has_no_idle_pool (a : Bool) (s : Sib18)
    (h : mustConnectToTransmit s = true) : idlePool a s = none := by
  cases s <;> simp_all [mustConnectToTransmit, idlePool]

/-- What the eNB may configure for a connected UE that asks to transmit: an unconstrained
autonomous pool, or the exceptional pool with scheduled resources otherwise. -/
inductive DedicatedSidelink where
  | autonomous (pool : Nat)
  | exceptionalPlusScheduled (pool : Nat)
  deriving DecidableEq, Repr

@[req "REQ-36300-23.10.3.0-021" "REQ-36300-23.10.3.0-022" "REQ-36300-23.10.3.0-023"
  "REQ-36300-23.10.3.0-024"]
def configureSidelink (authorizedByMme requested : Bool) (c : DedicatedSidelink) :
    Option DedicatedSidelink :=
  if authorizedByMme && requested then some c else none

theorem unauthorized_gets_nothing (r : Bool) (c : DedicatedSidelink) :
    configureSidelink false r c = none := rfl

/-! ## ProSe UE-to-network relay (23.10.4) -/

structure RelayConfig where
  minimumQuality : Option Int := none
  maximumQuality : Option Int := none
  deriving DecidableEq, Repr

/-- The relay discovery thresholds the Uu quality must respect. -/
@[req "REQ-36300-23.10.4-005" "REQ-36300-23.10.4-006" "REQ-36300-23.10.4-007"]
def relayEligible (c : RelayConfig) (rsrp : Int) : Bool :=
  decide (∀ m, c.minimumQuality = some m → m ≤ rsrp) &&
    decide (∀ m, c.maximumQuality = some m → rsrp ≤ m)

theorem eligible_within_thresholds (c : RelayConfig) (r m : Int)
    (h : relayEligible c r = true) (hm : c.minimumQuality = some m) : m ≤ r := by
  simp [relayEligible] at h
  exact h.1 m hm

/-- Relay and remote UE use a single carrier: PC5 and Uu are on the same one. -/
@[req "REQ-36300-23.10.4-001"]
def relayCarrierValid (uu pc5 : Nat) : Bool := decide (uu = pc5)

/-- The eNB may give discovery transmission resources by broadcast to idle and by dedicated
signalling to connected UEs, reception resources by broadcast, and communication resources,
with a remote UE threshold for solicitations. -/
structure RelayResources where
  discoveryBroadcast : List Nat
  discoveryDedicated : List Nat
  reception : List Nat
  communication : List Nat
  remoteThreshold : Option Int := none
  deriving DecidableEq, Repr

@[req "REQ-36300-23.10.4-002" "REQ-36300-23.10.4-003" "REQ-36300-23.10.4-004"
  "REQ-36300-23.10.4-008"]
def discoveryTx (r : RelayResources) : RrcMode → List Nat
  | .idle => r.discoveryBroadcast
  | .connected => r.discoveryDedicated

@[req "REQ-36300-23.10.4-009" "REQ-36300-23.10.4-010"]
def remoteMaySolicit (r : RelayResources) (rsrp : Int) : Bool :=
  decide (∀ t, r.remoteThreshold = some t → rsrp < t)

/-! ## Sidelink discovery (23.11) -/

/-- An announcing UE may be a synchronisation source, sending SBCCH and the synchronisation
signal on the resources that SIB19 gives for them. -/
@[req "REQ-36300-23.11.1-001"]
def discoverySync (announcing : Bool) (sib19 : Option Nat) : Option (Nat × List String) :=
  if announcing then sib19.map fun r => (r, syncSourceSignals true) else none

theorem no_resource_no_sync (a : Bool) : discoverySync a none = none := by
  cases a <;> rfl

inductive DiscoveryOffer where
  | sib19Pool (id : Nat)
  | supportOnly
  | dedicatedPool (id : Nat)
  | dedicatedResource (pool time frequency : Nat)
  deriving DecidableEq, Repr

/-- The connected UE may request resources; the eNB chooses among the options. -/
@[req "REQ-36300-23.11.3-001" "REQ-36300-23.11.3-002" "REQ-36300-23.11.3-003"
  "REQ-36300-23.11.3-004"]
def announceRequest (mode : RrcMode) (offer : DiscoveryOffer) : Bool :=
  mode == .connected && offer != .supportOnly

@[req "REQ-36300-23.11.3-005" "REQ-36300-23.11.3-006" "REQ-36300-23.11.3-007"]
def idleAnnouncePool (authorized : Bool) : DiscoveryOffer → Option Nat
  | .sib19Pool i => if authorized then some i else none
  | _ => none

@[req "REQ-36300-23.11.3-008" "REQ-36300-23.11.3-009"]
def dedicatedConfigured : DiscoveryOffer → Bool
  | .dedicatedPool _ | .dedicatedResource .. => true
  | _ => false

theorem support_only_needs_connection (a : Bool) : idleAnnouncePool a .supportOnly = none := rfl

/-- SIB19 may list frequencies, with PLMN, to monitor and to announce on; detailed
configuration for other frequencies may be left out, and then the eNB says how to get it. -/
structure Sib19 where
  monitorOn : List (Nat × Nat)
  announceOn : List (Nat × Nat)
  detailedFor : List (Nat × Nat)
  otherCarrierHint : Option Bool := none
  deriving DecidableEq, Repr

inductive Acquire where | fromServing | readOtherSib19 | requestFromServing
  deriving DecidableEq, Repr

@[req "REQ-36300-23.11.3-010" "REQ-36300-23.11.3-011" "REQ-36300-23.11.3-012"
  "REQ-36300-23.11.3-013"]
def howToAcquire (s : Sib19) (carrier : Nat × Nat) : Acquire :=
  if carrier ∈ s.detailedFor then .fromServing
  else match s.otherCarrierHint with
    | some true => .readOtherSib19
    | _ => .requestFromServing

theorem detailed_from_serving (s : Sib19) (c : Nat × Nat) (h : c ∈ s.detailedFor) :
    howToAcquire s c = .fromServing := by
  simp [howToAcquire, h]

/-- Reading another carrier never disturbs Uu; if that carrier broadcasts no announcement
resources the UE does not announce there. -/
@[req "REQ-36300-23.11.3-014" "REQ-36300-23.11.3-015" "REQ-36300-23.11.3-016"
  "REQ-36300-23.11.3-017"]
def mayAnnounceOnOther (authorised disturbsUu readOther : Bool) (otherPool : Option Nat) : Bool :=
  authorised && !disturbsUu && (!readOther || otherPool.isSome)

theorem no_pool_no_announcement (a d : Bool) : mayAnnounceOnOther a d true none = false := by
  simp [mayAnnounceOnOther]

theorem never_disturbs_uu (a r : Bool) (p : Option Nat) : mayAnnounceOnOther a true r p = false := by
  simp [mayAnnounceOnOther]

/-- Gaps let the same radio chain be used for discovery; they cover the overhead, apply to all
serving cells and may be removed. -/
structure DiscoveryGaps where
  subframes : List Nat
  overhead : Nat
  cells : List Nat
  deriving DecidableEq, Repr

@[req "REQ-36300-23.11.3-018" "REQ-36300-23.11.3-019" "REQ-36300-23.11.3-020"
  "REQ-36300-23.11.3-021"]
def configureGaps (wanted : Option DiscoveryGaps) (servingCells : List Nat) :
    Option DiscoveryGaps :=
  wanted.map fun g => { g with cells := servingCells }

theorem deconfigured_gaps (c : List Nat) : configureGaps none c = none := rfl

/-- The UE asks for gaps only when allowed, and never connects for that when the serving cell
has no SIB19. -/
@[req "REQ-36300-23.11.3-022" "REQ-36300-23.11.3-023" "REQ-36300-23.11.3-024"
  "REQ-36300-23.11.3-025"]
def gapRequest (sib19Broadcast allowed : Bool) (subframes : List Nat) : Option (List Nat) :=
  if sib19Broadcast && allowed then some subframes else none

/-- Announcing does not disturb transmission, monitoring does not disturb reception; the UE
makes no autonomous gaps and monitors in DRX occasions or with a second chain. -/
structure MonitorChance where
  drxOccasion : Bool
  secondRxChain : Bool
  deriving DecidableEq, Repr

@[req "REQ-36300-23.11.3-026" "REQ-36300-23.11.3-027" "REQ-36300-23.11.3-028"
  "REQ-36300-23.11.3-029"]
def mayMonitor (m : MonitorChance) : Bool := m.drxOccasion || m.secondRxChain

@[req "REQ-36300-23.11.3-030"]
def reportMonitoringInterest (before after : Bool) : Bool := before != after

theorem no_report_without_change (b : Bool) : reportMonitoringInterest b b = false := by
  cases b <;> rfl

/-! ## V2X sidelink (23.14) -/

/-- The two PC5 communication modes of V2X. -/
inductive Pc5Mode where | v2xSidelink | nrSidelink
  deriving DecidableEq, Repr

/-- Authorised UEs may use both modes, served by E-UTRAN or outside coverage. -/
@[req "REQ-36300-23.14.1.0-001"]
def pc5Modes (authorised _served : Bool) : List Pc5Mode :=
  if authorised then [.v2xSidelink, .nrSidelink] else []

theorem coverage_does_not_limit_modes (a x y : Bool) : pc5Modes a x = pc5Modes a y := rfl

/-- The connected UE may report its location so the eNB can give resources. -/
@[req "REQ-36300-23.14.1.1-001"]
def locationReport (mode : RrcMode) (position : Nat × Nat) : Option (Nat × Nat) :=
  if mode == .connected then some position else none

structure V2xConditions where
  exceptional : Bool
  inCoverageOnFrequency : Bool
  cellProvidesConfig : Bool
  sensingReady : Bool
  deriving DecidableEq, Repr

/-- The pool a V2X UE takes: the exceptional pool in exceptional cases and until sensing gives
results after a reselection, the preconfigured pools only when no cell gives a configuration. -/
@[req "REQ-36300-23.14.1.1-003" "REQ-36300-23.14.1.1-004" "REQ-36300-23.14.1.1-005"
  "REQ-36300-23.14.1.1-012"]
def v2xPool (c : V2xConditions) : PoolSource :=
  if c.cellProvidesConfig then
    if c.exceptional || !c.sensingReady then .exceptionalPool else .autonomousPool
  else if c.inCoverageOnFrequency then .exceptionalPool
  else .preconfigured

theorem no_preconfigured_with_cell_config (c : V2xConditions) (h : c.cellProvidesConfig = true) :
    v2xPool c ≠ .preconfigured := by
  unfold v2xPool
  simp only [h, ite_true]
  split <;> simp

/-- The pools of the target cell may be used before the handover is over once synchronised
with the configured source. -/
@[req "REQ-36300-23.14.1.1-002"]
def mayUseTargetPools (syncWithTargetCell syncWithGnss gnssIsSource : Bool) : Bool :=
  if gnssIsSource then syncWithGnss else syncWithTargetCell

/-- Connected UEs ask for resources with Sidelink UE Information. -/
@[req "REQ-36300-23.14.1.1-006"]
def v2xRequest (mode : RrcMode) (interested : Bool) : Bool := mode == .connected && interested

/-- Adjacent PSCCH and PSSCH are measured together, non adjacent ones separately. -/
@[req "REQ-36300-23.14.1.1-007" "REQ-36300-23.14.1.1-008"]
def measurementPools (adjacent : Bool) : Nat := if adjacent then 1 else 2

/-- A UE with scheduled resources may sense and report periodically; resources, including
exceptional pools, may be given for different frequencies, or only the frequency where to get
the configuration may be named. -/
@[req "REQ-36300-23.14.1.1-009" "REQ-36300-23.14.1.1-010" "REQ-36300-23.14.1.1-011"]
def acquireFrom (direct : Option Nat) (frequency : Nat) : Nat × Bool :=
  match direct with
  | some p => (p, true)
  | none => (frequency, false)

/-- The frequencies giving cross-carrier configuration are listed in SIB21 or preconfigured,
and an idle UE may prefer them. -/
@[req "REQ-36300-23.14.1.1-013" "REQ-36300-23.14.1.1-014"]
def crossCarrierPriority (sib21 preconfigured : List Nat) (freq : Nat) : Priority :=
  if freq ∈ sib21 ∨ freq ∈ preconfigured then .highest else .normal

/-- A UE with several transmit chains may send on several carriers; each service goes on its
own frequency, and a UE with autonomous selection picks the carriers. -/
@[req "REQ-36300-23.14.1.1-015" "REQ-36300-23.14.1.1-016" "REQ-36300-23.14.1.1-017"]
def usableCarriers (chains : Nat) (carriers : List Nat) : List Nat := carriers.take (max chains 1)

/-- Reselection happens with resource reselection, per sidelink process; a carrier already in
use may be kept while its channel busy ratio stays low. -/
@[req "REQ-36300-23.14.1.1-018" "REQ-36300-23.14.1.1-019"]
def keepCarrier (cbr threshold : Nat) : Bool := decide (cbr < threshold)

/-- All selected carriers share the synchronisation reference or priority configuration. -/
@[req "REQ-36300-23.14.1.1-020"]
def SameSync (sync : Nat → Nat) (selected : List Nat) : Prop :=
  ∀ a ∈ selected, ∀ b ∈ selected, sync a = sync b

theorem take_keeps_sync (sync : Nat → Nat) (l : List Nat) (n : Nat) (h : SameSync sync l) :
    SameSync sync (l.take n) := fun a ha b hb =>
  h a (List.mem_of_mem_take ha) b (List.mem_of_mem_take hb)

/-- Data of the configured priorities is duplicated until duplication is removed; the values
may be reported in Sidelink UE Information. -/
@[req "REQ-36300-23.14.1.1-021" "REQ-36300-23.14.1.1-022"]
def duplicates (configured : List Nat) (pppr : Nat) : Bool := configured.contains pppr

/-- A UE may receive V2X of other PLMNs, told directly or by frequency. -/
@[req "REQ-36300-23.14.1.1-023" "REQ-36300-23.14.1.1-024"]
def interPlmnReception (direct : Option Nat) (frequency : Nat) : Nat × Bool :=
  acquireFrom direct frequency

inductive Winner where | sidelink | uplink
  deriving DecidableEq, Repr

/-- When uplink and sidelink collide on different frequencies, the sidelink wins if its
priority value is below the configured threshold, and the uplink wins otherwise. -/
@[req "REQ-36300-23.14.1.1-025"]
def collisionWinner (pppp threshold : Nat) : Winner :=
  if pppp < threshold then .sidelink else .uplink

theorem low_priority_value_wins (p t : Nat) (h : p < t) : collisionWinner p t = .sidelink := by
  simp [collisionWinner, h]

/-- A pedestrian UE whose pool allows partial sensing only does not select at random there. -/
@[req "REQ-36300-23.14.1.1-026" "REQ-36300-23.14.1.1-027" "REQ-36300-23.14.1.1-028"]
def randomSelectionAllowed (partialSensingOnly : Bool) : Bool := !partialSensingOnly

end FiveGLean.TS36300
