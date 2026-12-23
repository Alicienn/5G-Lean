/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38214.Csi

/-!
# TS 38.214 clauses 5.2.1.4 and 5.2.1.4.1: resource settings of CSI reporting

* The role of each resource setting of a CSI report setting.
* The constraints on the channel and interference measurement resources of each codebook and
  report quantity.
* The occasions considered with SBFD symbols, and the frequency contents of a report.
-/

namespace FiveGLean.TS38214.CsiResources

/-! ### Roles of the resource settings -/

/-- What a resource setting is used for. -/
inductive Role where
  | channelMeasurement
  | channelPrediction
  /-- Interference measurement on CSI-IM or NZP CSI-RS. -/
  | interference
  | csiImInterference
  | nzpInterference
  deriving DecidableEq, Repr

/-- The roles of one, two or three resource settings of an aperiodic report without group based
beam reporting of Release 17 or 18; `prediction` for the `p-CRI`/`p-SSB-Index` quantities. -/
@[req "REQ-38214-5.2.1.4.1-004" "REQ-38214-5.2.1.4.1-005" "REQ-38214-5.2.1.4.1-006"]
def settingRoles (prediction : Bool) : Nat → Option (List Role)
  | 1 => some [.channelMeasurement]
  | 2 =>
    if prediction then some [.channelMeasurement, .channelPrediction]
    else some [.channelMeasurement, .interference]
  | 3 => some [.channelMeasurement, .csiImInterference, .nzpInterference]
  | _ => none

/-- The first resource setting always measures the channel. -/
theorem settingRoles_head (p : Bool) (n : Nat) (rs : List Role) (h : settingRoles p n = some rs) :
    rs.head? = some .channelMeasurement ∧ rs.length = n := by
  match n, h with
  | 1, h => cases h; exact ⟨rfl, rfl⟩
  | 2, h => cases p <;> · cases h; exact ⟨rfl, rfl⟩
  | 3, h => cases h; exact ⟨rfl, rfl⟩

/-- Semi-persistent and periodic reports use periodic or semi-persistent resource settings: one
for channel measurement, or two where the second is for prediction or interference. -/
@[req "REQ-38214-5.2.1.4.1-014" "REQ-38214-5.2.1.4.1-015" "REQ-38214-5.2.1.4.1-016"]
def periodicRoles (prediction l1Sinr : Bool) : Nat → Option (List Role)
  | 1 => some [.channelMeasurement]
  | 2 =>
    if prediction then some [.channelMeasurement, .channelPrediction]
    else if l1Sinr then some [.channelMeasurement, .interference]
    else some [.channelMeasurement, .csiImInterference]
  | _ => none

/-- Group based beam reporting of Release 17 or 18 links one setting with `S = 2` resource
sets (or the two CJT calibration sets). -/
def groupBasedSets : Nat := 2

/-- `noneBM-r19` links two periodic or two semi-persistent settings, both for channel
measurement. -/
def noneSettings (beamManagement : Bool) : List Role :=
  if beamManagement then [.channelMeasurement, .channelMeasurement] else [.channelMeasurement]

/-- `noneBM-r19` (`beamManagement`) links two settings and `none-csi-r19` one, all for channel
measurement and all periodic or all semi-persistent. Each entry is (role, time behaviour). -/
@[req "REQ-38214-5.2.1.4.1-023" "REQ-38214-5.2.1.4.1-028"]
def noneSettingsValid (beamManagement : Bool) (settings : List (Role × CsiRsResType)) : Bool :=
  settings.map (·.1) == noneSettings beamManagement &&
    ((settings.all fun s => s.2 == .periodic) || settings.all fun s => s.2 == .semiPersistent)

/-- With only `associatedIdForChannelPrediction`, the resources measured are among the predicted
ones. -/
@[req "REQ-38214-5.2.1.4.1-025"]
def measuredSubsetOfPredicted (onlyPredictionId : Bool) (measured predicted : List Nat) : Bool :=
  !onlyPredictionId || measured.all predicted.contains

/-- The prediction set is not measured. -/
@[req "REQ-38214-5.2.1.4.1-048"]
def measures : Role → Bool
  | .channelPrediction => false
  | _ => true

/-! ### Constraints on the measurement resources -/

/-- The codebook or report quantity kinds with constraints on the channel measurement set. -/
inductive MeasurementKind where
  /-- Type II and port selection Type II: a single resource. -/
  | typeII
  /-- Beam and `cri-RI-CQI` reports. -/
  | beam
  /-- Type II for CJT. -/
  | cjt
  /-- Predicted PMI Release 18. -/
  | doppler
  /-- `cri-RI-PMI-CQI` with two resource groups. -/
  | resourcePairs
  deriving DecidableEq, Repr

/-- Whether the number of channel measurement resources is allowed. -/
@[req "REQ-38214-5.2.1.4.1-049"]
def resourceCountValid : MeasurementKind → Nat → Bool
  | .typeII, k => k == 1
  | .beam, k => decide (1 ≤ k ∧ k ≤ 64)
  | .cjt, k => decide (1 ≤ k ∧ k ≤ 4)
  | .doppler, k => k == 1 || k == 4 || k == 8 || k == 12
  | .resourcePairs, k => decide (2 ≤ k ∧ k ≤ 8)

/-- The `codebookType` values of clause 5.2.1.4.1 with their own limit on the channel
measurement resources. -/
inductive CmrCodebook where
  | typeII | typeIIPortSelection | typeIIPortSelectionR16 | typeIIPortSelectionR17 | other
  deriving DecidableEq, Repr

/-- With `typeII`, `typeII-PortSelection`, `typeII-PortSelection-r16` or
`typeII-PortSelection-r17`, the channel measurement set has at most one CSI-RS resource. -/
@[req "REQ-38214-5.2.1.4.1-042"]
def codebookResourcesValid (codebookType : CmrCodebook) (resources : Nat) : Bool :=
  match codebookType with
  | .typeII | .typeIIPortSelection | .typeIIPortSelectionR16 | .typeIIPortSelectionR17 =>
    decide (resources ≤ 1)
  | .other => true

/-- With `reportQuantity` `none`, `cri-RI-CQI`, an RSRP or SINR quantity, a predicted RS
quantity, `rs-PAI-r19` or `noneBM-r19`, the channel measurement setting has at most 64
resources. -/
@[req "REQ-38214-5.2.1.4.1-043"]
def reportResourcesValid (q : CsiReportRules.ReportQuantity) (resources : Nat) : Bool :=
  !([CsiReportRules.ReportQuantity.none, .criRiCqi, .criRsrp, .ssbIndexRsrp, .criSinr,
      .ssbIndexSinr, .criRsrpIndex, .ssbIndexRsrpIndex, .criSinrIndex, .ssbIndexSinrIndex,
      .pCri, .pCriRsrp, .pSsbIndex, .pSsbIndexRsrp, .rsPai, .noneBm].contains q) ||
    decide (resources ≤ 64)

/-- The Release 18 predicted PMI codebook: 4, 8 or 12 aperiodic CSI-RS resources, or a single
periodic or semi-persistent one. -/
@[req "REQ-38214-5.2.1.4.1-052"]
def dopplerResourceCountValid (r : CsiRsResType) (k : Nat) : Bool :=
  if r == .aperiodic then k == 4 || k == 8 || k == 12 else k == 1

/-- The Release 19 predicted PMI codebook: `K` periodic or semi-persistent resources, or
`K_DOPP ∈ {4, 8, 12}` groups of `K` aperiodic resources each. -/
@[req "REQ-38214-5.2.1.4.1-069"]
def dopplerR19ResourcesValid (r : CsiRsResType) (k kDopp resources : Nat) : Bool :=
  if r == .aperiodic then (kDopp == 4 || kDopp == 8 || kDopp == 12) && resources == kDopp * k
  else resources == k

/-- With CSI-IM interference measurement for aggregated codebooks, the one CSI-IM resource of
the set is associated with all the channel measurement resources. -/
@[req "REQ-38214-5.2.1.4.1-066" "REQ-38214-5.2.1.4.1-073"]
def singleCsiImAssociation (channel csiIm : List Nat) : Option (List (Nat × Nat)) :=
  match csiIm with
  | [im] => some (channel.map fun c => (c, im))
  | _ => none

/-- Without L1-SINR, an NZP CSI-RS set for interference measurement has at most 18 ports. -/
@[req "REQ-38214-5.2.1.4.1-077"]
def nzpInterferencePortsValid (l1Sinr : Bool) (ports : Nat) : Bool :=
  l1Sinr || decide (ports ≤ 18)

/-- The resources of `cjtc` measurements are configured with the same bandwidth. -/
@[req "REQ-38214-5.2.1.4.1-039"]
def sameBandwidth (bandwidths : List Nat) : Bool :=
  bandwidths.all fun a => bandwidths.all (a == ·)

/-- The prediction setting has at most 64 resources. -/
@[req "REQ-38214-5.2.1.4.1-047"]
def predictionCountValid (k : Nat) : Bool := decide (k ≤ 64)

/-- With CSI-IM interference measurement, each channel resource has its CSI-IM resource, by
order. -/
@[req "REQ-38214-5.2.1.4.1-044" "REQ-38214-5.2.1.4.1-045"]
def csiImAssociation (channel csiIm : List Nat) : Option (List (Nat × Nat)) :=
  if channel.length = csiIm.length then some (channel.zip csiIm) else none

/-- For Type II CJT, predicted PMI and aggregated codebooks a single interference resource
serves all channel resources. -/
@[req "REQ-38214-5.2.1.4.1-050" "REQ-38214-5.2.1.4.1-051" "REQ-38214-5.2.1.4.1-056"
  "REQ-38214-5.2.1.4.1-057"]
def singleInterferenceResource (resources : List Nat) : Bool := resources.length == 1

/-- With NZP CSI-RS interference measurement for aggregated codebooks, one resource is
configured in the interference set. -/
@[req "REQ-38214-5.2.1.4.1-067" "REQ-38214-5.2.1.4.1-074"]
def aggregatedNzpInterferenceValid (resources : List Nat) : Bool :=
  singleInterferenceResource resources

theorem singleInterference_length (l : List Nat) (h : singleInterferenceResource l = true) :
    l.length = 1 := beq_iff_eq.mp h

/-- The spacing in slots of the aperiodic Doppler resources, or of the resource groups. -/
def dopplerSpacingValid (m : Nat) : Bool := m == 1 || m == 2

/-- Aperiodic resources of predicted PMI: one triggering instance for all of them, and first
resources of consecutive resources (or resource groups) `m ∈ {1, 2}` slots apart. -/
@[req "REQ-38214-5.2.1.4.1-053" "REQ-38214-5.2.1.4.1-070"]
def dopplerTimingValid (m : Nat) (triggerInstances firstSlots : List Nat) : Bool :=
  dopplerSpacingValid m && (triggerInstances.all fun a => triggerInstances.all (a == ·)) &&
    (firstSlots.zip firstSlots.tail).all fun p => p.2 == p.1 + m

/-- The aperiodic resources (or resource groups) are transmitted in their configured order:
`slotsInOrder` lists their slots by resource ID (or configured group order). -/
@[req "REQ-38214-5.2.1.4.1-054" "REQ-38214-5.2.1.4.1-071"]
def transmittedInOrder (slotsInOrder : List Nat) : Bool :=
  (slotsInOrder.zip slotsInOrder.tail).all fun p => decide (p.1 < p.2)

/-- Resource `sortedIndex`, in ascending order of resource ID, belongs to group
`sortedIndex / k` of `k` resources. -/
@[req "REQ-38214-5.2.1.4.1-072"]
def dopplerGroup (k sortedIndex : Nat) : Nat × Nat := (sortedIndex / k, sortedIndex % k)

theorem dopplerGroup_range (k g i : Nat) (hi : i < k) : dopplerGroup k (g * k + i) = (g, i) := by
  unfold dopplerGroup
  have h1 : (g * k + i) / k = g := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hi, Nat.add_zero]
  have h2 : (g * k + i) % k = i := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
  rw [h1, h2]

/-- Two resource groups of `K1` and `K2` resources with `N ∈ {1, 2}` pairs; a resource can be in
two pairs only in FR1. -/
@[req "REQ-38214-5.2.1.4.1-058" "REQ-38214-5.2.1.4.1-059" "REQ-38214-5.2.1.4.1-060"]
def resourcePairsValid (k1 k2 : Nat) (fr1 : Bool) (pairs : List (Nat × Nat)) : Bool :=
  decide (1 ≤ k1 ∧ 1 ≤ k2 ∧ k1 + k2 ≤ 8) && decide (pairs.length = 1 ∨ pairs.length = 2) &&
    pairs.all (fun p => decide (p.1 < k1 ∧ p.2 < k2)) &&
    (fr1 || (decide (pairs.map Prod.fst).Nodup && decide (pairs.map Prod.snd).Nodup))

/-- The aggregated ports of the Release 19 codebooks. -/
inductive Aggregated where
  | typeIOrEType2
  | valueOfN
  | dopplerR19
  deriving DecidableEq, Repr

/-- `K` resources of equal port number giving 48, 64 or 128 ports. -/
@[req "REQ-38214-5.2.1.4.1-061" "REQ-38214-5.2.1.4.1-062" "REQ-38214-5.2.1.4.1-068"]
def aggregationValid (c : Aggregated) (k portsEach : Nat) : Bool :=
  let p := k * portsEach
  decide (2 ≤ k ∧ k ≤ 4) &&
    match c with
    | .valueOfN => p == 48 || p == 64
    | _ => p == 48 || p == 64 || p == 128

/-- Ports of each resource: 24 or 32 for two resources, 16 for three, 16 or 32 for four.
(`valueOfN-r19` is further limited to 48 or 64 ports in total.) -/
@[req "REQ-38214-5.2.1.4.1-063" "REQ-38214-5.2.1.4.1-064" "REQ-38214-5.2.1.4.1-065"]
def portsPerResource : Nat → List Nat
  | 2 => [24, 32]
  | 3 => [16]
  | 4 => [16, 32]
  | _ => []

/-- These port numbers give 48, 64 or 128 ports. -/
theorem portsPerResource_valid : ∀ k ∈ [2, 3, 4], ∀ p ∈ portsPerResource k,
    aggregationValid .typeIOrEType2 k p = true := by decide

/-- TDCP uses one resource setting with `K_TRS ∈ {1, 2, 3}` TRS resource sets; 2 and 3 need a
capability. -/
@[req "REQ-38214-5.2.1.4.1-031" "REQ-38214-5.2.1.4.1-034"]
def tdcpValid (kTrs : Nat) (capability interference : Bool) : Bool :=
  !interference && (kTrs == 1 || (capability && (kTrs == 2 || kTrs == 3)))

/-- CJT calibration uses `N_TRP ∈ {2, 3, 4}` TRS resource sets, or single port resources for
`cjtc-P`, all with the same bandwidth and no interference measurement. -/
@[req "REQ-38214-5.2.1.4.1-037" "REQ-38214-5.2.1.4.1-040"]
def cjtcValid (nTrp : Nat) (phase singlePort interference : Bool) : Bool :=
  decide (2 ≤ nTrp ∧ nTrp ≤ 4) && !interference && (!phase || singlePort)

/-- All resources of the sets have the same bandwidth and subcarrier locations. -/
@[req "REQ-38214-5.2.1.4.1-033"]
def sameAllocation (allocations : List (Nat × Nat)) : Bool :=
  match allocations with
  | [] => true
  | a :: rest => rest.all (· == a)

/-- Interference from NZP CSI-RS: at most 18 ports, each port one interference layer (except
for L1-SINR). -/
@[req "REQ-38214-5.2.1.4.1-079"]
def interferenceLayers (ports : Nat) : Option Nat := if ports ≤ 18 then some ports else none

/-! ### SBFD symbols -/

/-- An occasion and whether it lies in SBFD symbols (`none` when mapped to both kinds). -/
structure Occasion where
  symbol : Nat
  sbfd : Option Bool
  deriving DecidableEq, Repr

/-- With SBFD symbols and `symbolType`, only occasions of the indicated kind are considered; an
occasion on both kinds is not received. Without SBFD symbols `symbolType` does not apply. -/
@[req "REQ-38214-5.2.1.4.1-018" "REQ-38214-5.2.1.4.1-020" "REQ-38214-5.2.1.4.1-021"
  "REQ-38214-5.2.1.4.1-022"]
def consideredOccasions (configuredSbfd : Bool) (symbolType : Option Bool) (os : List Occasion) :
    List Occasion :=
  if !configuredSbfd then os
  else os.filter fun o =>
    match o.sbfd, symbolType with
    | some k, some t => k == t
    | some _, none => true
    | none, _ => false

theorem consideredOccasions_kind (t : Bool) (os : List Occasion) (o : Occasion)
    (h : o ∈ consideredOccasions true (some t) os) : o.sbfd = some t := by
  unfold consideredOccasions at h
  simp only [Bool.not_true, Bool.false_eq_true, ite_false] at h
  obtain ⟨_, hp⟩ := List.mem_filter.mp h
  cases hs : o.sbfd with
  | none => simp [hs] at hp
  | some k =>
    simp only [hs, beq_iff_eq] at hp
    rw [hp]

/-- With `symbolType = 'sbfd'` a CSI sub-band holds only the PRBs that are in the DL BWP and in a
DL sub-band. -/
@[req "REQ-38214-5.2.1.4-047"]
def sbfdSubband (prbs : List Nat) (inBwp inDlSubband : Nat → Bool) : List Nat :=
  prbs.filter fun p => inBwp p && inDlSubband p

/-- With `symbolType = 'sbfd'` a UE can be configured with a CSI sub-band if at least one of its
PRBs is in the active DL BWP and in a DL sub-band. -/
@[req "REQ-38214-5.2.1.4-046"]
def sbfdSubbandConfigurable (prbs : List Nat) (inBwp inDlSubband : Nat → Bool) : Bool :=
  !(sbfdSubband prbs inBwp inDlSubband).isEmpty

/-- The RBs of a CSI-RS resource that carry CSI-RS in SBFD symbols: those in the active DL BWP
and in a DL sub-band. -/
@[req "REQ-38214-5.2.1.2-016"]
def sbfdCsiRsRbs (resourceRbs : List Nat) (inBwp inDlSubband : Nat → Bool) : List Nat :=
  resourceRbs.filter fun rb => inBwp rb && inDlSubband rb

theorem sbfdSubband_subset (l : List Nat) (a b : Nat → Bool) :
    (sbfdSubband l a b).Sublist l := by
  unfold sbfdSubband
  exact List.filter_sublist

/-! ### Frequency contents of a report -/

/-- Number of CQIs per codeword and of PMI indications in a report over `n` sub-bands. A
wideband report has one; sub-band CQI one per sub-band; sub-band PMI a wideband `i1` and an `i2`
per sub-band, but with two ports one PMI per sub-band. -/
@[req "REQ-38214-5.2.1.4-049" "REQ-38214-5.2.1.4-050" "REQ-38214-5.2.1.4-052"
  "REQ-38214-5.2.1.4-053"]
def cqiPmiCount (widebandCqi widebandPmi twoPorts : Bool) (n : Nat) : Nat × Nat :=
  (if widebandCqi then 1 else n,
   if widebandPmi then 1 else if twoPorts then n else n + 1)

@[req "REQ-38214-5.2.1.4-054"]
theorem cqiPmiCount_twoPorts (n : Nat) : (cqiPmiCount false false true n).2 = n := rfl

/-- The SSBRI `k` names the configured `(k+1)`-th entry of the CSI-SSB resource list. -/
@[req "REQ-38214-5.2.1.4-076"]
def ssbriResource (csiSsbResourceList : List Nat) (k : Nat) : Option Nat := csiSsbResourceList[k]?

/-- The SS/PBCH blocks a UE with `OD-SSB-Config` refers to: the configured ones of the serving
cell together with each on demand combination. -/
@[req "REQ-38214-5.2.1.4-078" "REQ-38214-5.2.1.4-079" "REQ-38214-5.2.1.4-080"]
def referredSsbs (common : Option (List Nat)) (onDemand : List (List Nat)) : List Nat :=
  common.getD [] ++ onDemand.flatten

/-- A CSI report ID may not be triggered twice by one DCI. -/
@[req "REQ-38214-5.2.1.4-072"]
def distinctReportIds (ids : List Nat) : Bool := decide ids.Nodup

/-! ### Tests -/

example : settingRoles false 2 = some [.channelMeasurement, .interference] := by decide
example : resourcePairsValid 2 2 false [(0, 0), (0, 1)] = false := by decide
example : resourcePairsValid 2 2 true [(0, 0), (0, 1)] = true := by decide
example : aggregationValid .typeIOrEType2 4 32 = true := by decide
example : dopplerGroup 4 9 = (2, 1) := by decide
example : cqiPmiCount false false false 7 = (7, 8) := by decide

/-! ### Resource settings (clause 5.2.1.2) -/

/-- What the list of CSI resource sets of one resource setting may refer to. -/
inductive SetKind where
  | nzpCsiRs | ssb | csiIm | srsRsrp | cliRssi
  deriving DecidableEq, Repr

/-- A setting has `S ≥ 1` sets: NZP CSI-RS and SS/PBCH block sets may be mixed, any other kind
stays alone. -/
@[req "REQ-38214-5.2.1.2-001"]
def setKindsValid (kinds : List SetKind) : Bool :=
  !kinds.isEmpty && (kinds.all (fun k => k == .nzpCsiRs || k == .ssb) ||
    kinds.all (· == .csiIm) || kinds.all (· == .srsRsrp) || kinds.all (· == .cliRssi))

/-- What a periodic or semi-persistent resource setting is used for. -/
inductive Usage where
  | plain
  | groupBased
  | tdcp
  | cjtc
  deriving DecidableEq, Repr

/-- The number `S` of resource sets of a periodic or semi-persistent setting: 2 with group based
reporting; for periodic settings, `K_TRS ∈ {1,2,3}` with TDCP and `N_TRP ∈ {2,3,4}` with
calibration reports (all sets with `trs-Info`); otherwise 1. Aperiodic settings are not limited
by this rule. -/
@[req "REQ-38214-5.2.1.2-004" "REQ-38214-5.2.1.4.1-009" "REQ-38214-5.2.1.4.1-030"]
def setCountValid (r : CsiRsResType) (u : Usage) (trsInfo : Bool) (s : Nat) : Bool :=
  match r, u with
  | .aperiodic, _ => true
  | _, .groupBased => s == 2
  | .periodic, .tdcp => decide (1 ≤ s ∧ s ≤ 3) && trsInfo
  | .periodic, .cjtc => decide (2 ≤ s ∧ s ≤ 4) && trsInfo
  | _, _ => s == 1

/-- With `cjtc-Dd`, `cjtc-F` or `cjtc-Dd-F` the CSI Resource Setting is periodic, with
`N_TRP ∈ {2,3,4}` resource sets, all with `trs-Info`. -/
@[req "REQ-38214-5.2.1.4.1-036"]
def cjtcTrsSettingValid (r : CsiRsResType) (trsInfo : Bool) (sets : Nat) : Bool :=
  r == .periodic && decide (2 ≤ sets ∧ sets ≤ 4) && trsInfo

/-- One resource identity has one time domain behaviour in all settings that contain it. Entries
are (resource identity, time domain behaviour), for one kind of resource. -/
@[req "REQ-38214-5.2.1.2-006" "REQ-38214-5.2.1.2-007"]
def behaviourConsistent (entries : List (Nat × Nat)) : Bool :=
  entries.all fun a => entries.all fun b => a.1 != b.1 || a.2 == b.2

/-- All resource settings linked to one report setting have the same time domain behaviour. -/
@[req "REQ-38214-5.2.1.2-008"]
def linkedBehaviourSame (settings : List CsiRsResType) : Bool :=
  settings.all fun a => settings.all (a == ·)

theorem behaviourConsistent_eq (l : List (Nat × Nat)) (h : behaviourConsistent l = true)
    (id t u : Nat) (h1 : (id, t) ∈ l) (h2 : (id, u) ∈ l) : t = u := by
  have := List.all_eq_true.mp (List.all_eq_true.mp h (id, t) h1) (id, u) h2
  simpa using this

/-- All resource settings of a report setting are in the same DL BWP. -/
@[req "REQ-38214-5.2.1.2-002"]
def sameBwp (bwps : List Nat) : Bool := bwps.all fun a => bwps.all (a == ·)

/-- In an SBFD DL sub-band a CSI-RS resource has at least `min(24, N_DL-SB)` PRBs, and at most
the `N_DL-SB` RBs that are both in the active DL BWP and in the sub-band. -/
@[req "REQ-38214-5.2.1.2-015"]
def sbfdResourceValid (common : Nat) (prbs : Nat) : Bool :=
  decide (min 24 common ≤ prbs ∧ prbs ≤ common)

/-- The interference measurement resources of the second setting for L1-SINR: CSI-IM, or NZP
CSI-RS with a number of ports and a density in REs per RB. -/
inductive SinrImr where
  | csiIm
  | nzpCsiRs (ports densityRe : Nat)
  deriving DecidableEq, Repr

/-- NZP CSI-RS for interference measurement has 1 port and density 3 REs per RB. -/
def SinrImr.valid : SinrImr → Bool
  | .csiIm => true
  | .nzpCsiRs ports densityRe => ports == 1 && densityRe == 3

/-- With separate resource settings for L1-SINR, each channel measurement resource (SS/PBCH
block or NZP CSI-RS) is associated with the CSI-IM or NZP CSI-RS interference resource at the
same position of its set; the two sets have as many resources. -/
@[req "REQ-38214-5.2.1.2-024" "REQ-38214-5.2.1.2-025"]
def sinrAssociation (kind : SinrImr) (channel interference : List Nat) :
    Option (List (Nat × Nat)) :=
  if channel.length = interference.length ∧ kind.valid = true then
    some (channel.zip interference)
  else none

theorem sinrAssociation_fst (k : SinrImr) (c i : List Nat) (l : List (Nat × Nat))
    (h : sinrAssociation k c i = some l) : l.map Prod.fst = c := by
  unfold sinrAssociation at h
  split at h
  · rename_i e
    cases h
    exact List.map_fst_zip (by omega)
  · cases h

/-- With one resource setting, L1-SINR measures channel and interference on the same 1-port
resources of density 3 REs per RB. -/
@[req "REQ-38214-5.2.1.2-023"]
def singleSettingSinrValid (ports densityRe : Nat) : Bool := ports == 1 && densityRe == 3

/-- With one resource setting for L1-SINR, each of its NZP CSI-RS resources is both the channel
and the interference measurement resource: the result pairs (channel, interference). -/
@[req "REQ-38214-5.2.1.2-022"]
def singleSettingSinrPairs (resourcesForChannelMeasurement : List Nat) : List (Nat × Nat) :=
  resourcesForChannelMeasurement.map fun r => (r, r)

/-- What an `LTM-CSI-ResourceConfig` contains: an `ltm-SSB-ResourceSet` or an
`LTM-NZP-CSI-RS-ResourceSet`. -/
@[req "REQ-38214-5.2.1.2-028"]
inductive LtmResourceSet where
  | ssb
  | nzpCsiRs
  deriving DecidableEq, Repr

/-- An LTM resource set lists as many candidate identities as SS/PBCH block or CSI-RS
indices. -/
@[req "REQ-38214-5.2.1.2-029" "REQ-38214-5.2.1.2-031"]
def ltmSetValid (indices candidateIds : List Nat) : Bool :=
  !indices.isEmpty && indices.length == candidateIds.length

/-- LTM NZP CSI-RS sets have `repetition` off when the report is `cri-RSRP`. -/
@[req "REQ-38214-5.2.1.2-032"]
def ltmRepetitionValid (criRsrp repetitionOn : Bool) : Bool := !criRsrp || !repetitionOn

/-- L1-SRS-RSRP and L1-CLI-RSSI reports use one resource setting, with the matching
measurement resources. -/
@[req "REQ-38214-5.2.1.2-013" "REQ-38214-5.2.1.2-014" "REQ-38214-5.2.1.2-034"
  "REQ-38214-5.2.1.2-035"]
def cliSettingsValid (srsRsrp : Bool) (settings : List SetKind) : Bool :=
  settings == [if srsRsrp then .srsRsrp else .cliRssi]

end FiveGLean.TS38214.CsiResources
