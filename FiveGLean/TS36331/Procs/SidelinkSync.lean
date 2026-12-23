/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clauses 5.10.7 and 5.10.9: sidelink synchronisation information

When the UE sends SLSS and `MasterInformationBlock-SL`, with which SLSSID, in
which subframes and with which contents, and how a receiver applies them.

SLSSIDs from 0 to 167 form the in coverage set, those from 168 to 335 the out of
coverage set (TS 36.211).
-/

namespace FiveGLean.TS36331.Procs.SidelinkSync

/-! ## When to transmit (clause 5.10.7.2) -/

/-- What is transmitted: SLSS, with or without the master information block. -/
structure Tx where
  slss : Bool
  mib : Bool
  deriving Repr, DecidableEq

def silent : Tx := ⟨false, false⟩

def below (threshold : Option Int) (measured : Int) : Bool :=
  match threshold with
  | some t => decide (measured < t)
  | none => false

/-- Network based (`networkControlledSyncTx` on) or, when it is not configured,
UE based below `syncTxThreshIC`. -/
def inCoverageTrigger (connected : Bool) (networkControlled : Option Bool)
    (threshold : Option Int) (rsrp : Int) : Bool :=
  match networkControlled with
  | some on => connected && on
  | none => below threshold rsrp

/-- Out of coverage: below `syncTxThreshOoC` of the SyncRef UE, or with none. -/
def outOfCoverageTrigger (threshold : Option Int) (syncRefRsrp : Option Int) : Bool :=
  match threshold, syncRefRsrp with
  | some _, none => true
  | some t, some r => decide (r < t)
  | none, _ => false

/-- Discovery in coverage: the MIB goes along only for PS announcements with
`syncTxPeriodic`. -/
@[req "REQ-36331-5.10.7.2-001" "REQ-36331-5.10.7.2-002" "REQ-36331-5.10.7.2-003"
  "REQ-36331-5.10.7.2-004"]
def discoveryInCoverage (connected : Bool) (networkControlled : Option Bool)
    (threshold : Option Int) (rsrp : Int) (ps periodic : Bool) : Tx :=
  if inCoverageTrigger connected networkControlled threshold rsrp then ⟨true, ps && periodic⟩
  else silent

@[req "REQ-36331-5.10.7.2-005" "REQ-36331-5.10.7.2-006"]
def discoveryOutOfCoverage (threshold syncRefRsrp : Option Int) : Tx :=
  if outOfCoverageTrigger threshold syncRefRsrp then ⟨true, true⟩ else silent

/-- A communication UE under network control transmits whether or not it has
data. -/
@[req "REQ-36331-5.10.7.2-007" "REQ-36331-5.10.7.2-008" "REQ-36331-5.10.7.2-009"]
def networkSync (allowed connected : Bool) (networkControlled : Option Bool) : Tx :=
  if allowed && connected && networkControlled == some true then ⟨true, true⟩ else silent

/-- While transmitting communication, in coverage. -/
@[req "REQ-36331-5.10.7.2-010" "REQ-36331-5.10.7.2-011" "REQ-36331-5.10.7.2-012"]
def commInCoverage (connected : Bool) (networkControlled : Option Bool)
    (threshold : Option Int) (rsrp : Int) : Tx :=
  if (!connected || networkControlled == none) && below threshold rsrp then ⟨true, true⟩
  else silent

@[req "REQ-36331-5.10.7.2-013" "REQ-36331-5.10.7.2-014"]
def commOutOfCoverage (threshold syncRefRsrp : Option Int) : Tx :=
  if outOfCoverageTrigger threshold syncRefRsrp then ⟨true, true⟩ else silent

/-- The restrictions of the synchronisation frequency list on a V2X frequency. -/
structure CarrierRule where
  syncFreqList : Option (List Nat)
  /-- Frequencies selected for transmission (TS 36.321). -/
  selected : List Nat
  syncCarrier : Option Nat
  txMultiFreq : Bool
  txDisabled : List Nat
  capable : Bool

def CarrierRule.allows (r : CarrierRule) (f : Nat) : Bool :=
  match r.syncFreqList with
  | none => true
  | some l =>
    r.selected.all (fun g => !l.contains g) || r.syncCarrier == some f ||
      (r.txMultiFreq && r.syncCarrier.isSome && r.syncCarrier != some f &&
        !r.txDisabled.contains f && r.selected.contains f && l.contains f && r.capable)

@[req "REQ-36331-5.10.7.2-015" "REQ-36331-5.10.7.2-016" "REQ-36331-5.10.7.2-017"]
def v2xInCoverage (allowed gnssOrCellReference : Bool) (rule : CarrierRule) (f : Nat)
    (connected : Bool) (networkControlled : Option Bool) (threshold : Option Int)
    (rsrp : Int) : Tx :=
  if allowed && gnssOrCellReference && rule.allows f &&
      inCoverageTrigger connected networkControlled threshold rsrp then ⟨true, true⟩
  else silent

@[req "REQ-36331-5.10.7.2-018" "REQ-36331-5.10.7.2-019"]
def v2xOutOfCoverage (offsetsConfigured : Bool) (rule : CarrierRule) (f : Nat)
    (directGnss selectsGnss : Bool) (threshold syncRefRsrp : Option Int) : Tx :=
  if offsetsConfigured && rule.allows f &&
      ((outOfCoverageTrigger threshold syncRefRsrp && !directGnss) || selectsGnss) then
    ⟨true, true⟩
  else silent

/-- Switching network control off silences a connected UE in coverage, whatever
it measures. -/
theorem network_off (threshold : Option Int) (rsrp : Int) :
    inCoverageTrigger true (some false) threshold rsrp = false := rfl

theorem unlisted_rule_allows (r : CarrierRule) (f : Nat) (h : r.syncFreqList = none) :
    r.allows f = true := by
  simp [CarrierRule.allows, h]

/-! ## SLSSID and subframes (clause 5.10.7.3) -/

/-- A synchronisation configuration entry. -/
structure SyncConfig where
  slssid : Nat
  offset : Nat
  gnssSync : Bool
  txParameters : Bool
  deriving Repr, DecidableEq

/-- Discovery takes the SLSSID and offset of the `discSyncConfig` entry that has
`txParameters`. -/
@[req "REQ-36331-5.10.7.3-001" "REQ-36331-5.10.7.3-002" "REQ-36331-5.10.7.3-003"]
def discoveryConfig (entries : List SyncConfig) : Option (Nat × Nat) :=
  (entries.find? (·.txParameters)).map fun e => (e.slssid, e.offset)

/-- The subframe for a discovery pool: the one indicated if it is the first of
the pool, else the nearest indicated one before it; only if it is free of regular
uplink transmission or inside a transmission gap. -/
@[req "REQ-36331-5.10.7.3-004" "REQ-36331-5.10.7.3-005"]
def discoverySubframe (indicated : List Nat) (poolFirst : Nat) (usable : Nat → Bool) :
    Option Nat :=
  let chosen :=
    if indicated.contains poolFirst then some poolFirst
    else (indicated.filter (· < poolFirst)).max?
  chosen.filter usable

theorem discovery_subframe_not_after (l : List Nat) (first s : Nat) (u : Nat → Bool)
    (h : discoverySubframe l first u = some s) : s ≤ first ∧ u s = true := by
  unfold discoverySubframe at h
  obtain ⟨hc, hu⟩ := Option.filter_eq_some_iff.mp h
  split at hc
  · cases hc; exact ⟨Nat.le_refl _, hu⟩
  · have := List.mem_filter.mp (List.max?_mem hc)
    have : s < first := by simpa using this.2
    exact ⟨Nat.le_of_lt this, hu⟩

/-- PS announcements with `syncTxPeriodic` add every fortieth subframe after. -/
@[req "REQ-36331-5.10.7.3-006"]
def periodicSubframes (ps periodic : Bool) (selected count : Nat) : List Nat :=
  if ps && periodic then (List.range count).map (selected + 40 * ·) else [selected]

/-- Communication takes the `commSyncConfig` entry with `txParameters`; without
network control only the subframes within the SC period in use. -/
@[req "REQ-36331-5.10.7.3-007" "REQ-36331-5.10.7.3-008" "REQ-36331-5.10.7.3-009"
  "REQ-36331-5.10.7.3-010"]
def commSync (entries : List SyncConfig) (networkControlled : Bool)
    (indicated : Nat → List Nat) (inUsedScPeriod : Nat → Bool) : Option (Nat × List Nat) :=
  (entries.find? (·.txParameters)).map fun e =>
    (e.slssid, if networkControlled then indicated e.offset
      else (indicated e.offset).filter inUsedScPeriod)

/-- V2X with GNSS selected in reach of configuration: SLSSID 0 and the offset of
the entry with `txParameters` and `gnss-Sync`. -/
@[req "REQ-36331-5.10.7.3-011" "REQ-36331-5.10.7.3-012" "REQ-36331-5.10.7.3-013"]
def v2xGnssConfigured (entries : List SyncConfig) : Option (Nat × Nat) :=
  (entries.find? fun e => e.txParameters && e.gnssSync).map fun e => (0, e.offset)

/-- V2X with a cell selected: the entry with `txParameters` and without
`gnss-Sync`. -/
@[req "REQ-36331-5.10.7.3-014" "REQ-36331-5.10.7.3-015" "REQ-36331-5.10.7.3-016"]
def v2xCellConfigured (entries : List SyncConfig) : Option (Nat × Nat) :=
  (entries.find? fun e => e.txParameters && !e.gnssSync).map fun e => (e.slssid, e.offset)

/-- The offsets of the preconfiguration. -/
structure Offsets where
  first : Nat
  second : Nat
  third : Option Nat

/-- V2X with GNSS and no configuration in reach. -/
@[req "REQ-36331-5.10.7.3-017" "REQ-36331-5.10.7.3-018" "REQ-36331-5.10.7.3-019"]
def v2xGnssPreconfigured (o : Offsets) : Nat × Nat := (0, o.third.getD o.first)

/-- What is known of the selected SyncRef UE. -/
structure SyncRefUe where
  slssid : Nat
  inCoverage : Bool
  offset : Nat
  deriving Repr, DecidableEq

/-- An offset, of the two preconfigured, other than the one the SyncRef UE
uses. -/
def otherOffset (o : Offsets) (used : Nat) : Nat :=
  if o.first = used then o.second else o.first

theorem otherOffset_differs (o : Offsets) (used : Nat) (h : o.first ≠ o.second) :
    otherOffset o used ≠ used := by
  unfold otherOffset
  split
  · next e => exact fun c => h (e.trans c.symm)
  · next e => exact e

/-- SLSSID and offset derived from a selected SyncRef UE. -/
@[req "REQ-36331-5.10.7.3-021" "REQ-36331-5.10.7.3-022"]
def fromSyncRef (v2x : Bool) (o : Offsets) (r : SyncRefUe) : Nat × Nat :=
  if r.inCoverage || decide (168 ≤ r.slssid) then (r.slssid, otherOffset o r.offset)
  else if v2x && o.third == some r.offset then (169, o.second)
  else (r.slssid + 168, otherOffset o r.offset)

@[req "REQ-36331-5.10.7.3-023" "REQ-36331-5.10.7.3-024"]
theorem from_offset3 (o : Offsets) (r : SyncRefUe) (hi : r.inCoverage = false)
    (hs : r.slssid < 168) (ho : o.third = some r.offset) :
    fromSyncRef true o r = (169, o.second) := by
  have : ¬ 168 ≤ r.slssid := by omega
  simp [fromSyncRef, hi, this, ho]

/-- A UE synchronised to an in coverage set SLSSID that is itself out of coverage
moves to the out of coverage set. -/
@[req "REQ-36331-5.10.7.3-025" "REQ-36331-5.10.7.3-026"]
theorem shifted_to_out_of_coverage_set (v2x : Bool) (o : Offsets) (r : SyncRefUe)
    (hi : r.inCoverage = false) (hs : r.slssid < 168)
    (ho : ¬(v2x = true ∧ o.third = some r.offset)) :
    fromSyncRef v2x o r = (r.slssid + 168, otherOffset o r.offset) ∧
      168 ≤ r.slssid + 168 ∧ r.slssid + 168 < 336 := by
  have : ¬ 168 ≤ r.slssid := by omega
  refine ⟨?_, by omega, by omega⟩
  cases v2x
  · simp [fromSyncRef, hi, this]
  · have h3 : o.third ≠ some r.offset := fun h => ho ⟨rfl, h⟩
    simp [fromSyncRef, hi, this, h3]

/-- With no SyncRef UE either preconfigured offset may be taken; `none` when a
SyncRef UE is selected. -/
@[req "REQ-36331-5.10.7.3-027"]
def freeOffset (o : Offsets) (syncRef : Option SyncRefUe) (pickSecond : Bool) : Option Nat :=
  if syncRef.isNone then some (if pickSecond then o.second else o.first) else none

/-! ## Master information block (clause 5.10.7.4) -/

/-- The fields of the sidelink master information block. -/
structure Mib where
  inCoverage : Bool
  bandwidth : Nat
  subframeAssignment : Option Nat
  reserved : Nat
  deriving Repr, DecidableEq

/-- The preconfigured general parameters. -/
structure General where
  bandwidth : Nat
  subframeAssignment : Option Nat
  reserved : Nat
  deriving Repr, DecidableEq

inductive Trigger
  | communication
  | discovery
  | v2x
  deriving Repr, DecidableEq

/-- The system information of the cell chosen for the operation. -/
structure Cell where
  ulBandwidth : Nat
  /-- `subframeAssignment` of `tdd-Config`. -/
  tdd : Option Nat
  sib18Reserved : Option Nat
  sib19Reserved : Option Nat
  sib21Reserved : Option Nat

/-- The situation the contents are taken from. -/
inductive Source
  | cell (c : Cell) (trigger : Trigger)
  /-- V2X out of coverage on a frequency of `v2x-InterFreqInfoList`. -/
  | interFreq (bandwidth : Nat) (general : General)
  /-- V2X out of coverage with GNSS timing and no `syncOffsetIndicator3`. -/
  | gnss (general : General)
  | syncRef (received : Mib)
  | preconfigured (general : General)

@[req "REQ-36331-5.10.7.4-001"]
def mib : Source → Mib
  | .cell c t =>
    let reserved := match t with
      | .communication => c.sib18Reserved
      | .discovery => c.sib19Reserved
      | .v2x => c.sib21Reserved
    ⟨true, c.ulBandwidth, c.tdd, reserved.getD 0⟩
  | .interFreq bw g => ⟨true, bw, g.subframeAssignment, g.reserved⟩
  | .gnss g => ⟨true, g.bandwidth, g.subframeAssignment, g.reserved⟩
  | .syncRef r => { r with inCoverage := false }
  | .preconfigured g => ⟨false, g.bandwidth, g.subframeAssignment, g.reserved⟩

@[req "REQ-36331-5.10.7.4-002" "REQ-36331-5.10.7.4-003" "REQ-36331-5.10.7.4-004"
  "REQ-36331-5.10.7.4-005"]
theorem in_coverage_contents (c : Cell) (t : Trigger) :
    (mib (.cell c t)).inCoverage = true ∧ (mib (.cell c t)).bandwidth = c.ulBandwidth ∧
      (mib (.cell c t)).subframeAssignment = c.tdd := ⟨rfl, rfl, rfl⟩

@[req "REQ-36331-5.10.7.4-006" "REQ-36331-5.10.7.4-007" "REQ-36331-5.10.7.4-008"
  "REQ-36331-5.10.7.4-009"]
theorem reserved_follows_trigger (c : Cell) :
    (mib (.cell c .communication)).reserved = c.sib18Reserved.getD 0 ∧
      (mib (.cell c .discovery)).reserved = c.sib19Reserved.getD 0 ∧
      (mib (.cell c .v2x)).reserved = c.sib21Reserved.getD 0 := ⟨rfl, rfl, rfl⟩

@[req "REQ-36331-5.10.7.4-010" "REQ-36331-5.10.7.4-011" "REQ-36331-5.10.7.4-012"]
theorem inter_frequency_contents (bw : Nat) (g : General) :
    mib (.interFreq bw g) = ⟨true, bw, g.subframeAssignment, g.reserved⟩ := rfl

@[req "REQ-36331-5.10.7.4-013" "REQ-36331-5.10.7.4-014"]
theorem gnss_contents (g : General) :
    mib (.gnss g) = ⟨true, g.bandwidth, g.subframeAssignment, g.reserved⟩ := rfl

@[req "REQ-36331-5.10.7.4-015" "REQ-36331-5.10.7.4-016"]
theorem sync_ref_contents (r : Mib) :
    (mib (.syncRef r)).inCoverage = false ∧ (mib (.syncRef r)).bandwidth = r.bandwidth ∧
      (mib (.syncRef r)).subframeAssignment = r.subframeAssignment ∧
      (mib (.syncRef r)).reserved = r.reserved := ⟨rfl, rfl, rfl, rfl⟩

@[req "REQ-36331-5.10.7.4-017" "REQ-36331-5.10.7.4-018"]
theorem preconfigured_contents (g : General) :
    mib (.preconfigured g) = ⟨false, g.bandwidth, g.subframeAssignment, g.reserved⟩ := rfl

/-- `directFrameNumber` and `directSubframeNumber` of the subframe that carries
the SLSS, counted from the start of the direct frame numbering. -/
@[req "REQ-36331-5.10.7.4-019"]
def frameNumbers (subframe : Nat) : Nat × Nat := (subframe / 10 % 1024, subframe % 10)

theorem frameNumbers_range (s : Nat) :
    (frameNumbers s).1 < 1024 ∧ (frameNumbers s).2 < 10 := by
  simp [frameNumbers]; omega

/-! ## Acquisition and reception (clause 5.10.9) -/

/-- The master information blocks of the SyncRef UE to keep valid. -/
@[req "REQ-36331-5.10.9.1-002" "REQ-36331-5.10.9.1-003" "REQ-36331-5.10.9.1-004"
  "REQ-36331-5.10.9.1-005"]
def requiredMibs (commOrPsDiscovery v2x hasSyncRef : Bool) : List Trigger :=
  if !hasSyncRef then []
  else (if commOrPsDiscovery then [.communication] else []) ++ (if v2x then [.v2x] else [])

/-- The receiver's sidelink timing and bandwidth. -/
structure Applied where
  bandwidth : Nat
  subframeAssignment : Option Nat
  directFrame : Nat
  directSubframe : Nat
  deriving Repr, DecidableEq

@[req "REQ-36331-5.10.9.2-001" "REQ-36331-5.10.9.2-002"]
def receiveMib (m : Mib) (frame subframe : Nat) : Applied :=
  ⟨m.bandwidth, m.subframeAssignment, frame, subframe⟩

/-- A UE that takes over its SyncRef UE's parameters repeats its bandwidth and
subframe assignment. -/
theorem relayed_bandwidth (r : Mib) (f s : Nat) :
    (receiveMib (mib (.syncRef r)) f s).bandwidth = r.bandwidth := rfl

end FiveGLean.TS36331.Procs.SidelinkSync
