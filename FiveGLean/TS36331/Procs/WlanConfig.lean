/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36331.WlanMobility

/-!
# TS 36.331 clauses 5.6.12 and 5.6.14 to 5.6.17: WLAN interworking

RAN assisted steering parameters and T350, LWA, RCLWI and LWIP configuration
and release, and the reports of WLAN status monitoring that
`FiveGLean/TS36331/WlanMobility.lean` leaves out.
-/

namespace FiveGLean.TS36331.Procs.WlanConfig

/-! ## The WLAN mobility set -/

/-- `VarWLAN-MobilityConfig`, `VarWLAN-Status`, T351 and the RCLWI, LWA, LWIP
and steering configurations. -/
structure State where
  mobilitySet : List Nat := []
  successReportRequested : Bool := false
  suspendConfig : Option (Bool × Bool) := none
  status : Option Nat := none
  t351 : Option Nat := none
  monitoring : Bool := false
  rclwi : Bool := false
  lwa : Bool := false
  lwip : Bool := false
  offloadDedicated : Option Nat := none
  offloadApplied : Option Nat := none
  t350 : Bool := false
  deriving Repr, DecidableEq

/-- Remove the identifiers listed in `wlan-ToReleaseList`, then add those of
`wlan-ToAddList`. -/
@[req "REQ-36331-5.6.14.2-005" "REQ-36331-5.6.14.2-006" "REQ-36331-5.6.17.2-003"
  "REQ-36331-5.6.17.2-004"]
def updateSet (set release add : List Nat) : List Nat :=
  let kept := set.filter fun w => !release.contains w
  kept ++ add.filter fun w => !kept.contains w

theorem added_are_in_set (set release add : List Nat) (w : Nat) (h : w ∈ add) :
    w ∈ updateSet set release add := by
  unfold updateSet
  simp only [List.mem_append, List.mem_filter, List.contains_eq_mem, Bool.not_eq_true',
    decide_eq_false_iff_not]
  by_cases hk : w ∈ set ∧ w ∉ release
  · exact .inl hk
  · exact .inr ⟨h, hk⟩

theorem released_are_gone (set release add : List Nat) (w : Nat) (h : w ∈ release)
    (ha : w ∉ add) : w ∉ updateSet set release add := by
  unfold updateSet
  simp [h, ha]

/-- The mobility configuration of `lwa-Configuration` or `lwip-Configuration`. -/
structure Mobility where
  release : List Nat := []
  add : List Nat := []
  associationTimer : Option Nat := none
  successReportRequested : Option Bool := none
  suspendConfig : Option (Bool × Bool) := none
  deriving Repr, DecidableEq

@[req "REQ-36331-5.6.14.2-007" "REQ-36331-5.6.14.2-008" "REQ-36331-5.6.14.2-009"]
def applyMobility (s : State) (m : Mobility) : State :=
  { s with
    mobilitySet := updateSet s.mobilitySet m.release m.add
    t351 := m.associationTimer <|> s.t351
    successReportRequested := m.successReportRequested.getD s.successReportRequested
    suspendConfig := m.suspendConfig <|> s.suspendConfig }

/-! ## Keys and tunnel -/

/-- What the UE passes to lower or upper layers. -/
inductive Output (K : Type) where
  | wlanKey (key : K)
  | lwipPsk (key : K)
  | configureTunnel (config : Nat)
  | releaseTunnel
  | stopDrbsUsingLwip
  | lwaReleased
  | disableDataHandling (drb : Nat)
  | pdcpDataRecovery (drb : Nat)
  deriving Repr, DecidableEq

/-- The S-K_WT key is derived from KeNB and the WT counter and given to the
upper layers for WLAN authentication. -/
@[req "REQ-36331-5.6.14.2-003" "REQ-36331-5.6.14.2-004"]
def lwaKey {K : Type} (derive : K → Nat → K) (kenb : K) (wtCounter : Option Nat) :
    List (Output K) :=
  (wtCounter.map fun c => [.wlanKey (derive kenb c)]).getD []

/-- The LWIP tunnel: configure it, then derive the PSK from KeNB and the LWIP
counter for its establishment. -/
@[req "REQ-36331-5.6.17.2-007" "REQ-36331-5.6.17.2-008" "REQ-36331-5.6.17.2-009"]
def lwipTunnel {K : Type} (derive : K → Nat → K) (kenb : K) (tunnel : Option Nat)
    (lwipCounter : Option Nat) : List (Output K) :=
  match tunnel with
  | none => []
  | some t =>
    .configureTunnel t ::
      (lwipCounter.map fun c => [.lwipPsk (derive kenb c)]).getD []

/-! ## Release -/

/-- Release of the LWA configuration: the data handling of each LWA DRB is
disabled with PDCP data recovery, the WLAN variables are deleted, T351 and the
monitoring stop and the upper layers are told. -/
@[req "REQ-36331-5.6.14.3-001" "REQ-36331-5.6.14.3-002" "REQ-36331-5.6.14.3-003"
  "REQ-36331-5.6.14.3-007"]
def releaseLwa {K : Type} (s : State) (lwaDrbs : List Nat) : State × List (Output K) :=
  ({ s with
      lwa := false, mobilitySet := [], successReportRequested := false,
      suspendConfig := none, status := none, t351 := none, monitoring := false },
    (lwaDrbs.flatMap fun d => [.disableDataHandling d, .pdcpDataRecovery d]) ++
      (if s.lwa then [.lwaReleased] else []))

@[req "REQ-36331-5.6.14.3-004" "REQ-36331-5.6.14.3-005" "REQ-36331-5.6.14.3-006"]
theorem releaseLwa_cleans {K : Type} (s : State) (d : List Nat) :
    let r := (releaseLwa (K := K) s d).1
    r.mobilitySet = [] ∧ r.status = none ∧ r.t351 = none ∧ r.monitoring = false := by
  simp [releaseLwa]

/-- Release of the LWIP configuration. -/
@[req "REQ-36331-5.6.17.3-001" "REQ-36331-5.6.17.3-004" "REQ-36331-5.6.17.3-005"
  "REQ-36331-5.6.17.3-006"]
def releaseLwip {K : Type} (s : State) : State × List (Output K) :=
  ({ s with
      lwip := false, mobilitySet := [], successReportRequested := false,
      suspendConfig := none, status := none, t351 := none, monitoring := false },
    [.stopDrbsUsingLwip, .releaseTunnel])

@[req "REQ-36331-5.6.17.3-002" "REQ-36331-5.6.17.3-003" "REQ-36331-5.6.17.3-007"]
theorem releaseLwip_cleans {K : Type} (s : State) :
    let r := (releaseLwip (K := K) s).1
    r.mobilitySet = [] ∧ r.status = none ∧ r.t351 = none ∧ r.monitoring = false := by
  simp [releaseLwip]

/-! ## Reception of the configurations -/

/-- `lwa-Configuration`: release, or setup which applies the mobility set and
starts the monitoring. -/
@[req "REQ-36331-5.6.14.2-001" "REQ-36331-5.6.14.2-002" "REQ-36331-5.6.14.2-010"]
def receiveLwa (s : State) (lwaDrbs : List Nat) (setup : Option (Option Mobility)) : State :=
  match setup with
  | none => (releaseLwa (K := Unit) s lwaDrbs).1
  | some m => { (m.map (applyMobility s)).getD s with lwa := true, monitoring := true }

/-- `lwip-Configuration`: the same for LWIP. -/
@[req "REQ-36331-5.6.17.1-001" "REQ-36331-5.6.17.2-001" "REQ-36331-5.6.17.2-002"
  "REQ-36331-5.6.17.2-010"]
def receiveLwip (s : State) (setup : Option (Option Mobility)) : State :=
  match setup with
  | none => if s.lwip then (releaseLwip (K := Unit) s).1 else s
  | some m => { (m.map (applyMobility s)).getD s with lwip := true, monitoring := true }

@[req "REQ-36331-5.6.17.2-005" "REQ-36331-5.6.17.2-006"]
theorem lwip_applies_timer_and_report (s : State) (m : Mobility) (t : Nat) (b : Bool)
    (ht : m.associationTimer = some t) (hb : m.successReportRequested = some b) :
    (receiveLwip s (some (some m))).t351 = some t ∧
      (receiveLwip s (some (some m))).successReportRequested = b := by
  simp [receiveLwip, applyMobility, ht, hb]

/-! ## RCLWI (5.6.16) -/

/-- What the upper layers are told. -/
inductive Indication where
  | moveToWlan (identifiers : List Nat)
  | moveFromWlan
  | rclwiReleased
  deriving Repr, DecidableEq

/-- The command of an `rclwi-Configuration` set up, or its release. -/
inductive Rclwi where
  | steerToWlan (identifiers : List Nat)
  | steerFromWlan
  | release
  deriving Repr, DecidableEq

/-- Steering to WLAN stores the identifiers and monitors them; steering from
WLAN and release clear the set, stop the monitoring and delete the status. -/
@[req "REQ-36331-5.6.16.2-001" "REQ-36331-5.6.16.2-002" "REQ-36331-5.6.16.2-003"
  "REQ-36331-5.6.16.2-004"]
def receiveRclwi (s : State) : Rclwi → State × Indication
  | .steerToWlan ids =>
    ({ s with rclwi := true, mobilitySet := ids, monitoring := true }, .moveToWlan ids)
  | .steerFromWlan =>
    ({ s with rclwi := true, mobilitySet := [], monitoring := false, status := none },
      .moveFromWlan)
  | .release =>
    ({ s with rclwi := false, mobilitySet := [], monitoring := false, status := none },
      .rclwiReleased)

@[req "REQ-36331-5.6.16.2-005" "REQ-36331-5.6.16.2-006" "REQ-36331-5.6.16.2-007"
  "REQ-36331-5.6.16.2-008"]
theorem steerFromWlan_clears (s : State) :
    let r := receiveRclwi s .steerFromWlan
    r.2 = .moveFromWlan ∧ r.1.mobilitySet = [] ∧ r.1.monitoring = false ∧ r.1.status = none := by
  simp [receiveRclwi]

@[req "REQ-36331-5.6.16.2-009" "REQ-36331-5.6.16.2-010" "REQ-36331-5.6.16.2-011"
  "REQ-36331-5.6.16.2-012"]
theorem release_clears (s : State) :
    let r := receiveRclwi s .release
    r.2 = .rclwiReleased ∧ r.1.mobilitySet = [] ∧ r.1.monitoring = false ∧
      r.1.status = none := by
  simp [receiveRclwi]

/-! ## Status reports (5.6.15) -/

/-- The connection status report carries the status of `VarWLAN-Status`. -/
@[req "REQ-36331-5.6.15.2.3-001" "REQ-36331-5.6.15.2.3-002" "REQ-36331-5.6.15.2.3-003"]
def statusReport (s : State) : Option Nat := s.status

/-- Initiating the reporting procedure sends the report. -/
@[req "REQ-36331-5.6.15.2.2-001" "REQ-36331-5.6.15.2.2-002"]
def initiateStatusReport (s : State) : List (Option Nat) := [statusReport s]

/-- At T351 expiry the status is `failureTimeout`, it is reported and the
monitoring stops. -/
@[req "REQ-36331-5.6.15.3-001" "REQ-36331-5.6.15.3-003"]
def onT351Expiry (timeout : Nat) (s : State) : State × List (Option Nat) :=
  let s' := { s with status := some timeout, t351 := none, monitoring := false }
  (s', initiateStatusReport s')

theorem expiry_reports_timeout (t : Nat) (s : State) : (onT351Expiry t s).2 = [some t] := rfl

/-- Status reports are sent after an association when requested, and when a
suspended connection is resumed. -/
@[req "REQ-36331-5.6.15.4-001" "REQ-36331-5.6.15.4-009" "REQ-36331-5.6.15.4-016"]
def reportsAfterAssociation (successReportRequested wasSuspended : Bool) : Bool :=
  successReportRequested || wasSuspended

/-- On failure of all WLANs the WLAN measurement reporting entries are removed. -/
@[req "REQ-36331-5.6.15.4-007"]
def removeWlanReportEntries (entries : List (Nat × Bool)) : List (Nat × Bool) :=
  entries.filter fun e => !e.2

theorem no_wlan_entries_left (l : List (Nat × Bool)) :
    ∀ e ∈ removeWlanReportEntries l, e.2 = false := by
  intro e he
  simp only [removeWlanReportEntries, List.mem_filter, Bool.not_eq_true'] at he
  exact he.2

/-- With RCLWI the failure releases it and tells the upper layers to move the
traffic away from WLAN. -/
@[req "REQ-36331-5.6.15.4-010"]
def onFailureWithRclwi (s : State) : State × Option Indication :=
  if s.rclwi then ({ s with rclwi := false }, some .moveFromWlan) else (s, none)

/-- A temporary unavailability triggers a PDCP status report when configured. -/
@[req "REQ-36331-5.6.15.4-013"]
def triggersPdcpStatusReport (suspendAllowed triggersStatusReport unavailable : Bool) : Bool :=
  suspendAllowed && triggersStatusReport && unavailable

/-! ## RAN assisted steering (5.6.12) -/

/-- The parameters given to upper layers: the dedicated ones, otherwise the
common ones of the RPLMN. -/
@[req "REQ-36331-5.6.12.1-001"]
def offloadParameters (dedicated common : Option Nat) : Option Nat := dedicated <|> common

/-- `wlan-OffloadInfo`: release restores the common configuration of the RPLMN
when broadcast; a setup applies the dedicated one. -/
@[req "REQ-36331-5.6.12.2-001" "REQ-36331-5.6.12.2-002" "REQ-36331-5.6.12.2-003"]
def receiveOffloadInfo (s : State) (setup : Option Nat) (commonOfRplmn : Option Nat) : State :=
  match setup with
  | none => { s with offloadDedicated := none, t350 := false, offloadApplied := commonOfRplmn }
  | some c => { s with offloadDedicated := some c, offloadApplied := some c }

/-- Whether the UE evaluates the steering rules and provides measurements. -/
@[req "REQ-36331-5.6.12.3-001" "REQ-36331-5.6.12.3-002" "REQ-36331-5.6.12.3-003"]
def evaluatesRules (configured idle rclwiLwaOrLwip : Bool) : Bool :=
  configured && (idle || !rclwiLwaOrLwip)

/-- T350 expiry or stop: the dedicated configuration and RCLWI are released and
the common one of the RPLMN applies. -/
@[req "REQ-36331-5.6.12.4-001" "REQ-36331-5.6.12.4-002" "REQ-36331-5.6.12.4-003"
  "REQ-36331-5.6.12.4-004"]
def onT350End (s : State) (commonOfRplmn : Option Nat) : State :=
  { s with offloadDedicated := none, t350 := false, rclwi := false,
           offloadApplied := commonOfRplmn }

/-- Selecting another cell than the PCell of the dedicated configuration stops
T350 and performs the same actions. -/
@[req "REQ-36331-5.6.12.5-001" "REQ-36331-5.6.12.5-002" "REQ-36331-5.6.12.5-003"]
def onCellSelection (s : State) (selectsOtherCell : Bool) (commonOfRplmn : Option Nat) : State :=
  if s.t350 && selectsOtherCell then onT350End s commonOfRplmn else s

theorem other_cell_drops_dedicated (s : State) (c : Option Nat) (h : s.t350 = true) :
    (onCellSelection s true c).offloadDedicated = none := by
  simp [onCellSelection, onT350End, h]

end FiveGLean.TS36331.Procs.WlanConfig
