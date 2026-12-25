/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38331.SystemInfo

/-!
# TS 38.331 clause 5.2.2.4.2: using SIB1

What the UE does with SIB1. A connected UE outside re-establishment only
forwards the identities, applies the common configuration and gets the SIBs it
needs. A camping UE first checks that it can use the bands and bandwidths of the
cell, then whether the cell is barred for its role, selects the band, forwards,
acquires the other system information and applies the uplink emission and power.
The barring fields of SIB1 are in `SibReception.lean`.

The per-direction inputs (band lists, carrier, initial bandwidth part) are the
ones the text names: downlink for TDD, uplink for FDD, and the RedCap-specific
initial bandwidth part when configured.
-/

namespace FiveGLean.TS38331.Sib1Use

open FiveGLean.Spec
open FiveGLean.TS38331.Si (Mode NsPmax UlPower selectEmission uplinkPower)

/-! ## What the UE and SIB1 say -/

/-- A band of `frequencyBandList` or `frequencyBandListAerial` and its
`nr-NS-PmaxList` or `nr-NS-PmaxListAerial`, `none` when not included. -/
structure Band where
  band : Nat
  emissions : Option (List NsPmax) := none
  deriving Repr, DecidableEq

/-- `carrierBandwidth` and the bandwidth of the initial BWP of one direction. -/
structure Carrier where
  carrier : Nat := 0
  bwp : Nat := 0
  deriving Repr, DecidableEq

structure Sul where
  bands : List Band
  uplink : Carrier
  pMax : Option Int := none
  deriving Repr, DecidableEq

structure Ue where
  bands : List Nat := []
  /-- The `additionalSpectrumEmission` values supported on a band. -/
  emissions : Nat → List Nat := fun _ => []
  ulBandwidths : List Nat := []
  dlBandwidths : List Nat := []
  sulBandwidths : List Nat := []
  shift7p5 : Bool := false
  aerial : Bool := false
  redcap : Bool := false
  /-- The bands on which a (e)RedCap UE supports full-duplex FDD. -/
  fullDuplexBands : List Nat := []
  iabMt : Bool := false
  mobileIab : Bool := false
  ncrMt : Bool := false
  wideAreaNcr : Bool := false
  /-- The selected, registered and equivalent PLMNs, or SNPNs. -/
  networks : List Nat := []
  snpnMode : Bool := false

structure Sib1 where
  cellIdentity : Nat := 0
  trackingAreaCode : Option Nat := none
  trackingAreaList : Option (List Nat) := none
  posSibMapping : Bool := false
  identity : Nat := 0
  tdd : Bool := true
  downlinkOnly : List Nat := []
  bands : List Band := []
  aerialBands : List Band := []
  ul : Carrier := {}
  dl : Carrier := {}
  pMax : Option Int := none
  shift7p5 : Bool := false
  halfDuplexRedcapAllowed : Bool := false
  /-- The networks for which a tracking area code or list is provided. -/
  trackingAreaFor : List Nat := []
  iabSupportFor : List Nat := []
  mobileIabSupportFor : List Nat := []
  ncrSupport : Bool := false
  emergencySupport : Bool := false
  eCallSupport : Bool := false
  /-- `UAC-AccessCategory1-SelectionAssistanceInfo` of the selected network,
  `a` being 0. -/
  uacSelection : Option Nat := none
  snpnAccess : List (Nat × Nat) := []
  sul : Option Sul := none

/-- A required SIB or posSIB, with what is stored and what `si-BroadcastStatus`
says for the SI message that carries it. -/
structure Needed where
  sib : Nat
  stored : Bool
  broadcasting : Bool
  deriving Repr, DecidableEq

/-- What matters when camping in `RRC_INACTIVE`. -/
structure Inactive where
  triggersUpperLayers : Bool := false
  inNotificationArea : Bool := true
  multicast : Bool := false
  /-- SIB24 is not scheduled in the new cell. -/
  sib24Missing : Bool := false
  /-- The multicast MCCH of the new cell lacks a joined session whose G-RNTI
  monitoring was stopped. -/
  ptmMissing : Bool := false
  deriving Repr, DecidableEq

/-! ## Outcome -/

inductive Reselection where
  /-- As the cell says for barred cells. -/
  | asBroadcast
  /-- As if `intraFreqReselection` were `notAllowed`. -/
  | asNotAllowed
  deriving Repr, DecidableEq

inductive Act where
  | forwardCellIdentity (id : Nat)
  | forwardTrackingAreaCode (tac : Option Nat)
  | forwardTrackingAreaList (tal : List Nat)
  | forwardPosSibMapping
  | forwardIdentity (network : Nat)
  | forwardEmergencySupport
  | forwardECallSupport
  | forwardAccessSelection (category : Nat)
  | forwardSnpnAccess (snpn indicators : Nat)
  | selectBand (uplinkSul : Bool) (band : Nat)
  | applyBandwidth (uplink sul : Bool) (resourceBlocks : Nat)
  | applyUplinkPower (sul : Bool) (power : UlPower)
  | applyServingCellConfigCommon
  | applyPcchConfig
  | rnaUpdate
  | resumeForMulticast
  | useStored (sib : Nat) (positioning : Bool)
  | acquireSiMessage (sib : Nat) (positioning : Bool)
  | requestSi (sib : Nat)
  | requestPosSi (sib : Nat)
  | acquireRequiredSib (sib : Nat) (positioning : Bool)
  | considerSulConfigured
  deriving Repr, DecidableEq

inductive Outcome where
  | barred (reselection : Reselection)
  | used (acts : List Act)
  deriving Repr, DecidableEq

/-! ## Connected mode -/

/-- The identities forwarded by a connected UE. -/
def forwardedConnected (s : Sib1) : List Act :=
  .forwardCellIdentity s.cellIdentity
    :: ((s.trackingAreaCode.map fun t => Act.forwardTrackingAreaCode (some t)).toList
      ++ (s.trackingAreaList.map Act.forwardTrackingAreaList).toList
      ++ if s.posSibMapping then [.forwardPosSibMapping] else [])

@[req "REQ-38331-5.2.2.4.2-029" "REQ-38331-5.2.2.4.2-030" "REQ-38331-5.2.2.4.2-031"]
def connected (s : Sib1) (needed neededPos : List Needed) : List Act :=
  forwardedConnected s ++ [.applyServingCellConfigCommon]
    ++ needed.map (fun n =>
      if n.stored then .useStored n.sib false else .acquireRequiredSib n.sib false)
    ++ neededPos.map fun n =>
      if n.stored then .useStored n.sib true else .acquireRequiredSib n.sib true

/-! ## Can the UE use the cell -/

/-- A supported channel bandwidth contained in the carrier and covering the
initial bandwidth part; the widest is taken. -/
def usableBandwidth (supported : List Nat) (c : Carrier) : Option Nat :=
  (supported.filter fun b => b ≤ c.carrier && c.bwp ≤ b).max?

@[req "REQ-38331-5.2.2.4.2-045" "REQ-38331-5.2.2.4.2-046" "REQ-38331-5.2.2.4.2-048"
  "REQ-38331-5.2.2.4.2-049"]
theorem chosen_bandwidth_fits (s : List Nat) (c : Carrier) (b : Nat)
    (h : usableBandwidth s c = some b) : b ∈ s ∧ b ≤ c.carrier ∧ c.bwp ≤ b := by
  unfold usableBandwidth at h
  have p := List.mem_filter.mp (List.max?_mem h)
  exact ⟨p.1, by simpa using p.2⟩

/-- The UE supports the band, and one of its emission values when a list is
included. -/
def emissionOk (u : Ue) (b : Band) : Bool :=
  u.bands.contains b.band &&
    b.emissions.all fun l => (selectEmission (u.emissions b.band) l).isSome

/-- A (e)RedCap UE in FDD needs `halfDuplexRedCapAllowed` or full-duplex
support on the band. -/
def duplexOk (u : Ue) (s : Sib1) (bands : List Band) : Bool :=
  !u.redcap || s.tdd || s.halfDuplexRedcapAllowed ||
    bands.any fun b => u.fullDuplexBands.contains b.band

/-- The conditions under which the UE goes on with the cell. -/
@[req "REQ-38331-5.2.2.4.2-032" "REQ-38331-5.2.2.4.2-033" "REQ-38331-5.2.2.4.2-034"
  "REQ-38331-5.2.2.4.2-035"]
def supportsCell (u : Ue) (s : Sib1) : Bool :=
  (s.bands ++ s.aerialBands).any
      (fun b => u.bands.contains b.band && !s.downlinkOnly.contains b.band)
    && (u.iabMt || u.wideAreaNcr || (s.bands ++ s.aerialBands).any (emissionOk u))
    && (usableBandwidth u.ulBandwidths s.ul).isSome
    && (usableBandwidth u.dlBandwidths s.dl).isSome
    && (!s.shift7p5 || u.shift7p5)
    && duplexOk u s (s.bands ++ s.aerialBands)

/-- None of the UE's networks is in the list. -/
def noneFor (u : Ue) (provided : List Nat) : Bool := u.networks.all fun n => !provided.contains n

/-- Whether the cell is barred for lack of a tracking area or of support for the
node type of the UE. -/
@[req "REQ-38331-5.2.2.4.2-036" "REQ-38331-5.2.2.4.2-038" "REQ-38331-5.2.2.4.2-040"
  "REQ-38331-5.2.2.4.2-042"]
def roleBarred (u : Ue) (s : Sib1) : Bool :=
  noneFor u s.trackingAreaFor
    || (u.iabMt && !u.mobileIab && noneFor u s.iabSupportFor)
    || (u.ncrMt && !s.ncrSupport)
    || (u.mobileIab && noneFor u s.mobileIabSupportFor)

/-! ## Band selection -/

/-- The first aerial band with its own emission list and a supported value. -/
@[req "REQ-38331-5.2.2.4.2-050"]
def aerialOwnList (u : Ue) (s : Sib1) : Option Band :=
  s.aerialBands.find? fun b => u.bands.contains b.band &&
    b.emissions.any fun l => (selectEmission (u.emissions b.band) l).isSome

/-- The first aerial band without its own list, with a supported value in the
`nr-NS-PmaxList` of the same band number. -/
@[req "REQ-38331-5.2.2.4.2-051"]
def aerialTerrestrialList (u : Ue) (s : Sib1) : Option Band :=
  s.aerialBands.find? fun b => u.bands.contains b.band && b.emissions.isNone &&
    s.bands.any fun t => t.band == b.band &&
      t.emissions.any fun l => (selectEmission (u.emissions t.band) l).isSome

@[req "REQ-38331-5.2.2.4.2-054"]
def terrestrialBand (u : Ue) (s : Sib1) : Option Band :=
  s.bands.find? fun b => emissionOk u b &&
    (!u.redcap || s.tdd || s.halfDuplexRedcapAllowed || u.fullDuplexBands.contains b.band)

/-- An aerial UE takes an aerial band if it can; if the cell lists aerial bands
it cannot use, the cell is barred. -/
@[req "REQ-38331-5.2.2.4.2-052" "REQ-38331-5.2.2.4.2-053"]
def selectBand (u : Ue) (s : Sib1) : Except Reselection (Option Band) :=
  if u.aerial then
    match (aerialOwnList u s).orElse fun _ => aerialTerrestrialList u s with
    | some b => .ok (some b)
    | none => if s.aerialBands.isEmpty then .ok (terrestrialBand u s) else .error .asNotAllowed
  else .ok (terrestrialBand u s)

/-! ## The actions on a usable cell -/

@[req "REQ-38331-5.2.2.4.2-044" "REQ-38331-5.2.2.4.2-047"]
def applyBandwidths (u : Ue) (s : Sib1) : List Act :=
  ((usableBandwidth u.ulBandwidths s.ul).map (Act.applyBandwidth true false)).toList
    ++ ((usableBandwidth u.dlBandwidths s.dl).map (Act.applyBandwidth false false)).toList

@[req "REQ-38331-5.2.2.4.2-055" "REQ-38331-5.2.2.4.2-056" "REQ-38331-5.2.2.4.2-057"
  "REQ-38331-5.2.2.4.2-058"]
def forwardedCamping (s : Sib1) : List Act :=
  [.forwardCellIdentity s.cellIdentity, .forwardTrackingAreaCode s.trackingAreaCode]
    ++ (s.trackingAreaList.map Act.forwardTrackingAreaList).toList
    ++ if s.posSibMapping then [.forwardPosSibMapping] else []

/-- The network identity is forwarded, then an inactive UE whose forwarded
information triggers no message may update its notification area or resume for
multicast. -/
@[req "REQ-38331-5.2.2.4.2-059" "REQ-38331-5.2.2.4.2-060" "REQ-38331-5.2.2.4.2-061"]
def identityAndInactive (mode : Mode) (s : Sib1) (i : Inactive) : List Act :=
  .forwardIdentity s.identity ::
    if mode = .inactive ∧ i.triggersUpperLayers = false then
      (if i.inNotificationArea then [] else [.rnaUpdate])
        ++ if i.multicast && (i.sib24Missing || i.ptmMissing) then [.resumeForMulticast] else []
    else []

@[req "REQ-38331-5.2.2.4.2-062" "REQ-38331-5.2.2.4.2-063" "REQ-38331-5.2.2.4.2-064"
  "REQ-38331-5.2.2.4.2-065"]
def serviceIndications (u : Ue) (s : Sib1) : List Act :=
  (if s.emergencySupport then [.forwardEmergencySupport] else [])
    ++ (if s.eCallSupport then [.forwardECallSupport] else [])
    ++ ((s.uacSelection.filter (· ≤ 2)).map Act.forwardAccessSelection).toList
    ++ if u.snpnMode then s.snpnAccess.map fun a => .forwardSnpnAccess a.1 a.2 else []

@[req "REQ-38331-5.2.2.4.2-066" "REQ-38331-5.2.2.4.2-067"]
def commonConfiguration : List Act := [.applyServingCellConfigCommon, .applyPcchConfig]

@[req "REQ-38331-5.2.2.4.2-068" "REQ-38331-5.2.2.4.2-069" "REQ-38331-5.2.2.4.2-070"]
def requiredSib (n : Needed) : Act :=
  if n.stored then .useStored n.sib false
  else if n.broadcasting then .acquireSiMessage n.sib false
  else .requestSi n.sib

@[req "REQ-38331-5.2.2.4.2-071" "REQ-38331-5.2.2.4.2-072" "REQ-38331-5.2.2.4.2-073"]
def requiredPosSib (n : Needed) : Act :=
  if n.stored then .useStored n.sib true
  else if n.broadcasting then .acquireSiMessage n.sib true
  else .requestPosSi n.sib

/-- The emission value and power of the normal uplink on the selected band: the
aerial list when the UE supports one of its values, else `nr-NS-PmaxList`. -/
@[req "REQ-38331-5.2.2.4.2-074" "REQ-38331-5.2.2.4.2-075" "REQ-38331-5.2.2.4.2-076"
  "REQ-38331-5.2.2.4.2-077"]
def uplinkEmission (u : Ue) (s : Sib1) (band : Nat) : UlPower :=
  let listOf (bands : List Band) :=
    ((bands.find? (·.band == band)).bind (·.emissions)).getD []
  let aerial := listOf s.aerialBands
  uplinkPower (u.emissions band)
    (if u.aerial && (selectEmission (u.emissions band) aerial).isSome then aerial
      else listOf s.bands) s.pMax

/-! ## Supplementary uplink -/

/-- The first band of the supplementary uplink the UE can select. -/
def sulBand (u : Ue) (s : Sib1) (sul : Sul) : Option Band :=
  sul.bands.find? fun b => emissionOk u b &&
    (!u.redcap || s.tdd || s.halfDuplexRedcapAllowed || u.fullDuplexBands.contains b.band)

/-- Supplementary uplink is configured when the UE supports a band, an emission
value, the duplex mode and a bandwidth that fits. -/
@[req "REQ-38331-5.2.2.4.2-078" "REQ-38331-5.2.2.4.2-079" "REQ-38331-5.2.2.4.2-080"
  "REQ-38331-5.2.2.4.2-081"]
def sulActions (u : Ue) (s : Sib1) : List Act :=
  match s.sul with
  | none => []
  | some sul =>
    match sulBand u s sul, usableBandwidth u.sulBandwidths sul.uplink with
    | some b, some width =>
      [.considerSulConfigured, .selectBand true b.band, .applyBandwidth true true width,
        .applyUplinkPower true (uplinkPower (u.emissions b.band) (b.emissions.getD []) sul.pMax)]
    | _, _ => []

/-- The bandwidth applied on the supplementary uplink fits its carrier. -/
@[req "REQ-38331-5.2.2.4.2-082" "REQ-38331-5.2.2.4.2-083"]
theorem sul_bandwidth_fits (u : Ue) (s : Sib1) (width : Nat)
    (h : .applyBandwidth true true width ∈ sulActions u s) :
    ∃ sul, s.sul = some sul ∧ width ≤ sul.uplink.carrier ∧ sul.uplink.bwp ≤ width := by
  unfold sulActions at h
  split at h
  · simp at h
  · rename_i sul hs
    split at h
    · rename_i b w hb hw
      simp only [List.mem_cons, reduceCtorEq, Act.applyBandwidth.injEq, true_and,
        List.not_mem_nil, or_false, false_or] at h
      subst h
      exact ⟨sul, hs, (chosen_bandwidth_fits _ _ _ hw).2⟩
    · simp at h

/-- The emission and power on the supplementary uplink come from its own list
and `p-Max`. -/
@[req "REQ-38331-5.2.2.4.2-084" "REQ-38331-5.2.2.4.2-085" "REQ-38331-5.2.2.4.2-086"]
theorem sul_power (u : Ue) (s : Sib1) (sul : Sul) (b : Band) (width : Nat)
    (hs : s.sul = some sul) (hb : sulBand u s sul = some b)
    (hw : usableBandwidth u.sulBandwidths sul.uplink = some width) :
    .applyUplinkPower true (uplinkPower (u.emissions b.band) (b.emissions.getD []) sul.pMax)
      ∈ sulActions u s := by
  simp [sulActions, hs, hb, hw]

/-! ## The procedure -/

/-- Everything done on a camped cell that the UE can use, on the selected band. -/
def campingActions (mode : Mode) (u : Ue) (s : Sib1) (i : Inactive) (band : Option Band)
    (needed neededPos : List Needed) : List Act :=
  applyBandwidths u s ++ (band.map fun b => Act.selectBand false b.band).toList
    ++ forwardedCamping s ++ identityAndInactive mode s i ++ serviceIndications u s
    ++ commonConfiguration ++ needed.map requiredSib ++ neededPos.map requiredPosSib
    ++ (band.map fun b => Act.applyUplinkPower false (uplinkEmission u s b.band)).toList
    ++ sulActions u s

/-- A cell the UE cannot use on its bands or bandwidths is barred as if
intra-frequency reselection were not allowed. -/
@[req "REQ-38331-5.2.2.4.2-087" "REQ-38331-5.2.2.4.2-088"]
def camping (mode : Mode) (u : Ue) (s : Sib1) (i : Inactive)
    (needed neededPos : List Needed) : Outcome :=
  if supportsCell u s then
    if roleBarred u s then .barred .asBroadcast
    else match selectBand u s with
      | .error r => .barred r
      | .ok band => .used (campingActions mode u s i band needed neededPos)
  else .barred .asNotAllowed

/-- A connected UE disregards the band lists unless it is re-establishing. -/
@[req "REQ-38331-5.2.2.4.2-024"]
def useSib1 (mode : Mode) (u : Ue) (s : Sib1) (i : Inactive)
    (needed neededPos : List Needed) : Outcome :=
  if mode.camping then camping mode u s i needed neededPos
  else .used (connected s needed neededPos)

/-- A UE in RRC_CONNECTED while T311 is not running forwards these identities. -/
@[req "REQ-38331-5.2.2.4.2-025" "REQ-38331-5.2.2.4.2-026" "REQ-38331-5.2.2.4.2-027"
  "REQ-38331-5.2.2.4.2-028"]
def forwardedOnSib1 (mode : Mode) (s : Sib1) : List Act :=
  if mode.camping then [] else forwardedConnected s

/-- On reception the acquired SIB1 replaces the stored one, then it is used. -/
@[req "REQ-38331-5.2.2.4.2-002"]
def receiveSib1 (mode : Mode) (u : Ue) (s : Sib1) (i : Inactive)
    (needed neededPos : List Needed) : Option Sib1 × Outcome :=
  (some s, useSib1 mode u s i needed neededPos)

/-! ## Properties -/

theorem connected_ignores_bands (u : Ue) (s : Sib1) (i : Inactive) (n p : List Needed)
    (bands aerial : List Band) :
    useSib1 (.connected false) u { s with bands := bands, aerialBands := aerial } i n p =
      useSib1 (.connected false) u s i n p := rfl

theorem connected_never_barred (u : Ue) (s : Sib1) (i : Inactive) (n p : List Needed)
    (r : Reselection) : useSib1 (.connected false) u s i n p ≠ .barred r := by
  simp [useSib1, Mode.camping]

/-- A camping UE uses a cell only if it supports it and no node-type rule bars
it. -/
theorem used_cell_is_supported (mode : Mode) (u : Ue) (s : Sib1) (i : Inactive)
    (n p : List Needed) (acts : List Act) (h : camping mode u s i n p = .used acts) :
    supportsCell u s = true ∧ roleBarred u s = false := by
  unfold camping at h
  split at h
  · split at h
    · simp at h
    · rename_i hs hr
      exact ⟨hs, by simpa using hr⟩
  · simp at h

/-- On a supported cell that bars the node's role, the procedure ends with the
reselection the cell asks for. -/
@[req "REQ-38331-5.2.2.4.2-037" "REQ-38331-5.2.2.4.2-039" "REQ-38331-5.2.2.4.2-041"
  "REQ-38331-5.2.2.4.2-043"]
theorem role_barred_reselects (mode : Mode) (u : Ue) (s : Sib1) (i : Inactive)
    (n p : List Needed) (h : supportsCell u s = true) (k : roleBarred u s = true) :
    camping mode u s i n p = .barred .asBroadcast := by
  simp [camping, h, k]

theorem cell_without_tracking_area_not_used(mode : Mode) (u : Ue) (s : Sib1) (i : Inactive)
    (n p : List Needed) (acts : List Act) (h : s.trackingAreaFor = []) :
    camping mode u s i n p ≠ .used acts := by
  intro hc
  have := (used_cell_is_supported mode u s i n p acts hc).2
  simp [roleBarred, noneFor, h] at this

theorem no_rna_update_outside_inactive (mode : Mode) (s : Sib1) (i : Inactive)
    (h : mode ≠ .inactive) : identityAndInactive mode s i = [.forwardIdentity s.identity] := by
  simp [identityAndInactive, h]

/-! ## Examples -/

private def ue : Ue :=
  { bands := [78], emissions := fun _ => [0], ulBandwidths := [52, 106, 273],
    dlBandwidths := [273], networks := [1] }

private def cell : Sib1 :=
  { bands := [⟨78, none⟩], ul := ⟨133, 51⟩, dl := ⟨273, 51⟩, trackingAreaFor := [1] }

#guard usableBandwidth ue.ulBandwidths cell.ul = some 106
#guard supportsCell ue cell
#guard roleBarred ue cell = false
#guard camping .idle ue { cell with trackingAreaFor := [2] } {} [] [] = .barred .asBroadcast
#guard camping .idle ue { cell with bands := [⟨41, none⟩] } {} [] [] = .barred .asNotAllowed
#guard requiredPosSib ⟨1, false, false⟩ = .requestPosSi 1

end FiveGLean.TS38331.Sib1Use
