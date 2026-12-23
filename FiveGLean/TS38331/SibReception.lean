/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38331.SystemInfo

/-!
# TS 38.331 clause 5.2.2.4: actions on reception of the MIB and the SIBs

Cell barring from the MIB and SIB1, the uplink power from SIB2 and SIB4, the
assembly of the warning messages of SIB7 and SIB8, the segmented SIBs, and what
is forwarded or configured on the other SIBs.
-/

namespace FiveGLean.TS38331.SibRx

open FiveGLean.Spec
open FiveGLean.TS38331.Si (Mode NsPmax UlPower selectEmission uplinkPower maxAge)

/-! ## MIB (5.2.2.4.1) -/

/-- The UE and access facts that exempt the UE from `cellBarred` in the MIB. -/
structure MibUe where
  ntnAccess : Bool := false
  nesCellDtxDrx : Bool := false
  atgAccess : Bool := false
  iabMt : Bool := false
  ncrMt : Bool := false
  /-- A RedCap, eRedCap or 2Rx XR UE in a cell that transmits SIB1. -/
  readsSib1WhenBarred : Bool := false
  deriving Repr

inductive MibAction where
  | storeMib
  | acquireSib1
  | considerBarred
  | reselectOnSameFrequency
  /-- `systemFrameNumber`, `pdcch-ConfigSIB1`, `subCarrierSpacingCommon`,
  `ssb-SubcarrierOffset` and `dmrs-TypeA-Position`. -/
  | applyParameters
  deriving Repr, DecidableEq

def MibUe.exempt (u : MibUe) : Bool :=
  u.ntnAccess || u.nesCellDtxDrx || u.atgAccess || u.iabMt || u.ncrMt

@[req "REQ-38331-5.2.2.4.1-003" "REQ-38331-5.2.2.4.1-004" "REQ-38331-5.2.2.4.1-005"]
def mibBarredActions (u : MibUe) : List MibAction :=
  (if u.readsSib1WhenBarred then [.acquireSib1] else [])
    ++ [.considerBarred, .reselectOnSameFrequency]

@[req "REQ-38331-5.2.2.4.1-001" "REQ-38331-5.2.2.4.1-002" "REQ-38331-5.2.2.4.1-006"]
def mibActions (mode : Mode) (u : MibUe) (cellBarred : Bool) : List MibAction :=
  .storeMib ::
    if mode.camping then
      if cellBarred && !u.exempt then mibBarredActions u else [.applyParameters]
    else []

/-! ## Barring from SIB1 (5.2.2.4.2) -/

/-- The access type and the UE category that SIB1 barring looks at. -/
structure BarUe where
  ntnAccess : Bool := false
  atgAccess : Bool := false
  fixedVsat : Bool := false
  mobileVsat : Bool := false
  redcap : Bool := false
  eredcap : Bool := false
  xr2Rx : Bool := false
  nesCellDtxDrx : Bool := false
  halfDuplexOnly : Bool := false
  rxBranches : Nat := 2
  deriving Repr

/-- The barring fields of SIB1. `none` is an absent field, `some true` is
`barred`. -/
structure Sib1Barring where
  ntn : Option Bool := none
  fixedVsat : Option Bool := none
  mobileVsat : Option Bool := none
  atg : Option Bool := none
  redcapReselectionPresent : Bool := true
  halfDuplexRedcapAllowed : Bool := true
  redcap1Rx : Option Bool := none
  redcap2Rx : Option Bool := none
  xr2Rx : Option Bool := none
  nesPresent : Bool := true
  eredcapReselectionPresent : Bool := true
  eredcap1Rx : Option Bool := none
  eredcap2Rx : Option Bool := none
  deriving Repr

/-- "Set to barred or not included". -/
def barredOrAbsent (x : Option Bool) : Bool := x != some false

/-- "Present and set to barred". -/
def presentBarred (x : Option Bool) : Bool := x == some true

@[req "REQ-38331-5.2.2.4.2-003" "REQ-38331-5.2.2.4.2-004"]
def ntnBarred (u : BarUe) (s : Sib1Barring) : Bool := u.ntnAccess && barredOrAbsent s.ntn

@[req "REQ-38331-5.2.2.4.2-005" "REQ-38331-5.2.2.4.2-006"]
def vsatBarred (u : BarUe) (s : Sib1Barring) : Bool :=
  u.ntnAccess &&
    ((u.fixedVsat && barredOrAbsent s.fixedVsat) || (u.mobileVsat && barredOrAbsent s.mobileVsat))

@[req "REQ-38331-5.2.2.4.2-007" "REQ-38331-5.2.2.4.2-008"]
def atgBarred (u : BarUe) (s : Sib1Barring) : Bool := u.atgAccess && barredOrAbsent s.atg

private def rxBarred (rx : Nat) (one two : Option Bool) : Bool :=
  (presentBarred one && rx == 1) || (presentBarred two && rx == 2)

@[req "REQ-38331-5.2.2.4.2-009" "REQ-38331-5.2.2.4.2-010" "REQ-38331-5.2.2.4.2-011"
  "REQ-38331-5.2.2.4.2-012"]
def redcapBarred (u : BarUe) (s : Sib1Barring) : Bool :=
  u.redcap &&
    (!s.redcapReselectionPresent || (!s.halfDuplexRedcapAllowed && u.halfDuplexOnly) ||
      rxBarred u.rxBranches s.redcap1Rx s.redcap2Rx)

@[req "REQ-38331-5.2.2.4.2-013" "REQ-38331-5.2.2.4.2-014"]
def xrBarred (u : BarUe) (s : Sib1Barring) : Bool := u.xr2Rx && presentBarred s.xr2Rx

@[req "REQ-38331-5.2.2.4.2-015" "REQ-38331-5.2.2.4.2-016"]
def nesBarred (u : BarUe) (s : Sib1Barring) (mibBarred : Bool) : Bool :=
  u.nesCellDtxDrx && mibBarred && !s.nesPresent

@[req "REQ-38331-5.2.2.4.2-017" "REQ-38331-5.2.2.4.2-018" "REQ-38331-5.2.2.4.2-019"
  "REQ-38331-5.2.2.4.2-020"]
def eredcapBarred (u : BarUe) (s : Sib1Barring) : Bool :=
  u.eredcap &&
    (!s.eredcapReselectionPresent || (!s.halfDuplexRedcapAllowed && u.halfDuplexOnly) ||
      rxBarred u.rxBranches s.eredcap1Rx s.eredcap2Rx)

/-- Whether SIB1 bars the cell for this UE. -/
def sib1Barred (mode : Mode) (u : BarUe) (s : Sib1Barring) (mibBarred : Bool) : Bool :=
  mode.camping &&
    (ntnBarred u s || vsatBarred u s || atgBarred u s || redcapBarred u s || xrBarred u s ||
      nesBarred u s mibBarred || eredcapBarred u s)

/-- A connected UE that is not in re-establishment is never barred by SIB1. -/
theorem connected_not_barred (u : BarUe) (s : Sib1Barring) (b : Bool) :
    sib1Barred (.connected false) u s b = false := rfl

/-- An ordinary terrestrial UE with no special category is not barred. -/
theorem ordinary_ue_not_barred (mode : Mode) (s : Sib1Barring) (b : Bool) :
    sib1Barred mode {} s b = false := by
  simp [sib1Barred, ntnBarred, vsatBarred, atgBarred, redcapBarred, xrBarred, nesBarred,
    eredcapBarred]

/-- An NTN cell that does not say `cellBarredNTN` is barred for NTN access. -/
theorem ntn_absent_bars (u : BarUe) (s : Sib1Barring) (hu : u.ntnAccess = true)
    (hs : s.ntn = none) : sib1Barred .idle u s false = true := by
  simp [sib1Barred, Mode.camping, ntnBarred, barredOrAbsent, hu, hs]

/-! ## Using SIB1 (5.2.2.4.2) -/

/-- An entry of `PLMN-IdentityInfoList` or `npn-IdentityInfoList`. -/
structure AccessEntry where
  identity : Nat
  trackingAreaCode : Nat
  cellIdentity : Nat
  deriving Repr, DecidableEq

/-- SIB1 as stored: the barring fields are above. -/
@[req "REQ-38331-5.2.2.4.2-001" "REQ-38331-5.2.2.4.2-002"]
def storeSib1 {α : Type} (sib1 : α) : Option α := some sib1

/-- The entry whose values the UE uses in the rest of its procedures: the NPN
entry when the selected network is reached through one, else the PLMN entry. -/
@[req "REQ-38331-5.2.2.4.2-021" "REQ-38331-5.2.2.4.2-022"]
def accessEntry (selected : Nat) (viaNpn : Bool) (npn plmn : List AccessEntry) :
    Option AccessEntry :=
  match (if viaNpn then npn.find? (·.identity == selected) else none) with
  | some e => some e
  | none => plmn.find? (·.identity == selected)

/-- An inactive UE does not use the configuration of a feature that the serving
cell does not support. -/
@[req "REQ-38331-5.2.2.4.2-023"]
def usableFeatures (cellSupports : List Nat) (configured : List Nat) : List Nat :=
  configured.filter cellSupports.contains

theorem usableFeatures_supported (s c : List Nat) : ∀ f ∈ usableFeatures s c, f ∈ s := by
  intro f hf
  simpa using (List.mem_filter.mp hf).2

/-! ## SIB2 and SIB4: uplink emission and power (5.2.2.4.3, 5.2.2.4.5) -/

/-- The `nr-NS-PmaxList`s of one frequency band. -/
structure BandEmissions where
  list : List NsPmax
  aerialList : List NsPmax := []
  pMax : Option Int := none
  deriving Repr

/-- The list an aerial UE uses when it supports one of its values. -/
def bandList (supported : List Nat) (aerialUe : Bool) (b : BandEmissions) : List NsPmax :=
  if aerialUe && (selectEmission supported b.aerialList).isSome then b.aerialList else b.list

@[req "REQ-38331-5.2.2.4.3-002" "REQ-38331-5.2.2.4.3-003" "REQ-38331-5.2.2.4.3-004"
  "REQ-38331-5.2.2.4.3-005"]
def sib2Normal (supported : List Nat) (aerialUe : Bool) (b : BandEmissions) : UlPower :=
  uplinkPower supported (bandList supported aerialUe b) b.pMax

/-- The supplementary uplink band of SIB2; without a supported value only
`p-Max` applies. -/
@[req "REQ-38331-5.2.2.4.3-006" "REQ-38331-5.2.2.4.3-007" "REQ-38331-5.2.2.4.3-008"
  "REQ-38331-5.2.2.4.3-009"]
def sib2Supplementary (supported : List Nat) (sul : BandEmissions) : UlPower :=
  uplinkPower supported sul.list sul.pMax

/-- SIB2 while camping: the normal uplink, and the supplementary one if the UE
selected a band there. -/
@[req "REQ-38331-5.2.2.4.3-001" "REQ-38331-5.2.2.4.3-010"]
def sib2Uplink (mode : Mode) (supported : List Nat) (aerialUe : Bool) (b : BandEmissions)
    (sul : Option BandEmissions) : Option (UlPower × Option UlPower) :=
  if mode.camping then
    some (sib2Normal supported aerialUe b, sul.map (sib2Supplementary supported))
  else none

/-- A UE that is not aerial never takes its values from the aerial list. -/
theorem non_aerial_uses_list (supported : List Nat) (b : BandEmissions) :
    bandList supported false b = b.list := rfl

@[req "REQ-38331-5.2.2.4.5-002" "REQ-38331-5.2.2.4.5-003" "REQ-38331-5.2.2.4.5-004"
  "REQ-38331-5.2.2.4.5-005"]
def sib4Normal (supported : List Nat) (aerialUe : Bool) (b : BandEmissions) : UlPower :=
  sib2Normal supported aerialUe b

@[req "REQ-38331-5.2.2.4.5-006" "REQ-38331-5.2.2.4.5-007" "REQ-38331-5.2.2.4.5-008"
  "REQ-38331-5.2.2.4.5-009"]
def sib4Supplementary (supported : List Nat) (sul : BandEmissions) : UlPower :=
  sib2Supplementary supported sul

/-- One inter-frequency carrier of SIB4. A downlink only band gives no uplink
values. -/
@[req "REQ-38331-5.2.2.4.5-001" "REQ-38331-5.2.2.4.5-010"]
def sib4Carrier (supported : List Nat) (aerialUe downlinkOnly : Bool) (b : BandEmissions)
    (sul : Option BandEmissions) : Option (UlPower × Option UlPower) :=
  if downlinkOnly then none
  else some (sib4Normal supported aerialUe b, sul.map (sib4Supplementary supported))

/-- With T331 running, an idle or inactive UE performs 5.7.8.1a. -/
@[req "REQ-38331-5.2.2.4.5-011"]
def sib4IdleMeasurements (mode : Mode) (t331Running : Bool) : Bool :=
  (mode == .idle || mode == .inactive) && t331Running

/-! ## Warning messages: SIB6, SIB7, SIB8 (5.2.2.4.7 to 5.2.2.4.9) -/

/-- The identification of a warning message. -/
structure Warning where
  messageIdentifier : Nat
  serialNumber : Nat
  deriving Repr, DecidableEq

/-- A segment of a warning message and of its area coordinates. -/
structure Segment where
  warning : Warning
  number : Nat
  /-- `warningMessageSegmentType` is `lastSegment`. -/
  last : Bool
  deriving Repr, DecidableEq

/-- A last segment is stored and so is every segment before it. -/
def complete (segments : List Segment) : Bool :=
  segments.any fun s =>
    s.last && (List.range (s.number + 1)).all fun i => segments.any (·.number == i)

/-- SIB6 (ETWS primary notification) goes to upper layers as it is. -/
@[req "REQ-38331-5.2.2.4.7-001" "REQ-38331-5.2.2.4.7-002"]
def sib6Forward (w : Warning) : List Warning := [w]

/-- The reception state of SIB7. -/
structure Sib7 where
  current : Option Warning := none
  buffer : List Segment := []
  /-- When the first segment of `buffer` arrived. -/
  since : Nat := 0
  receiving : Bool := false
  deriving Repr

/-- Other identifiers than the current ones discard what was buffered. -/
@[req "REQ-38331-5.2.2.4.8-002" "REQ-38331-5.2.2.4.8-003" "REQ-38331-5.2.2.4.8-004"]
def sib7Adopt (s : Sib7) (w : Warning) (now : Nat) : Sib7 :=
  if s.current = some w then s else { current := some w, buffer := [], since := now }

/-- Keep a segment and go on receiving SIB7. -/
@[req "REQ-38331-5.2.2.4.8-010" "REQ-38331-5.2.2.4.8-011" "REQ-38331-5.2.2.4.8-012"
  "REQ-38331-5.2.2.4.8-018"]
def sib7Keep (s : Sib7) (buffer : List Segment) : Sib7 := { s with buffer, receiving := true }

/-- Assemble and forward the complete message. -/
@[req "REQ-38331-5.2.2.4.8-005" "REQ-38331-5.2.2.4.8-006" "REQ-38331-5.2.2.4.8-007"
  "REQ-38331-5.2.2.4.8-013"]
def sib7Deliver (w : Warning) (buffer : List Segment) : Warning × List Segment := (w, buffer)

/-- Stop receiving SIB7 and forget the current identifiers. -/
@[req "REQ-38331-5.2.2.4.8-008" "REQ-38331-5.2.2.4.8-009" "REQ-38331-5.2.2.4.8-016"
  "REQ-38331-5.2.2.4.8-017"]
def sib7Stop : Sib7 := {}

/-- Reception of one segment of SIB7. -/
@[req "REQ-38331-5.2.2.4.8-001" "REQ-38331-5.2.2.4.8-014" "REQ-38331-5.2.2.4.8-015"
  "REQ-38331-5.2.2.4.8-019"]
def receiveSib7 (s : Sib7) (seg : Segment) (now : Nat) : Sib7 × Option (Warning × List Segment) :=
  let s := sib7Adopt s seg.warning now
  let buffer := s.buffer ++ [seg]
  if complete buffer then (sib7Stop, some (sib7Deliver seg.warning buffer))
  else (sib7Keep s buffer, none)

/-- Discard an assembly that is three hours old. -/
@[req "REQ-38331-5.2.2.4.8-020" "REQ-38331-5.2.2.4.8-021"]
def ageSib7 (s : Sib7) (now : Nat) : Sib7 := if now < s.since + maxAge then s else {}

/-- Every buffered segment belongs to the current warning. -/
def Sib7.Consistent (s : Sib7) : Prop := ∀ g ∈ s.buffer, s.current = some g.warning

theorem sib7_consistent_preserved (s : Sib7) (seg : Segment) (now : Nat) (h : s.Consistent) :
    (receiveSib7 s seg now).1.Consistent := by
  have adopt : (sib7Adopt s seg.warning now).Consistent ∧
      (sib7Adopt s seg.warning now).current = some seg.warning := by
    unfold sib7Adopt
    split
    · exact ⟨h, by assumption⟩
    · exact ⟨fun g hg => by simp at hg, rfl⟩
  unfold receiveSib7
  dsimp only
  split
  · intro g hg
    simp [sib7Stop] at hg
  · intro g hg
    simp only [sib7Keep] at hg ⊢
    rcases List.mem_append.mp hg with hg | hg
    · exact adopt.1 g hg
    · rw [List.mem_singleton.mp hg]
      exact adopt.2

/-- Only complete messages reach the upper layers. -/
theorem sib7_delivers_complete (s : Sib7) (seg : Segment) (now : Nat) (w : Warning)
    (l : List Segment) (h : (receiveSib7 s seg now).2 = some (w, l)) :
    complete l = true ∧ w = seg.warning := by
  unfold receiveSib7 sib7Deliver at h
  dsimp only at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by assumption, rfl⟩
  · simp at h

/-- The warning messages being assembled from SIB8, one entry per pair of
identifiers. -/
abbrev Sib8 := List (Warning × List Segment)

/-- The segments stored for a warning. -/
def Sib8.stored (s : Sib8) (w : Warning) : Option (List Segment) :=
  (s.find? (·.1 == w)).map (·.2)

/-- Forget a warning. -/
def Sib8.forget (s : Sib8) (w : Warning) : Sib8 := s.filter (·.1 != w)

/-- A SIB8 that carries the whole message is forwarded at once. -/
@[req "REQ-38331-5.2.2.4.9-001" "REQ-38331-5.2.2.4.9-002" "REQ-38331-5.2.2.4.9-003"]
def sib8Whole (seg : Segment) : Bool := seg.number == 0 && seg.last

/-- Add a segment to a running assembly. -/
@[req "REQ-38331-5.2.2.4.9-004" "REQ-38331-5.2.2.4.9-005" "REQ-38331-5.2.2.4.9-010"]
def sib8Store (s : Sib8) (w : Warning) (segments : List Segment) : Sib8 :=
  (w, segments) :: s.forget w

/-- Deliver a completed assembly and delete everything held for it. -/
@[req "REQ-38331-5.2.2.4.9-006" "REQ-38331-5.2.2.4.9-007" "REQ-38331-5.2.2.4.9-008"
  "REQ-38331-5.2.2.4.9-009"]
def sib8Finish (s : Sib8) (w : Warning) (segments : List Segment) :
    Sib8 × Option (Warning × List Segment) :=
  (s.forget w, some (w, segments))

/-- Start assembling a new pair of identifiers. -/
@[req "REQ-38331-5.2.2.4.9-011" "REQ-38331-5.2.2.4.9-012" "REQ-38331-5.2.2.4.9-013"
  "REQ-38331-5.2.2.4.9-014"]
def sib8Start (s : Sib8) (seg : Segment) : Sib8 := sib8Store s seg.warning [seg]

/-- Reception of one segment of SIB8. -/
@[req "REQ-38331-5.2.2.4.9-015"]
def receiveSib8 (s : Sib8) (seg : Segment) : Sib8 × Option (Warning × List Segment) :=
  if sib8Whole seg then (s, some (seg.warning, [seg]))
  else
    match s.stored seg.warning with
    | some old =>
      let l := old ++ [seg]
      if complete l then sib8Finish s seg.warning l else (sib8Store s seg.warning l, none)
    | none => (sib8Start s seg, none)

/-- The UE drops an assembly that stays incomplete for too long. -/
@[req "REQ-38331-5.2.2.4.9-016"]
def sib8Discard (s : Sib8) (expired : List Warning) : Sib8 :=
  s.filter fun a => !expired.contains a.1

private theorem stored_forget_self (s : Sib8) (w : Warning) : (s.forget w).stored w = none := by
  have h : (s.forget w).find? (·.1 == w) = none := by
    rw [List.find?_eq_none]
    intro a ha
    simpa [Sib8.forget] using (List.mem_filter.mp ha).2
  simp [Sib8.stored, h]

private theorem find?_forget (s : Sib8) (w v : Warning) (h : v ≠ w) :
    (s.forget w).find? (·.1 == v) = s.find? (·.1 == v) := by
  induction s with
  | nil => rfl
  | cons a t ih =>
    unfold Sib8.forget at ih ⊢
    by_cases ha : a.1 = w
    · have hv : a.1 ≠ v := fun e => h (e.symm.trans ha)
      simp [ha, Ne.symm h, ih]
    · simp [ha, List.find?_cons, ih]

/-- A delivered warning is no longer being assembled. -/
theorem sib8_delivery_forgets (s : Sib8) (seg : Segment) (h : sib8Whole seg = false)
    (l : Warning × List Segment) (hd : (receiveSib8 s seg).2 = some l) :
    (receiveSib8 s seg).1.stored seg.warning = none := by
  unfold receiveSib8 at hd ⊢
  simp only [h, Bool.false_eq_true, ite_false] at hd ⊢
  cases hs : s.stored seg.warning with
  | none => simp [hs] at hd
  | some old =>
    simp only [hs] at hd ⊢
    split at hd
    · rename_i hc
      simp only [hc, ite_true, sib8Finish]
      exact stored_forget_self s seg.warning
    · simp at hd

/-- The assembly of one warning does not touch the others. -/
theorem sib8_others_untouched (s : Sib8) (seg : Segment) (v : Warning) (h : v ≠ seg.warning) :
    (receiveSib8 s seg).1.stored v = s.stored v := by
  have keep : ∀ l, (sib8Store s seg.warning l).stored v = s.stored v := by
    intro l
    simp [sib8Store, Sib8.stored, Ne.symm h, find?_forget s _ _ h]
  unfold receiveSib8
  split
  · rfl
  · cases hs : s.stored seg.warning with
    | none => exact keep _
    | some old =>
      dsimp only
      split
      · simp [sib8Finish, Sib8.stored, find?_forget s _ _ h]
      · exact keep _

/-! ## Segmented SIBs: SIB12, SIB17, SIB17bis, SIB23 -/

/-- The stored segments of one SIB. -/
structure Segments where
  valueTag : Nat := 0
  numbers : List Nat := []
  /-- When the first of them arrived. -/
  since : Nat := 0
  deriving Repr, DecidableEq

/-- Store a segment, after discarding those of another `valueTag`. -/
def Segments.receive (s : Segments) (tag number now : Nat) : Segments :=
  if s.numbers = [] ∨ s.valueTag ≠ tag then ⟨tag, [number], now⟩
  else { s with numbers := number :: s.numbers }

/-- All `total` segments are there. -/
def Segments.complete (s : Segments) (total : Nat) : Bool :=
  (List.range total).all s.numbers.contains

/-- Discard the segments after three hours or on cell (re)selection. -/
def Segments.keep (s : Segments) (now : Nat) (reselected : Bool) : Segments :=
  if reselected || decide (s.since + maxAge ≤ now) then {} else s

@[req "REQ-38331-5.2.2.4.13-001" "REQ-38331-5.2.2.4.13-002" "REQ-38331-5.2.2.4.13-003"
  "REQ-38331-5.2.2.4.13-004"]
def receiveSib12 := Segments.receive

@[req "REQ-38331-5.2.2.4.13-023" "REQ-38331-5.2.2.4.13-024"]
def keepSib12 := Segments.keep

@[req "REQ-38331-5.2.2.4.19-001" "REQ-38331-5.2.2.4.19-002" "REQ-38331-5.2.2.4.19-003"
  "REQ-38331-5.2.2.4.19-004"]
def receiveSib17 := Segments.receive

@[req "REQ-38331-5.2.2.4.19-005" "REQ-38331-5.2.2.4.19-006"]
def keepSib17 := Segments.keep

@[req "REQ-38331-5.2.2.4.19-007" "REQ-38331-5.2.2.4.19-008" "REQ-38331-5.2.2.4.19-009"
  "REQ-38331-5.2.2.4.19-010"]
def receiveSib17bis := Segments.receive

@[req "REQ-38331-5.2.2.4.19-011" "REQ-38331-5.2.2.4.19-012"]
def keepSib17bis := Segments.keep

@[req "REQ-38331-5.2.2.4.25-001" "REQ-38331-5.2.2.4.25-002" "REQ-38331-5.2.2.4.25-003"
  "REQ-38331-5.2.2.4.25-004"]
def receiveSib23 := Segments.receive

@[req "REQ-38331-5.2.2.4.25-009" "REQ-38331-5.2.2.4.25-010"]
def keepSib23 := Segments.keep

/-- A new `valueTag` leaves only the new segment. -/
theorem new_valueTag_discards (s : Segments) (tag number now : Nat) (h : s.valueTag ≠ tag) :
    s.receive tag number now = ⟨tag, [number], now⟩ := by
  simp [Segments.receive, h]

/-- After a cell reselection nothing is kept. -/
theorem reselection_discards (s : Segments) (now : Nat) : s.keep now true = {} := by
  simp [Segments.keep]

/-! ## Sidelink configuration from SIB12 and SIB23 -/

/-- What upper layers configured the UE for. -/
structure SlUe where
  rxCommunication : Bool := false
  txCommunication : Bool := false
  prsMeasurement : Bool := false
  prsTransmission : Bool := false
  rxDiscovery : Bool := false
  txDiscovery : Bool := false
  /-- For some discovery kind that upper layers ask for, SIB12 includes the
  matching field (`sl-L2U2N-Relay`, `sl-NonRelayDiscovery`, and so on). -/
  discoveryAllowed : Bool := false
  remoteUe : Bool := false
  deriving Repr

/-- What SIB12-IEs include. -/
structure Sib12Content where
  freqInfoList : Bool := false
  bearerConfig : Bool := false
  rlcBearerExt : Bool := false
  measConfig : Bool := false
  drxConfig : Bool := false
  remoteTimers : Bool := false
  deriving Repr

inductive SlAction where
  | useRxPool
  | useTxPool
  | measureCbr
  | useSync
  | useRxPoolForPrs
  | useTxPoolForPrs
  | measureCbrForPrs
  | useSyncForPositioning
  | useDiscoveryRxPool
  | useDiscoveryTxPool
  | measureCbrForDiscovery
  | useSyncForDiscovery
  | configureSidelinkDrbs
  | configureAdditionalRlcBearers
  | storeMeasConfig
  | configureDrx
  deriving Repr, DecidableEq

@[req "REQ-38331-5.2.2.4.13-005" "REQ-38331-5.2.2.4.13-006" "REQ-38331-5.2.2.4.13-007"
  "REQ-38331-5.2.2.4.13-008"]
def communicationActions (u : SlUe) : List SlAction :=
  (if u.rxCommunication then [.useRxPool] else [])
    ++ (if u.txCommunication then [.useTxPool, .measureCbr, .useSync] else [])

@[req "REQ-38331-5.2.2.4.13-009" "REQ-38331-5.2.2.4.13-010" "REQ-38331-5.2.2.4.13-011"
  "REQ-38331-5.2.2.4.13-012"]
def positioningActions (u : SlUe) : List SlAction :=
  (if u.prsMeasurement then [.useRxPoolForPrs] else [])
    ++ (if u.prsTransmission then
      [.useTxPoolForPrs, .measureCbrForPrs, .useSyncForPositioning] else [])

@[req "REQ-38331-5.2.2.4.13-013" "REQ-38331-5.2.2.4.13-014" "REQ-38331-5.2.2.4.13-015"
  "REQ-38331-5.2.2.4.13-016"]
def discoveryActions (u : SlUe) : List SlAction :=
  (if u.rxDiscovery then [.useDiscoveryRxPool] else [])
    ++ (if u.txDiscovery && u.discoveryAllowed then
      [.useDiscoveryTxPool, .measureCbrForDiscovery, .useSyncForDiscovery] else [])

@[req "REQ-38331-5.2.2.4.13-017" "REQ-38331-5.2.2.4.13-018" "REQ-38331-5.2.2.4.13-019"
  "REQ-38331-5.2.2.4.13-020"]
def commonConfigActions (c : Sib12Content) : List SlAction :=
  (if c.bearerConfig then [.configureSidelinkDrbs] else [])
    ++ (if c.bearerConfig && c.rlcBearerExt then [.configureAdditionalRlcBearers] else [])
    ++ (if c.measConfig then [.storeMeasConfig] else [])
    ++ (if c.drxConfig then [.configureDrx] else [])

/-- All the actions on a complete SIB12. -/
def sib12Actions (u : SlUe) (c : Sib12Content) : List SlAction :=
  (if c.freqInfoList then communicationActions u ++ positioningActions u ++ discoveryActions u
   else []) ++ commonConfigActions c

/-- Where the values of T300, T301 and T319 come from. -/
inductive TimerSource where
  | sib12RemoteUe
  | sib1
  deriving Repr, DecidableEq

/-- An L2 U2N Remote UE takes the timers of SIB12, if SIB12 has them. A
`none` leaves the previous values in place. -/
@[req "REQ-38331-5.2.2.4.13-021" "REQ-38331-5.2.2.4.13-022"]
def timerSource (u : SlUe) (c : Sib12Content) : Option TimerSource :=
  if u.remoteUe then (if c.remoteTimers then some .sib12RemoteUe else none) else some .sib1

/-- A UE that upper layers did not configure for sidelink starts nothing. -/
theorem unconfigured_ue_starts_nothing (c : Sib12Content) :
    ∀ a ∈ sib12Actions {} c, a ∈ commonConfigActions c := by
  simp [sib12Actions, communicationActions, positioningActions, discoveryActions]

/-- SL-PRS resources of SIB23. -/
@[req "REQ-38331-5.2.2.4.25-005" "REQ-38331-5.2.2.4.25-006" "REQ-38331-5.2.2.4.25-007"
  "REQ-38331-5.2.2.4.25-008"]
def sib23Actions (u : SlUe) (posFreqInfoList : Bool) : List SlAction :=
  if posFreqInfoList then positioningActions u else []

/-! ## The other SIBs -/

/-- What the reception of a SIB hands on. -/
inductive Effect where
  | forwardHrnn
  | forwardGroupIds
  | forwardDisasterRoaming
  /-- Perform the actions of `SystemInformationBlockType21` of TS 36.331. -/
  | lteSib21
  /-- Perform the actions of `SystemInformationBlockType26` of TS 36.331. -/
  | lteSib26
  | sliceReselectionPriorities
  deriving Repr, DecidableEq

@[req "REQ-38331-5.2.2.4.11-001" "REQ-38331-5.2.2.4.11-002"]
def sib10Effects : List Effect := [.forwardHrnn]

@[req "REQ-38331-5.2.2.4.20-001" "REQ-38331-5.2.2.4.20-002"]
def sib18Effects : List Effect := [.forwardGroupIds]

@[req "REQ-38331-5.2.2.4.17-001" "REQ-38331-5.2.2.4.17-002"]
def sib15Effects : List Effect := [.forwardDisasterRoaming]

@[req "REQ-38331-5.2.2.4.14-001"]
def sib13Effects : List Effect := [.lteSib21]

@[req "REQ-38331-5.2.2.4.15-001"]
def sib14Effects : List Effect := [.lteSib26]

@[req "REQ-38331-5.2.2.4.18-001"]
def sib16Effects : List Effect := [.sliceReselectionPriorities]

/-- SIB11 with T331 running: perform 5.7.8.1a. -/
@[req "REQ-38331-5.2.2.4.12-001" "REQ-38331-5.2.2.4.12-002"]
def sib11IdleMeasurements (mode : Mode) (t331Running : Bool) : Bool :=
  sib4IdleMeasurements mode t331Running

/-! ### SIB9: time synchronisation status (5.2.2.4.10) -/

/-- The gNB identity is the `gNB-ID-Length` leftmost bits of the 36 bit cell
identity, taken from the first NPN entry in an NPN-only cell and from the first
PLMN entry otherwise. -/
@[req "REQ-38331-5.2.2.4.10-002" "REQ-38331-5.2.2.4.10-003" "REQ-38331-5.2.2.4.10-004"]
def globalGnbId (npnOnly : Bool) (npn plmn : AccessEntry) (gnbIdLength : Nat) : Nat × Nat :=
  let e := if npnOnly then npn else plmn
  (e.identity, e.cellIdentity >>> (36 - gnbIdLength))

/-- `VarTSS-Info`. -/
structure VarTssInfo where
  storedEventId : Option Nat := none
  storedGnbId : Option (Nat × Nat) := none
  deriving Repr, DecidableEq

/-- SIB9 with `eventID-TSS`: the result says whether upper layers are told that
the clock quality may have changed. -/
@[req "REQ-38331-5.2.2.4.10-005" "REQ-38331-5.2.2.4.10-006" "REQ-38331-5.2.2.4.10-007"]
def receiveEventId (s : VarTssInfo) (eventId : Nat) (gnb : Nat × Nat) : VarTssInfo × Bool :=
  if s.storedEventId = some eventId ∧ s.storedGnbId = some gnb then (s, false)
  else (⟨some eventId, some gnb⟩, true)

/-- `referenceTimeInfo` may be processed as in 5.7.1.3. -/
@[req "REQ-38331-5.2.2.4.10-001"]
def referenceTimeHandled (implemented : Bool) : Bool := implemented

/-- Receiving the same SIB9 again notifies nothing. -/
theorem same_eventId_silent (s : VarTssInfo) (e : Nat) (g : Nat × Nat) :
    (receiveEventId (receiveEventId s e g).1 e g).2 = false := by
  unfold receiveEventId
  split
  · simp [*]
  · simp

/-! ### SIB19 and SIB26 -/

/-- T430 starts from the epoch time of SIB19, for the uplink synchronisation
validity duration. -/
@[req "REQ-38331-5.2.2.4.21-001" "REQ-38331-5.2.2.4.21-002"]
def t430Expiry (mode : Mode) (epoch validity : Nat) : Option Nat :=
  match mode with
  | .connected _ => some (epoch + validity)
  | _ => none

/-- The stored SIB26 of a cell. -/
structure Sib26 where
  cell : Nat
  /-- `validSIB26-Cells`. -/
  validCells : List Nat := []
  deriving Repr

@[req "REQ-38331-5.2.2.4.28-001" "REQ-38331-5.2.2.4.28-002"]
def storeSib26 (cell : Nat) (validCells : List Nat) : Sib26 := ⟨cell, validCells⟩

/-- The stored SIB26 serves the OD-SIB1 acquisition of its own cell and of the
listed cells. -/
@[req "REQ-38331-5.2.2.4.28-003" "REQ-38331-5.2.2.4.28-004"]
def Sib26.usableFor (s : Sib26) (cell : Nat) : Bool := cell == s.cell || s.validCells.contains cell

/-! ## Examples -/

#guard sib1Barred .idle { redcap := true, rxBranches := 1 } { redcap1Rx := some true } false
#guard !sib1Barred .idle { redcap := true, rxBranches := 2 } { redcap1Rx := some true } false
#guard (receiveSib7 {} ⟨⟨1, 2⟩, 0, true⟩ 0).2 = some (⟨1, 2⟩, [⟨⟨1, 2⟩, 0, true⟩])
#guard (receiveSib7 (receiveSib7 {} ⟨⟨1, 2⟩, 1, true⟩ 0).1 ⟨⟨1, 2⟩, 0, false⟩ 1).2.isSome
#guard (receiveSib8 (receiveSib8 [] ⟨⟨1, 2⟩, 0, false⟩).1 ⟨⟨1, 2⟩, 1, true⟩).1.length = 0

end FiveGLean.TS38331.SibRx
