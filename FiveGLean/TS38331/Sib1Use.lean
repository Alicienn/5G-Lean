/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 5.2.2.4.2: using SIB1

What the UE does with SIB1: in connected mode it only refreshes what upper
layers need, otherwise it checks that it can use the cell's band and bandwidth,
applies the common configuration, gathers the other system information and
picks the emission mask and maximum power.
-/

namespace FiveGLean.TS38331.Sib1Use

open FiveGLean.Spec

/-! ## Connected mode -/

structure Info where
  cellIdentity : Nat
  trackingAreaCode : Option Nat := none
  trackingAreaList : Option (List Nat) := none
  posSibMapping : Bool := false
  deriving Repr, DecidableEq

inductive Act where
  | forward (what : String)
  | apply (what : String)
  | useStored (what : String)
  | acquire (what : String)
  | request (what : String)
  | barred (reselectionNotAllowed : Bool)
  | initiate (procedure : String)
  deriving Repr, DecidableEq

@[req "REQ-38331-5.2.2.4.2-025" "REQ-38331-5.2.2.4.2-026" "REQ-38331-5.2.2.4.2-027"
  "REQ-38331-5.2.2.4.2-028"]
def forwarded (i : Info) : List Act :=
  .forward "cellIdentity"
    :: (if i.trackingAreaCode.isSome then [.forward "trackingAreaCode"] else [])
    ++ (if i.trackingAreaList.isSome then [.forward "trackingAreaList"] else [])
    ++ (if i.posSibMapping then [.forward "posSIB-MappingInfo"] else [])

/-- A connected UE ignores the band list and only forwards identities, applies
the common configuration and gets the SIBs it needs. -/
@[req "REQ-38331-5.2.2.4.2-024" "REQ-38331-5.2.2.4.2-029"]
def connected (i : Info) (required stored : List String) : List Act :=
  forwarded i ++ [.apply "servingCellConfigCommon"]
    ++ required.map fun s => if stored.contains s then .useStored s else .acquire s

@[req "REQ-38331-5.2.2.4.2-030" "REQ-38331-5.2.2.4.2-031"]
theorem required_sib_stored_or_acquired (i : Info) (req stored : List String) (s : String)
    (h : s ∈ req) : .useStored s ∈ connected i req stored ∨
      .acquire s ∈ connected i req stored := by
  cases k : stored.contains s
  · refine .inr (List.mem_append_right _ (List.mem_map.mpr ⟨s, h, ?_⟩))
    simp only [k, Bool.false_eq_true, ite_false]
  · refine .inl (List.mem_append_right _ (List.mem_map.mpr ⟨s, h, ?_⟩))
    simp only [k, ite_true]

/-! ## Band and bandwidth support -/

/-- A supported channel bandwidth that fits the carrier and covers the initial
bandwidth part, in resource blocks. -/
def usableBandwidth (supported : List Nat) (carrier bwp : Nat) : Option Nat :=
  (supported.filter fun b => b ≤ carrier && bwp ≤ b).max?

@[req "REQ-38331-5.2.2.4.2-032" "REQ-38331-5.2.2.4.2-033" "REQ-38331-5.2.2.4.2-034"
  "REQ-38331-5.2.2.4.2-035"]
def bandwidthsSupported (ulSupported dlSupported : List Nat) (ulCarrier ulBwp dlCarrier
    dlBwp : Nat) : Bool :=
  (usableBandwidth ulSupported ulCarrier ulBwp).isSome &&
    (usableBandwidth dlSupported dlCarrier dlBwp).isSome

/-- The uplink and downlink channel bandwidths applied. -/
@[req "REQ-38331-5.2.2.4.2-044" "REQ-38331-5.2.2.4.2-047"]
def appliedBandwidths (ulSupported dlSupported : List Nat) (ulCarrier ulBwp dlCarrier
    dlBwp : Nat) : Option Nat × Option Nat :=
  (usableBandwidth ulSupported ulCarrier ulBwp, usableBandwidth dlSupported dlCarrier dlBwp)

@[req "REQ-38331-5.2.2.4.2-045" "REQ-38331-5.2.2.4.2-046" "REQ-38331-5.2.2.4.2-048"
  "REQ-38331-5.2.2.4.2-049"]
theorem chosen_bandwidth_fits (s : List Nat) (c w b : Nat)
    (h : usableBandwidth s c w = some b) : b ≤ c ∧ w ≤ b := by
  unfold usableBandwidth at h
  have m := List.max?_mem h
  have p := (List.mem_filter.mp m).2
  simpa using p

theorem chosen_bandwidth_supported (s : List Nat) (c w b : Nat)
    (h : usableBandwidth s c w = some b) : b ∈ s := by
  unfold usableBandwidth at h
  exact (List.mem_filter.mp (List.max?_mem h)).1

/-! ## Cells without tracking area or support -/

structure Cell where
  trackingArea : Bool := true
  iabMt : Bool := false
  mobileIab : Bool := false
  iabSupport : Bool := false
  mobileIabSupport : Bool := false
  ncrMt : Bool := false
  ncrSupport : Bool := false
  deriving Repr, DecidableEq

/-- Whether the UE considers the cell barred. -/
@[req "REQ-38331-5.2.2.4.2-036" "REQ-38331-5.2.2.4.2-038" "REQ-38331-5.2.2.4.2-040"
  "REQ-38331-5.2.2.4.2-042"]
def barred (c : Cell) : Bool :=
  !c.trackingArea || (c.iabMt && !c.mobileIab && !c.iabSupport) || (c.ncrMt && !c.ncrSupport)
    || (c.mobileIab && !c.mobileIabSupport)

/-- From a barred cell, reselection goes to other cells of the frequency. -/
@[req "REQ-38331-5.2.2.4.2-037" "REQ-38331-5.2.2.4.2-039" "REQ-38331-5.2.2.4.2-041"
  "REQ-38331-5.2.2.4.2-043"]
def reselectionAfterBarring (c : Cell) : Option String :=
  if barred c then some "other cells on the same frequency" else none

theorem plain_ue_needs_tracking_area (t : Bool) : barred { trackingArea := t } = !t := by
  cases t <;> rfl

/-! ## Frequency band selection -/

structure Band where
  band : Nat
  uePresent : Bool
  emissionSupported : Bool
  aerialPmax : Bool := false
  aerialEmissionSupported : Bool := false
  deriving Repr, DecidableEq

/-- An aerial UE first looks for a band with its own emission list, then for
one whose terrestrial emission values it supports. -/
@[req "REQ-38331-5.2.2.4.2-050" "REQ-38331-5.2.2.4.2-051"]
def aerialBand (list : List Band) : Option Band :=
  (list.find? fun b => b.uePresent && b.aerialPmax && b.aerialEmissionSupported).orElse fun _ =>
    list.find? fun b => b.uePresent && !b.aerialPmax && b.emissionSupported

@[req "REQ-38331-5.2.2.4.2-054"]
def terrestrialBand (list : List Band) : Option Band :=
  list.find? fun b => b.uePresent && b.emissionSupported

inductive Selection where
  | band (b : Band)
  | barredNotAllowed
  deriving Repr, DecidableEq

/-- An aerial UE whose cell lists aerial bands it cannot use treats the cell as
barred with intra-frequency reselection not allowed. -/
@[req "REQ-38331-5.2.2.4.2-052" "REQ-38331-5.2.2.4.2-053"]
def select (aerial : Bool) (aerialList plmnList : List Band) : Selection :=
  if aerial && !aerialList.isEmpty then
    (aerialBand aerialList).elim .barredNotAllowed .band
  else (terrestrialBand plmnList).elim .barredNotAllowed .band

theorem selected_band_supported (l : List Band) (b : Band) (h : terrestrialBand l = some b) :
    b.uePresent = true ∧ b.emissionSupported = true := by
  have := List.find?_some h
  simpa using this

/-! ## Unusable cell -/

@[req "REQ-38331-5.2.2.4.2-087" "REQ-38331-5.2.2.4.2-088"]
def unsupportedCell : Act := .barred true

/-! ## Forwarding, resumption and configuration -/

structure Camp where
  inactive : Bool := false
  triggersUpperLayers : Bool := false
  inRna : Bool := true
  multicast : Bool := false
  sib24Missing : Bool := false
  ptmMissing : Bool := false
  emergency : Bool := false
  eCall : Bool := false
  uacSelection : Option Char := none
  snpnMode : Bool := false
  snpnAccess : List Nat := []
  deriving Repr, DecidableEq

@[req "REQ-38331-5.2.2.4.2-055" "REQ-38331-5.2.2.4.2-056" "REQ-38331-5.2.2.4.2-057"
  "REQ-38331-5.2.2.4.2-059"]
def identities (i : Info) : List Act := forwarded i ++ [.forward "PLMN or SNPN identity"]

@[req "REQ-38331-5.2.2.4.2-058"]
theorem pos_sib_mapping_forwarded (i : Info) (h : i.posSibMapping = true) :
    .forward "posSIB-MappingInfo" ∈ identities i := by
  simp [identities, forwarded, h]

/-- An inactive UE outside its notification area updates it, and one that has
lost multicast resumes. -/
@[req "REQ-38331-5.2.2.4.2-060" "REQ-38331-5.2.2.4.2-061"]
def inactiveActions (c : Camp) : List Act :=
  (if c.inactive && !c.triggersUpperLayers && !c.inRna then [.initiate "RNA update (5.3.13.8)"]
    else [])
    ++ (if c.inactive && c.multicast && (c.sib24Missing || c.ptmMissing) then
      [.initiate "resume for multicast (5.3.13.1d)"] else [])

theorem connected_has_no_rna_update (c : Camp) (h : c.inactive = false) :
    inactiveActions c = [] := by
  simp [inactiveActions, h]

@[req "REQ-38331-5.2.2.4.2-062" "REQ-38331-5.2.2.4.2-063" "REQ-38331-5.2.2.4.2-064"
  "REQ-38331-5.2.2.4.2-065"]
def serviceIndications (c : Camp) : List Act :=
  (if c.emergency then [.forward "ims-EmergencySupport"] else [])
    ++ (if c.eCall then [.forward "eCallOverIMS-Support"] else [])
    ++ (match c.uacSelection with
      | some x => if x = 'a' || x = 'b' || x = 'c' then
          [.forward "access category 1 selection info"] else []
      | none => [])
    ++ (if c.snpnMode then c.snpnAccess.map fun n => .forward s!"SNPN-AccessInfo {n}" else [])

@[req "REQ-38331-5.2.2.4.2-066" "REQ-38331-5.2.2.4.2-067"]
def commonConfiguration : List Act :=
  [.apply "servingCellConfigCommon", .apply "PCCH configuration (9.1.1.3)"]

/-! ## Other system information -/

structure Si where
  name : String
  stored : Bool
  broadcasting : Bool
  positioning : Bool := false
  deriving Repr, DecidableEq

/-- A stored copy is used; otherwise the SI message is read if broadcast and
requested if not. Positioning SIBs have their own request procedure. -/
@[req "REQ-38331-5.2.2.4.2-068" "REQ-38331-5.2.2.4.2-069" "REQ-38331-5.2.2.4.2-070"
  "REQ-38331-5.2.2.4.2-071"]
def obtain (s : Si) : Act :=
  if s.stored then .useStored s.name
  else if s.broadcasting then .acquire s!"SI message with {s.name} (5.2.2.3.2)"
  else .request (s.name ++ (if s.positioning then " (5.2.2.3.3a)" else " (5.2.2.3.3)"))

@[req "REQ-38331-5.2.2.4.2-072" "REQ-38331-5.2.2.4.2-073"]
theorem request_only_when_not_broadcast (s : Si) (n : String) (h : obtain s = .request n) :
    s.stored = false ∧ s.broadcasting = false := by
  obtain ⟨_, a, b, _⟩ := s
  cases a <;> cases b <;> simp_all [obtain]

/-! ## Emission and power -/

structure Emission where
  values : List Nat
  supported : List Nat
  deriving Repr, DecidableEq

/-- The first listed emission value the UE supports. -/
@[req "REQ-38331-5.2.2.4.2-074" "REQ-38331-5.2.2.4.2-075"]
def firstSupported (e : Emission) : Option Nat := e.values.find? e.supported.contains

@[req "REQ-38331-5.2.2.4.2-076" "REQ-38331-5.2.2.4.2-077"]
def maxPower (additionalPmax : Option Int) (pMax : Int) : Int := additionalPmax.getD pMax

structure Sul where
  present : Bool := false
  bandSupported : Bool := false
  emissionSupported : Bool := false
  duplexOk : Bool := true
  supportedBandwidths : List Nat := []
  carrier : Nat := 0
  bwp : Nat := 0
  deriving Repr, DecidableEq

@[req "REQ-38331-5.2.2.4.2-078" "REQ-38331-5.2.2.4.2-079" "REQ-38331-5.2.2.4.2-080"
  "REQ-38331-5.2.2.4.2-081"]
def sulConfigured (s : Sul) : Bool :=
  s.present && s.bandSupported && s.emissionSupported && s.duplexOk
    && (usableBandwidth s.supportedBandwidths s.carrier s.bwp).isSome

@[req "REQ-38331-5.2.2.4.2-082" "REQ-38331-5.2.2.4.2-083"]
theorem sul_bandwidth_fits (s : Sul) (b : Nat)
    (h : usableBandwidth s.supportedBandwidths s.carrier s.bwp = some b) :
    b ≤ s.carrier ∧ s.bwp ≤ b :=
  chosen_bandwidth_fits _ _ _ _ h

@[req "REQ-38331-5.2.2.4.2-084" "REQ-38331-5.2.2.4.2-085" "REQ-38331-5.2.2.4.2-086"]
def sulEmissionAndPower (e : Emission) (additionalPmax : Option Int) (pMax : Int) :
    Option Nat × Int :=
  (firstSupported e, maxPower additionalPmax pMax)

/-! ## Examples -/

#guard usableBandwidth [52, 106, 273] 133 51 = some 106
#guard select true [⟨78, true, false, false, false⟩] [] = .barredNotAllowed
#guard obtain { name := "SIB19", stored := false, broadcasting := false } =
  .request "SIB19 (5.2.2.3.3)"
#guard maxPower none 23 = 23

end FiveGLean.TS38331.Sib1Use
