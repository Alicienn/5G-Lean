/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.413 clause 9.3: descriptive and recommendation sentences as definitions and properties

The nine sentences of clause 9.3 that state a permission or a recommendation about the
meaning of an IE rather than a rule on the message are encoded here as executable
definitions with proved properties:

* Emergency Area ID: an area may cover several cells and is defined by the operator (9.3.1.48);
* Last Visited (PS)Cell Information: cell specific information in a choice (9.3.1.96, 9.3.1.235);
* AMF Name and AIOTF Name: human readable `PrintableString` / `VisibleString` names (9.3.3.21, 9.3.3.76);
* Cell Capacity Class Value and Capacity Value: linear scales (9.3.1.198, 9.3.1.199);
* Communication Service Type: selects the service whose QoE is collected (9.3.1.224).

The linear scales are one reading of "linear relation" chosen in this model (see `docs/FROM_MEMORY.md`).
-/

namespace FiveGLean.TS38413.Descriptive

open FiveGLean.Spec

/-! ## Emergency Area ID (9.3.1.48) -/

/-- Emergency Area ID: `OCTET STRING (SIZE(3))`. -/
structure EmergencyAreaId where
  /-- The three octets. -/
  octets : List UInt8
  /-- The size constraint. -/
  size3 : octets.length = 3
  deriving Repr

/-- An operator-defined emergency area map: each cell (a cell identity) belongs to the
area chosen by the operator. -/
def EmergencyAreaMap (Cell : Type) := Cell → List UInt8

/-- The cells of an area. -/
def cellsOfArea {Cell : Type} [DecidableEq (List UInt8)] (cells : List Cell)
    (m : EmergencyAreaMap Cell) (a : List UInt8) : List Cell :=
  cells.filter (fun c => decide (m c = a))

/-- An Emergency Area ID may consist of several cells; the grouping is the operator's choice. -/
@[req "REQ-38413-9.3.1.48-001"]
theorem emergency_area_many_cells :
    ∃ (m : EmergencyAreaMap Nat), (cellsOfArea [1, 2, 3] m [0, 0, 1]).length = 3 :=
  ⟨fun _ => [0, 0, 1], by decide⟩

/-! ## Last Visited Cell Information (9.3.1.96, 9.3.1.235) -/

/-- Cell specific information of a last visited cell: opaque octets defined by the
specification of the radio technology. -/
inductive LastVisitedCell where
  /-- NG-RAN cell information. -/
  | ngRan (info : List UInt8)
  /-- E-UTRAN cell information. -/
  | eUtran (info : List UInt8)
  /-- UTRAN cell information. -/
  | utran (info : List UInt8)
  /-- GERAN cell information. -/
  | geran (info : List UInt8)
  deriving DecidableEq, Repr

/-- The cell specific content. -/
def LastVisitedCell.content : LastVisitedCell → List UInt8
  | .ngRan i | .eUtran i | .utran i | .geran i => i

/-- Last Visited Cell Information may contain cell specific information of any of the four kinds. -/
@[req "REQ-38413-9.3.1.96-001"]
theorem last_visited_cell_specific (i : List UInt8) :
    (LastVisitedCell.ngRan i).content = i ∧ (LastVisitedCell.eUtran i).content = i ∧
    (LastVisitedCell.utran i).content = i ∧ (LastVisitedCell.geran i).content = i :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Last Visited PSCell Information: the PSCell identity (when SCG resources are configured) and
optional cell specific information. -/
structure LastVisitedPSCell where
  /-- Cell specific information, when present. -/
  cellSpecific : Option (List UInt8)
  deriving DecidableEq, Repr

/-- The Last Visited PSCell Information may carry cell specific information, but need not. -/
@[req "REQ-38413-9.3.1.235-001"]
theorem last_visited_pscell_optional :
    (LastVisitedPSCell.mk none).cellSpecific = none ∧
    ∀ i, (LastVisitedPSCell.mk (some i)).cellSpecific = some i :=
  ⟨rfl, fun _ => rfl⟩

/-! ## Human readable AMF and AIOTF names (9.3.3.21, 9.3.3.76) -/

/-- A printable ASCII character (`PrintableString` alphabet of X.680: letters, digits, space and
`' ( ) + , - . / : = ?`). -/
def isPrintableChar (c : Char) : Bool :=
  c.isAlphanum && c.toNat < 128 || [' ', '\'', '(', ')', '+', ',', '-', '.', '/', ':', '=', '?'].contains c

/-- An AMF Name: `PrintableString (SIZE(1..150, ...))`, root part. -/
def validAmfName (n : String) : Bool :=
  1 ≤ n.length && n.length ≤ 150 && n.toList.all isPrintableChar

/-- The name an operator shows for an AMF: the name itself. -/
def amfDisplayName (n : String) : Option String := if validAmfName n then some n else none

/-- An AMF Name identifies the AMF and may be used as its human readable name unchanged. -/
@[req "REQ-38413-9.3.3.21-001"]
theorem amf_name_human_readable (n : String) (h : validAmfName n = true) :
    amfDisplayName n = some n := by simp [amfDisplayName, h]

/-- An AIOTF name: `VisibleString (SIZE(1..150))` or `UTF8String (SIZE(1..150))`, both optional. -/
structure AiotfName where
  /-- Visible string form. -/
  visible : Option String := none
  /-- UTF-8 form. -/
  utf8 : Option String := none
  deriving DecidableEq, Repr

/-- The human readable AIOTF name: the UTF-8 form if present, else the visible form. -/
def AiotfName.display (n : AiotfName) : Option String := n.utf8.orElse (fun _ => n.visible)

/-- The AIOTF name may be used as a human readable name. -/
@[req "REQ-38413-9.3.3.76-001"]
theorem aiotf_name_human_readable (s : String) :
    ({ visible := some s } : AiotfName).display = some s ∧
    ({ utf8 := some s } : AiotfName).display = some s := ⟨rfl, rfl⟩

/-! ## Linear scales (9.3.1.198, 9.3.1.199) -/

/-- Cell Capacity Class Value: `1` for the minimum capacity, `100` for the maximum, and a linear
relation in between. -/
def capacityClassValue (minCap maxCap cap : Nat) : Nat :=
  if maxCap ≤ minCap then 1 else 1 + 99 * (min (max cap minCap) maxCap - minCap) / (maxCap - minCap)

/-- The class value is in `1..100`, equals `1` at the minimum capacity and `100` at the maximum,
and is monotone in the capacity. -/
@[req "REQ-38413-9.3.1.198-001"]
theorem capacityClass_scale (minCap maxCap : Nat) (h : minCap < maxCap) :
    capacityClassValue minCap maxCap minCap = 1 ∧ capacityClassValue minCap maxCap maxCap = 100 := by
  have h1 : ¬ maxCap ≤ minCap := by omega
  have e : 99 * (maxCap - minCap) / (maxCap - minCap) = 99 :=
    Nat.mul_div_cancel _ (by omega)
  simp [capacityClassValue, h1, Nat.le_of_lt h, e]

/-- Monotonicity of the class value. -/
@[req "REQ-38413-9.3.1.198-001"]
theorem capacityClass_mono (minCap maxCap a b : Nat) (hab : a ≤ b) :
    capacityClassValue minCap maxCap a ≤ capacityClassValue minCap maxCap b := by
  unfold capacityClassValue
  split
  · exact Nat.le_refl _
  · have : min (max a minCap) maxCap ≤ min (max b minCap) maxCap := by omega
    have h2 : min (max a minCap) maxCap - minCap ≤ min (max b minCap) maxCap - minCap := by omega
    have := Nat.div_le_div_right (c := maxCap - minCap) (Nat.mul_le_mul_left 99 h2)
    omega

/-- Capacity Value: share of the E-UTRAN resources still available, on a linear `0..100` scale,
after the minimum resources of existing services are reserved. -/
def capacityValue (total reserved used : Nat) : Nat :=
  if total = 0 then 0 else 100 * (total - min total (reserved + used)) / total

/-- `0` when nothing is available, `100` when everything is available (no reservation, no use). -/
@[req "REQ-38413-9.3.1.199-001" "REQ-38413-9.3.1.199-002"]
theorem capacityValue_scale (total : Nat) (h : 0 < total) :
    capacityValue total 0 0 = 100 ∧ capacityValue total total 0 = 0 := by
  have e : 100 * total / total = 100 := Nat.mul_div_cancel _ h
  simp [capacityValue, Nat.pos_iff_ne_zero.mp h, e]

/-- More reserved resources never increase the reported capacity. -/
@[req "REQ-38413-9.3.1.199-001"]
theorem capacityValue_antitone (total r r' u : Nat) (h : r ≤ r') :
    capacityValue total r' u ≤ capacityValue total r u := by
  unfold capacityValue
  split
  · exact Nat.le_refl _
  · have : total - min total (r + u) ≥ total - min total (r' + u) := by omega
    exact Nat.div_le_div_right (Nat.mul_le_mul_left 100 this)

/-! ## Communication Service Type (9.3.1.224) -/

/-- Communication Service Type of the QoE configuration. -/
inductive CommServiceType where
  /-- MBS broadcast. -/
  | mbsBroadcast
  /-- MBS multicast. -/
  | mbsMulticast
  /-- Unicast. -/
  | unicast
  deriving DecidableEq, Repr

/-- The kind of service a QoE measurement report is about. -/
abbrev ServiceKind := CommServiceType

/-- QoE measurement collection is performed for a service exactly when its kind is the type
indicated by the IE. -/
@[req "REQ-38413-9.3.1.224-002"]
def qoeCollected (indicated : CommServiceType) (service : ServiceKind) : Bool :=
  decide (indicated = service)

/-- Exactly one communication service type is collected for a given indication. -/
@[req "REQ-38413-9.3.1.224-002"]
theorem qoeCollected_unique (t s : CommServiceType) : qoeCollected t s = true ↔ t = s := by
  simp [qoeCollected]

end FiveGLean.TS38413.Descriptive
