/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS37355.Methods

/-!
# TS 37.355 clauses 6.5.10 to 6.5.13: NR DL-TDOA, DL-AoD, Multi-RTT and AI/ML positioning

The DL-PRS data shared between methods, conditions on request fields, mutually exclusive
extensions, timing error margins and TEG information.
-/

namespace FiveGLean.TS37355.NrMethods

open FiveGLean.Spec

/-! ## Assistance data and requests -/

/-- When the assistance data of one method omits the DL-PRS data but selects DL-PRS indices, the
data is in the element of another method. -/
@[req "REQ-37355-6.5.10.1-002" "REQ-37355-6.5.11.1-002" "REQ-37355-6.5.12.1-002"]
def prsDataElsewhere (ownData selectedIndices : Bool) : Bool := !ownData && selectedIndices

/-- Request fields for which a bit of `nr-AdType` must be set. -/
structure AdType where
  dlPrs : Bool
  posCalc : Bool
  pruInfo : Bool := false
  deriving Repr, DecidableEq

@[req "REQ-37355-6.5.10.2-001"]
def perAdAllowed (t : AdType) : Bool := t.pruInfo

@[req "REQ-37355-6.5.10.2-002" "REQ-37355-6.5.11.2-001"]
def posCalcRequestAllowed (t : AdType) : Bool := t.posCalc

@[req "REQ-37355-6.5.10.2-003" "REQ-37355-6.5.10.2-004" "REQ-37355-6.5.11.2-002"
  "REQ-37355-6.5.11.2-003"]
def dlPrsRequestAllowed (t : AdType) : Bool := t.dlPrs

@[req "REQ-37355-6.5.12.2-001" "REQ-37355-6.5.12.2-002"]
def rttDlPrsRequestAllowed (t : AdType) : Bool := dlPrsRequestAllowed t

/-- The AI/ML request for expected angles comes with the assistance data request. -/
@[req "REQ-37355-6.5.13.2-001"]
def aimlExpectedAngleAllowed (assistanceDataReq : Bool) : Bool := assistanceDataReq

/-- The server says whether the target may ask for more assistance data. -/
@[req "REQ-37355-6.5.10.5-001" "REQ-37355-6.5.11.5-001" "REQ-37355-6.5.12.5-001"
  "REQ-37355-6.5.13.5-001"]
def mayRequestNrData (assistanceAvailability : Bool) : Bool := assistanceAvailability

/-! ## Mutually exclusive fields -/

/-- A base field and its extension: with the extension present the base field is absent. -/
@[req "REQ-37355-6.5.10.4-003" "REQ-37355-6.5.10.4-004" "REQ-37355-6.5.10.4-005"
  "REQ-37355-6.5.10.4-006"]
def exclusive {α β : Type} (base : Option α) (ext : Option β) : Option α × Option β :=
  if ext.isSome then (none, ext) else (base, none)

@[req "REQ-37355-6.5.10.5-002" "REQ-37355-6.5.10.5-003" "REQ-37355-6.5.12.5-004"
  "REQ-37355-6.5.12.5-009"]
def additionalPathFields {α β : Type} (paths : Option α) (pathsExt : Option β) :
    Option α × Option β := exclusive paths pathsExt

@[req "REQ-37355-6.5.11.4-002" "REQ-37355-6.5.11.4-003" "REQ-37355-6.5.11.5-003"]
def aodFields {α β : Type} (base : Option α) (ext : Option β) : Option α × Option β :=
  exclusive base ext

@[req "REQ-37355-6.5.12.4-006" "REQ-37355-6.5.12.4-007" "REQ-37355-6.5.12.4-008"
  "REQ-37355-6.5.12.4-009"]
def rttMeasurementFields {α β : Type} (base : Option α) (ext : Option β) : Option α × Option β :=
  exclusive base ext

/-- The two fields are never both present. -/
theorem exclusive_at_most_one {α β : Type} (b : Option α) (e : Option β) :
    ¬((exclusive b e).1.isSome ∧ (exclusive b e).2.isSome) := by
  cases e <;> simp [exclusive]

/-- A request for the UE transmit-receive TEG information excludes the measurement field that uses
a different receive TEG for the same DL-PRS, and asks for the TEG information. -/
structure TegRequest where
  maxPerPair : Option Nat := none
  tegRequest : Bool := false
  sameResourceDifferentTegs : Option Nat := none
  deriving Repr

@[req "REQ-37355-6.5.10.5-007" "REQ-37355-6.5.12.5-005" "REQ-37355-6.5.12.5-007"]
def TegRequest.withRequest (r : TegRequest) : TegRequest :=
  if r.maxPerPair.isSome then { r with tegRequest := true } else r

@[req "REQ-37355-6.5.12.5-006" "REQ-37355-6.5.12.5-008"]
def TegRequest.withoutOther (r : TegRequest) : TegRequest :=
  if r.maxPerPair.isSome then { r with sameResourceDifferentTegs := none } else r

/-- A request built with both rules asks for TEG information and omits the other field. -/
theorem TegRequest.rules (r : TegRequest) (h : r.maxPerPair.isSome = true) :
    r.withRequest.withoutOther.tegRequest = true ∧
      r.withRequest.withoutOther.sameResourceDifferentTegs = none := by
  simp [TegRequest.withRequest, TegRequest.withoutOther, h]

/-- With the aggregated resource information, the single resource identifiers are not given and
the identifier in the measurement element is ignored by the receiver. -/
structure ResourceReference where
  resourceId : Option Nat
  resourceSetId : Option Nat
  elementPrsId : Option Nat
  deriving Repr

@[req "REQ-37355-6.5.10.4-007" "REQ-37355-6.5.12.4-010"]
def applyAggregation (aggregated : Bool) (r : ResourceReference) : ResourceReference :=
  if aggregated then ⟨none, none, none⟩ else r

/-! ## Receive hopping and timing granularity -/

/-- A configured hopping bandwidth wider than the DL-PRS of the assistance data is taken to equal
the latter. -/
@[req "REQ-37355-6.5.10.5-004" "REQ-37355-6.5.11.5-002" "REQ-37355-6.5.12.5-010"]
def hoppingBandwidth (configured prsBandwidth : Nat) : Nat := min configured prsBandwidth

theorem hoppingBandwidth_le (c p : Nat) : hoppingBandwidth c p ≤ p := Nat.min_le_right ..

theorem hoppingBandwidth_within (c p : Nat) (h : c ≤ p) : hoppingBandwidth c p = c :=
  Nat.min_eq_left h

/-- The granularity the UE may choose, and the extended factor that replaces the plain one. -/
@[req "REQ-37355-6.5.10.5-005" "REQ-37355-6.5.10.5-006" "REQ-37355-6.5.12.5-002"
  "REQ-37355-6.5.12.5-003"]
def granularityFactor (plain ext : Option Nat) (chosen : Nat) : Nat := ext.getD (plain.getD chosen)

theorem granularityFactor_ext (a : Option Nat) (b c : Nat) :
    granularityFactor a (some b) c = b := rfl

/-! ## TEG timing error margins and report fields -/

/-- The margin assumed when a TEG identifier is given without one: the largest applicable. -/
@[req "REQ-37355-6.5.10.4-001" "REQ-37355-6.5.12.4-002" "REQ-37355-6.5.12.4-003"
  "REQ-37355-6.5.12.4-004"]
def assumedMargin (signalled : Option Nat) (values : List Nat) : Nat :=
  signalled.getD (values.foldl max 0)

theorem assumedMargin_is_max (values : List Nat) (v : Nat) (h : v ∈ values) :
    v ≤ assumedMargin none values := by
  have key : ∀ (l : List Nat) (a : Nat), a ≤ l.foldl max a ∧ ∀ x ∈ l, x ≤ l.foldl max a := by
    intro l
    induction l with
    | nil => simp
    | cons b l ih =>
      intro a
      have h := ih (max a b)
      simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
      exact ⟨Nat.le_trans (Nat.le_max_left ..) h.1,
        Nat.le_trans (Nat.le_max_right ..) h.1, h.2⟩
  simpa [assumedMargin] using (key values 0).2 v h

/-- At most eight changes of the TEG and SRS association per transmit TEG, for at most eight
TEGs. -/
@[req "REQ-37355-6.5.12.4-001"]
def maxTegSets : Nat := 8 * 8

theorem maxTegSets_value : maxTegSets = 64 := rfl

/-- A TRP identifier is used by one TRP only. -/
@[req "REQ-37355-6.5.10.4-002" "REQ-37355-6.5.11.4-001" "REQ-37355-6.5.12.4-005"]
def trpIdsDistinct (ids : List Nat) : Prop := ids.Nodup

/-- The line of sight indicator per resource exists only when the indicator choice says so. -/
@[req "REQ-37355-6.5.10.4-008" "REQ-37355-6.5.11.4-004" "REQ-37355-6.5.12.4-011"]
def perResourceIndicator {α : Type} (perResourceChosen : Bool) (indicator : α) : Option α :=
  if perResourceChosen then some indicator else none

/-! ## Capabilities -/

/-- A UE supporting additional path reporting and first path DL-PRS RSRP reports the path RSRP for
one or two additional paths. -/
@[req "REQ-37355-6.5.10.6-001" "REQ-37355-6.5.12.6-005"]
def rsrppPaths (additionalPathsReport firstPathRsrp : Bool) : List Nat :=
  if additionalPathsReport && firstPathRsrp then [1, 2] else []

/-- With the later field of the maximum number of measurements, the earlier one takes the value
8. -/
@[req "REQ-37355-6.5.11.6-001" "REQ-37355-6.5.11.6-002"]
def legacyMeasurementLimit (later : Option Nat) (value : Nat) : Nat :=
  if later.isSome then 8 else value

/-- DL-PRS and SRS may be on different frequency layers and bands. -/
@[req "REQ-37355-6.5.12.6-001" "REQ-37355-6.5.12.6-002" "REQ-37355-6.5.12.6-003"
  "REQ-37355-6.5.12.6-004"]
structure SrsAssociation where
  prsLayers : List Nat
  srsBand : Nat
  prsBand : Nat
  deriving Repr

/-- A spare field in the AI/ML capability is ignored, and the bandwidth aggregation values stay
within those of single resources. -/
@[req "REQ-37355-6.5.13.6-001"]
def aimlCapability {α : Type} (value : α) (_spare : Option Nat) : α := value

@[req "REQ-37355-6.5.13.6-002" "REQ-37355-6.5.13.6-003"]
def aimlAggregationWithinSingle (n nSingle t tSingle perSlot perSlotSingle : Nat) : Bool :=
  NrCommon.aggregationWithinSingle n nSingle t tSingle perSlot perSlotSingle

end FiveGLean.TS37355.NrMethods
