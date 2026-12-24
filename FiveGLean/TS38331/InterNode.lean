/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 11 and annexes C and D: inter-node messages and early
implementation

What the nodes put in the inter-node messages, the compulsory information of
a handover preparation, and what a UE comprehends of the transfer syntax.
-/

namespace FiveGLean.TS38331.InterNode

open FiveGLean.Spec

/-! ## Fields of the inter-node messages (11.2.2) -/

/-- What the SN sends to the MN in this field: the band combination and feature
set it now selects for the SCG, whenever either differs from the previous
selection, also when `allowedBC-ListMRDC` allows the new one; `none` when the
selection is unchanged. -/
@[req "REQ-38331-11.2.2-003"]
def informedSelection (old new : Nat × Nat) : Option (Nat × Nat) :=
  if old = new then none else some new

#guard informedSelection (1, 2) (1, 3) = some (1, 3)
#guard informedSelection (1, 2) (1, 2) = none

theorem unchanged_selection_not_informed (s : Nat × Nat) : informedSelection s s = none := by
  simp [informedSelection]

/-- The power headrooms reported, each with the SRS resource set it is
associated with: two when two PHRs are enabled, one per set, else one that is
tied to none. -/
@[req "REQ-38331-11.2.2-004" "REQ-38331-11.2.2-009"]
def powerHeadrooms (twoPhr : Bool) : List (Option Nat) :=
  if twoPhr then [some 0, some 1] else [none]

/-- The `measResultPerMOList` with one entry without any optional field, which
a sender with no measurement result may send. With results there is no such
list. -/
@[req "REQ-38331-11.2.2-006"]
def emptyEntryList {α : Type} (available : List α) : Option (List (Option α)) :=
  if available.isEmpty then some [none] else none

/-- The per-band fields of `UERadioPagingInformation` that are included. -/
structure PagingRxIncluded where
  oneRxRedCapPerBand : Bool := false
  twoRxRedCapPerBand : Bool := false
  oneRxERedCapPerBand : Bool := false
  twoRxERedCapPerBand : Bool := false
  twoRxXrPerBand : Bool := false
  deriving Repr, DecidableEq

/-- The fields that a per-band field supersedes. -/
inductive LegacyRxField where
  /-- `numberOfRxRedCap-r17` -/
  | numberOfRxRedCap
  /-- `numberOfRxERedCap-r18` -/
  | numberOfRxERedCap
  /-- `supportOf2RxXR-r18` -/
  | supportOf2RxXr
  deriving Repr, DecidableEq

/-- Whether the receiving gNB may ignore one of the older fields. -/
@[req "REQ-38331-11.2.2-010" "REQ-38331-11.2.2-011" "REQ-38331-11.2.2-012"
  "REQ-38331-11.2.2-013"]
def mayIgnore (p : PagingRxIncluded) : LegacyRxField → Bool
  | .numberOfRxRedCap => p.oneRxRedCapPerBand || p.twoRxRedCapPerBand
  | .numberOfRxERedCap => p.oneRxERedCapPerBand || p.twoRxERedCapPerBand
  | .supportOf2RxXr => p.twoRxXrPerBand

/-- With `twoRxXR-PerBand` included, `supportOf2RxXR-r18` may be ignored. -/
@[req "REQ-38331-11.2.2-014"]
theorem xr_per_band_supersedes (p : PagingRxIncluded) (h : p.twoRxXrPerBand = true) :
    mayIgnore p .supportOf2RxXr = true := h

/-! ## Compulsory information of a handover (11.2.3) -/

structure FieldValue where
  name : String
  value : Nat
  deriving Repr, DecidableEq

/-- The fields that the source may leave out when it did not receive the latest
configuration from the source SN. -/
def omissibleSnFields : List String :=
  ["sourceSCG-NR-Config", "sourceSCG-EUTRA-Config", "sourceRB-SN-Config"]

/-- Every field of the current AS configuration is sent, whatever its need code
or condition; only the SN containers may be left out, and only when the source
did not receive the latest configuration from the source SN. -/
@[req "REQ-38331-11.2.3-001" "REQ-38331-11.2.3-002"]
def handoverContentValid (current sent : List FieldValue) (hasLatestSnConfig : Bool) : Bool :=
  current.all fun f => sent.contains f || (omissibleSnFields.contains f.name && !hasLatestSnConfig)

theorem complete_content_needs_nothing_omitted (c : List FieldValue) (h : Bool) :
    handoverContentValid c c h = true := by
  simp only [handoverContentValid, List.all_eq_true, Bool.or_eq_true]
  intro f hf
  exact Or.inl (List.contains_iff_mem.mpr hf)

/-- In the `CG-Config` and `CG-ConfigInfo` containers sent upon a change of SN,
every field of the current AS configuration is sent, unless its field
description states otherwise. -/
@[req "REQ-38331-11.2.3-003"]
def snChangeContentValid (current sent : List FieldValue) (statedOtherwise : List String) : Bool :=
  current.all fun f => sent.contains f || statedOtherwise.contains f.name

/-- The fields the sender includes: every changed listed field (what each one
then carries is `listedFieldContent`), and every other field with its value, even
unchanged, unless something else is stated for it. -/
@[req "REQ-38331-11.2.3-005"]
def interNodeContent (listed changed all : List FieldValue) (statedOtherwise : List String) :
    List FieldValue :=
  listed.filter changed.contains
    ++ all.filter fun f => !listed.contains f && !statedOtherwise.contains f.name

/-- What the MN or SN puts in a listed field of `CG-Config` or `CG-ConfigInfo`.
`previous` and `current` are the whole configuration covered by the field, as the
previous inter-node message gave it and as it is now. A changed configuration is
always signalled, as the whole current configuration unless the field description
states otherwise (`stated`: what the field then carries instead). An unchanged one
may be left out (`sendUnchanged` is the sender's choice). -/
@[req "REQ-38331-11.2.3-004"]
def listedFieldContent {α : Type} [DecidableEq α] (previous current : α) (stated : Option α)
    (sendUnchanged : Bool) : Option α :=
  if current = previous ∧ sendUnchanged = false then none else some (stated.getD current)

-- A change is signalled as the whole configuration, not as the changed entry.
#guard listedFieldContent [1, 2] [1, 3] none false = some [1, 3]
#guard listedFieldContent [1, 2] [1, 3] (some [3]) false = some [3]
#guard listedFieldContent [1, 2] [1, 2] none false = none

/-! ## Change requests and early implementation (annexes C, D) -/

/-- A feature implemented early, of a later release than the indicated one. -/
structure EarlyFeature where
  release : Nat
  feature : Nat
  /-- The system information block holding its non-critical extension. -/
  sib : Option Nat := none
  deriving Repr, DecidableEq

structure Early where
  /-- The release the UE indicates in `accessStratumRelease`. -/
  release : Nat
  early : List EarlyFeature := []
  deriving Repr, DecidableEq

/-- A part of the transfer syntax: its release and the feature it is for, or
whether it says that extensions are absent. -/
structure Part where
  release : Nat
  feature : Nat
  indicatesAbsence : Bool := false
  deriving Repr, DecidableEq

/-- The parts of the transfer syntax comprehended: all of the indicated release;
of a later one, those of the features implemented early; and those that indicate
the absence of extensions up to the release of an early feature. -/
@[req "REQ-38331-D-001" "REQ-38331-D-002" "REQ-38331-D-006" "REQ-38331-D-007"]
def comprehends (u : Early) (p : Part) : Bool :=
  decide (p.release ≤ u.release)
    || (u.early.any fun f => f.release == p.release && f.feature == p.feature)
    || (p.indicatesAbsence && u.early.any fun f => decide (p.release ≤ f.release))

theorem indicated_release_comprehended (u : Early) (p : Part) (h : p.release ≤ u.release) :
    comprehends u p = true := by
  simp [comprehends, h]

/-- The features that a UE supports configuration of when an early implemented
feature needs a critically extended field: all it supports that have a sub-field
in the extension. -/
@[req "REQ-38331-D-003" "REQ-38331-D-004"]
def configurableUnderExtension (ueSupports extensionSubFields : List Nat) : List Nat :=
  extensionSubFields.filter ueSupports.contains

/-- The release whose version of a feature the network assumes under such an
extension: that of `accessStratumRelease` for a modified feature. -/
@[req "REQ-38331-D-005"]
def assumedFeatureRelease (modified : Bool) (indicated early : Nat) : Nat :=
  if modified then indicated else early

/-- A SIB with fields of an early implemented non-critical extension may hold
other extensions introduced after the indicated release: the UE comprehends
these intermediate fields too, up to the release of the early feature. -/
@[req "REQ-38331-D-009"]
def comprehendsSystemInformationField (u : Early) (sib fieldRelease : Nat) : Bool :=
  decide (fieldRelease ≤ u.release)
    || u.early.any fun f => f.sib == some sib && decide (fieldRelease ≤ f.release)

/-! ## Examples -/

#guard mayIgnore { twoRxERedCapPerBand := true } .numberOfRxERedCap
#guard mayIgnore { twoRxERedCapPerBand := true } .numberOfRxRedCap = false
#guard comprehends ⟨15, [⟨16, 1, none⟩]⟩ ⟨16, 2, false⟩ = false
#guard comprehends ⟨15, [⟨17, 1, none⟩]⟩ ⟨16, 2, true⟩
#guard comprehendsSystemInformationField ⟨15, [⟨17, 1, some 1⟩]⟩ 1 16

end FiveGLean.TS38331.InterNode
