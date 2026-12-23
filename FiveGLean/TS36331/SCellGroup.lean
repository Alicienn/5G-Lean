/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36331.SCell

/-!
# TS 36.331 clauses 5.3.10.3 to 5.3.10.3e: SCell groups, the PSCell and the
secondary RLC bearers

SCell addition and release are in `SCell.lean`. Here: the groups that share a
common configuration, the PSCell, the triggered cell lists and the RLC bearers
of NE-DC and of duplication.
-/

namespace FiveGLean.TS36331.SCellGroup

open SCell

/-- A re-establishment or a resumption releases all SCells. -/
@[req "REQ-36331-5.3.10.3-090" "REQ-36331-5.3.10.3-091"]
def releaseAll (cells : List SCell) : List SCell :=
  release cells (cells.map (·.index))

theorem releaseAll_empty (cells : List SCell) : releaseAll cells = [] := by
  unfold releaseAll release
  rw [List.filter_eq_nil_iff]
  intro c h
  have : c.index ∈ cells.map (·.index) := List.mem_map.mpr ⟨c, h, rfl⟩
  rw [List.contains_iff_mem.mpr this]
  decide

/-- The PSCell: its identity and dedicated configuration. -/
structure PSCell where
  identity : Nat
  dedicated : Nat
  activated : Bool
  deriving Repr, DecidableEq

/-- Addition uses the common and dedicated configurations and activates the
cell; modification changes the dedicated one. -/
@[req "REQ-36331-5.3.10.3-103" "REQ-36331-5.3.10.3-104" "REQ-36331-5.3.10.3-105"]
def psCellAddMod (current : Option PSCell) (identity dedicated : Nat) : PSCell :=
  match current with
  | none => ⟨identity, dedicated, true⟩
  | some p => { p with dedicated := dedicated }

/-- A newly added PSCell is activated. -/
theorem psCell_added_active (i d : Nat) : (psCellAddMod none i d).activated = true := rfl

/-- A measurement object's triggered cells after an SCell addition: the added
cell leaves them when SCells do not apply to the measurement. -/
@[req "REQ-36331-5.3.10.3-097"]
def pruneTriggered (scellsApply : Bool) (added : Nat) (triggered : List Nat) : List Nat :=
  if scellsApply then triggered else triggered.filter (· != added)

theorem pruned (a : Nat) (t : List Nat) : a ∉ pruneTriggered false a t := by
  simp [pruneTriggered]

/-- Membership of SCells in groups: which group, and whether the group has a
common configuration. -/
structure Member where
  index : Nat
  group : Option Nat := none
  /-- Parameters configured for the SCell itself. -/
  own : List Nat := []
  /-- Parameters taken from the group common configuration. -/
  fromGroup : List Nat := []
  deriving Repr, DecidableEq

/-- Apply the group common configuration to the parameters the SCell does not
configure itself. -/
@[req "REQ-36331-5.3.10.3-115" "REQ-36331-5.3.10.3-116" "REQ-36331-5.3.10.3-118"]
def applyCommon (common : List Nat) (m : Member) : Member :=
  { m with fromGroup := common.filter fun p => !m.own.contains p }

/-- The group configuration never overrides an SCell's own parameter. -/
theorem own_kept (common : List Nat) (m : Member) (p : Nat) (h : p ∈ m.own) :
    p ∉ (applyCommon common m).fromGroup := by
  simp [applyCommon, h]

/-- Leave a group: its common configuration no longer applies. -/
@[req "REQ-36331-5.3.10.3-107" "REQ-36331-5.3.10.3-108" "REQ-36331-5.3.10.3-112"
  "REQ-36331-5.3.10.3-113"]
def leave (m : Member) : Member := { m with group := none, fromGroup := [] }

/-- Join a group and apply its common configuration. -/
@[req "REQ-36331-5.3.10.3-114" "REQ-36331-5.3.10.3-117"]
def join (g : Nat) (common : List Nat) (m : Member) : Member :=
  applyCommon common { m with group := some g }

/-- Release of the listed groups. -/
@[req "REQ-36331-5.3.10.3-109"]
def releaseGroups (groups : List Nat) (cells : List Member) : List Member :=
  cells.map fun m => if m.group.any groups.contains then leave m else m

/-- Re-establishment releases all groups. -/
@[req "REQ-36331-5.3.10.3-110"]
def releaseAllGroups (cells : List Member) : List Member := cells.map leave

theorem no_group_left (cells : List Member) :
    ∀ m ∈ releaseAllGroups cells, m.group = none ∧ m.fromGroup = [] := by
  intro m h
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp h
  exact ⟨rfl, rfl⟩

/-- What happens to an SCG RLC bearer of NE-DC. -/
inductive ScgRlc
  /-- Establish and associate with the NR PDCP entity of the same identity. -/
  | establish
  /-- Re-establish if asked, then reconfigure. -/
  | reconfigure (reestablish : Bool)
  deriving Repr, DecidableEq

/-- A new identity establishes; a current one reconfigures. -/
@[req "REQ-36331-5.3.10.3-085" "REQ-36331-5.3.10.3-086" "REQ-36331-5.3.10.3-087"
  "REQ-36331-5.3.10.3-088"]
def neDcBearer (current : List Nat) (drb : Nat) (reestablishRlc : Bool) : ScgRlc :=
  if current.contains drb then .reconfigure reestablishRlc else .establish

/-- The secondary RLC bearer of a DRB (duplication). -/
inductive Secondary
  | release
  | setup
  deriving Repr, DecidableEq

/-- What is done for `rlc-BearerConfigSecondary`. -/
inductive Action
  | release
  | establish
  | reconfigure
  | none
  deriving Repr, DecidableEq

/-- Setup establishes a missing secondary bearer and reconfigures an existing
one; release removes it. -/
@[req "REQ-36331-5.3.10.3-004" "REQ-36331-5.3.10.3-018" "REQ-36331-5.3.10.3-019"
  "REQ-36331-5.3.10.3-020"]
def secondary (configured : Bool) : Option Secondary → Action
  | some .release => .release
  | some .setup => if configured then .reconfigure else .establish
  | Option.none => .none

/-- The session or bearer identity a new DRB is associated with, or reported to
upper layers as a new establishment. -/
inductive Association
  | associate
  | indicate
  deriving Repr, DecidableEq

/-- A DRB that reuses an identity of the current configuration is associated,
otherwise its establishment is indicated. -/
@[req "REQ-36331-5.3.10.3-006" "REQ-36331-5.3.10.3-007"]
def associate (identityInUse : List Nat) (identity : Nat) : Association :=
  if identityInUse.contains identity then .associate else .indicate

end FiveGLean.TS36331.SCellGroup
