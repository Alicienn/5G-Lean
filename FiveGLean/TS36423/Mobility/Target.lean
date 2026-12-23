/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36423.Mobility.Source

/-!
# The handovers prepared at a target eNB (TS 36.423 clauses 8.2.1 and 8.2.4)
-/

namespace FiveGLean.TS36423.Mobility

/-- One prepared handover, identified by the two UE X2AP IDs. -/
structure Preparation where
  oldUeId : Nat
  newUeId : Nat
  cells : List Nat
  conditional : Bool := false
  daps : Bool := false
  deriving DecidableEq, Repr

/-- The prepared handovers of a target eNB on one X2 interface (the Old eNB UE X2AP IDs are those
of the one source eNB). -/
abbrev Prepared := List Preparation

/-- Whether a conditional handover with this New eNB UE X2AP ID and target cell is prepared. -/
def hasConditional (l : Prepared) (newUeId cell : Nat) : Bool :=
  l.any (fun p => p.conditional && p.newUeId == newUeId && p.cells.contains cell)

/-- Remove the cell of an existing conditional preparation that a new request replaces. -/
def removeCell (l : Prepared) (newUeId cell : Nat) : Prepared :=
  (l.map (fun p =>
    if p.conditional && p.newUeId == newUeId then
      { p with cells := p.cells.filter (· != cell) }
    else p)).filter (fun p => !p.cells.isEmpty)

/-- A conditional request that names an existing New eNB UE X2AP ID removes that preparation for
the target cell before adding the new one. -/
@[req "REQ-36423-8.2.1.2-003"]
def acceptPreparation (l : Prepared) (replaces : Option Nat) (cell : Nat) (p : Preparation) :
    Prepared :=
  (match replaces with
    | some i => removeCell l i cell
    | none => l) ++ [p]

/-- Whether a `HANDOVER CANCEL` concerns a preparation: by the Old eNB UE X2AP ID and, when it
is included, also by the New eNB UE X2AP ID. -/
def HandoverCancel.concerns (m : HandoverCancel) (p : Preparation) : Bool :=
  p.oldUeId == m.oldUeId && m.newUeId.all (· == p.newUeId)

/-- `HANDOVER CANCEL` at the target: a conditional handover can lose only the listed candidate
cells; otherwise every resource of the context is released. A cancel for an unknown context is
ignored, and so is the list for a handover that is not conditional. -/
@[req "REQ-36423-8.2.4.2-002" "REQ-36423-8.2.4.2-004" "REQ-36423-8.2.4.4-001"
  "REQ-36423-8.2.4.4-002"]
def cancelPreparation (l : Prepared) (m : HandoverCancel) : Prepared :=
  (l.map (fun p =>
    if m.concerns p then
      { p with cells := match m.candidateCells with
          | some cells => if p.conditional then p.cells.filter (fun c => !cells.contains c)
              else []
          | none => [] }
    else p)).filter (fun p => !p.cells.isEmpty)

/-- A cancel without candidate list leaves nothing of the context. -/
theorem cancel_releases (l : Prepared) (m : HandoverCancel) (h : m.candidateCells = none)
    (p : Preparation) (hp : p ∈ cancelPreparation l m) : m.concerns p = false := by
  unfold cancelPreparation at hp
  obtain ⟨hmap, hne⟩ := List.mem_filter.mp hp
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hmap
  split at hne
  · simp [h] at hne
  · rename_i hq
    rw [ite_eq_right hq]
    simpa using hq

/-- Cancelling never removes a preparation of another context, unless it had no cell. -/
theorem cancel_keeps_others (l : Prepared) (m : HandoverCancel) (p : Preparation)
    (hp : p ∈ l) (ho : p.oldUeId ≠ m.oldUeId) (hc : p.cells ≠ []) :
    p ∈ cancelPreparation l m := by
  unfold cancelPreparation
  refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨p, hp, ?_⟩, by simpa using hc⟩
  simp [HandoverCancel.concerns, ho]

/-- A preparation that another New eNB UE X2AP ID designates survives the cancel. -/
theorem cancel_keeps_other_new_id (l : Prepared) (m : HandoverCancel) (p : Preparation) (i : Nat)
    (hp : p ∈ l) (hm : m.newUeId = some i) (hn : i ≠ p.newUeId) (hc : p.cells ≠ []) :
    p ∈ cancelPreparation l m := by
  unfold cancelPreparation
  refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨p, hp, ?_⟩, by simpa using hc⟩
  simp [HandoverCancel.concerns, hm, hn]

/-- Candidate cells that were not prepared on this connection are ignored. -/
@[req "REQ-36423-8.2.4.4-003"]
theorem cancel_foreign_cells (p : Preparation) (cells : List Nat) (h : ∀ c ∈ p.cells, c ∉ cells) :
    p.cells.filter (fun c => !cells.contains c) = p.cells := by
  refine List.filter_eq_self.mpr (fun c hc => ?_)
  simpa using h c hc

/-- `CONDITIONAL HANDOVER CANCEL` from the target to the source. -/
structure ConditionalHandoverCancel where
  oldUeId : Nat
  newUeId : Nat
  cause : Nat
  candidateCells : Option (List Nat) := none
  deriving DecidableEq, Repr

/-- The target cancels a prepared conditional handover with the reason and both UE IDs. -/
@[req "REQ-36423-8.2.6.2-001" "REQ-36423-8.2.6.2-002"]
def conditionalCancel (p : Preparation) (cause : Nat) (cells : Option (List Nat)) :
    ConditionalHandoverCancel :=
  { oldUeId := p.oldUeId, newUeId := p.newUeId, cause := cause, candidateCells := cells }

end FiveGLean.TS36423.Mobility
