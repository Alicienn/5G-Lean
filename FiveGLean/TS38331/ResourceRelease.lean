/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 5.3.12: release of PUCCH and SRS on a request of lower layers

A release request concerns one serving cell, and acts on all its bandwidth
parts.
-/

namespace FiveGLean.TS38331.ResRelease

open FiveGLean.Spec

/-- The releasable uplink resources of one bandwidth part. -/
structure BwpUl where
  csiPucch : Bool := false
  ltmCsiPucch : Bool := false
  schedulingRequest : Bool := false
  /-- A `pucch-Resource` of a `CSI-ReportUE-Initiated` on this cell. -/
  ueInitiatedPucch : Bool := false
  srs : Bool := false
  posLinkedForAggregation : Bool := false
  txTegRequest : Bool := false
  posSrsInactive : Bool := false
  posTxHopping : Bool := false
  posLinkedInactive : Bool := false
  /-- Anything else, which the requests leave alone. -/
  other : Nat := 0
  deriving Repr, DecidableEq

structure Cell where
  id : Nat
  bwps : List BwpUl
  deriving Repr, DecidableEq

inductive Request where
  | pucch
  | srs
  /-- Positioning SRS configuration for RRC_INACTIVE. -/
  | posSrsInactive
  deriving Repr, DecidableEq

@[req "REQ-38331-5.3.12-002" "REQ-38331-5.3.12-003" "REQ-38331-5.3.12-004"]
def releasePucch (b : BwpUl) : BwpUl :=
  ⟨false, false, false, false, b.srs, b.posLinkedForAggregation, b.txTegRequest,
    b.posSrsInactive, b.posTxHopping, b.posLinkedInactive, b.other⟩

@[req "REQ-38331-5.3.12-007" "REQ-38331-5.3.12-008" "REQ-38331-5.3.12-009"]
def releaseSrs (b : BwpUl) : BwpUl :=
  { b with srs := false, posLinkedForAggregation := false, txTegRequest := false }

@[req "REQ-38331-5.3.12-011" "REQ-38331-5.3.12-012" "REQ-38331-5.3.12-013"]
def releasePosInactive (b : BwpUl) : BwpUl :=
  { b with posSrsInactive := false, posTxHopping := false, posLinkedInactive := false }

/-- A `CSI-ReportUE-Initiated`: the serving cell that `pucch-Cell` names and its
`pucch-Resource`, if configured. -/
structure UeInitiatedReport where
  pucchCell : Nat
  pucchResource : Option Nat
  deriving Repr, DecidableEq

/-- On a PUCCH release request for `cell`, the `pucch-Resource` of every
`CSI-ReportUE-Initiated` whose `pucch-Cell` is that cell is released. -/
@[req "REQ-38331-5.3.12-005"]
def releaseUeInitiated (cell : Nat) (l : List UeInitiatedReport) : List UeInitiatedReport :=
  l.map fun r => if r.pucchCell = cell then { r with pucchResource := none } else r

def releaseBwp : Request → BwpUl → BwpUl
  | .pucch => releasePucch
  | .srs => releaseSrs
  | .posSrsInactive => releasePosInactive

/-- A PUCCH or SRS request names a serving cell; the positioning request for
`RRC_INACTIVE` names none. -/
@[req "REQ-38331-5.3.12-001" "REQ-38331-5.3.12-006" "REQ-38331-5.3.12-010"]
def onRequest (r : Request) (cell : Nat) (cells : List Cell) : List Cell :=
  cells.map fun c =>
    if c.id = cell ∨ r = .posSrsInactive then { c with bwps := c.bwps.map (releaseBwp r) } else c

theorem other_cells_untouched (r : Request) (hr : r ≠ .posSrsInactive) (n : Nat)
    (cells : List Cell) : ∀ c ∈ cells, c.id ≠ n → c ∈ onRequest r n cells := by
  intro c hc h
  exact List.mem_map.mpr ⟨c, hc, by simp [h, hr]⟩

theorem pucch_released_everywhere (n : Nat) (cells : List Cell) :
    ∀ c ∈ onRequest .pucch n cells, c.id = n → ∀ b ∈ c.bwps,
      b.csiPucch = false ∧ b.schedulingRequest = false := by
  intro c hc hid b hb
  obtain ⟨c₀, _, rfl⟩ := List.mem_map.mp hc
  split at hb
  · obtain ⟨b₀, _, rfl⟩ := List.mem_map.mp hb
    simp [releaseBwp, releasePucch]
  · rename_i h
    rw [ite_eq_right h] at hid
    exact absurd (Or.inl hid) h

theorem release_keeps_the_rest (r : Request) (b : BwpUl) : (releaseBwp r b).other = b.other := by
  cases r <;> rfl

theorem release_idempotent (r : Request) (b : BwpUl) :
    releaseBwp r (releaseBwp r b) = releaseBwp r b := by
  cases r <;> rfl

end FiveGLean.TS38331.ResRelease
