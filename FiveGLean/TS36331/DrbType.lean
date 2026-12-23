/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clause 5.3.10.3: DRB type change between MCG and SCG

In dual connectivity a DRB can move from the master to the secondary cell
group and back. The PDCP entity takes the security configuration of the new
group and the RLC entities, the secondary one included, move with it.

Not modelled: split DRBs and LWA bearers.
-/

namespace FiveGLean.TS36331.DrbType

/-- A cell group. -/
inductive Group
  | mcg
  | scg
  deriving Repr, DecidableEq

/-- A DRB: where its RLC entity is and which security PDCP uses. -/
structure Drb where
  id : Nat
  rlc : Group
  /-- The group of the secondary RLC entity (duplication), if there is one. -/
  secondaryRlc : Option Group := none
  security : Group
  /-- The `pdcp-Config` in use. -/
  pdcpConfig : Nat := 0
  deriving Repr, DecidableEq

/-- Move PDCP security and every RLC entity of the DRB to group `g`, applying
the received `pdcp-Config` if included. -/
def move (group : Group) (pdcp : Option Nat) (d : Drb) : Drb :=
  { id := d.id
    rlc := group
    secondaryRlc := d.secondaryRlc.map (fun _ => group)
    security := group
    pdcpConfig := pdcp.getD d.pdcpConfig }

/-- SCG to MCG (`drb-TypeChange` set to `toMCG`). -/
@[req "REQ-36331-5.3.10.3-036" "REQ-36331-5.3.10.3-037"]
def toMcg (pdcp : Option Nat) (d : Drb) : Drb := move .mcg pdcp d

/-- MCG to SCG (`drb-Type` set to `scg`). -/
@[req "REQ-36331-5.3.10.3-051" "REQ-36331-5.3.10.3-052"]
def toScg (pdcp : Option Nat) (d : Drb) : Drb := move .scg pdcp d

/-- PDCP and the RLC entities are in the same group. -/
def consistent (d : Drb) : Bool :=
  d.rlc == d.security && d.secondaryRlc.all (· == d.security)

theorem moves_consistent (p : Option Nat) (d : Drb) :
    consistent (toMcg p d) = true ∧ consistent (toScg p d) = true := by
  cases h : d.secondaryRlc <;> simp [consistent, toMcg, toScg, move, h]

/-- Moving to the secondary group and back without new `pdcp-Config` gives the
original MCG bearer. -/
theorem roundtrip (d : Drb) (h1 : d.rlc = .mcg) (h2 : d.security = .mcg)
    (h3 : ∀ g ∈ d.secondaryRlc, g = .mcg) : toMcg none (toScg none d) = d := by
  obtain ⟨i, r, s, sec, p⟩ := d
  subst h1 h2
  cases s with
  | none => rfl
  | some g =>
    have : g = .mcg := h3 g rfl
    subst this
    rfl

end FiveGLean.TS36331.DrbType
