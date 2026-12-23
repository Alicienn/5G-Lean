/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clause 5.3.10.3: DRB type change between MCG and SCG

In dual connectivity a DRB can move from the master to the secondary cell
group and back. The PDCP entity takes the security configuration of the new
group and the RLC entity moves with it.

Not modelled: split DRBs, secondary RLC entities for duplication and LWA
bearers.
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
  security : Group
  deriving Repr, DecidableEq

/-- SCG to MCG (`drb-TypeChange` set to `toMCG`). -/
@[req "REQ-36331-5.3.10.3-036" "REQ-36331-5.3.10.3-037"]
def toMcg (d : Drb) : Drb := { d with rlc := .mcg, security := .mcg }

/-- MCG to SCG (`drb-Type` set to `scg`). -/
@[req "REQ-36331-5.3.10.3-051" "REQ-36331-5.3.10.3-052"]
def toScg (d : Drb) : Drb := { d with rlc := .scg, security := .scg }

/-- PDCP and RLC stay in the same group. -/
def consistent (d : Drb) : Bool := d.rlc == d.security

theorem moves_consistent (d : Drb) :
    consistent (toMcg d) = true ∧ consistent (toScg d) = true := by
  simp [consistent, toMcg, toScg]

/-- Moving to the secondary group and back gives the original MCG bearer. -/
theorem roundtrip (d : Drb) (h1 : d.rlc = .mcg) (h2 : d.security = .mcg) :
    toMcg (toScg d) = d := by
  cases d
  simp_all [toMcg, toScg]

end FiveGLean.TS36331.DrbType
