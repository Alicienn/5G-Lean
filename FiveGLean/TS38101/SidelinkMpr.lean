/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38101.Data.SidelinkMpr
import FiveGLean.TS38101.Mpr

/-!
# TS 38.101-1 clauses 6.2E.2 and 6.2F.2: sidelink and shared spectrum MPR

The sidelink regions are the inner and outer regions of clause 6.2.2 without an
edge region. For public safety UEs of power class 1 the clause sends S-SSB to
Table 6.2E.2.2-2, which is the PSSCH table of power class 2 rather than the
S-SSB table; it is modelled as written (AMB-3810106).
-/

namespace FiveGLean.TS38101

/-- The region of a sidelink allocation: inner or outer. -/
def slRegion (a : RbAlloc) : Region := if a.isInner then .inner else .outer

theorem slRegion_ne_edge (a : RbAlloc) : slRegion a ≠ .edge := by
  unfold slRegion
  split <;> simp

/-- The value of the row of a modulation, at a column of the table. -/
def slMprAt (t : List SlMprRow) (m : Modulation) (column : Nat) : Option Db :=
  (t.find? (·.modulation == m)).bind (·.values[column]?)

/-- Tables with columns outer, inner. -/
def slMprOuterInner (t : List SlMprRow) (m : Modulation) (reg : Region) : Option Db :=
  slMprAt t m (if reg = .inner then 1 else 0)

/-- MPR of PSCCH and PSSCH of power classes 3 and 2. -/
@[req "REQ-38101-1-6.2E.2.2-001"]
def v2xMprTable : PowerClass → Option (List SlMprRow)
  | .pc3 => some v2xMprPc3
  | .pc2 => some v2xMprPc2
  | _ => none

/-- With two antenna connectors the MPR of clause 6.2E.2 applies to the power
of Table 6.2E.1.1-1; a power class 2 UE with SL MIMO or Tx diversity has its own
table. -/
@[req "REQ-38101-1-6.2E.2.2-003"]
def v2xMimoMprTable : PowerClass → Option (List SlMprRow)
  | .pc2 => some v2xMprPc2TwoTx
  | c => v2xMprTable c

/-- MPR of S-SSB of power classes 3 and 2. -/
@[req "REQ-38101-1-6.2E.2.2-002"]
def v2xSsbMprOf (reg : Region) : Option Db := v2xSsbMpr[if reg = .inner then 1 else 0]?

/-- MPR of a single RB PSFCH transmission. -/
def psfchSingleMpr : PowerClass → Option Db
  | .pc3 => some 35
  | .pc2 => some 45
  | _ => none

/-- MPR of simultaneous PSFCH transmissions spanning `gap` RBs of a channel of
`nrb` RBs, already a multiple of 0.5 dB. -/
def psfchMultiMpr (cls : PowerClass) (gap nrb : Nat) : Option Db :=
  match cls with
  | .pc3 => some (if 20 * gap ≤ 11 * nrb then 75 else 120)
  | .pc2 => some (if 5 * gap < 2 * nrb then 85 else if 20 * gap < 11 * nrb then 100 else 140)
  | _ => none

/-- A wider PSFCH span never needs less reduction. -/
theorem psfchMultiMpr_mono (cls : PowerClass) (g1 g2 nrb : Nat) (h : g1 ≤ g2) (a b : Db)
    (ha : psfchMultiMpr cls g1 nrb = some a) (hb : psfchMultiMpr cls g2 nrb = some b) :
    a ≤ b := by
  cases cls <;> simp [psfchMultiMpr] at ha hb <;> subst ha hb <;> split <;> split <;>
    first | omega | (split <;> omega) | (split <;> split <;> omega)

/-- Intra-band concurrent operation: PSCCH and PSSCH with contiguous allocation
have columns inner, outer; with non-contiguous allocation inner, outer 1,
outer 2. -/
@[req "REQ-38101-1-6.2E.2.3-002" "REQ-38101-1-6.2E.2.3-003"
  "REQ-38101-1-6.2E.2.3-006" "REQ-38101-1-6.2E.2.3-007"]
def v2xConcurrentMprTable (cls : PowerClass) (contiguous : Bool) : Option (List SlMprRow) :=
  match cls with
  | .pc3 => some (if contiguous then v2xConcurrentMprPc3 else v2xConcurrentNcMprPc3)
  | .pc2 => some (if contiguous then v2xConcurrentMprPc2 else v2xConcurrentNcMprPc2)
  | _ => none

/-- Concurrent PSFCH with a single RB and S-SSB use the MPR of clause
6.2E.2.2. -/
@[req "REQ-38101-1-6.2E.2.3-004" "REQ-38101-1-6.2E.2.3-005"
  "REQ-38101-1-6.2E.2.3-008" "REQ-38101-1-6.2E.2.3-009"]
def concurrentPsfchSsbMpr (cls : PowerClass) (reg : Region) : Option Db × Option Db :=
  (psfchSingleMpr cls, v2xSsbMprOf reg)

/-- Public safety UE of power class 1: PSCCH and PSSCH use the power class 3
table, PSFCH the power class 3 values. -/
@[req "REQ-38101-1-6.2E.2.4-001" "REQ-38101-1-6.2E.2.4-002"]
def psPc1Mpr : List SlMprRow × Option Db := (v2xMprPc3, psfchSingleMpr .pc3)

-- see AMB-3810106
/-- Public safety UE of power class 1, S-SSB: the values of Table 6.2E.2.2-2
(QPSK, the modulation of PSBCH), as the clause is written. -/
@[req "REQ-38101-1-6.2E.2.4-003"]
def psPc1SsbMpr (reg : Region) : Option Db := slMprOuterInner v2xMprPc2 .qpsk reg

/-- The clause as written gives an S-SSB outer value 0.5 dB below the S-SSB
table. -/
theorem psPc1SsbMpr_differs :
    psPc1SsbMpr .outer = some 55 ∧ v2xSsbMprOf .outer = some 60 := by
  decide

/-- In every sidelink table the inner region allows no more than the others. -/
theorem slMpr_inner_le_outer :
    ([v2xMprPc3, v2xMprPc2, v2xMprPc2TwoTx].all fun t => t.all fun r =>
      match r.values with
      | [outer, inner] => decide (inner ≤ outer)
      | _ => false) = true ∧
    ([v2xConcurrentMprPc3, v2xConcurrentMprPc2, v2xConcurrentNcMprPc3,
      v2xConcurrentNcMprPc2].all fun t => t.all fun r =>
      match r.values with
      | inner :: outer => outer.all fun o => decide (inner ≤ o)
      | [] => false) = true := by
  decide +kernel

/-! ## Inter-band operation -/

/-- A reduction applied per component carrier: each carrier gets its own. -/
def perCarrier {α : Type} (f : α → Db) (carriers : List α) : List Db := carriers.map f

/-- MPR of inter-band concurrent V2X and SL-U operation. -/
@[req "REQ-38101-1-6.2E.2.3-001" "REQ-38101-1-6.2E.2F.3-001"]
def interBandSlMpr {α : Type} : (α → Db) → List α → List Db := perCarrier

/-- A-MPR of inter-band concurrent V2X and SL-U operation. -/
@[req "REQ-38101-1-6.2E.3.4-001" "REQ-38101-1-6.2E.3F.7-001"]
def interBandSlAmpr {α : Type} : (α → Db) → List α → List Db := perCarrier

theorem perCarrier_get {α : Type} (f : α → Db) (cc : List α) (k : Nat) :
    (perCarrier f cc)[k]? = cc[k]?.map f := by
  simp [perCarrier]

/-! ## Shared spectrum channel access -/

/-- With uplink full power and shared spectrum, the MPR tables of clause 6.2F.2
by power class. -/
@[req "REQ-38101-1-6.2F.2D-002"]
def sharedMimoMprTables : PowerClass → List (List SharedMprRow)
  | .pc5 => [sharedMprPc5]
  | .pc3 => [sharedMprPc3, sharedMprPc3TwoTx]
  | _ => []

/-- A partial allocation is allowed at least the reduction of a full one. -/
theorem sharedMpr_full_le_partial :
    ([sharedMprPc5, sharedMprPc3, sharedMprPc3TwoTx].all fun t => t.all fun r =>
      match r.full, r.partialAlloc with
      | some f, some p => decide (f ≤ p)
      | _, _ => false) = true := by
  decide +kernel

end FiveGLean.TS38101
