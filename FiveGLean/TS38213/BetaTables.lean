/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.PucchUci
import FiveGLean.TS38213.HarqType2

/-!
# TS 38.213 clause 9.3: the rows of the offset tables and the offset sources
-/

namespace FiveGLean.TS38213.BetaTables

open PucchUci

/-! ### Table 9.3-1, rows 1 to 20 and the reserved indexes -/

@[req "REQ-38213-9.3-034" "REQ-38213-9.3-035" "REQ-38213-9.3-036" "REQ-38213-9.3-037"]
theorem ack_rows_1_4 : betaAckTable 1 = some 2000 ∧ betaAckTable 2 = some 2500 ∧
    betaAckTable 3 = some 3125 ∧ betaAckTable 4 = some 4000 := ⟨rfl, rfl, rfl, rfl⟩

@[req "REQ-38213-9.3-038" "REQ-38213-9.3-039" "REQ-38213-9.3-040" "REQ-38213-9.3-041"]
theorem ack_rows_5_8 : betaAckTable 5 = some 5000 ∧ betaAckTable 6 = some 6250 ∧
    betaAckTable 7 = some 8000 ∧ betaAckTable 8 = some 10000 := ⟨rfl, rfl, rfl, rfl⟩

@[req "REQ-38213-9.3-042" "REQ-38213-9.3-043" "REQ-38213-9.3-044" "REQ-38213-9.3-045"]
theorem ack_rows_9_12 : betaAckTable 9 = some 12625 ∧ betaAckTable 10 = some 15875 ∧
    betaAckTable 11 = some 20000 ∧ betaAckTable 12 = some 31000 := ⟨rfl, rfl, rfl, rfl⟩

@[req "REQ-38213-9.3-046" "REQ-38213-9.3-047" "REQ-38213-9.3-048" "REQ-38213-9.3-049"]
theorem ack_rows_13_16 : betaAckTable 13 = some 50000 ∧ betaAckTable 14 = some 80000 ∧
    betaAckTable 15 = some 126000 ∧ betaAckTable 16 = some 600 := ⟨rfl, rfl, rfl, rfl⟩

@[req "REQ-38213-9.3-050" "REQ-38213-9.3-051" "REQ-38213-9.3-052" "REQ-38213-9.3-053"]
theorem ack_rows_17_20 : betaAckTable 17 = some 400 ∧ betaAckTable 18 = some 200 ∧
    betaAckTable 19 = some 100 ∧ betaAckTable 20 = some 50 := ⟨rfl, rfl, rfl, rfl⟩

@[req "REQ-38213-9.3-055" "REQ-38213-9.3-056" "REQ-38213-9.3-057" "REQ-38213-9.3-058"]
theorem ack_reserved_22_25 : betaAckTable 22 = none ∧ betaAckTable 23 = none ∧
    betaAckTable 24 = none ∧ betaAckTable 25 = none := ⟨rfl, rfl, rfl, rfl⟩

@[req "REQ-38213-9.3-059" "REQ-38213-9.3-060" "REQ-38213-9.3-061" "REQ-38213-9.3-062"]
theorem ack_reserved_26_29 : betaAckTable 26 = none ∧ betaAckTable 27 = none ∧
    betaAckTable 28 = none ∧ betaAckTable 29 = none := ⟨rfl, rfl, rfl, rfl⟩

@[req "REQ-38213-9.3-063" "REQ-38213-9.3-064"]
theorem ack_reserved_30_31 : betaAckTable 30 = none ∧ betaAckTable 31 = none := ⟨rfl, rfl⟩

/-! ### Table 9.3-2 -/

/-- The columns name the indexes of the CSI Part 1 and Part 2 offsets and the offsets. -/
@[req "REQ-38213-9.3-066" "REQ-38213-9.3-067" "REQ-38213-9.3-068" "REQ-38213-9.3-069"]
def csiOffsets (idx1 idx2 : Nat) : Option Nat × Option Nat := (betaCsiTable idx1, betaCsiTable idx2)

@[req "REQ-38213-9.3-070" "REQ-38213-9.3-071" "REQ-38213-9.3-072" "REQ-38213-9.3-073"]
theorem csi_reserved_19_22 : betaCsiTable 19 = none ∧ betaCsiTable 20 = none ∧
    betaCsiTable 21 = none ∧ betaCsiTable 22 = none := ⟨rfl, rfl, rfl, rfl⟩

@[req "REQ-38213-9.3-074" "REQ-38213-9.3-075" "REQ-38213-9.3-076" "REQ-38213-9.3-077"]
theorem csi_reserved_23_26 : betaCsiTable 23 = none ∧ betaCsiTable 24 = none ∧
    betaCsiTable 25 = none ∧ betaCsiTable 26 = none := ⟨rfl, rfl, rfl, rfl⟩

@[req "REQ-38213-9.3-078" "REQ-38213-9.3-079" "REQ-38213-9.3-080" "REQ-38213-9.3-081"]
theorem csi_reserved_27_30 : betaCsiTable 27 = none ∧ betaCsiTable 28 = none ∧
    betaCsiTable 29 = none ∧ betaCsiTable 30 = none := ⟨rfl, rfl, rfl, rfl⟩

@[req "REQ-38213-9.3-082"]
theorem csi_reserved_31 : betaCsiTable 31 = none := rfl

/-! ### Tables 9.3-3 and 9.3-3A: the offsets an indicator field selects -/

/-- The offsets of one indicator value: HARQ-ACK, HARQ-ACK of priority 0 and of priority 1, and
CSI Part 1 and 2. -/
structure Offsets where
  ack : Nat
  ack0 : Nat
  ack1 : Nat
  csi1 : Nat
  csi2 : Nat
  deriving Repr, DecidableEq

/-- The indicator value picks the offsets at that position of the configured indexes. -/
@[req "REQ-38213-9.3-084" "REQ-38213-9.3-085" "REQ-38213-9.3-086" "REQ-38213-9.3-087"]
def indicated (configured : List Offsets) (field : Nat) : Option Offsets := configured[field]?

/-- The CSI columns, and the second to fourth indexes of the two bit indicator. -/
@[req "REQ-38213-9.3-088" "REQ-38213-9.3-090" "REQ-38213-9.3-091" "REQ-38213-9.3-092"]
def indicated2 (a b c d : Offsets) (field : Fin 4) : Offsets := [a, b, c, d].get field

/-- The one bit indicator picks one of two sets of indexes. -/
@[req "REQ-38213-9.3-094" "REQ-38213-9.3-095" "REQ-38213-9.3-096" "REQ-38213-9.3-097"]
def indicated1 (a b : Offsets) (field : Fin 2) : Offsets := [a, b].get field

@[req "REQ-38213-9.3-098" "REQ-38213-9.3-100"]
theorem indicated1_second (a b : Offsets) : indicated1 a b 1 = b ∧ indicated1 a b 0 = a :=
  ⟨rfl, rfl⟩

/-! ### Sources of the offsets -/

/-- Offsets are defined for HARQ-ACK and CSI, and for CG-UCI and UTO-UCI in a configured grant
PUSCH. -/
inductive Kind | harqAck | csi1 | csi2 | cgUci | utoUci
  deriving Repr, DecidableEq

@[req "REQ-38213-9.3-001" "REQ-38213-9.3-002"]
def kindAllowed (configuredGrant : Bool) : Kind → Bool
  | .cgUci | .utoUci => configuredGrant
  | _ => true

/-- The values are signalled by the DCI format or by higher layers; a DCI field wins. -/
@[req "REQ-38213-9.3-003"]
def source (dci : Option Nat) (higher : Nat) : Nat := dci.getD higher

/-- With `uci-MuxWithDiffPrio`, HARQ-ACK of the other priority uses the cross-priority offsets:
`betaOffsetsCrossPri1` for priority 1 in a priority 0 PUSCH and `betaOffsetsCrossPri0` for the
reverse. -/
inductive Set_ | same | cross1 | cross0
  deriving Repr, DecidableEq

@[req "REQ-38213-9.3-005" "REQ-38213-9.3-007" "REQ-38213-9.3-011" "REQ-38213-9.3-023"]
def offsetSet (diffPrio : Bool) (ackPrio puschPrio : Nat) : Set_ :=
  if !diffPrio || ackPrio = puschPrio then .same
  else if ackPrio = 1 then .cross1 else .cross0

/-- The cross-priority offsets are configured in the range of Table 9.3-1. -/
@[req "REQ-38213-9.3-009" "REQ-38213-9.3-014" "REQ-38213-9.3-016"]
def crossOffset (idx : Nat) : Option Nat := betaAckTable idx

/-- A CG-UCI offset comes from `betaOffsetCG-UCI`, a UTO-UCI one from `betaOffsetUTO-UCI`, both
mapped with Table 9.3-1. -/
@[req "REQ-38213-9.3-024" "REQ-38213-9.3-028"]
def cgOffset (idx : Nat) : Option Nat := betaAckTable idx

/-- UEIRI bits with HARQ-ACK use the second index up to 11 bits and the third above. -/
@[req "REQ-38213-9.3-027"]
def ueiriIndex (o i1 i2 : Nat) : Nat := if o ≤ 11 then i1 else i2

end FiveGLean.TS38213.BetaTables
