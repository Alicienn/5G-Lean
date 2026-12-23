/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38214.Pusch

/-!
# TS 38.214 clause 6.2.2: UE DM-RS transmission procedure

The DM-RS parameters of PUSCH: ports for MsgA and configured grants without
dynamic scheduling, additional positions, CDM groups without data and the PUSCH
to DM-RS EPRE ratio.
-/

namespace FiveGLean.TS38214

/-- DCI 0_2 and 0_3 follow the DCI 0_1 procedures with their own `dmrs-Uplink`
parameters. -/
@[req "REQ-38214-6.2.2-001" "REQ-38214-6.2.2-002"]
def puschDmrsParamsOf (f : PuschDciFormat) : PuschDciFormat :=
  match f with
  | .f02 => .f02
  | _ => .f01

/-- Up to two scrambling identities, the same for both mapping types. -/
@[req "REQ-38214-6.2.2-009" "REQ-38214-6.2.2-010"]
def puschDmrsScramblingOk (ids : List Nat) : Bool := decide (ids.length ≤ 2)

/-- The configured DM-RS ports of a PUSCH without a dynamic grant in RRC_INACTIVE
(`sdt-DMRS-Ports`) or RACH-less handover (`rrc-DMRS-Ports`), by SS/PBCH block. -/
@[req "REQ-38214-6.2.2-011" "REQ-38214-6.2.2-012" "REQ-38214-6.2.2-013" "REQ-38214-6.2.2-014"]
def cgPortOfSsb (ports : List Nat) (ssb : Nat) : Option Nat :=
  if ports.isEmpty then none else ports[ssb % ports.length]?

theorem cgPortOfSsb_mem (p : List Nat) (s v : Nat) (h : cgPortOfSsb p s = some v) : v ∈ p := by
  unfold cgPortOfSsb at h
  split at h
  · cases h
  · exact List.mem_of_getElem? h

/-- `dmrs-Type`, `maxLength` (or `msgA-MaxLength`): without it only single symbol
DM-RS. -/
@[req "REQ-38214-6.2.2-015" "REQ-38214-6.2.2-016" "REQ-38214-6.2.2-017" "REQ-38214-6.2.2-018"]
def puschDmrsSymbolsAllowed (maxLength : Option Nat) (symbols : Nat) : Bool :=
  decide (symbols = 1 ∨ (symbols = 2 ∧ maxLength = some 2))

/-- Additional positions `pos0`..`pos3` for single and `pos0`, `pos1` for double
symbol DM-RS, also for MsgA; they follow the tables of TS 38.211. -/
@[req "REQ-38214-6.2.2-019" "REQ-38214-6.2.2-020"]
def puschDmrsAdditionalOk (doubleSymbol : Bool) (pos : Nat) : Bool :=
  if doubleSymbol then decide (pos ≤ 1) else decide (pos ≤ 3)

/-- With PT-RS, the second port set (4-7, 6-11, 12-15, 18-23 by configuration type)
is not scheduled at the same time. -/
@[req "REQ-38214-6.2.2-021" "REQ-38214-6.2.2-022" "REQ-38214-6.2.2-023" "REQ-38214-6.2.2-024"]
def ptrsForbiddenPorts (type2 enhanced : Bool) : Nat × Nat :=
  match type2, enhanced with
  | false, false => (4, 7)
  | true, false => (6, 11)
  | false, true => (4, 15)
  | true, true => (6, 23)

/-- The forbidden ports of the enhanced types: both listed ranges. -/
def ptrsPortForbidden (type2 enhanced : Bool) (p : Nat) : Bool :=
  match type2, enhanced with
  | false, false => decide (4 ≤ p ∧ p ≤ 7)
  | true, false => decide (6 ≤ p ∧ p ≤ 11)
  | false, true => decide ((4 ≤ p ∧ p ≤ 7) ∨ (12 ≤ p ∧ p ≤ 15))
  | true, true => decide ((6 ≤ p ∧ p ≤ 11) ∨ (18 ≤ p ∧ p ≤ 23))

@[req "REQ-38214-6.2.2-025" "REQ-38214-6.2.2-026"]
def ptrsDmrsConfigOk (type2 enhanced ptrs : Bool) (ports : List Nat) : Bool :=
  !ptrs || ports.all fun p => !ptrsPortForbidden type2 enhanced p

/-- CDM group counts 1, 2 and 3 mean groups {0}, {0,1} and {0,1,2}. -/
@[req "REQ-38214-6.2.2-027"]
def puschCdmGroupsWithoutData (n : Nat) : List Nat := List.range n

/-- MsgA: two CDM groups unless `msgA-PUSCH-DMRS-CDM-group` picks one of {0,1}. -/
@[req "REQ-38214-6.2.2-029" "REQ-38214-6.2.2-030"]
def msgACdmGroups (configured : Option (Fin 2)) : List Nat :=
  match configured with
  | none => [0, 1]
  | some g => [g.val]

/-- MsgA ports per CDM group: 4 for double symbol DM-RS unless configured, value 0
the first port, value 1 the first two. -/
@[req "REQ-38214-6.2.2-031" "REQ-38214-6.2.2-032"]
def msgAPortsPerGroup (configured : Option (Fin 2)) : Nat :=
  match configured with
  | none => 4
  | some v => v.val + 1

/-- Table 6.2.2-1: the PUSCH to DM-RS EPRE ratio in centi-dB; three groups only for
configuration type 2. -/
@[req "REQ-38214-6.2.2-034" "REQ-38214-6.2.2-035" "REQ-38214-6.2.2-036"]
def puschDmrsEpreCentiDb (type2 : Bool) (groups : Nat) : Option Int :=
  match groups with
  | 1 => some 0
  | 2 => some (-300)
  | 3 => if type2 then some (-477) else none
  | _ => none

theorem puschDmrsEpre_type1_three : puschDmrsEpreCentiDb false 3 = none := rfl

/-- With type B each actual repetition has its own DM-RS by its duration, and no
indicated port configuration is invalid for one of them. -/
@[req "REQ-38214-6.2.2-040" "REQ-38214-6.2.2-041"]
def typeBPortsValid (valid : Nat → Bool) (actualDurations : List Nat) : Bool :=
  actualDurations.all valid

/-- In SBFD symbols DM-RS only maps to PRBs in the active BWP and the UL subband. -/
@[req "REQ-38214-6.2.2-042"]
def puschSbfdDmrsPrbs (assigned usable : List Nat) : List Nat := assigned.filter usable.contains

/-! ### Checks -/

#guard cgPortOfSsb [3, 5] 3 = some 5
#guard !ptrsDmrsConfigOk false true true [13]

end FiveGLean.TS38214
