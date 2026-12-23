/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38212.Dci01Fields

/-!
# TS 38.212 clause 7.3.1.1.2: meaning of small fields of DCI format 0_1

PTRS-DMRS association, minimum applicable scheduling offset, redundancy version and the channel
access entries, as functions of the field value. The tables of the specification are checked
against them row by row in `UlFieldRows.lean`.
-/

namespace FiveGLean.TS38212.UlField

open FiveGLean.TS38212.Fallback (clog)

/-- The DMRS port that shares a PTRS port: entry `v` of the scheduled ports. -/
def ptrsPort (ports : List Nat) (v : Nat) : Option Nat := ports[v]?

/-- A field for two PTRS ports of `w` bits each: the MSBs are for port 0, the LSBs for port 1. -/
def ptrsSplit (w v : Nat) : Nat × Nat := (v / 2 ^ w, v % 2 ^ w)

/-- Splitting a two port field loses nothing. -/
theorem ptrsSplit_join (w v : Nat) : (ptrsSplit w v).1 * 2 ^ w + (ptrsSplit w v).2 = v := by
  unfold ptrsSplit
  rw [Nat.mul_comm]
  exact Nat.div_add_mod v (2 ^ w)

/-- The MSBs of a two port field are the value for PTRS port 0. -/
theorem ptrsSplit_fst (w msb lsb : Nat) (h : lsb < 2 ^ w) :
    (ptrsSplit w (msb * 2 ^ w + lsb)).1 = msb := by
  unfold ptrsSplit
  rw [Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos w), Nat.div_eq_of_lt h, Nat.add_zero]

/-- The LSBs of a two port field are the value for PTRS port 1. -/
theorem ptrsSplit_snd (w msb lsb : Nat) (h : lsb < 2 ^ w) :
    (ptrsSplit w (msb * 2 ^ w + lsb)).2 = lsb := by
  unfold ptrsSplit
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h]

/-- The two DMRS ports that a field of two PTRS values of `w` bits each indicates: the MSBs
index `msbPorts` and the LSBs index `lsbPorts`. -/
def ptrsPorts (w : Nat) (msbPorts lsbPorts : List Nat) (v : Nat) : Option Nat × Option Nat :=
  (msbPorts[(ptrsSplit w v).1]?, lsbPorts[(ptrsSplit w v).2]?)

theorem ptrsPorts_fst (w msb lsb : Nat) (msbPorts lsbPorts : List Nat) (h : lsb < 2 ^ w) :
    (ptrsPorts w msbPorts lsbPorts (msb * 2 ^ w + lsb)).1 = msbPorts[msb]? := by
  simp only [ptrsPorts, ptrsSplit_fst _ _ _ h]

theorem ptrsPorts_snd (w msb lsb : Nat) (msbPorts lsbPorts : List Nat) (h : lsb < 2 ^ w) :
    (ptrsPorts w msbPorts lsbPorts (msb * 2 ^ w + lsb)).2 = lsbPorts[lsb]? := by
  simp only [ptrsPorts, ptrsSplit_snd _ _ _ h]

/-- Minimum applicable scheduling offset: the configured value of the given index, 0 if there
is none. -/
def minSchedulingOffset (configured : List Nat) (bit : Nat) : Nat := configured.getD bit 0

/-- Redundancy version of each value of the 1 bit field used per scheduled PUSCH. -/
def rvValues : List Nat := [0, 2]

/-- The two field values select different redundancy versions. -/
theorem rvValues_nodup : rvValues.Nodup := by decide

/-- Uplink channel access types of the entries for frequency range 1. -/
inductive AccessType where
  | type1 | type2A | type2B | type2C
  deriving DecidableEq, Repr

/-- The pairs of access type and CP extension index, in the order of the table. -/
def accessKinds : List (AccessType × Nat) :=
  [(.type2C, 0), (.type2C, 2), (.type2B, 0), (.type2B, 2), (.type2A, 0), (.type2A, 1),
   (.type2A, 3), (.type1, 0), (.type1, 1), (.type1, 2), (.type1, 3)]

/-- The allowed entries in frequency range 1: each pair with the channel access priority classes
1 to 4. -/
def accessEntries : List (AccessType × Nat × Nat) :=
  accessKinds.flatMap fun k => (List.range 4).map fun p => (k.1, k.2, p + 1)

/-- No entry is listed twice. -/
theorem accessEntries_nodup : accessEntries.Nodup := by decide +kernel

/-- A list configuring every entry needs the 6 bits that the field has at most. -/
theorem accessEntries_width : accessEntries.length = 44 ∧ clog accessEntries.length = 6 := by
  decide +kernel

/-- Channel access types of the entries for frequency range 2-2. -/
def accessTypes22 : List Nat := [1, 2, 3]

end FiveGLean.TS38212.UlField
