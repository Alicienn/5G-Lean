/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38212.UlAntennaPorts
import FiveGLean.TS38212.DlAntennaPorts
import FiveGLean.TS38211.DmrsTables

/-!
# TS 38.212 antenna port tables against TS 38.211

Every row of the generated tables of clauses 7.3.1.1.2 and 7.3.1.2.2 is checked against the
DM-RS port tables of TS 38.211 (clauses 6.4.1.1.3 and 7.4.1.1.2): port numbers that exist for
the configuration, number of layers, CDM groups without data that cover the CDM groups of the
scheduled ports, and double-symbol ports only with two front-load symbols.
-/

namespace FiveGLean.TS38212

open FiveGLean.TS38211.DmrsTables

/-- CDM group of a port according to the TS 38.211 table of the configuration type. -/
def portGroup (uplink : Bool) (dmrsType port : Nat) : Option Nat :=
  let table := match uplink, dmrsType with
    | true, 1 => puschType1
    | true, _ => puschType2
    | false, 1 => pdschType1
    | false, _ => pdschType2
  let p := if uplink then port else port + 1000
  (table.find? fun r => r.port == p).map (·.cdmGroup)

/-- Ports usable with a single front-load symbol: 0 to 3 (type 1) or 0 to 5 (type 2), plus the
additional ports 8 to 11 (type 1) or 12 to 17 (type 2) of `dmrs-TypeEnh`. -/
def singleSymbolPorts (dmrsType : Nat) (enhanced : Bool) : List Nat :=
  if dmrsType == 1 then List.range 4 ++ (if enhanced then [8, 9, 10, 11] else [])
  else List.range 6 ++ (if enhanced then [12, 13, 14, 15, 16, 17] else [])

/-- Ports of a configuration, depending on `maxLength`. -/
def configPorts (dmrsType maxLength : Nat) (enhanced : Bool) : List Nat :=
  if maxLength == 1 then singleSymbolPorts dmrsType enhanced
  else if dmrsType == 1 then List.range (if enhanced then 16 else 8)
  else List.range (if enhanced then 24 else 12)

/-- The values are `0 .. n-1` for the rows, then the reserved values, and the total is a power of
two, so that the field has a whole number of bits. -/
def ApTable.valuesOk (t : ApTable) : Bool :=
  t.rows.map (·.value) == List.range t.rows.length &&
  (t.reserved.flatMap fun r => List.range' r.1 (r.2 + 1 - r.1)) ==
    List.range' t.rows.length (t.size - t.rows.length) &&
  (List.range 10).any (fun b => t.size == 2 ^ b)

/-- Ports are distinct, exist in the configuration and their number is the number of layers. -/
def ApTable.portsOk (t : ApTable) : Bool :=
  t.rows.all fun r =>
    decide r.ports.Nodup &&
    r.ports.all (fun p => (configPorts t.dmrsType t.maxLength t.enhanced).contains p) &&
    decide (t.layers.1 ≤ r.ports.length) && decide (r.ports.length ≤ t.layers.2)

/-- The CDM groups without data include the CDM group of every scheduled port, and there are at
most as many as the configuration type has. -/
def ApTable.cdmOk (uplink : Bool) (t : ApTable) : Bool :=
  t.rows.all fun r =>
    decide (1 ≤ r.cdmGroups) && decide (r.cdmGroups ≤ t.dmrsType + 1) &&
    r.ports.all fun p =>
      match portGroup uplink t.dmrsType p with
      | some g => decide (g < r.cdmGroups)
      | none => false

/-- Front-load symbols: at most `maxLength`, and the ports of the second time weight only with
two symbols. -/
def ApTable.frontOk (t : ApTable) : Bool :=
  t.rows.all fun r =>
    decide (1 ≤ r.front) && decide (r.front ≤ t.maxLength) &&
    (r.front == 2 || r.ports.all fun p => (singleSymbolPorts t.dmrsType t.enhanced).contains p)

/-- A value of the field is either a row of the table or not selectable: with contiguous row
values, any value past the last row selects nothing. -/
theorem ApTable.lookup_eq_none (t : ApTable) (h : t.rows.map (·.value) = List.range t.rows.length)
    (v : Nat) (hv : t.rows.length ≤ v) : t.lookup v = none := by
  unfold ApTable.lookup
  rw [List.find?_eq_none]
  intro r hr
  have : r.value ∈ t.rows.map (·.value) := List.mem_map_of_mem hr
  rw [h, List.mem_range] at this
  simp only [beq_iff_eq]
  omega

/-- The two uplink tables whose reserved range contradicts their rows (AMB-3890, AMB-3891). -/
def ulApDefective : List ApTable := [ulAp18A, ulAp23A]

/-- Every other uplink table has contiguous values filling a whole number of bits. -/
theorem ul_values :
    ulApTables.all (fun t => ulApDefective.contains t || t.valuesOk) = true := by decide +kernel

/-- Table 7.3.1.1.2-18A reserves "3-15" although values 3 and 4 are defined rows. -/
theorem ul_18A_defect : ulAp18A.valuesOk = false ∧ ulAp18A.lookup 3 ≠ none ∧
    (3, 15) ∈ ulAp18A.reserved := by decide +kernel

/-- Table 7.3.1.1.2-23A reserves "12-31" after the rows 0 and 1: values 2 to 11 are neither
defined nor reserved. -/
theorem ul_23A_defect : ulAp23A.valuesOk = false ∧ ulAp23A.lookup 2 = none ∧
    ulAp23A.reserved = [(12, 31)] := by decide +kernel

theorem dl_values : dlApTables.all ApTable.valuesOk = true := by decide +kernel
theorem ul_ports : ulApTables.all ApTable.portsOk = true := by decide +kernel
theorem dl_ports : dlApTables.all ApTable.portsOk = true := by decide +kernel
theorem ul_cdm : ulApTables.all (ApTable.cdmOk true) = true := by decide +kernel
theorem dl_cdm : dlApTables.all (ApTable.cdmOk false) = true := by decide +kernel
theorem ul_front : ulApTables.all ApTable.frontOk = true := by decide +kernel
theorem dl_front : dlApTables.all ApTable.frontOk = true := by decide +kernel

end FiveGLean.TS38212
