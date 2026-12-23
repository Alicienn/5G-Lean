/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36211.Epdcch
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Basic

/-!
# TS 36.211: short physical downlink control channel (clause 6.8C)
-/

namespace FiveGLean.TS36211.Spdcch

open FiveGLean.Spec

/-! ## Formats -/

/-- Table 6.8C.1-2: SCCEs of one SPDCCH of a format. -/
def scces (format : Nat) : Option Nat := [1, 2, 4, 8][format]?

/-- Table 6.8C.1-1: SREGs per SCCE, from the reference signal and the number of symbols. -/
def sregsPerScce (dmrsBased : Bool) (symbols : Nat) : Nat :=
  if dmrsBased && symbols == 3 then 6 else 4

/-! ## Symbols of an SPDCCH (Tables 6.8C.5-1 and 6.8C.5-2) -/

/-- Symbols `l` of the second slot for a slot-SPDCCH, `nCrs` symbols when CRS based. -/
def slotSymbols (dmrsBased : Bool) (nCrs : Nat) : List Nat :=
  if !dmrsBased && nCrs == 1 then [0] else [0, 1]

/-- Symbols `l`, relative to the slot, of a subslot-SPDCCH: by PDCCH length and subslot number,
with `dmrs`, one CRS symbol or two. None in subslot 0, where the DCI is carried by the PDCCH. -/
@[req "REQ-36211-6.8C.5-010" "REQ-36211-6.8C.5-012"]
def subslotSymbols (pdcch subslot : Nat) (dmrsBased : Bool) (nCrs : Nat) : List Nat :=
  let pick (d one two : List Nat) := if dmrsBased then d else if nCrs = 1 then one else two
  match subslot with
  | 1 => if pdcch = 2 then pick [2, 3, 4] [2] [2, 3] else pick [3, 4] [3] [3, 4]
  | 2 => pick [5, 6] [5] [5, 6]
  | 3 => pick [0, 1] [0] [0, 1]
  | 4 => pick [2, 3] [2] [2, 3]
  | 5 => pick [4, 5, 6] [4] [4, 5]
  | _ => []

/-- The CRS-based symbols are the first one or two of the DMRS-based ones, and the DMRS-based
ones are 2 or 3, the lengths of Table 6.8C.1-1. -/
theorem subslot_table : ∀ p ∈ [1, 2, 3], ∀ s ∈ [1, 2, 3, 4, 5],
    ((subslotSymbols p s true 0).length = 2 ∨ (subslotSymbols p s true 0).length = 3) ∧
    subslotSymbols p s false 1 = (subslotSymbols p s true 0).take 1 ∧
    subslotSymbols p s false 2 = (subslotSymbols p s true 0).take 2 := by
  decide

/-- The subslots of one slot do not share symbols. -/
theorem subslots_disjoint : ∀ p ∈ [1, 2, 3], ∀ a ∈ [1, 2, 3, 4, 5], ∀ b ∈ [1, 2, 3, 4, 5],
    a < b → (a ≤ 2 ↔ b ≤ 2) → ∀ l ∈ subslotSymbols p a true 0, l ∉ subslotSymbols p b true 0 := by
  decide

/-- A slot-SPDCCH is only in the second slot; a subslot-SPDCCH not in subslot 0. -/
@[req "REQ-36211-6.8C.5-011"]
def allowed (slotBased : Bool) (slot subslot : Nat) : Bool :=
  if slotBased then slot == 1 else subslot != 0

/-! ## Mapping -/

/-- Block interleaver of the SREGs of a candidate of `n` SCCEs: written row by row in `n` rows
of 4 columns, read column by column. -/
def interleave (n : Nat) : List Nat :=
  (List.range 4).flatMap fun c => (List.range n).map fun r => r * 4 + c

theorem mem_interleave (n x : Nat) : x ∈ interleave n ↔ x < 4 * n := by
  simp only [interleave, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨c, hc, r, hr, rfl⟩
    omega
  · intro h
    exact ⟨x % 4, Nat.mod_lt _ (by decide), x / 4, by omega, by omega⟩

theorem interleave_nodup (n : Nat) : (interleave n).Nodup := by
  unfold interleave
  rw [List.nodup_flatMap]
  constructor
  · intro c _
    exact List.Nodup.map (fun a b h => by omega) List.nodup_range
  · refine List.Pairwise.imp_of_mem ?_ List.nodup_range
    intro a b ha hb hab x hxa hxb
    simp only [List.mem_range] at ha hb
    simp only [List.mem_map, List.mem_range] at hxa hxb
    obtain ⟨r, _, rfl⟩ := hxa
    obtain ⟨r', _, h⟩ := hxb
    omega

/-- The interleaver is a permutation of the SREGs of the candidate. -/
theorem interleave_perm (n : Nat) : (interleave n).Perm (List.range (4 * n)) := by
  rw [List.perm_ext_iff_of_nodup (interleave_nodup n) List.nodup_range]
  intro x
  rw [mem_interleave, List.mem_range]

/-- What a UE knows about an element. -/
structure Ctx extends Epdcch.Ctx where
  /-- UE-specific reference signal associated with the SPDCCH. -/
  ueRs : Nat × Nat → Bool
  /-- Synchronization signal, core part of PBCH, PBCH repetition, or reserved by the PBCH. -/
  syncPbch : Nat × Nat → Bool
  /-- Symbols of Table 6.8C.5-1 or 6.8C.5-2. -/
  symbols : List Nat

/-- The element belongs to the mapping: in the SREGs, free of CRS, UE-specific reference signal
and excluded CSI reference signals, on a symbol of the table. -/
@[req "REQ-36211-6.8C.5-002" "REQ-36211-6.8C.5-003" "REQ-36211-6.8C.5-004"
  "REQ-36211-6.8C.5-005"]
def available (c : Ctx) (e : Nat × Nat) : Bool :=
  c.assigned e && !c.crs e && !c.ueRs e && !Epdcch.csiExcluded c.toCtx e && c.symbols.contains e.2

/-- Synchronization and broadcast elements are counted in the mapping but not used. -/
@[req "REQ-36211-6.8C.5-013"]
def status (c : Ctx) (e : Nat × Nat) : Mapper.Status :=
  if !available c e then .skipped else if c.syncPbch e then .counted else .sent

/-- Order of the elements of a DMRS-based SPDCCH: increasing `k`, then `l`. -/
@[req "REQ-36211-6.8C.5-014"]
def dmrsOrder (subcarriers symbols : List Nat) : List (Nat × Nat) :=
  Mapper.kThenL subcarriers symbols

/-- Order of a CRS-based SPDCCH: the SREGs (one resource block in one symbol) in the order of the
interleaver, each in increasing order of `k`. -/
def crsOrder (sregs : List (Nat × Nat)) (nScce : Nat) : List (Nat × Nat) :=
  (interleave nScce).flatMap fun i =>
    match sregs[i]? with
    | some (prb, l) => (List.range 12).map fun k => (12 * prb + k, l)
    | none => []

/-- The mapping of the symbol vectors. -/
@[req "REQ-36211-6.8C.5-001"]
def mapping {α : Type} (c : Ctx) (elements : List (Nat × Nat)) (y : List α) :
    List ((Nat × Nat) × α) :=
  Mapper.mapSymbols (status c) elements y

theorem mapping_available {α : Type} (c : Ctx) (els : List (Nat × Nat)) (y : List α) :
    ∀ p ∈ mapping c els y, available c p.1 = true ∧ c.syncPbch p.1 = false := by
  intro p hp
  have h := Mapper.mapSymbols_sent _ _ _ p hp
  unfold status at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i ha hs
      exact ⟨by simpa using ha, by simpa using hs⟩

end FiveGLean.TS36211.Spdcch
