/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38212.Dci02
import FiveGLean.TS38212.Dci12
import FiveGLean.TS38212.DlAntennaPorts
import FiveGLean.TS38212.UlAntennaPorts

/-!
# TS 38.212 clause 7.3: field widths that depend on a condition

The widths of some DCI fields, as functions of the parameters their sentences name. Format 0_2
states "0, 1, 2 or 4 bits" for the downlink assignment index and then one to six bits
(docs/findings, F38212-10): only the second statement is linked.
-/

namespace FiveGLean.TS38212.WidthRules

open FiveGLean.TS38212.Fallback (clog)

/-! ## Format 1_2 -/

/-- `K2`: `resourceAllocationType1GranularityDCI-1-2`, or 1 when it is not configured. -/
@[req "REQ-38212-7.3.1.2.3-015"]
def granularity12 (configured : Option Nat) : Nat := configured.getD 1

/-- The rate matching indicator: one bit for each configured group, group 1 first (MSB). -/
@[req "REQ-38212-7.3.1.2.3-026"]
def rateMatchField (group1 group2 : Option Bool) : List Bool := group1.toList ++ group2.toList

theorem rateMatchField_length (group1 group2 : Option Bool) :
    (rateMatchField group1 group2).length = group1.isSome.toNat + group2.isSome.toNat := by
  cases group1 <;> cases group2 <;> rfl

/-- HARQ process number: the extended size parameter when configured, otherwise
`harq-ProcessNumberSizeDCI-1-2`. -/
@[req "REQ-38212-7.3.1.2.3-035" "REQ-38212-7.3.1.2.3-036" "REQ-38212-7.3.1.2.3-037"]
def harqBits12 (extended : Option (Fin 6)) (base : Fin 5) : Nat :=
  (extended.map Fin.val).getD base.val

theorem harqBits12_le (extended : Option (Fin 6)) (base : Fin 5) :
    harqBits12 extended base ≤ 5 := by
  cases extended <;> simp [harqBits12] ; omega

/-- The list of enhanced Type 3 codebooks: the secondary one for the secondary PUCCH group of
a UE with a PUCCH-SCell. -/
@[req "REQ-38212-7.3.1.2.3-062"]
def type3Entries (pucchSCell secondaryGroup : Bool) (primary secondary : Nat) : Nat :=
  if pucchSCell && secondaryGroup then secondary else primary

/-- Enhanced Type 3 codebook indicator. -/
@[req "REQ-38212-7.3.1.2.3-060" "REQ-38212-7.3.1.2.3-061"]
def type3Bits (configured : Bool) (entries : Nat) : Nat :=
  if configured then clog entries else 0

/-- With at most eight configured codebooks the indicator has at most three bits. -/
@[req "REQ-38212-7.3.1.2.3-059"]
theorem type3Bits_le (configured : Bool) (entries : Nat) (h : entries ≤ 8) :
    type3Bits configured entries ≤ 3 := by
  cases configured
  · simp [type3Bits]
  · exact Dci12.clog_le (b := 3) h

/-- Every downlink antenna port table needs four to eight bits. -/
theorem dlApTables_bits :
    (dlApTables.all fun t => 4 ≤ clog t.size && clog t.size ≤ 8) = true := by
  decide +kernel

/-- The antenna port field of format 1_2, with the widths of the tables of its mapping types
(`0` for a mapping type that is not configured), has 0 or 4 to 8 bits. -/
@[req "REQ-38212-7.3.1.2.3-066"]
theorem portBits12_mem (c : Dci12.Cfg)
    (hA : c.portBitsA = 0 ∨ ∃ t ∈ dlApTables, c.portBitsA = clog t.size)
    (hB : c.portBitsB = 0 ∨ ∃ t ∈ dlApTables, c.portBitsB = clog t.size) :
    c.portBits ∈ [0, 4, 5, 6, 7, 8] := by
  have range : ∀ n, (n = 0 ∨ ∃ t ∈ dlApTables, n = clog t.size) →
      n = 0 ∨ 4 ≤ n ∧ n ≤ 8 := by
    rintro n (h0 | ⟨t, ht, rfl⟩)
    · exact .inl h0
    · have := List.all_eq_true.mp dlApTables_bits t ht
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      exact .inr this
  have a := range _ hA
  have b := range _ hB
  simp only [Dci12.Cfg.portBits, List.mem_cons, List.not_mem_nil, or_false]
  split <;> omega

/-! ## Format 1_3 -/

/-- Transmission configuration indication of format 1_3: `tci-PresentInDCI` enabled and
`tci-ListDCI-1-3` configured with `entries` entries. -/
@[req "REQ-38212-7.3.1.2.4-135" "REQ-38212-7.3.1.2.4-136" "REQ-38212-7.3.1.2.4-137"]
def tciBits13 (enabled : Bool) (entries : Option Nat) : Nat :=
  match enabled, entries with
  | true, some n => clog n
  | _, _ => 0

/-! ## Format 1_0 -/

/-- The RNTIs for which format 1_0 can carry LSBs of the SFN. -/
inductive SfnRnti
  | msgB
  | ra

/-- LSBs of SFN. `window` is the configured response window in milliseconds:
`msgB-responseWindow`, or `ra-ResponseWindow` (`-v1610`) for RA-RNTI. -/
@[req "REQ-38212-7.3.1.2.1-109"]
def sfnBits (rnti : SfnRnti) (shared : Bool) (window : Nat) : Nat :=
  match rnti with
  | .msgB => if 10 < window then 2 else 0
  | .ra => if shared && 10 < window then 2 else 0

/-! ## Format 0_2 -/

/-- A downlink assignment index that is not configured takes no bit. -/
@[req "REQ-38212-7.3.1.1.3-046"]
theorem dai02_absent (dynamic two : Bool) (mc : Dci02.Multicast) :
    (Dci02.daiWidths false dynamic two mc).sum = 0 := by
  simp [Dci02.daiWidths]

/-- A configured one takes one to six bits. -/
@[req "REQ-38212-7.3.1.1.3-047"]
theorem dai02_present (dynamic two : Bool) (mc : Dci02.Multicast) :
    (Dci02.daiWidths true dynamic two mc).sum ∈ [1, 2, 3, 4, 5, 6] := by
  cases dynamic <;> cases two <;> cases mc <;> decide

/-- `L_max` for non-codebook based transmission. `dci02` is `maxMIMO-LayersDCI-0-2`, `sdm` and
`sfn` are its variants for SDM and SFN, `ueMax` is what the UE supports on the cell. -/
@[req "REQ-38212-7.3.1.1.3-076" "REQ-38212-7.3.1.1.3-077" "REQ-38212-7.3.1.1.3-078"
  "REQ-38212-7.3.1.1.3-079"]
def lmax02 (supports : Bool) (dci02 sdm sfn : Option Nat) (ueMax : Nat) : Nat :=
  match supports, dci02 with
  | true, some d =>
    match sdm, sfn with
    | some s, _ => max d s
    | none, some f => max d f
    | none, none => d
  | _, _ => ueMax

@[req "REQ-38212-7.3.1.1.3-080"]
theorem lmax02_otherwise (supports : Bool) (dci02 sdm sfn : Option Nat) (ueMax : Nat)
    (h : supports = false ∨ dci02 = none) : lmax02 supports dci02 sdm sfn ueMax = ueMax := by
  rcases h with rfl | rfl
  · rfl
  · cases supports <;> rfl

/-- The antenna port field of format 0_2; `tableBits` is the width of the applicable table. -/
def antennaBits02 (present : Bool) (tableBits : Nat) : Nat := if present then tableBits else 0

@[req "REQ-38212-7.3.1.1.3-150"]
theorem antennaBits02_absent (tableBits : Nat) : antennaBits02 false tableBits = 0 := rfl

/-- With any uplink antenna port table the field has two to six bits. -/
@[req "REQ-38212-7.3.1.1.3-151"]
theorem antennaBits02_present (t : ApTable) (h : t ∈ ulApTables) :
    antennaBits02 true (clog t.size) ∈ [2, 3, 4, 5, 6] := by
  have all : (ulApTables.all fun t => [2, 3, 4, 5, 6].contains (clog t.size)) = true := by
    decide +kernel
  simpa [antennaBits02] using List.all_eq_true.mp all t h

/-! ## Format 2_3 -/

/-- The closed loop indicators of the carriers: `(twoStates, value)` for each carrier, where
`twoStates` is `srs-TwoSeparatePowerControlAdjustmentStates`. -/
@[req "REQ-38212-7.3.1.3.4-012"]
def loopBits (carriers : List (Bool × Bool)) : List Bool :=
  carriers.filterMap fun c => if c.1 then some c.2 else none

theorem loopBits_length (carriers : List (Bool × Bool)) :
    (loopBits carriers).length = (carriers.filter (·.1)).length := by
  induction carriers with
  | nil => rfl
  | cons c cs ih => cases h : c.1 <;> simp_all [loopBits]

end FiveGLean.TS38212.WidthRules
