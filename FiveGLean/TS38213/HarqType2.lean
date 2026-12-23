/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.213 clauses 9.1.3, 9.1.3.2, 9.1.3.3 and 9.3: Type-2 variants and UCI offsets on PUSCH

* Disabled HARQ processes and inapplicable feedback timing (clause 9.1.3).
* The Type-2 codebook in a PUSCH and Table 9.1.3-2 (clause 9.1.3.2).
* The grouped codebook of two PDSCH groups, `pdsch-HARQ-ACK-Codebook-r16` (clause 9.1.3.3).
* Which beta offsets a PUSCH takes, Tables 9.3-3 and 9.3-3A, and the UTO-UCI bitmap
  (clauses 9.3, 9.3.1).
-/

namespace FiveGLean.TS38213.Type2

/-! ### General (clause 9.1.3) -/

/-- A transport block of a HARQ process with disabled feedback has no bits in the Type-2
codebook. -/
@[req "REQ-38213-9.1.3-005" "REQ-38213-9.1.3-006"]
def keptPdschs (pdschs : List (Bool × Bool)) : List Bool :=
  (pdschs.filter (·.1)).map (·.2)

theorem keptPdschs_length (p : List (Bool × Bool)) :
    (keptPdschs p).length = p.countP (·.1) := by
  simp [keptPdschs, List.countP_eq_length_filter]

/-- A DCI format with an inapplicable feedback timing has its HARQ-ACK sent in the slot given by
a later DCI format with an applicable value, or not at all. -/
@[req "REQ-38213-9.1.3-009" "REQ-38213-9.1.3-010" "REQ-38213-9.1.3-016"]
def deferredSlot (first : Option Nat) (later : List (Option Nat)) : Option Nat :=
  first.orElse fun _ => later.findSome? id

theorem deferredSlot_applicable (s : Nat) (l : List (Option Nat)) :
    deferredSlot (some s) l = some s := rfl

/-! ### On a PUSCH (clause 9.1.3.2) -/

/-- Table 9.1.3-2: the DAI field `(MSB, LSB)` of the scheduling DCI format. -/
@[req "REQ-38213-9.1.3.2-006" "REQ-38213-9.1.3.2-018" "REQ-38213-9.1.3.2-019"
  "REQ-38213-9.1.3.2-021"]
def ulDaiValue (field : Fin 4) : Nat := field.val + 1

/-- The DAI value is the number of counted pairs `X ≥ 1` modulo 4, with 0 written 4. -/
theorem ulDaiValue_counts (x : Nat) (hx : 1 ≤ x) :
    ulDaiValue ⟨(x - 1) % 4, Nat.mod_lt _ (by decide)⟩ % 4 = x % 4 := by
  simp only [ulDaiValue]; omega

/-- With the DAI value 4 and no PDCCH received, no codebook is generated: the field means that
nothing is expected. -/
@[req "REQ-38213-9.1.3.2-010" "REQ-38213-9.1.3.2-012"]
def noCodebook (vUl : Nat) (receivedPdcch : Bool) : Bool := vUl == 4 && !receivedPdcch

/-- Without a DAI field the PUSCH takes no codebook when nothing was received. -/
@[req "REQ-38213-9.1.3.2-002" "REQ-38213-9.1.3.2-003" "REQ-38213-9.1.3.2-004"]
def puschWithoutDai (receivedAny : Bool) : Bool := receivedAny

/-! ### Grouped codebook (clause 9.1.3.3) -/

/-- The second HARQ-ACK information, of group `(g + 1) mod 2`: its bits, or, when the indicated
new feedback indicator does not match the current one, NACKs sized by the DAI of that group
(clause 9.1.3.1 with `M = 0` and `V_temp2 = V_DAI`). -/
@[req "REQ-38213-9.1.3.3-020" "REQ-38213-9.1.3.3-027"]
def secondGroup (indicated : Option Bool) (current : Bool) (nTb : Nat) (vDai : Option Nat)
    (bits : List Bool) : List Bool :=
  match indicated with
  | some v => if v != current then List.replicate (nTb * vDai.getD 0) false else bits
  | none => bits

/-- `q = 0`: only group `g`. `q = 1`: both, group 0 first. -/
@[req "REQ-38213-9.1.3.3-029" "REQ-38213-9.1.3.3-030" "REQ-38213-9.1.3.3-033"
  "REQ-38213-9.1.3.3-035"]
def grouped (g q : Bool) (first second sps : List Bool) : List Bool :=
  (if !q then first else if g then second ++ first else first ++ second) ++ sps

/-- With both groups requested the codebook does not depend on which group the DCI format
indicates: the bits of group 0 come first. -/
theorem grouped_order (g : Bool) (b0 b1 sps : List Bool) :
    grouped g true (if g then b1 else b0) (if g then b0 else b1) sps = b0 ++ b1 ++ sps := by
  cases g <;> simp [grouped]

theorem grouped_only_first (g : Bool) (a b s : List Bool) : grouped g false a b s = a ++ s := by
  simp [grouped]

/-- The power bit count adds the second group when it is requested. -/
@[req "REQ-38213-9.1.3.3-049" "REQ-38213-9.1.3.3-050"]
def nHarqGroups (q : Bool) (ng nOther : Nat) : Nat := if q then ng + nOther else ng

/-! ### Beta offsets of a PUSCH (clause 9.3) -/

/-- Where the beta offsets come from. -/
inductive BetaSource
  /-- `betaOffsets = 'semiStatic'` -/
  | semiStatic
  /-- the first of the values of `betaOffsets = 'dynamic'`, for DCI format 0_0 -/
  | firstDynamic
  /-- the first of the values of `CG-UCI-OnPUSCH = 'dynamic'`, for a configured grant -/
  | firstDynamicCg
  /-- the beta_offset indicator field of the DCI format -/
  | indicated
  /-- the values of `CG-UCI-OnPUSCH` of a configured grant -/
  | configuredGrant
  deriving Repr, DecidableEq

/-- The PUSCH as far as the beta offsets go. -/
structure Pusch where
  configuredGrant : Bool := false
  /-- `CG-UCI-OnPUSCH = 'semiStatic'` -/
  cgSemiStatic : Bool := true
  dci00 : Bool := false
  indicatorField : Bool := false
  /-- `betaOffsets = 'dynamic'` -/
  dynamic : Bool := false
  deriving Repr, DecidableEq

@[req "REQ-38213-9.3-004" "REQ-38213-9.3-006" "REQ-38213-9.3-008" "REQ-38213-9.3-010"]
def betaSource (p : Pusch) : BetaSource :=
  if p.configuredGrant then (if p.cgSemiStatic then .configuredGrant else .firstDynamicCg)
  else if p.indicatorField then .indicated
  else if p.dci00 && p.dynamic then .firstDynamic
  else .semiStatic

/-- A DCI format with a beta_offset indicator field selects with it. -/
@[req "REQ-38213-9.3-021" "REQ-38213-9.3-022"]
def indicatedIndex (values : List Nat) (field : Nat) : Option Nat := values[field]?

/-- Tables 9.3-3 and 9.3-3A: a two bit indicator picks one of four configured indexes, a one bit
indicator one of two. -/
@[req "REQ-38213-9.3-083" "REQ-38213-9.3-089" "REQ-38213-9.3-093" "REQ-38213-9.3-099"]
def betaEntry (bits field : Nat) : Option Nat :=
  if (bits = 1 ∨ bits = 2) ∧ field < 2 ^ bits then some (field + 1) else none

theorem betaEntry_lt (b f e : Nat) (h : betaEntry b f = some e) : e ≤ 2 ^ b := by
  unfold betaEntry at h
  split at h
  · rename_i hc; simp at h; omega
  · cases h

/-- The CG-UCI and UTO-UCI have the priority of the PUSCH; with `cg-UCI-Multiplexing` or UTO-UCI
the HARQ-ACK of that priority is encoded jointly. -/
@[req "REQ-38213-9.3-025" "REQ-38213-9.3-026" "REQ-38213-9.3-029" "REQ-38213-9.3-030"]
def jointlyEncoded (puschPriority ackPriority : Nat) (multiplexing : Bool) : Bool :=
  multiplexing && puschPriority == ackPriority

/-! ### UTO-UCI (clause 9.3.1) -/

/-- The UTO-UCI bitmap: bit 1 means the UE will not transmit that configured grant occasion; a
reported 1 stays 1 in later reports. The new bitmap starts `shift` occasions after the previous
one, so that bit `i` of it is about the same occasion as bit `i + shift` of the previous one. -/
@[req "REQ-38213-9.3.1-001" "REQ-38213-9.3.1-002" "REQ-38213-9.3.1-004"
  "REQ-38213-9.3.1-005"]
def utoUpdate (shift : Nat) (previous new : List Bool) : List Bool :=
  new.mapIdx fun i b => b || previous.getD (i + shift) false

theorem utoUpdate_keeps (shift : Nat) (previous new : List Bool) (i : Nat) (h : i < new.length)
    (hp : previous.getD (i + shift) false = true) :
    (utoUpdate shift previous new)[i]? = some true := by
  unfold utoUpdate
  rw [List.getElem?_eq_getElem (by simpa using h)]
  simp at hp ⊢
  simp [hp]

/-- With unpaired spectrum the occasions that collide with downlink symbols are left out. -/
@[req "REQ-38213-9.3.1-003"]
def utoOccasions (occasions : List (Nat × Bool)) : List Nat :=
  (occasions.filter fun o => !o.2).map (·.1)

end FiveGLean.TS38213.Type2
