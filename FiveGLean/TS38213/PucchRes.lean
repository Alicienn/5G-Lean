/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.PucchUci

/-!
# TS 38.213 clause 9.2.1: PUCCH resources

Common resources before dedicated configuration (hops, cyclic shift, interlace), the parameters
of a dedicated PUCCH resource, the SPS PUCCH list, and the CCE index of linked PDCCH candidates.
-/

namespace FiveGLean.TS38213.PucchRes

/-! ### Common resources -/

/-- In FR2-2 `nrofPRBs` of `PUCCH-ConfigCommon` or of a format can give the number of PRBs;
otherwise it is 1. -/
@[req "REQ-38213-9.2.1-002" "REQ-38213-9.2.1-068" "REQ-38213-9.2.1-070" "REQ-38213-9.2.1-075"]
def nPrb (fr22 : Bool) (nrofPrbs : Option Nat) : Nat := if fr22 then nrofPrbs.getD 1 else 1

/-- Before dedicated configuration the PUCCH hops unless the UE uses interlaces. -/
@[req "REQ-38213-9.2.1-004"]
def commonHopping (useInterlace : Bool) : Bool := !useInterlace

/-- The PUCCH before dedicated configuration uses the spatial filter of the PUSCH scheduled by
the RAR UL grant. -/
@[req "REQ-38213-9.2.1-006"]
def commonFilter {Filter : Type} (rarPuschFilter : Filter) : Filter := rarPuschFilter

/-- Without a HARQ-ACK codebook configuration at most one HARQ-ACK bit is generated. -/
@[req "REQ-38213-9.2.1-007"]
def bitsOk (codebookProvided : Bool) (bits : Nat) : Bool := codebookProvided || decide (bits ≤ 1)

/-- With linked search space sets the CCE index and the CORESET are those of the set with the
smaller index. -/
@[req "REQ-38213-9.2.1-009"]
def linkedSet (i j : Nat) : Nat := min i j

structure Cand where
  firstCce : Nat
  level : Nat
  index : Nat
  deriving Repr, DecidableEq

/-- The case where the CCE index is taken from the level-16 candidate: the first set has the
larger index, the first and third candidates share CCE and level, the second and fourth match
them by index and level, the CORESET of the first set is one-symbol non-interleaved, and the
second and fourth candidates start at different CCEs. -/
@[req "REQ-38213-9.2.1-010" "REQ-38213-9.2.1-011" "REQ-38213-9.2.1-012" "REQ-38213-9.2.1-014"]
def useLevel16 (set1 set2 : Nat) (c1 c2 c3 c4 : Cand) (nonInterleavedOneSymbol : Bool) : Bool :=
  decide (set2 < set1) && c1.firstCce == c3.firstCce && c1.level == c3.level &&
    c2.index == c1.index && c2.level == c1.level && c4.index == c3.index &&
    c4.level == c3.level && nonInterleavedOneSymbol && c2.firstCce != c4.firstCce

/-- The first CCE of the level-16 candidate among the second and fourth ones. -/
@[req "REQ-38213-9.2.1-013" "REQ-38213-9.2.1-015"]
def level16Cce (c2 c4 : Cand) : Nat := if c2.level = 16 then c2.firstCce else c4.firstCce

/-- The first and second hop of common resource `r`, in PRBs from the start of the uplink
subband: `offset * nRb` from one edge of a BWP of `size` PRBs, shifted by `r / nCs` resources. -/
@[req "REQ-38213-9.2.1-017" "REQ-38213-9.2.1-018" "REQ-38213-9.2.1-020" "REQ-38213-9.2.1-021"]
def commonHops (r nCs ulStart size offset nRb : Nat) : Nat × Nat :=
  let low (k : Nat) := ulStart + offset * nRb + (k / nCs) * nRb
  let high (k : Nat) := ulStart + size - offset * nRb - (1 + k / nCs) * nRb
  if r / 8 = 0 then (low r, high r) else (high (r - 8), low (r - 8))

/-- Resources `r + 8` use the hops of resource `r` in the opposite order. -/
theorem commonHops_swap (r nCs ulStart size offset nRb : Nat) (h : r < 8) :
    commonHops (r + 8) nCs ulStart size offset nRb
      = (commonHops r nCs ulStart size offset nRb).swap := by
  have h0 : r / 8 = 0 := by omega
  have h1 : (r + 8) / 8 ≠ 0 := by omega
  have h2 : r + 8 - 8 = r := by omega
  unfold commonHops
  simp only [h0, h1, h2, ite_true, ite_false, Prod.swap_prod_mk]

/-- Initial cyclic shift index `r mod N_CS`, for hopping and interlaced resources. -/
@[req "REQ-38213-9.2.1-019" "REQ-38213-9.2.1-022" "REQ-38213-9.2.1-025"]
def shiftIndex (r nCs : Nat) : Nat := r % nCs

theorem shiftIndex_lt (r nCs : Nat) (h : 0 < nCs) : shiftIndex r nCs < nCs := Nat.mod_lt _ h

/-- Interlace index of a common resource: `(m0 + r / N_CS) mod M`, `m0` being the PRB offset of
the table. -/
@[req "REQ-38213-9.2.1-023" "REQ-38213-9.2.1-024"]
def interlaceIndex (m0 r nCs M : Nat) : Nat := (m0 + r / nCs) % M

theorem interlaceIndex_lt (m0 r nCs M : Nat) (h : 0 < M) : interlaceIndex m0 r nCs M < M :=
  Nat.mod_lt _ h

/-- The UE does not expect index 15 with interlaces. -/
@[req "REQ-38213-9.2.1-030"]
def interlaceCommonIndexOk (idx : Nat) : Bool := idx != 15

/-- With interlaces the first symbol of some format 0 resources moves to 9. -/
@[req "REQ-38213-9.2.1-026" "REQ-38213-9.2.1-027" "REQ-38213-9.2.1-028"]
def firstSymbolOverride (idx r format base : Nat) : Nat :=
  if format = 0 ∧ ((idx = 0 ∧ 10 ≤ r) ∨ ((idx = 1 ∨ idx = 2) ∧ r = 15)) then 9 else base

/-- Orthogonal cover code index of a common format 1 resource: 0, except indices 3, 7 and 11
with interlaces where it is 1 for `r ≥ 10`. -/
@[req "REQ-38213-9.2.1-005" "REQ-38213-9.2.1-029"]
def commonOcc (useInterlace : Bool) (idx r : Nat) : Nat :=
  if useInterlace ∧ (idx = 3 ∨ idx = 7 ∨ idx = 11) ∧ 10 ≤ r then 1 else 0

/-! ### Dedicated resources -/

/-- A dedicated PUCCH resource, with an index and the parameters of its format. -/
@[req "REQ-38213-9.2.1-051" "REQ-38213-9.2.1-052" "REQ-38213-9.2.1-053" "REQ-38213-9.2.1-061"]
structure Resource where
  id : Nat
  startingPrb : Nat
  startingPrbSbfd : Option Nat
  secondHopPrb : Option Nat
  secondHopPrbSbfd : Option Nat
  intraSlotHopping : Bool
  interlace0 : Option Nat
  interlace1 : Option Nat
  rbSet : Option Nat
  applyTci : Option Nat
  format : Nat
  deriving Repr

/-- The first PRB, with the SBFD value for a transmission over SBFD symbols. -/
@[req "REQ-38213-9.2.1-054"]
def firstPrb (x : Resource) (sbfdSymbols : Bool) : Nat :=
  if sbfdSymbols then x.startingPrbSbfd.getD x.startingPrb else x.startingPrb

/-- The first PRB of the second hop. -/
@[req "REQ-38213-9.2.1-055" "REQ-38213-9.2.1-056"]
def secondPrb (x : Resource) (sbfdSymbols : Bool) : Option Nat :=
  if !x.intraSlotHopping then none
  else if sbfdSymbols then x.secondHopPrbSbfd.or x.secondHopPrb else x.secondHopPrb

/-- With interlaces the resource carries the first interlace, an optional second one and the
RB set. -/
@[req "REQ-38213-9.2.1-057" "REQ-38213-9.2.1-058" "REQ-38213-9.2.1-059"]
def interlacesOf (x : Resource) : List Nat := x.interlace0.toList ++ x.interlace1.toList

/-- Which of the indicated TCI states apply to the resource: 1, 2 or both (3). -/
@[req "REQ-38213-9.2.1-060"]
def appliedTciStates (x : Resource) : List Nat :=
  match x.applyTci with
  | some 3 => [1, 2]
  | some k => [k]
  | none => []

/-- Under shared spectrum access both hops are in the same RB set. -/
@[req "REQ-38213-9.2.1-062"]
def hopsSameRbSet (rbSetOf : Nat → Nat) (x : Resource) : Bool :=
  match x.secondHopPrb with
  | some p => rbSetOf x.startingPrb == rbSetOf p
  | none => true

/-- `useInterlacePUCCH-PUSCH` is configured in all UL BWPs or in none. -/
@[req "REQ-38213-9.2.1-063"]
def interlaceConsistent (bwps : List Bool) : Bool := bwps.all id || bwps.all (!·)

/-- The PRBs of a resource: those of the interlace inside the RB set. -/
@[req "REQ-38213-9.2.1-064"]
def interlacedRbs (interlace rbSet : List Nat) : List Nat := interlace.filter (rbSet.contains ·)

/-- Each interlace has 10 or 11 PRBs inside the RB set. -/
@[req "REQ-38213-9.2.1-065" "REQ-38213-9.2.1-066"]
def interlaceSizeOk (n : Nat) : Bool := n == 10 || n == 11

/-- Parameters a format carries, besides the format number. -/
structure FormatParams where
  cyclicShift : Bool
  nrofSymbols : Bool
  startingSymbol : Bool
  timeDomainOcc : Bool
  nrofPrbs : Bool
  occ : Bool
  deriving Repr, DecidableEq

@[req "REQ-38213-9.2.1-067" "REQ-38213-9.2.1-069" "REQ-38213-9.2.1-071" "REQ-38213-9.2.1-074"]
def formatParams : Nat → FormatParams
  | 0 => ⟨true, true, true, false, false, false⟩
  | 1 => ⟨true, true, true, true, false, false⟩
  | 2 | 3 => ⟨false, true, true, false, true, false⟩
  | _ => ⟨false, true, true, false, false, true⟩

/-- With the extension of formats 2 and 3 a second interlace, or else an OCC length and index,
can be given. -/
@[req "REQ-38213-9.2.1-072"]
def extension (hasSecondInterlace : Bool) : Bool × Bool := (hasSecondInterlace, !hasSecondInterlace)

/-- Format 3 with the extension uses the lowest PRBs of the interlaces. -/
@[req "REQ-38213-9.2.1-073"]
def lowestPrbs (m : Nat) (interlaces : List Nat) : List Nat := interlaces.take m

/-- The first symbol of a resource is relative to the sub-slot for a resource of a resource set
or an SPS list when `subslotLengthForPUCCH` is provided, and to the slot otherwise. -/
@[req "REQ-38213-9.2.1-076" "REQ-38213-9.2.1-077"]
def symbolOrigin (slotStart subslotStart : Nat) (subslotConfigured harqResource : Bool) : Nat :=
  if subslotConfigured ∧ harqResource then subslotStart else slotStart

/-- A resource set holds at most 32 resources for the first set and 8 for the others. -/
@[req "REQ-38213-9.2.1-079" "REQ-38213-9.2.1-081" "REQ-38213-9.2.1-082"]
def setSizeOk (setIdx nResources : Nat) : Bool := decide (nResources ≤ if setIdx = 0 then 32 else 8)

/-! ### SPS PUCCH resources -/

/-- The entry of `SPS-PUCCH-AN-List` for `o` bits: the first for up to 2 bits, then by the
payload bounds `N1`, `N2` (1706 if absent) and 1706. -/
@[req "REQ-38213-9.2.1-088" "REQ-38213-9.2.1-089" "REQ-38213-9.2.1-090" "REQ-38213-9.2.1-091"]
def spsEntry (n1 n2 : Option Nat) (o : Nat) : Nat :=
  if o ≤ 2 then 0 else if o ≤ n1.getD 1706 then 1 else if o ≤ n2.getD 1706 then 2 else 3

/-- The fourth entry covers the sizes above `N2` up to 1706 bits. -/
@[req "REQ-38213-9.2.1-092"]
def spsFourth (n1 n2 : Option Nat) (o : Nat) : Bool := spsEntry n1 n2 o == 3 && decide (o ≤ 1706)

theorem spsEntry_lt (n1 n2 : Option Nat) (o : Nat) : spsEntry n1 n2 o < 4 := by
  unfold spsEntry
  split
  · omega
  · split
    · omega
    · split <;> omega

end FiveGLean.TS38213.PucchRes
