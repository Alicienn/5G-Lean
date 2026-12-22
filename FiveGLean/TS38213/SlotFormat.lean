/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.213 clause 11.1: slot configuration

* TDD-UL-DL-ConfigurationCommon with `pattern1` and optional `pattern2`
  (clause 11.1): symbol level DL/UL/flexible layout per slot.
* TDD-UL-DL-ConfigurationDedicated overriding only flexible symbols.
* Slot formats of DCI format 2_0 (Table 11.1.1-1, formats 0 to 55, 255) and
  their combination with the semi-static configuration.
* Rules for flexible symbols (scheduled reception and transmission, PDCCH
  monitoring in CORESET symbols).

Slot format indexes 56 to 254 are reserved. SBFD symbols, extended cyclic
prefix, directional collision handling and channel occupancy are out of scope.
The valid periodicities per numerology are lost by the plain conversion
(AMB-3801) and were compared with the rendered specification, as was
Table 11.1.1-1 (all 56 rows, against the source document).
-/

namespace FiveGLean.TS38213.SlotFormat

inductive Sym | D | U | F
  deriving DecidableEq, Repr

/-- Number of OFDM symbols per slot (normal cyclic prefix). -/
def slotLen : Nat := 14

def Sym.ofChar : Char → Sym
  | 'D' => .D
  | 'U' => .U
  | _ => .F

/-- Table 11.1.1-1, slot formats 0 to 3. -/
@[req "REQ-38213-11.1.1-031" "REQ-38213-11.1.1-032" "REQ-38213-11.1.1-033" "REQ-38213-11.1.1-034"]
def sfiRows0 : List String := [
  "DDDDDDDDDDDDDD",
  "UUUUUUUUUUUUUU",
  "FFFFFFFFFFFFFF",
  "DDDDDDDDDDDDDF"]

/-- Table 11.1.1-1, slot formats 4 to 7. -/
@[req "REQ-38213-11.1.1-035" "REQ-38213-11.1.1-036" "REQ-38213-11.1.1-037" "REQ-38213-11.1.1-038"]
def sfiRows1 : List String := [
  "DDDDDDDDDDDDFF",
  "DDDDDDDDDDDFFF",
  "DDDDDDDDDDFFFF",
  "DDDDDDDDDFFFFF"]

/-- Table 11.1.1-1, slot formats 8 to 11. -/
@[req "REQ-38213-11.1.1-039" "REQ-38213-11.1.1-040" "REQ-38213-11.1.1-041" "REQ-38213-11.1.1-042"]
def sfiRows2 : List String := [
  "FFFFFFFFFFFFFU",
  "FFFFFFFFFFFFUU",
  "FUUUUUUUUUUUUU",
  "FFUUUUUUUUUUUU"]

/-- Table 11.1.1-1, slot formats 12 to 15. -/
@[req "REQ-38213-11.1.1-043" "REQ-38213-11.1.1-044" "REQ-38213-11.1.1-045" "REQ-38213-11.1.1-046"]
def sfiRows3 : List String := [
  "FFFUUUUUUUUUUU",
  "FFFFUUUUUUUUUU",
  "FFFFFUUUUUUUUU",
  "FFFFFFUUUUUUUU"]

/-- Table 11.1.1-1, slot formats 16 to 19. -/
@[req "REQ-38213-11.1.1-047" "REQ-38213-11.1.1-048" "REQ-38213-11.1.1-049" "REQ-38213-11.1.1-050"]
def sfiRows4 : List String := [
  "DFFFFFFFFFFFFF",
  "DDFFFFFFFFFFFF",
  "DDDFFFFFFFFFFF",
  "DFFFFFFFFFFFFU"]

/-- Table 11.1.1-1, slot formats 20 to 23. -/
@[req "REQ-38213-11.1.1-051" "REQ-38213-11.1.1-052" "REQ-38213-11.1.1-053" "REQ-38213-11.1.1-054"]
def sfiRows5 : List String := [
  "DDFFFFFFFFFFFU",
  "DDDFFFFFFFFFFU",
  "DFFFFFFFFFFFUU",
  "DDFFFFFFFFFFUU"]

/-- Table 11.1.1-1, slot formats 24 to 27. -/
@[req "REQ-38213-11.1.1-055" "REQ-38213-11.1.1-056" "REQ-38213-11.1.1-057" "REQ-38213-11.1.1-058"]
def sfiRows6 : List String := [
  "DDDFFFFFFFFFUU",
  "DFFFFFFFFFFUUU",
  "DDFFFFFFFFFUUU",
  "DDDFFFFFFFFUUU"]

/-- Table 11.1.1-1, slot formats 28 to 31. -/
@[req "REQ-38213-11.1.1-059" "REQ-38213-11.1.1-060" "REQ-38213-11.1.1-061" "REQ-38213-11.1.1-062"]
def sfiRows7 : List String := [
  "DDDDDDDDDDDDFU",
  "DDDDDDDDDDDFFU",
  "DDDDDDDDDDFFFU",
  "DDDDDDDDDDDFUU"]

/-- Table 11.1.1-1, slot formats 32 to 35. -/
@[req "REQ-38213-11.1.1-063" "REQ-38213-11.1.1-064" "REQ-38213-11.1.1-065" "REQ-38213-11.1.1-066"]
def sfiRows8 : List String := [
  "DDDDDDDDDDFFUU",
  "DDDDDDDDDFFFUU",
  "DFUUUUUUUUUUUU",
  "DDFUUUUUUUUUUU"]

/-- Table 11.1.1-1, slot formats 36 to 39. -/
@[req "REQ-38213-11.1.1-067" "REQ-38213-11.1.1-068" "REQ-38213-11.1.1-069" "REQ-38213-11.1.1-070"]
def sfiRows9 : List String := [
  "DDDFUUUUUUUUUU",
  "DFFUUUUUUUUUUU",
  "DDFFUUUUUUUUUU",
  "DDDFFUUUUUUUUU"]

/-- Table 11.1.1-1, slot formats 40 to 43. -/
@[req "REQ-38213-11.1.1-071" "REQ-38213-11.1.1-072" "REQ-38213-11.1.1-073" "REQ-38213-11.1.1-074"]
def sfiRows10 : List String := [
  "DFFFUUUUUUUUUU",
  "DDFFFUUUUUUUUU",
  "DDDFFFUUUUUUUU",
  "DDDDDDDDDFFFFU"]

/-- Table 11.1.1-1, slot formats 44 to 47. -/
@[req "REQ-38213-11.1.1-075" "REQ-38213-11.1.1-076" "REQ-38213-11.1.1-077" "REQ-38213-11.1.1-078"]
def sfiRows11 : List String := [
  "DDDDDDFFFFFFUU",
  "DDDDDDFFUUUUUU",
  "DDDDDFUDDDDDFU",
  "DDFUUUUDDFUUUU"]

/-- Table 11.1.1-1, slot formats 48 to 51. -/
@[req "REQ-38213-11.1.1-079" "REQ-38213-11.1.1-080" "REQ-38213-11.1.1-081" "REQ-38213-11.1.1-082"]
def sfiRows12 : List String := [
  "DFUUUUUDFUUUUU",
  "DDDDFFUDDDDFFU",
  "DDFFUUUDDFFUUU",
  "DFFUUUUDFFUUUU"]

/-- Table 11.1.1-1, slot formats 52 to 55. -/
@[req "REQ-38213-11.1.1-083" "REQ-38213-11.1.1-084" "REQ-38213-11.1.1-085" "REQ-38213-11.1.1-086"]
def sfiRows13 : List String := [
  "DFFFFFUDFFFFFU",
  "DDFFFFUDDFFFFU",
  "FFFFFFFDDDDDDD",
  "DDFFFUUUDDDDDD"]

/-- Table 11.1.1-1: slot formats 0 to 55 for the normal cyclic prefix, as
strings of fourteen symbols `D`, `U`, `F`. -/
@[req "REQ-38213-11.1.1-028"]
def sfiTable : List String :=
  sfiRows0 ++
    sfiRows1 ++
    sfiRows2 ++
    sfiRows3 ++
    sfiRows4 ++
    sfiRows5 ++
    sfiRows6 ++
    sfiRows7 ++
    sfiRows8 ++
    sfiRows9 ++
    sfiRows10 ++
    sfiRows11 ++
    sfiRows12 ++
    sfiRows13

/-- The slot format of a format index of Table 11.1.1-1; `none` for the
reserved indexes 56 to 254 and for 255 (format determined by the
semi-static configuration and DCI formats). -/
def sfiFormat (i : Nat) : Option (List Sym) :=
  (sfiTable[i]?).map fun s => s.toList.map Sym.ofChar

/-- The table has 56 formats of 14 symbols each. -/
theorem sfiTable_wf : sfiTable.length = 56 ∧
    sfiTable.all (fun s => s.length == 14 && s.toList.all (fun c => c == 'D' || c == 'U' || c == 'F'))
      = true := by
  decide

/-! ### Semi-static pattern -/

/-- A TDD pattern: period in slots, DL-only slots, DL symbols after them,
UL-only slots, UL symbols before them. -/
structure Pattern where
  period : Nat
  nDlSlots : Nat
  nDlSyms : Nat
  nUlSlots : Nat
  nUlSyms : Nat
  deriving Repr, DecidableEq

/-- Well-formed pattern: the DL slots, the UL slots and the two partial
slots fit in the period. -/
def Pattern.wf (p : Pattern) : Prop :=
  p.nDlSlots + p.nUlSlots ≤ p.period ∧ p.nDlSyms < 14 ∧ p.nUlSyms < 14 ∧ 0 < p.period

/-- Symbol `s` of slot `i` of one period of a pattern: the first `nDlSlots`
slots are downlink, the last `nUlSlots` uplink, the `nDlSyms` symbols after
the DL slots are downlink, the `nUlSyms` symbols before the UL slots are
uplink, all remaining symbols are flexible. -/
@[req "REQ-38213-11.1-018" "REQ-38213-11.1-019" "REQ-38213-11.1-020" "REQ-38213-11.1-021"]
def Pattern.sym (p : Pattern) (i s : Nat) : Sym :=
  if i < p.nDlSlots then .D
  else if p.period ≤ i + p.nUlSlots then .U
  else if i = p.nDlSlots && s < p.nDlSyms then .D
  else if i + p.nUlSlots + 1 = p.period && 14 ≤ s + p.nUlSyms then .U
  else .F

/-- Symbol of slot `j` with `pattern1` followed by an optional `pattern2`
(common configuration, clause 11.1); the pair repeats. -/
@[req "REQ-38213-11.1-003" "REQ-38213-11.1-023" "REQ-38213-11.1-031" "REQ-38213-11.1-039"]
def commonSym (p1 : Pattern) (p2 : Option Pattern) (j s : Nat) : Sym :=
  match p2 with
  | none => p1.sym (j % p1.period) s
  | some q =>
    let k := j % (p1.period + q.period)
    if k < p1.period then p1.sym k s else q.sym (k - p1.period) s

/-- A slot configuration period of `us` microseconds is valid for the reference
SCS configuration `mu` (`μ_ref ∈ {0, 1, 2, 3, 5, 6}`). The clause restricts
0.625 ms to `μ ∈ {3, 5, 6}`, 1.25 ms to `{2, 3, 5, 6}`, 2.5 ms to
`{1, 2, 3, 5, 6}` and 10 ms to `{0, 1, 2, 3, 5}`. The other periods have no
stated restriction but must be a whole number of slots (0.5 ms excludes
`μ = 0`). -/
@[req "REQ-38213-11.1-013" "REQ-38213-11.1-014" "REQ-38213-11.1-015" "REQ-38213-11.1-016"]
def validPeriod (mu : Nat) (us : Nat) : Bool :=
  match us with
  | 500 => decide (mu ∈ [1, 2, 3, 5, 6])
  | 625 => decide (mu ∈ [3, 5, 6])
  | 1250 => decide (mu ∈ [2, 3, 5, 6])
  | 2500 => decide (mu ∈ [1, 2, 3, 5, 6])
  | 10000 => decide (mu ∈ [0, 1, 2, 3, 5])
  | 1000 | 2000 | 3000 | 4000 | 5000 => decide (mu ∈ [0, 1, 2, 3, 5, 6])
  | _ => false

/-- Number of slots of a period of `us` microseconds: `us · 2^mu / 1000`. -/
@[req "REQ-38213-11.1-017"]
def periodSlots (mu us : Nat) : Nat := us * 2 ^ mu / 1000

/-- Every valid period is a whole number of slots and divides 20 ms. -/
theorem validPeriod_slots : ∀ mu ∈ List.range 7, ∀ us ∈ [500, 625, 1000, 1250, 2000, 2500, 3000,
    4000, 5000, 10000], validPeriod mu us = true → (us * 2 ^ mu) % 1000 = 0 := by
  decide

/-- With a slot period of one ms-quantum the DL slots come first: a pattern
with `d` DL slots has slot 0 downlink in every symbol if `d ≥ 1`. -/
theorem sym_first_dl (p : Pattern) (h : 0 < p.nDlSlots) (s : Nat) : p.sym 0 s = .D := by
  simp [Pattern.sym, h]

/-- Within a period, the last slot is uplink in every symbol if `u ≥ 1` and it
is not a DL slot. -/
theorem sym_last_ul (p : Pattern) (hu : 0 < p.nUlSlots) (hd : p.nDlSlots < p.period)
    (s : Nat) :
    p.sym (p.period - 1) s = .U := by
  unfold Pattern.sym
  have h1 : ¬ p.period - 1 < p.nDlSlots := by
    by_cases h : p.nUlSlots = 0
    · omega
    · omega
  have h2 : p.period ≤ p.period - 1 + p.nUlSlots := by omega
  simp [h1, h2]

/-- Dedicated configuration of one slot (clause 11.1): all downlink, all
uplink, or `explicit` with leading DL and trailing UL symbols; the rest is
flexible. -/
inductive DedSlot
  | allDownlink
  | allUplink
  | explicit (nDl nUl : Nat)
  deriving Repr, DecidableEq

@[req "REQ-38213-11.1-074" "REQ-38213-11.1-075" "REQ-38213-11.1-076" "REQ-38213-11.1-078"]
def DedSlot.sym : DedSlot → Nat → Sym
  | .allDownlink, _ => .D
  | .allUplink, _ => .U
  | .explicit nDl nUl, s => if s < nDl then .D else if 14 ≤ s + nUl then .U else .F

/-- Combination of the common symbol with the dedicated one: the dedicated
configuration overrides only flexible symbols. -/
@[req "REQ-38213-11.1-068" "REQ-38213-11.1-079" "REQ-38213-11.1-083"]
def overrideFlex (common ded : Sym) : Sym := if common = .F then ded else common

/-- Downlink and uplink symbols of the common configuration are never
changed by the dedicated configuration. -/
theorem overrideFlex_keeps (c d : Sym) (h : c ≠ .F) : overrideFlex c d = c := by
  simp [overrideFlex, h]

/-- The dedicated configuration is consistent with the common one if it does
not turn a downlink symbol into uplink or the converse. -/
@[req "REQ-38213-11.1-080"]
def dedConsistent (common ded : Sym) : Bool :=
  !((common = .D && ded = .U) || (common = .U && ded = .D))

/-! ### DCI format 2_0 -/

/-- Slot format indicated by an SFI-index value combined with the
semi-static symbol: only flexible symbols can be changed by the SFI; SFI index
255 leaves the semi-static configuration. -/
@[req "REQ-38213-11.1.1-088" "REQ-38213-11.1.1-117" "REQ-38213-11.1.1-087"]
def effectiveSym (semi : Sym) (sfi : Option Sym) : Sym :=
  match sfi with
  | none => semi
  | some x => if semi = .F then x else semi

/-- The SFI never overrides DL or UL symbols of the semi-static configuration. -/
theorem effectiveSym_semi (semi : Sym) (x : Option Sym) (h : semi ≠ .F) :
    effectiveSym semi x = semi := by
  cases x <;> simp [effectiveSym, h]

/-- Effective symbols of a slot from the semi-static slot and the slot format
index of DCI format 2_0 (`none`: no SFI). Reserved indexes and 255 keep the
semi-static configuration. -/
def effectiveSlot (semi : List Sym) (sfi : Option Nat) : List Sym :=
  match sfi.bind sfiFormat with
  | none => semi
  | some f => List.zipWith (fun a b => effectiveSym a (some b)) semi f

/-- Application of an SFI that is consistent with the semi-static
configuration (no D where U and conversely, `REQ-38213-11.1.1-117`). -/
@[req "REQ-38213-11.1.1-117" "REQ-38213-11.1.1-114" "REQ-38213-11.1.1-115"]
def sfiConsistent (semi : Sym) (x : Sym) : Bool := dedConsistent semi x && (semi = .F || x ≠ .F)

/-- What a symbol allows when scheduled by DCI: reception of PDSCH/CSI-RS in
downlink symbols, and in flexible symbols (when a DCI format indicates it);
transmission in uplink symbols, and in flexible symbols when a DCI format,
RAR UL grant, fallbackRAR UL grant or successRAR indicates it. -/
@[req "REQ-38213-11.1-084" "REQ-38213-11.1-086" "REQ-38213-11.1-087" "REQ-38213-11.1.1-124"]
def canReceive (eff : Sym) (indicatedByDci : Bool) : Bool :=
  match eff with
  | .D => true
  | .F => indicatedByDci
  | .U => false

def canTransmit (eff : Sym) (indicatedByDci : Bool) : Bool :=
  match eff with
  | .U => true
  | .F => indicatedByDci
  | .D => false

/-- PDCCH in a CORESET symbol which is flexible by the semi-static
configuration is received only if the SFI indicates downlink. -/
@[req "REQ-38213-11.1.1-123"]
def pdcchMonitorable (semi : Sym) (sfi : Option Sym) : Bool :=
  effectiveSym semi sfi = .D

/-- A downlink or uplink symbol is never both receivable and transmittable
(a flexible symbol can be either, the UE does not expect both). -/
theorem not_both (e : Sym) (he : e ≠ .F) (a b : Bool) : ¬ (canReceive e a = true ∧ canTransmit e b = true) := by
  cases e <;> simp_all [canReceive, canTransmit]

end FiveGLean.TS38213.SlotFormat
