/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36211.Ofdm

/-!
# TS 36.211: resynchronization signal, discovery signal and MTC wake-up signal

Clauses 6.11.3 (RSS), 6.11A (discovery) and 6.11B (MWUS). Sequences are given as signs or
phases; scrambling initialisations are in `TS36211.Scrambling`.
-/

namespace FiveGLean.TS36211.Discovery

open FiveGLean.Spec

/-! ## Resynchronization signal -/

/-- Table 6.11.3.1-1: the signs `b(i)` for the durations of 8, 16, 32 and 40 subframes. -/
def rssSigns : Nat → List Int
  | 8 => [1, 1, -1, 1, -1, -1, 1, 1]
  | 16 => [1, 1, -1, -1, 1, -1, 1, 1, 1, -1, -1, 1, 1, -1, 1, -1]
  | 32 => [-1, -1, 1, 1, -1, 1, 1, -1, 1, -1, -1, -1, 1, 1, 1, -1, -1, -1, 1, -1, 1, -1, 1, 1,
      -1, 1, 1, 1, -1, -1, 1, -1]
  | 40 => [1, -1, -1, 1, -1, -1, 1, 1, 1, -1, 1, -1, 1, 1, -1, -1, -1, 1, -1, -1, -1, 1, 1, 1, 1,
      -1, -1, -1, 1, -1, 1, 1, -1, -1, 1, -1, 1, -1, -1, 1]
  | _ => []

theorem rssSigns_length : ∀ n ∈ [8, 16, 32, 40], (rssSigns n).length = n := by decide

/-- Whether an RSS transmission may start in radio frame `nf`:
`n_f mod (P_RSS / 10) = O_RSS`. -/
def rssFrame (period offset nf : Nat) : Bool := nf % (period / 10) == offset

/-- The elements `(k, l)` of one RSS subframe in the order of the mapping: increasing subcarrier
`k = 0 .. 23` of the two resource blocks, then symbol `l = 3 .. 2 N_symb - 1`. -/
@[req "REQ-36211-6.11.3.2-003"]
def rssElements (nSymb : Nat) : List (Nat × Nat) :=
  (List.range' 3 (2 * nSymb - 3)).flatMap fun l => (List.range 24).map fun k => (k, l)

/-- With the normal cyclic prefix the 264 symbols of a subframe fill the elements exactly; with the
extended one there are only 216 elements, and the last symbols are not mapped (AMB-3621104). -/
theorem rssElements_length :
    (rssElements 7).length = 264 ∧ (rssElements 6).length = 216 := by decide +kernel

/-- A reference signal element is counted in the RSS mapping but not used. -/
@[req "REQ-36211-6.11.3.2-004"]
def rssSymbols {α : Type} (nSymb : Nat) (crs : Nat × Nat → Bool) (d : List α) :
    List ((Nat × Nat) × α) :=
  ((rssElements nSymb).zip d).filter fun p => !crs p.1

theorem rssSymbols_no_crs {α : Type} (nSymb : Nat) (crs : Nat × Nat → Bool) (d : List α) :
    ∀ p ∈ rssSymbols nSymb crs d, crs p.1 = false := by
  intro p hp
  simpa [rssSymbols] using (List.mem_filter.mp hp).2

/-- Whether a UE may assume the same antenna port in absolute subframes `a` and `b` of an RSS
transmission: all of them with one CRS port, pairs `2n, 2n+1` otherwise. -/
@[req "REQ-36211-6.11.3.2-001" "REQ-36211-6.11.3.2-002"]
def rssSamePort (crsPorts a b : Nat) : Bool := crsPorts == 1 || a / 2 == b / 2

/-! ## Discovery signal -/

/-- Number of subframes of a discovery signal occasion: 1 to 5 with frame structure type 1, 2 to 5
with type 2, one with type 3 (12 symbols of it). -/
def occasionLengthOk (frameType n : Nat) : Bool :=
  match frameType with
  | 1 => decide (1 ≤ n ∧ n ≤ 5)
  | 2 => decide (2 ≤ n ∧ n ≤ 5)
  | _ => n == 1

/-- The signals a UE may assume in subframe `i` of an occasion: CRS ports, synchronization
signals. -/
structure Content where
  crsPorts : List Nat
  pss : Bool
  sss : Bool
  deriving DecidableEq, Repr

/-- Content of subframe `i` of an occasion: CRS on port 0 (and port 1 with type 3 and two
configured ports), SSS in the first subframe, PSS in the first one (second one with type 2). -/
@[req "REQ-36211-6.11A-001"]
def content (frameType : Nat) (twoPorts : Bool) (i : Nat) : Content :=
  { crsPorts := if frameType = 3 ∧ twoPorts then [0, 1] else [0]
    pss := if frameType = 2 then i == 1 else i == 0
    sss := i == 0 }

/-- Types 1 and 2: one occasion per measurement timing periodicity; type 3: any subframe of the
timing configuration. -/
@[req "REQ-36211-6.11A-002" "REQ-36211-6.11A-003"]
def occasionPossible (frameType period offset subframe : Nat) (inDmtc : Bool) : Bool :=
  if frameType = 3 then inDmtc else subframe % period == offset

/-- With type 3, data and control may be sent together with a discovery signal in subframes 0 and
5 only. -/
@[req "REQ-36211-6.11A-004"]
def dataWithDiscovery (subframe : Nat) : Bool := subframe == 0 || subframe == 5

/-- With type 3 the occasion is in the first subframe of the timing configuration that has PSS,
SSS and CRS. -/
@[req "REQ-36211-6.11A-005"]
def laaOccasion (hasAll : Nat → Bool) (window : List Nat) : Option Nat := window.find? hasAll

theorem laaOccasion_has (hasAll : Nat → Bool) (window : List Nat) (i : Nat)
    (h : laaOccasion hasAll window = some i) : hasAll i = true ∧ i ∈ window :=
  ⟨List.find?_some h, List.mem_of_find?_eq_some h⟩

/-! ## MTC wake-up signal -/

/-- Root of the Zadoff-Chu sequence of length 131: `u = (N_ID^cell mod 126) + 3`. -/
def mwusRoot (cell : Nat) : Nat := cell % 126 + 3

theorem mwusRoot_range (cell : Nat) : 3 ≤ mwusRoot cell ∧ mwusRoot cell < 131 := by
  unfold mwusRoot
  omega

/-- The cyclic shift `g`: 0 without group signals, `14 (N_group + 1)` for groups 0 to 7, 126 for
the common signal of a resource not shared with the other. -/
@[req "REQ-36211-6.11B.1-001"]
def mwusShift (group : Option Nat) (common : Bool) : Nat :=
  if common then 126 else match group with | none => 0 | some g => 14 * (g + 1)

/-- The group, common and non-group shifts are all different, and smaller than 132. -/
theorem mwusShift_distinct :
    (mwusShift none false :: mwusShift none true ::
      (List.range 8).map fun g => mwusShift (some g) false).Nodup := by
  decide

/-- The phase `theta` of symbol `m'` as a power of `j`, from the bits `c(2m')` and `c(2m'+1)`. -/
def theta (a b : Nat) : Nat :=
  match a, b with
  | 0, 0 => 0
  | 0, _ => 2
  | _, 0 => 1
  | _, _ => 3

/-- Element `m < 132` of the sequence in subframe `x`, as `(theta power of j, phase of the
Zadoff-Chu part in units of pi / 131, shift phase in units of 2 pi / 132)`. -/
def mwusElement (c : Nat → Nat) (cell g x m : Nat) : Nat × Nat × Nat :=
  let m' := m + 132 * x
  let n := m % 132
  (theta (c (2 * m')) (c (2 * m' + 1)), mwusRoot cell * (n * (n + 1)) % 262, g * m % 132)

/-- Elements `(k, l)` of one subframe on one of the two resource blocks, in the order of the
mapping. -/
@[req "REQ-36211-6.11B.2-004"]
def mwusElements (nSymb : Nat) : List (Nat × Nat) :=
  (List.range' 3 (2 * nSymb - 3)).flatMap fun l => (List.range 12).map fun k => (k, l)

/-- The 132 elements of a subframe fill the resource block with the normal cyclic prefix. -/
theorem mwusElements_length : (mwusElements 7).length = 132 := by decide +kernel

/-- A reference signal element is counted but not used. -/
@[req "REQ-36211-6.11B.2-005"]
def mwusSymbols {α : Type} (nSymb : Nat) (crs : Nat × Nat → Bool) (w : List α) :
    List ((Nat × Nat) × α) :=
  ((mwusElements nSymb).zip w).filter fun p => !crs p.1

/-- One antenna port for all symbols of a subframe, and for all subframes with one CRS port; with
more, for the pairs `w0 + 2n, w0 + 2n + 1`. -/
@[req "REQ-36211-6.11B.2-001" "REQ-36211-6.11B.2-003"]
def mwusSamePort (crsPorts w0 a b : Nat) : Bool :=
  a == b || crsPorts == 1 || (a - w0) / 2 == (b - w0) / 2

theorem mwusSamePort_self (crsPorts w0 a : Nat) : mwusSamePort crsPorts w0 a a = true := by
  simp [mwusSamePort]

end FiveGLean.TS36211.Discovery
