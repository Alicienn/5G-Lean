/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.List.Nodup

/-!
# TS 38.214 clause 5.1.2.3 and VRB-to-PRB mapping: PRB bundling and interleaving

* The VRB-to-PRB mapping of downlink resource allocation type 1: non-interleaved (identity) and
  interleaved with bundle size `L ∈ {2, 4}` (the interleaver of TS 38.211 clause 7.3.1.6, with
  `R = 2` rows). The mapping is defined in TS 38.211, which is not part of the converted
  specification set; it is written from the published specification (AMB-3832). TS 38.214 only
  refers to it, so these declarations carry no requirement links.
* PRB bundling (clause 5.1.2.3): the precoding granularity `P'_BWP`, the selection of the bundle
  size for static and dynamic bundling, the sizes of the first and last PRG, the PRG of a PRB, and
  the assignment of PRGs to the two TCI states of the FDM schemes. The PRG size equations are
  missing from the converted text (AMB-3833).
-/

namespace FiveGLean.TS38214

/-! ### Interleaved VRB-to-PRB mapping -/

/-- Number of resource block bundles of a BWP starting at CRB `nStart` with `nSize` PRBs:
`⌈(nSize + nStart mod L) / L⌉`. -/
def vrbNumBundles (nStart nSize L : Nat) : Nat := (nSize + nStart % L + L - 1) / L

/-- Bundle `j` of the VRB domain is mapped to bundle `f j` of the PRB domain: with `C = ⌊N/2⌋`
columns and `R = 2` rows, bundle `j = 2c + r` goes to `r·C + c`; the last bundle is mapped to
itself. -/
def vrbBundleMap (n j : Nat) : Nat :=
  if j + 1 = n then j else (j % 2) * (n / 2) + j / 2

theorem vrbBundleMap_lt {n j : Nat} (h : j < n) : vrbBundleMap n j < n := by
  unfold vrbBundleMap
  split
  · omega
  · rcases Nat.mod_two_eq_zero_or_one j with h2 | h2 <;> simp [h2] <;> omega

theorem vrbBundleMap_inj {n a b : Nat} (ha : a < n) (hb : b < n)
    (h : vrbBundleMap n a = vrbBundleMap n b) : a = b := by
  unfold vrbBundleMap at h
  rcases Nat.mod_two_eq_zero_or_one a with h2 | h2 <;>
  rcases Nat.mod_two_eq_zero_or_one b with h3 | h3 <;>
  split at h <;> split at h <;> (try simp only [h2, h3] at h) <;> omega

/-- The bundle interleaver is a permutation of `0 .. n-1`. -/
theorem vrbBundleMap_perm (n : Nat) :
    ((List.range n).map (vrbBundleMap n)).Perm (List.range n) := by
  have hnd : ((List.range n).map (vrbBundleMap n)).Nodup := by
    refine List.Nodup.map_on ?_ List.nodup_range
    intro a ha b hb h
    exact vrbBundleMap_inj (List.mem_range.mp ha) (List.mem_range.mp hb) h
  have hsub : ((List.range n).map (vrbBundleMap n)) ⊆ List.range n := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (vrbBundleMap_lt (List.mem_range.mp hj))
  exact (hnd.subperm hsub).perm_of_length_le (by simp)

/-- Size of bundle `j` in PRBs for a BWP `(nStart, nSize)` and bundle size `L`: the first bundle
has `L − nStart mod L` PRBs, the last one `(nStart + nSize) mod L` (or `L` if that is 0), all the
others `L`. -/
def vrbBundleSize (nStart nSize L j : Nat) : Nat :=
  let n := vrbNumBundles nStart nSize L
  if n = 1 then nSize
  else if j = 0 then L - nStart % L
  else if j + 1 = n then (if (nStart + nSize) % L = 0 then L else (nStart + nSize) % L)
  else L

/-- First PRB (relative to the BWP) of bundle `j` of the (VRB or PRB) domain. -/
def vrbBundleStart (nStart L j : Nat) : Nat := if j = 0 then 0 else j * L - nStart % L

/-- VRB-to-PRB mapping. `interleaved = none` is the non-interleaved mapping (identity); with
`some L` the VRB `v` (relative to the BWP) in bundle `j` goes to the same offset of bundle
`vrbBundleMap n j`. -/
def vrbToPrb (interleaved : Option Nat) (nStart nSize v : Nat) : Nat :=
  match interleaved with
  | none => v
  | some L =>
    let n := vrbNumBundles nStart nSize L
    let j := (v + nStart % L) / L
    vrbBundleStart nStart L (vrbBundleMap n j) + (v - vrbBundleStart nStart L j)

/-- The non-interleaved mapping is the identity. -/
theorem vrbToPrb_none (nStart nSize v : Nat) : vrbToPrb none nStart nSize v = v := rfl

/-! ### PRB bundling (clause 5.1.2.3) -/

/-- The precoding granularity `P'_BWP`: 2, 4 or wideband. -/
inductive PrgSize where
  | n2
  | n4
  | wideband
  deriving DecidableEq, Repr

/-- Number of PRBs of a granularity other than wideband. -/
def PrgSize.prbs : PrgSize → Option Nat
  | .n2 => some 2
  | .n4 => some 4
  | .wideband => none

/-- The RRC configuration `prb-BundlingType`. -/
inductive PrbBundlingCfg where
  | notConfigured
  | staticBundling (size : PrgSize)
  | dynamicBundling (set1 : List PrgSize) (set2 : PrgSize)
  deriving DecidableEq, Repr

/-- The PRG size `P'_BWP` of a PDSCH scheduled by DCI format 1_1 with CRC scrambled by C-RNTI,
MCS-C-RNTI or CS-RNTI. `indicator` is the PRB bundling size indicator of the DCI, `contiguous`
tells whether the scheduled PRBs are contiguous, `schedPrbs` is their number and `bwpSize` is the
size of the bandwidth part.

* not configured: 2 PRBs;
* static bundling: the configured `bundleSize`;
* dynamic bundling: indicator 0 selects the value of the second set; indicator 1 selects the single
  value of the first set, or, with two values (2 or 4, and wideband), wideband if the scheduled
  PRBs are contiguous and more than half of the bandwidth part, otherwise that other value. -/
@[req "REQ-38214-5.1.2.3-014" "REQ-38214-5.1.2.3-017" "REQ-38214-5.1.2.3-018"
  "REQ-38214-5.1.2.3-021"]
def prgSizeSelect (cfg : PrbBundlingCfg) (indicator contiguous : Bool) (schedPrbs bwpSize : Nat) :
    PrgSize :=
  match cfg with
  | .notConfigured => .n2
  | .staticBundling s => s
  | .dynamicBundling set1 set2 =>
    if !indicator then set2
    else match set1 with
      | [s] => s
      | [a, b] =>
        let other := if a == .wideband then b else a
        if contiguous && bwpSize < 2 * schedPrbs then .wideband else other
      | _ => set2

/-- The two valued first set with indicator 1: wideband iff contiguous and larger than half of the
bandwidth part (the rule of the 'n2-wideband' and 'n4-wideband' settings). -/
@[req "REQ-38214-5.1.2.3-019"]
theorem prgSizeSelect_two (set2 : PrgSize) (n bwp : Nat) (c : Bool) :
    prgSizeSelect (.dynamicBundling [.n2, .wideband] set2) true c n bwp
      = if c && bwp < 2 * n then .wideband else .n2 := by
  simp [prgSizeSelect]

/-- DCI format 1_0 or 4_0 for broadcast and 4_1 for multicast: `P'_BWP` is 2 PRBs, whatever
is configured. -/
@[req "REQ-38214-5.1.2.3-013"]
def prgSizeForDci (dci10Or40Or41 : Bool) (configured : PrgSize) : PrgSize :=
  if dci10Or40Or41 then .n2 else configured

/-- A bundle size of 4 PRBs is not expected when the nominal RBG size is 2 or when the
VRB-to-PRB interleaving unit is 2. -/
@[req "REQ-38214-5.1.2.3-022"]
def prgN4Allowed (nominalRbgSize : Nat) (interleavingUnit : Option Nat) : Bool :=
  !(nominalRbgSize == 2 || interleavingUnit == some 2)

/-- Size of the first PRG: `P' − nStart mod P'` (the PRGs are partitioned from CRB 0). -/
def prgFirstSize (nStart p : Nat) : Nat := p - nStart % p

/-- Size of the last PRG: `(nStart + nSize) mod P'` if that is nonzero, otherwise `P'`. -/
def prgLastSize (nStart nSize p : Nat) : Nat :=
  if (nStart + nSize) % p = 0 then p else (nStart + nSize) % p

/-- The sizes of the first and of the last PRG of a bandwidth part. -/
@[req "REQ-38214-5.1.2.3-008"]
def prgEdgeSizes (nStart nSize p : Nat) : Nat × Nat :=
  (prgFirstSize nStart p, prgLastSize nStart nSize p)

theorem prgFirstSize_pos (nStart p : Nat) (hp : 0 < p) : 0 < prgFirstSize nStart p := by
  unfold prgFirstSize
  have := Nat.mod_lt nStart hp
  omega

theorem prgFirstSize_le (nStart p : Nat) : prgFirstSize nStart p ≤ p := by
  unfold prgFirstSize; omega

theorem prgLastSize_pos (nStart nSize p : Nat) (hp : 0 < p) : 0 < prgLastSize nStart nSize p := by
  unfold prgLastSize
  have := Nat.mod_lt (nStart + nSize) hp
  split <;> omega

theorem prgLastSize_le (nStart nSize p : Nat) (hp : 0 < p) : prgLastSize nStart nSize p ≤ p := by
  unfold prgLastSize
  have := Nat.mod_lt (nStart + nSize) hp
  split <;> omega

/-- Index of the PRG of the PRB with common resource block index `crb` (first PRG of the BWP has
index 0), for `P' ∈ {2, 4}`. -/
@[req "REQ-38214-5.1.2.3-006"]
def prgIndex (nStart p crb : Nat) : Nat := crb / p - nStart / p

/-- The first PRB of the BWP is in PRG 0. -/
theorem prgIndex_start (nStart p : Nat) : prgIndex nStart p nStart = 0 := by
  simp [prgIndex]

/-- Two TCI states of the FDM schemes: with wideband, the first `⌈N/2⌉`... of the `N` allocated
PRBs go to the first TCI state (index 0) and the rest to the second (index 1); with `P' ∈ {2, 4}`
even PRGs (numbered from 0 within the allocation) go to the first TCI state and odd PRGs to the
second. `i` is the PRB number within the allocation (wideband) or the PRG number. -/
@[req "REQ-38214-5.1.2.3-024" "REQ-38214-5.1.2.3-025"]
def prgTciIndex (wideband : Bool) (nAlloc i : Nat) : Nat :=
  if wideband then (if i < (nAlloc + 1) / 2 then 0 else 1) else i % 2

end FiveGLean.TS38214
