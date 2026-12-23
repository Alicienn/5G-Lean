/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36211.Crs
import FiveGLean.TS36211.UeRs
import FiveGLean.TS36211.Mapper
import FiveGLean.TS36211.Scrambling
import Mathlib.Data.Nat.ModEq

/-!
# TS 36.211: enhanced physical downlink control channel (clause 6.8A)

Resource-element groups, control channel elements, antenna ports and the mapping to resource
elements. A resource element of a physical resource-block pair is `(k, l)`, with `l` counted over
the whole subframe.
-/

namespace FiveGLean.TS36211.Epdcch

open FiveGLean.Spec

/-! ## Enhanced resource-element groups (clause 6.2.4A) -/

/-- Demodulation reference signals of ports 107 to 110 in a normal subframe with the normal cyclic
prefix. -/
def dmrsNormal (k l : Nat) : Bool :=
  (l % 7 == 5 || l % 7 == 6) && (List.range 3).any fun j => UeRs.reservedBy [7, 9] j k

/-- Demodulation reference signals of ports 107 and 108 with the extended cyclic prefix. -/
def dmrsExtended (k l : Nat) : Bool :=
  (l % 6 == 4 || l % 6 == 5) && (List.range 4).any fun j => UeRs.subcarrierExt (l / 6) j == k

/-- The elements of a resource-block pair that are numbered: all but those of the demodulation
reference signals, first in frequency then in time. -/
def pairElements (cp : Ofdm.Cp) (dmrs : Nat → Nat → Bool) : List (Nat × Nat) :=
  (Mapper.kThenL (List.range 12) (List.range (2 * Crs.nSymb cp))).filter fun e => !dmrs e.1 e.2

/-- EREG `i`: the elements numbered `i` when numbering cyclically from 0 to 15. -/
def ereg {α : Type} (elements : List α) (i : Nat) : List α :=
  (elements.zipIdx.filter fun p => p.2 % 16 == i).map Prod.fst

theorem mem_ereg {α : Type} (els : List α) (i : Nat) (e : α) :
    e ∈ ereg els i ↔ ∃ n, n % 16 = i ∧ els[n]? = some e := by
  unfold ereg
  simp only [List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨⟨a, n⟩, ⟨hm, hn⟩, rfl⟩
    exact ⟨n, hn, List.mem_zipIdx_iff_getElem?.mp hm⟩
  · rintro ⟨n, hn, h⟩
    exact ⟨(e, n), ⟨List.mem_zipIdx_iff_getElem?.mpr h, hn⟩, rfl⟩

/-- Every numbered element is in one of the 16 EREGs. -/
theorem ereg_cover {α : Type} (els : List α) (e : α) (h : e ∈ els) : ∃ i < 16, e ∈ ereg els i := by
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp h
  exact ⟨n % 16, Nat.mod_lt _ (by decide), (mem_ereg ..).mpr ⟨n, rfl, hn⟩⟩

/-- No element is in two EREGs. -/
theorem ereg_disjoint {α : Type} (els : List α) (hn : els.Nodup) (i j : Nat) (e : α)
    (hi : e ∈ ereg els i) (hj : e ∈ ereg els j) : i = j := by
  obtain ⟨a, ha, hea⟩ := (mem_ereg ..).mp hi
  obtain ⟨b, hb, heb⟩ := (mem_ereg ..).mp hj
  have hlt : a < els.length := (List.getElem?_eq_some_iff.mp hea).1
  have : a = b := (List.Nodup.getElem?_inj hlt hn).mp (hea.trans heb.symm)
  omega

/-- 144 elements are numbered with the normal cyclic prefix and 128 with the extended one, so each
EREG has 9 or 8 elements. -/
theorem ereg_sizes :
    ((pairElements .normal dmrsNormal).length = 144 ∧
      ∀ i < 16, (ereg (pairElements .normal dmrsNormal) i).length = 9) ∧
    ((pairElements .extended dmrsExtended).length = 128 ∧
      ∀ i < 16, (ereg (pairElements .extended dmrsExtended) i).length = 8) := by
  decide +kernel

/-! ## Control channel elements and formats (clause 6.8A.1) -/

/-- Table 6.8A.1-1: EREGs per ECCE, from the cyclic prefix and the special subframe
configuration, `none` in a normal subframe. -/
def eregsPerEcce (cp : Ofdm.Cp) (special : Option Nat) : Nat :=
  match cp, special with
  | .normal, none => 4
  | .normal, some c => if c ∈ [3, 4, 8] then 4 else 8
  | .extended, _ => 8

/-- ECCEs per resource-block pair. -/
def eccesPerPair (cp : Ofdm.Cp) (special : Option Nat) : Nat := 16 / eregsPerEcce cp special

theorem eregsPerEcce_cases (cp : Ofdm.Cp) (special : Option Nat) :
    eregsPerEcce cp special = 4 ∨ eregsPerEcce cp special = 8 := by
  cases cp
  · cases special
    · exact .inl rfl
    · simp only [eregsPerEcce]
      split
      · exact .inl rfl
      · exact .inr rfl
  · exact .inr rfl

theorem eregs_times_ecces (cp : Ofdm.Cp) (special : Option Nat) :
    eregsPerEcce cp special * eccesPerPair cp special = 16 := by
  unfold eccesPerPair
  rcases eregsPerEcce_cases cp special with h | h <;> rw [h]

/-- `(EREG, resource-block pair)` of the `j`-th EREG of ECCE `n` with localized mapping, `e` ECCEs
per pair. -/
def localized (e n j : Nat) : Nat × Nat := (n % e + j * e, n / e)

/-- The same with distributed mapping over the `r` pairs of the set, with `g` EREGs per ECCE. -/
def distributed (g e r n j : Nat) : Nat × Nat := (n / r + j * e, (n + j * max 1 (r / g)) % r)

private theorem digits {e a b j j' : Nat} (ha : a < e) (hb : b < e) (h : a + j * e = b + j' * e) :
    a = b ∧ j = j' := by
  have h1 := congrArg (· % e) h
  simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1
  subst h1
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_left_cancel h)⟩

/-- Localized mapping: two different `(ECCE, j)` never give the same EREG of the same pair. -/
theorem localized_injective (e n n' j j' : Nat) (he : 0 < e)
    (h : localized e n j = localized e n' j') : n = n' ∧ j = j' := by
  simp only [localized, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := digits (Nat.mod_lt _ he) (Nat.mod_lt _ he) h.1
  refine ⟨?_, h2⟩
  rw [← Nat.div_add_mod n e, ← Nat.div_add_mod n' e, h.2, h1]

/-- Distributed mapping: two different `(ECCE, j)` of the set never give the same EREG of the same
pair. -/
theorem distributed_injective (g e r n n' j j' : Nat) (hr : 0 < r) (hn : n < e * r)
    (hn' : n' < e * r) (h : distributed g e r n j = distributed g e r n' j') :
    n = n' ∧ j = j' := by
  simp only [distributed, Prod.mk.injEq] at h
  have hq : n / r < e := (Nat.div_lt_iff_lt_mul hr).mpr hn
  have hq' : n' / r < e := (Nat.div_lt_iff_lt_mul hr).mpr hn'
  obtain ⟨h1, h2⟩ := digits hq hq' h.1
  subst h2
  refine ⟨?_, rfl⟩
  have hm : n % r = n' % r := Nat.ModEq.add_right_cancel' (j * max 1 (r / g)) h.2
  rw [← Nat.div_add_mod n r, ← Nat.div_add_mod n' r, h1, hm]

/-- Both mappings use EREG numbers below 16. -/
theorem localized_ereg_lt (g e n j : Nat) (he : 0 < e) (h : g * e = 16) (hj : j < g) :
    (localized e n j).1 < 16 := by
  have h1 := Nat.mod_lt n he
  have h2 : (j + 1) * e ≤ g * e := Nat.mul_le_mul_right e hj
  rw [Nat.succ_mul] at h2
  simp only [localized]
  omega

theorem distributed_ereg_lt (g e r n j : Nat) (hr : 0 < r) (hn : n < e * r) (h : g * e = 16)
    (hj : j < g) : (distributed g e r n j).1 < 16 := by
  have h1 : n / r < e := (Nat.div_lt_iff_lt_mul hr).mpr hn
  have h2 : (j + 1) * e ≤ g * e := Nat.mul_le_mul_right e hj
  rw [Nat.succ_mul] at h2
  simp only [distributed]
  omega

/-- Table 6.8A.1-2: ECCEs of one EPDCCH of a format, in case A or B. -/
def ecces (caseA dist : Bool) (format : Nat) : Option Nat :=
  match format with
  | 0 => some (if caseA then 2 else 1)
  | 1 => some (if caseA then 4 else 2)
  | 2 => some (if caseA then 8 else 4)
  | 3 => some (if caseA then 16 else 8)
  | 4 => if dist then some (if caseA then 32 else 16) else none
  | _ => none

/-- Case A uses twice as many ECCEs as case B. -/
theorem ecces_caseA (dist : Bool) : ∀ f < 6, ecces true dist f = (ecces false dist f).map (2 * ·) := by
  cases dist <;> decide

/-- One or two sets of resource-block pairs (EPDCCH), or of resources (SPDCCH), are configured. -/
@[req "REQ-36211-6.8A.1-002" "REQ-36211-6.8C.1-002"]
def validSets {α : Type} (sets : List α) : Bool := decide (1 ≤ sets.length ∧ sets.length ≤ 2)

/-! ## Scrambling (clauses 6.8A.2 and 6.8C.2) -/

/-- `b̃(i) = (b(i) + c(i)) mod 2`, with `c_init` of the subframe and of the set `n_ID,m`. -/
@[req "REQ-36211-6.8A.2-001" "REQ-36211-6.8C.2-001"]
def scrambled (sf nIdM : Nat) (b : List Nat) : List Nat :=
  Scrambling.scramble (Scrambling.gold (Scrambling.epdcchCinit sf nIdM) b.length) b

/-! ## Antenna ports (clause 6.8A.5) -/

/-- `n'` for localized transmission, `nLow` the lowest ECCE of the transmission. -/
def portIndex (perPair nLow rnti nEcce : Nat) : Nat :=
  nLow % perPair + rnti % min nEcce perPair

theorem portIndex_lt (perPair nLow rnti nEcce : Nat) (h : nEcce ∣ perPair ∨ perPair ∣ nEcce)
    (hp : 0 < perPair) (he : 0 < nEcce) (hl : nEcce ∣ nLow) :
    portIndex perPair nLow rnti nEcce < perPair := by
  unfold portIndex
  rcases h with h | h
  · have hle := Nat.le_of_dvd hp h
    rw [Nat.min_eq_left hle]
    have hd : nEcce ∣ nLow % perPair := (Nat.dvd_mod_iff h).mpr hl
    have h1 := Nat.mod_lt nLow hp
    have h2 : nEcce ∣ perPair - nLow % perPair := Nat.dvd_sub h hd
    have h3 := Nat.le_of_dvd (by omega) h2
    have h4 := Nat.mod_lt rnti he
    omega
  · have hle := Nat.le_of_dvd he h
    rw [Nat.min_eq_right hle]
    have h0 : nLow % perPair = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans h hl)
    have := Nat.mod_lt rnti hp
    omega

/-- Table 6.8A.5-1: the port of `n'`. -/
def localizedPort (cp : Ofdm.Cp) (special : Option Nat) (n' : Nat) : Option Nat :=
  match cp with
  | .normal => if eregsPerEcce cp special = 4 then [107, 108, 109, 110][n']? else [107, 109][n']?
  | .extended => [107, 108][n']?

/-- The table has one port per ECCE of a resource-block pair. -/
theorem localizedPort_isSome (cp : Ofdm.Cp) (special : Option Nat) (n' : Nat) :
    (localizedPort cp special n').isSome = true ↔ n' < eccesPerPair cp special := by
  unfold localizedPort eccesPerPair
  cases cp
  · rcases eregsPerEcce_cases .normal special with h | h <;> simp [h]
  · simp [eregsPerEcce]

/-- Distributed transmission: the elements of an EREG alternate between two ports. -/
def distributedPort (cp : Ofdm.Cp) (i : Nat) : Nat :=
  if i % 2 = 0 then 107 else if cp = .normal then 109 else 108

/-! ## Mapping to resource elements (clause 6.8A.5) -/

/-- What a UE knows about an element of a resource-block pair. -/
structure Ctx where
  /-- Part of the EREGs assigned to the transmission. -/
  assigned : Nat × Nat → Bool
  /-- Cell-specific reference signal. -/
  crs : Nat × Nat → Bool
  /-- Zero-power CSI reference signal of the standard or of the other TS 36.213 configuration. -/
  zeroPower : Nat × Nat → Bool
  /-- Reserved CSI-RS resources of the discovery signal configuration. -/
  discovery : Nat × Nat → Bool
  /-- Non-zero-power CSI reference signal for CSI reporting. -/
  nzp : Nat × Nat → Bool
  /-- Of those, configured by `csi-RS-ConfigNZP-ApList`. -/
  apList : Nat × Nat → Bool

/-- The zero-power configuration is the standard one unless TS 36.213 clause 9.1.4.3 provides
other values. -/
@[req "REQ-36211-6.8A.5-006" "REQ-36211-6.8C.5-007" "REQ-36211-6.4-009"]
def zeroPowerConfig {α : Type} (standard : α) (other : Option α) : α := other.getD standard

/-- Up to five reserved CSI-RS resources can be configured for the discovery signal. -/
@[req "REQ-36211-6.8A.5-007" "REQ-36211-6.8C.5-008" "REQ-36211-6.4-010"]
def validDiscovery {α : Type} (resources : List α) : Bool := decide (resources.length ≤ 5)

/-- The element is used by a CSI reference signal that the mapping excludes. -/
@[req "REQ-36211-6.8A.5-004" "REQ-36211-6.8A.5-008"]
def csiExcluded (c : Ctx) (e : Nat × Nat) : Bool :=
  c.zeroPower e || c.discovery e || (c.nzp e && !c.apList e)

/-- The first symbol of the EPDCCH: `l_start` in the first slot, or in the second one when a
frame structure type 3 transmission starts there (`s07`). -/
@[req "REQ-36211-6.8A.5-009" "REQ-36211-6.8A.5-010"]
def startOk (secondSlot : Bool) (nSymb lStart l : Nat) : Bool :=
  decide ((if secondSlot then nSymb + lStart else lStart) ≤ l)

/-- The four criteria of clause 6.8A.5. -/
@[req "REQ-36211-6.8A.5-002" "REQ-36211-6.8A.5-003"]
def available (c : Ctx) (secondSlot : Bool) (nSymb lStart : Nat) (e : Nat × Nat) : Bool :=
  c.assigned e && !c.crs e && !csiExcluded c e && startOk secondSlot nSymb lStart e.2

/-- The order of the mapping: increasing `k`, then `l`, the first slot before the second. -/
@[req "REQ-36211-6.8A.5-011"]
def order (nSubcarriers nSymb : Nat) : List (Nat × Nat) :=
  Mapper.kThenL (List.range nSubcarriers) (List.range (2 * nSymb))

/-- The mapping of the block of symbols. -/
@[req "REQ-36211-6.8A.5-001"]
def mapping {α : Type} (c : Ctx) (secondSlot : Bool) (nSubcarriers nSymb lStart : Nat)
    (y : List α) : List ((Nat × Nat) × α) :=
  Mapper.mapSymbols (fun e => if available c secondSlot nSymb lStart e then .sent else .skipped)
    (order nSubcarriers nSymb) y

/-- A symbol is only put on an assigned element free of CRS and excluded CSI-RS, from the start
symbol on. -/
theorem mapping_available {α : Type} (c : Ctx) (s : Bool) (nK nSymb lStart : Nat) (y : List α) :
    ∀ p ∈ mapping c s nK nSymb lStart y, available c s nSymb lStart p.1 = true := by
  intro p hp
  have h := Mapper.mapSymbols_sent _ _ _ p hp
  split at h
  · assumption
  · cases h

end FiveGLean.TS36211.Epdcch
