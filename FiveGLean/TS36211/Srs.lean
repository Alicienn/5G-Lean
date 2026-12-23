/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36211.Frame

/-!
# TS 36.211 clause 5.5.3: sounding reference signal

The bandwidth configurations of Tables 5.5.3.2-1 to 5.5.3.2-4 (read from the rendered document),
the comb mapping, the frequency position index and the additional SRS of rel-16. The tables form
a tree: each bandwidth level divides the one above exactly.
-/

namespace FiveGLean.TS36211.Srs

/-- One SRS bandwidth configuration: `(m_SRS,b, N_b)` for `b = 0 .. 3`. -/
abbrev Row := List (Nat × Nat)

/-- Table 5.5.3.2-1: `6 ≤ N_RB^UL ≤ 40`. -/
def table1 : List Row :=
  [[(36, 1), (12, 3), (4, 3), (4, 1)], [(32, 1), (16, 2), (8, 2), (4, 2)],
   [(24, 1), (4, 6), (4, 1), (4, 1)], [(20, 1), (4, 5), (4, 1), (4, 1)],
   [(16, 1), (4, 4), (4, 1), (4, 1)], [(12, 1), (4, 3), (4, 1), (4, 1)],
   [(8, 1), (4, 2), (4, 1), (4, 1)], [(4, 1), (4, 1), (4, 1), (4, 1)]]

/-- Table 5.5.3.2-2: `40 < N_RB^UL ≤ 60`. -/
def table2 : List Row :=
  [[(48, 1), (24, 2), (12, 2), (4, 3)], [(48, 1), (16, 3), (8, 2), (4, 2)],
   [(40, 1), (20, 2), (4, 5), (4, 1)], [(36, 1), (12, 3), (4, 3), (4, 1)],
   [(32, 1), (16, 2), (8, 2), (4, 2)], [(24, 1), (4, 6), (4, 1), (4, 1)],
   [(20, 1), (4, 5), (4, 1), (4, 1)], [(16, 1), (4, 4), (4, 1), (4, 1)]]

/-- Table 5.5.3.2-3: `60 < N_RB^UL ≤ 80`. -/
def table3 : List Row :=
  [[(72, 1), (24, 3), (12, 2), (4, 3)], [(64, 1), (32, 2), (16, 2), (4, 4)],
   [(60, 1), (20, 3), (4, 5), (4, 1)], [(48, 1), (24, 2), (12, 2), (4, 3)],
   [(48, 1), (16, 3), (8, 2), (4, 2)], [(40, 1), (20, 2), (4, 5), (4, 1)],
   [(36, 1), (12, 3), (4, 3), (4, 1)], [(32, 1), (16, 2), (8, 2), (4, 2)]]

/-- Table 5.5.3.2-4: `80 < N_RB^UL ≤ 110`. -/
def table4 : List Row :=
  [[(96, 1), (48, 2), (24, 2), (4, 6)], [(96, 1), (32, 3), (16, 2), (4, 4)],
   [(80, 1), (40, 2), (20, 2), (4, 5)], [(72, 1), (24, 3), (12, 2), (4, 3)],
   [(64, 1), (32, 2), (16, 2), (4, 4)], [(60, 1), (20, 3), (4, 5), (4, 1)],
   [(48, 1), (24, 2), (12, 2), (4, 3)], [(48, 1), (16, 3), (8, 2), (4, 2)]]

/-- The table of an uplink bandwidth. -/
def tableFor (nUlRb : Nat) : List Row :=
  if nUlRb ≤ 40 then table1 else if nUlRb ≤ 60 then table2
  else if nUlRb ≤ 80 then table3 else table4

/-- Every configuration is a tree: `m_SRS,b = m_SRS,b+1 · N_{b+1}`, all `m` are multiples of 4
and `N_0 = 1`. -/
def rowTree (r : Row) : Bool :=
  r.length == 4 && (r.headD (0, 0)).2 == 1 && r.all (fun p => p.1 % 4 == 0) &&
    (r.zip r.tail).all fun (a, b) => a.1 == b.1 * b.2

theorem tables_are_trees : (table1 ++ table2 ++ table3 ++ table4).all rowTree = true := by
  decide +kernel

/-- The widest SRS bandwidth of every configuration fits in the smallest bandwidth of its
table (configurations of table 1 with `m_SRS,0 > N_RB^UL` are not usable). -/
theorem tables_fit :
    (table2.all fun r => (r.headD (0, 0)).1 ≤ 60) = true ∧
    (table3.all fun r => (r.headD (0, 0)).1 ≤ 72) = true ∧
    (table4.all fun r => (r.headD (0, 0)).1 ≤ 96) = true := by decide +kernel

/-! ## Basic SRS (clause 5.5.3.2.1) -/

/-- Sequence length `M_sc,b = m_SRS,b · 12 / K_TC`. -/
def seqLength (m kTc : Nat) : Nat := m * 12 / kTc

theorem seqLength_exact (m kTc : Nat) (h : kTc = 2 ∨ kTc = 4) (hm : m % 4 = 0) :
    seqLength m kTc * kTc = m * 12 := by
  unfold seqLength; rcases h with h | h <;> subst h <;> omega

/-- The sequence, scaled by `β_SRS / √N_ap`, occupies the subcarriers `K_TC k' + k_0`. -/
@[req "REQ-36211-5.5.3.2.1-001"]
def mapSrs {α : Type} [Mul α] (scale : α) (kTc k0 : Nat) (r : List α) : List (Nat × α) :=
  r.mapIdx fun k x => (kTc * k + k0, scale * x)

/-- Two combs of the same `K_TC` with different offsets never share a subcarrier. -/
theorem comb_disjoint {kTc a b k k' : Nat} (ha : a < kTc) (hb : b < kTc)
    (e : kTc * k + a = kTc * k' + b) : a = b := by
  have := congrArg (· % kTc) e
  simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this

/-- SRS is transmitted in the last symbol of an uplink subframe. -/
@[req "REQ-36211-5.5.3.2.1-003"]
def srsSymbol (nSymb : Nat) : Nat := 2 * nSymb - 1

/-- For UpPTS with `srsMaxUpPts` enabled, `m_SRS,0^max` is the largest `m_SRS,0` of the
configurations not above `N_RB^UL - 6 N_RA`; otherwise `m_SRS,0` is kept. -/
@[req "REQ-36211-5.5.3.2.1-002"]
def mSrs0Max (maxUpPts : Bool) (nUlRb nRa m0 : Nat) : Nat :=
  if maxUpPts then
    (((tableFor nUlRb).map fun r => (r.headD (0, 0)).1).filter (· ≤ nUlRb - 6 * nRa)).foldl max 0
  else m0

theorem mSrs0Max_fits (nUlRb nRa m0 : Nat) : mSrs0Max true nUlRb nRa m0 ≤ nUlRb - 6 * nRa := by
  have h : ∀ (l : List Nat) (a b : Nat), a ≤ b → (∀ x ∈ l, x ≤ b) → l.foldl max a ≤ b := by
    intro l
    induction l with
    | nil => simp
    | cons y ys ih =>
      intro a b ha hl
      exact ih (max a y) b (Nat.max_le.mpr ⟨ha, hl y (List.mem_cons_self ..)⟩)
        (fun x hx => hl x (List.mem_cons_of_mem _ hx))
  unfold mSrs0Max
  simp only [ite_true]
  refine h _ 0 _ (Nat.zero_le _) fun x hx => ?_
  simpa using (List.mem_filter.mp hx).2

/-! ## Frequency position -/

/-- `Π_{b'=b_hop}^{b} N_b'`, with `N_{b_hop} = 1`. -/
def treeProduct (n : Nat → Nat) (bHop b : Nat) : Nat :=
  ((List.range (b - bHop)).map fun i => n (bHop + 1 + i)).foldl (· * ·) 1

/-- `F_b(n_SRS)`. -/
def hopOffset (n : Nat → Nat) (bHop b nSrs : Nat) : Nat :=
  let p := treeProduct n bHop b
  let q := treeProduct n bHop (b - 1)
  if n b % 2 = 0 then n b / 2 * (nSrs % p / q) + nSrs % p / (2 * q)
  else n b / 2 * (nSrs / q)

/-- Frequency position index `n_b`: constant without hopping (`b_hop ≥ B_SRS`) and for the
levels `b ≤ b_hop`, else advanced by `F_b(n_SRS)`. -/
def position (n m : Nat → Nat) (bSrs bHop nRrc b nSrs : Nat) : Nat :=
  if bSrs ≤ bHop ∨ b ≤ bHop then 4 * nRrc / m b % n b
  else (hopOffset n bHop b nSrs + 4 * nRrc / m b) % n b

theorem position_lt (n m : Nat → Nat) (bSrs bHop nRrc b nSrs : Nat) (h : 0 < n b) :
    position n m bSrs bHop nRrc b nSrs < n b := by
  unfold position; split <;> exact Nat.mod_lt _ h

/-! ## Additional SRS (clause 5.5.3.2.2) -/

/-- The allowed repetition factors `srs-RepNumAdd`. -/
def repetitions : List Nat := [1, 2, 3, 4, 6, 7, 8, 9, 12, 13]

/-- `n_SRS = ⌊l' / R⌋`, where `l'` counts the SRS symbols of the subframe without guard
symbols. -/
@[req "REQ-36211-5.5.3.2.2-004"]
def addNSrs (l' r : Nat) : Nat := l' / r

/-- Duration without antenna switching: `N = R N_FH + (N_FH - 1) G_FH`. -/
def duration (r nFh gFh : Nat) : Nat := r * nFh + (nFh - 1) * gFh

/-- Duration with antenna switching over `N_AS` antennas. -/
def durationSwitching (r nAs nFh gAs gFh : Nat) : Nat :=
  r * nAs * nFh + (nAs - 1) * gAs + (nFh - 1) * nAs * gFh + (nAs - 1) * (1 - gAs) * gFh

/-- `N_FH` derived from the duration `N` (no antenna switching): `(N + G_FH) / (R + G_FH)`. -/
@[req "REQ-36211-5.5.3.2.2-007"]
def nFreqHops (n r gFh : Nat) : Nat := (n + gFh) / (r + gFh)

theorem nFreqHops_duration (r nFh gFh : Nat) (hr : 0 < r) (hf : 0 < nFh) :
    nFreqHops (duration r nFh gFh) r gFh = nFh := by
  obtain ⟨k, rfl⟩ : ∃ k, nFh = k + 1 := ⟨nFh - 1, by omega⟩
  have e : duration r (k + 1) gFh + gFh = (r + gFh) * (k + 1) := by
    simp only [duration, Nat.add_sub_cancel, Nat.mul_add, Nat.add_mul, Nat.mul_comm k]
    omega
  unfold nFreqHops
  rw [e]
  exact Nat.mul_div_cancel_left _ (by omega)

/-- With one antenna the switching formula is the plain one. -/
theorem durationSwitching_one (r nFh gAs gFh : Nat) :
    durationSwitching r 1 nFh gAs gFh = duration r nFh gFh := by
  simp [durationSwitching, duration]

/-- Parameters given by the higher layers (`srs-...-Add`), first group. -/
@[req "REQ-36211-5.5.3.2.2-005" "REQ-36211-5.5.3.2.2-006" "REQ-36211-5.5.3.2.2-008"
  "REQ-36211-5.5.3.2.2-009"]
structure AddFrequencyConfig where
  /-- `srs-BandwidthAdd`, `B_SRS`. -/
  bandwidth : Nat
  /-- `srs-HoppingBandwidthAdd`, `b_hop`. -/
  hoppingBandwidth : Nat
  /-- `srs-FreqDomainPosAdd`, `n_RRC`. -/
  freqDomainPos : Nat
  /-- `srs-AntennaPortAdd`, `N_ap`. -/
  antennaPorts : Nat
  deriving Repr, DecidableEq

/-- Parameters given by the higher layers, second group. -/
@[req "REQ-36211-5.5.3.2.2-010" "REQ-36211-5.5.3.2.2-011" "REQ-36211-5.5.3.2.2-012"]
structure AddCombConfig where
  /-- `srs-CyclicShiftAdd`, `n_SRS^cs`. -/
  cyclicShift : Nat
  /-- `srs-TransmissionCombNumAdd`, `K_TC`. -/
  combNum : Nat
  /-- `srs-TransmissionCombAdd`. -/
  comb : Nat
  deriving Repr, DecidableEq

/-- A guard symbol is inserted between frequency hops and between antenna switches when the
corresponding higher-layer parameter is configured. -/
@[req "REQ-36211-5.5.3.2.2-002" "REQ-36211-5.5.3.2.2-003"]
def guardSymbols (guardFh guardAs : Bool) (hopBoundary switchBoundary : Bool) : Nat :=
  if (guardFh && hopBoundary) || (guardAs && switchBoundary) then 1 else 0

/-- Additional SRS is mapped as basic SRS, with the exceptions above. -/
@[req "REQ-36211-5.5.3.2.2-001"]
def mapAdditional {α : Type} [Mul α] (scale : α) (kTc k0 : Nat) (r : List α) :
    List (Nat × α) :=
  mapSrs scale kTc k0 r

end FiveGLean.TS36211.Srs
