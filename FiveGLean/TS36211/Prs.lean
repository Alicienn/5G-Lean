/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36211.Ofdm

/-!
# TS 36.211: positioning reference signals (clause 6.10.4)

Resource elements, with and without frequency hopping, and subframe configuration of the
positioning reference signals. The sequence initialisation is in `TS36211.Scrambling`.
-/

namespace FiveGLean.TS36211.Prs

open FiveGLean.Spec

/-! ## Resource elements -/

/-- Symbols of a slot that carry positioning reference signals, per cyclic prefix, slot parity
and number of PBCH antenna ports. -/
def symbols : Ofdm.Cp → Nat → Nat → List Nat
  | .normal, ns, ports =>
    if ns % 2 = 0 then [3, 5, 6] else if ports = 4 then [2, 3, 5, 6] else [1, 2, 3, 5, 6]
  | .extended, ns, ports =>
    if ns % 2 = 0 then [4, 5] else if ports = 4 then [2, 4, 5] else [1, 2, 4, 5]

/-- The positioning symbols never carry cell-specific reference signals: symbols 0 and 4 (0 and
3 with the extended cyclic prefix) and, when four ports are used, symbol 1. -/
theorem symbols_no_crs (cp : Ofdm.Cp) (ns ports l : Nat) (h : l ∈ symbols cp ns ports) :
    l ≠ 0 ∧ l ≠ (match cp with | .normal => 4 | .extended => 3) ∧ (ports = 4 → l ≠ 1) := by
  cases cp <;> simp only [symbols] at h ⊢ <;> split at h
  all_goals
    try split at h
    all_goals
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      refine ⟨by omega, by omega, fun _ => by omega⟩

/-- The frequency offset of a symbol: `(6 - l + v_shift) mod 6`, or with `5 - l` with the
extended cyclic prefix, where `v_shift = N_ID^PRS mod 6`. -/
def offset (cp : Ofdm.Cp) (nId l : Nat) : Nat :=
  ((match cp with | .normal => 6 | .extended => 5) - l + nId % 6) % 6

/-- Subcarrier of the `m`-th positioning reference symbol, `m = 0 .. 2 N_PRS - 1`, when the
first resource block of the signal is `first`: `6 (m + first) + offset`. -/
def subcarrier (cp : Ofdm.Cp) (nId l first m : Nat) : Nat := 6 * (m + first) + offset cp nId l

/-- Without hopping the signal is centred by taking `first = N_DL - N_PRS`, and the sequence index
is `m' = m + N_max - N_PRS`. -/
@[req "REQ-36211-6.10.4.2-001"]
def withoutHopping (cp : Ofdm.Cp) (nId l nRbDl nRbPrs nRbMax m : Nat) : Nat × Nat :=
  (subcarrier cp nId l (nRbDl - nRbPrs) m, m + nRbMax - nRbPrs)

/-- `n_i^RB`: `N_DL - N_PRS` for the first band, twice the configured first resource block for the
other ones. -/
def bandStart (nRbDl nRbPrs : Nat) (starts : Nat → Nat) (i : Nat) : Nat :=
  if i = 0 then nRbDl - nRbPrs else 2 * starts i

/-- With hopping, occasion `j` of the group uses band `i = j mod N_band`, and the sequence index
is `m' = m + n_i^RB + N_max - N_DL`. -/
@[req "REQ-36211-6.10.4.2-002"]
def withHopping (cp : Ofdm.Cp) (nId l nRbDl nRbPrs nRbMax nBand : Nat) (starts : Nat → Nat)
    (j m : Nat) : Nat × Nat :=
  let first := bandStart nRbDl nRbPrs starts (j % nBand)
  (subcarrier cp nId l first m, m + first + nRbMax - nRbDl)

/-- In the first band hopping gives the same resource elements and sequence elements as no
hopping. -/
theorem withHopping_first_band (cp : Ofdm.Cp) (nId l nRbDl nRbPrs nRbMax nBand : Nat)
    (starts : Nat → Nat) (j m : Nat) (h : nRbPrs ≤ nRbDl) (hm : nRbDl ≤ nRbMax)
    (hj : j % nBand = 0) :
    withHopping cp nId l nRbDl nRbPrs nRbMax nBand starts j m =
      withoutHopping cp nId l nRbDl nRbPrs nRbMax m := by
  simp only [withHopping, withoutHopping, bandStart, hj, ite_true, Prod.mk.injEq, true_and]
  omega

/-- Two symbols of a slot whose indices differ modulo 6 use different subcarriers. -/
theorem offset_distinct (cp : Ofdm.Cp) (nId l l' : Nat) (hl : l < 6) (hl' : l' < 6)
    (h : offset cp nId l = offset cp nId l') : l = l' := by
  cases cp <;> simp only [offset] at h <;> omega

/-- The signal is not mapped on the core part of the PBCH nor on the synchronization signals. -/
@[req "REQ-36211-6.10.4-005" "REQ-36211-6.10.4-001"]
def mappable (configuredDlSubframe inPrsBand pbchCoreOrSync : Bool) : Bool :=
  configuredDlSubframe && inPrsBand && !pbchCoreOrSync

/-- Cyclic prefix of the positioning symbols of an MBSFN subframe: that of subframe 0 when normal
subframes are also positioning subframes, the extended one otherwise. -/
@[req "REQ-36211-6.10.4-002" "REQ-36211-6.10.4-003"]
def mbsfnCp (normalSubframesToo : Bool) (subframe0 : Ofdm.Cp) : Ofdm.Cp :=
  if normalSubframesToo then subframe0 else .extended

/-- The start of positioning symbol `l` is that of a subframe where every symbol has the cyclic
prefix of the positioning symbols. -/
@[req "REQ-36211-6.10.4-004"]
def symbolStart (cp : Ofdm.Cp) (l : Nat) : Nat := Ofdm.symbolStart (.khz15 cp) l

/-! ## Subframe configuration -/

/-- Table 6.10.4.3-1: period and offset in subframes of the configuration index; indices from 2555
are reserved. -/
def config (i : Nat) : Option (Nat × Nat) :=
  if i < 160 then some (160, i)
  else if i < 480 then some (320, i - 160)
  else if i < 1120 then some (640, i - 480)
  else if i < 2400 then some (1280, i - 1120)
  else if i < 2405 then some (5, i - 2400)
  else if i < 2415 then some (10, i - 2405)
  else if i < 2435 then some (20, i - 2415)
  else if i < 2475 then some (40, i - 2435)
  else if i < 2555 then some (80, i - 2475)
  else none

/-- Every offset of the table is smaller than its period. -/
theorem config_offset_lt (i t d : Nat) (h : config i = some (t, d)) : d < t := by
  unfold config at h
  repeat' split at h
  all_goals simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
  all_goals omega

/-- Whether subframe `ns / 2` of frame `nf` is the first of a positioning occasion:
`(10 n_f + floor(n_s / 2) - Delta) mod T = 0`. -/
@[req "REQ-36211-6.10.4.3-003"]
def occasionStart (t d nf ns : Nat) : Bool := (10 * nf + ns / 2 + t - d) % t == 0

/-- The `N_PRS` consecutive downlink subframes of an occasion, skipping DwPTS. -/
@[req "REQ-36211-6.10.4.3-001" "REQ-36211-6.10.4.3-002"]
def occasionSubframes (isDownlink : Nat → Bool) (start nPrs horizon : Nat) : List Nat :=
  ((List.range' start horizon).filter isDownlink).take nPrs

theorem occasionSubframes_downlink (isDownlink : Nat → Bool) (start nPrs horizon : Nat) :
    ∀ i ∈ occasionSubframes isDownlink start nPrs horizon, isDownlink i = true :=
  fun _ hi => (List.mem_filter.mp (List.mem_of_mem_take hi)).2

end FiveGLean.TS36211.Prs
