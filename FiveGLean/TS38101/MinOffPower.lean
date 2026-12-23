/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38101.CaPower

/-!
# TS 38.101-1 clauses 6.3.1 and 6.3.2: minimum and transmit OFF output power

The minimum output power is `-40 dBm` up to 20 MHz, and above that
`-40 + 10 log10 (BW / 20)` rounded down to one decimal. The table below holds the
rounded values and `minPower_is_floor` proves that each one is exactly that
rounding, using integer powers only (no logarithm).

Offsets: `v` is the value in tenths of dBm. `v ≤ 10·(-40 + 10·log10(bw/20)) < v + 1`
is equivalent to `10^(v+400)·20^100 ≤ bw^100 < 10^(v+401)·20^100`.
-/

namespace FiveGLean.TS38101

/-- Table 6.3.1-1: `(channel bandwidth in MHz, minimum output power in dBm/10)`. -/
def minPowerTable : List (Nat × Db) :=
  [(3, -400), (5, -400), (7, -400), (10, -400), (15, -400), (20, -400),
   (25, -391), (30, -383), (35, -376), (40, -370), (45, -365), (50, -361),
   (60, -353), (70, -346), (80, -340), (90, -335), (100, -331)]

/-- The reference subcarrier spacing of the measurement bandwidth (kHz). -/
def refScsKHz (bw : Nat) : Nat := if bw ≤ 50 then 15 else 30

/-- `MBW = REF_SCS·(12·N_RB + 1) / 1000` MHz, here in kHz. -/
def measurementBwKHz (scsKHz nRb : Nat) : Nat := scsKHz * (12 * nRb + 1)

/-- The minimum output power of a channel bandwidth. -/
def minPower (bw : Nat) : Option Db := (minPowerTable.find? (·.1 == bw)).map (·.2)

/-- Above 20 MHz the tabulated value is the one-decimal rounding down of
`-40 + 10 log10 (bw / 20)`. -/
theorem minPower_is_floor :
    ∀ p ∈ minPowerTable, 20 ≤ p.1 →
      10 ^ (p.2 + 400).toNat * 20 ^ 100 ≤ p.1 ^ 100 ∧
      p.1 ^ 100 < 10 ^ (p.2 + 401).toNat * 20 ^ 100 := by
  decide

/-- A wider channel never lowers the minimum output power. -/
theorem minPower_monotone :
    ∀ p ∈ minPowerTable, ∀ q ∈ minPowerTable, p.1 ≤ q.1 → p.2 ≤ q.2 := by
  decide

/-- The minimum output power requirement: the mean power over 1 ms does not
exceed the table value. -/
@[req "REQ-38101-1-6.3.1-001"]
def minPowerMet (bw : Nat) (measured : Db) : Bool :=
  match minPower bw with
  | some limit => decide (measured ≤ limit)
  | none => false

theorem minPowerMet_lower (bw : Nat) (m m' : Db) (h : m' ≤ m) (hm : minPowerMet bw m = true) :
    minPowerMet bw m' = true := by
  unfold minPowerMet at *
  split at hm <;> simp_all <;> omega

/-- With several antenna connectors the minimum output power is that of the sum
of their mean powers (UL MIMO, Tx diversity). -/
@[req "REQ-38101-1-6.3D.1-001" "REQ-38101-1-6.3G.1-001"]
def minPowerSumMet (L : Linear) (bw : Nat) (perConnector : List Db) : Bool :=
  match minPower bw with
  | some limit => decide (L.sum perConnector ≤ L.lin limit)
  | none => false

/-- When the sum meets the limit every connector does too. -/
theorem lin_le_sum (L : Linear) {l : List Db} {x : Db} (hx : x ∈ l) : L.lin x ≤ L.sum l := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    simp only [Linear.sum, List.map_cons, List.sum_cons] at ih ⊢
    cases List.mem_cons.1 hx with
    | inl h => subst h; omega
    | inr h => have := ih h; omega

theorem minPowerSum_each (L : Linear) (bw : Nat) (l : List Db) (x limit : Db) (hx : x ∈ l)
    (hl : minPower bw = some limit) (h : minPowerSumMet L bw l = true) :
    L.lin x ≤ L.lin limit := by
  unfold minPowerSumMet at h
  rw [hl] at h
  exact Nat.le_trans (lin_le_sum L hx) (of_decide_eq_true h)

/-- Table 6.3.2-1: transmit OFF power, the same for every channel bandwidth. -/
def offPowerLimit : Db := -500

/-- The transmit OFF power does not exceed the table value. -/
@[req "REQ-38101-1-6.3.2-001"]
def offPowerMet (measured : Db) : Bool := decide (measured ≤ offPowerLimit)

/-- With several antenna connectors the OFF power applies to each of them. -/
@[req "REQ-38101-1-6.3D.2-001" "REQ-38101-1-6.3G.2-001"]
def offPowerPerConnectorMet (perConnector : List Db) : Bool := perConnector.all offPowerMet

/-- The OFF power is far below the minimum output power. -/
theorem off_below_minPower : ∀ p ∈ minPowerTable, offPowerLimit < p.2 := by decide

/-! ## ATG terminals (clauses 6.3J.1, 6.3J.1D) -/

/-- ATG minimum output power: the terrestrial table raised by 25 dB with an
omni-directional antenna and by 21 dB with an antenna array (Tables 6.3J.1-1
and 6.3J.1-2). -/
def atgMinPower (array : Bool) (bw : Nat) : Option Db :=
  if bw = 3 ∨ bw = 7 then none
  else (minPower bw).map (· + if array then 210 else 250)

/-- ATG minimum output power with two connectors: the sum of the mean powers of
all connectors (or TAB connectors). -/
@[req "REQ-38101-1-6.3J.1D-001"]
def atgMinPowerSumMet (L : Linear) (bw : Nat) (perConnector : List Db) : Bool :=
  match atgMinPower false bw with
  | some limit => decide (L.sum perConnector ≤ L.lin limit)
  | none => false

theorem atgMinPower_values :
    atgMinPower false 20 = some (-150) ∧ atgMinPower true 20 = some (-190) ∧
    atgMinPower false 100 = some (-81) ∧ atgMinPower true 100 = some (-121) := by
  decide

/-! ## Sidelink (clauses 6.3E.1 and 6.3E.2) -/

/-- Table 6.3E.1.1-1: `(channel bandwidth, minimum output power, maximum
transmission bandwidth in RB at 15 kHz)`. Bandwidth 5 MHz is for public safety
in band n14 only. -/
def slMinPowerTable : List (Nat × Db × Nat) :=
  [(5, -300, 25), (10, -300, 52), (20, -300, 106), (30, -282, 160), (40, -270, 216)]

/-- The measurement bandwidths printed in Table 6.3E.1.1-1 are those of the
`MBW` formula at 15 kHz: 4.515, 9.375, 19.095, 28.815 and 38.895 MHz. -/
theorem slMeasurementBw :
    slMinPowerTable.map (fun r => measurementBwKHz 15 r.2.2) =
      [4515, 9375, 19095, 28815, 38895] := by
  decide

/-- Sidelink minimum output power, non-concurrent operation. -/
@[req "REQ-38101-1-6.3E.1.1-001"]
def slMinPower (bw : Nat) : Option Db := (slMinPowerTable.find? (·.1 == bw)).map (·.2.1)

/-- SL intra-band CA: Table 6.3E.1.1A-1 applies per component carrier (10 to
40 MHz). -/
@[req "REQ-38101-1-6.3E.1.1A-001"]
def slCaMinPower (bw : Nat) : Option Db := if bw = 5 then none else slMinPower bw

/-- The minimum output power requirement applies per carrier. -/
def slCaMinPowerMet (carriers : List (Nat × Db)) : Bool :=
  carriers.all fun c =>
    match slCaMinPower c.1 with
    | some limit => decide (c.2 ≤ limit)
    | none => false

/-- Transmit OFF power of the sidelink: `-50 dBm` for every channel bandwidth
(Tables 6.3E.2.1-1 and 6.3E.2.1A-1). -/
@[req "REQ-38101-1-6.3E.2.1-001" "REQ-38101-1-6.3E.2.1A-001"]
def slOffPower (bw : Nat) : Option Db := (slMinPower bw).map fun _ => offPowerLimit

/-- The sidelink has the OFF power of the uplink. -/
theorem slOffPower_eq (bw : Nat) (v : Db) (h : slOffPower bw = some v) : v = offPowerLimit := by
  unfold slOffPower at h
  cases hm : slMinPower bw <;> simp_all

/-! ## Uplink CA with UL MIMO (clause 6.3H) and ATG (clause 6.3J.1) -/

/-- Intra-band contiguous CA with UL MIMO: on each component carrier the sum of
both connectors meets the single carrier minimum output power (clause
6.3A.1.1 refers to clause 6.3.1). Each element is the bandwidth of a carrier
with the powers of its connectors. -/
@[req "REQ-38101-1-6.3H.1.1-001"]
def caMimoMinPowerMet (L : Linear) (carriers : List (Nat × List Db)) : Bool :=
  carriers.all fun c => minPowerSumMet L c.1 c.2

/-- Intra-band contiguous CA with UL MIMO: each connector of each component
carrier meets the OFF power. -/
@[req "REQ-38101-1-6.3H.1.2-001"]
def caMimoOffPowerMet (carriers : List (List Db)) : Bool :=
  carriers.all offPowerPerConnectorMet

/-- ATG minimum output power requirement (Table 6.3J.1-1 for an
omni-directional antenna, Table 6.3J.1-2 for an antenna array). -/
@[req "REQ-38101-1-6.3J.1-001"]
def atgMinPowerMet (array : Bool) (bw : Nat) (measured : Db) : Bool :=
  match atgMinPower array bw with
  | some limit => decide (measured ≤ limit)
  | none => false

end FiveGLean.TS38101
