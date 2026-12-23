/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38101.DefaultClass

/-!
# Power class fallback of inter-band uplink CA with UL MIMO or Tx diversity

Clauses 6.2H.3.1, 6.2L.3.1 and 6.2C.1 (SUL). The average uplink share of the two
bands, `0.5 (Duty_x / maxDuty_x + Duty_y / maxDuty_y)`, is compared to the
capability exactly, without rounding: percentages are cross multiplied.

The text nests the doubling of `maxDuty` for P-Max between 23 and 26 dBm
ambiguously; it is applied to a band of power class 1.5 here (AMB-3810107).
-/

namespace FiveGLean.TS38101

/-- One band of the combination: its uplink share (percent), power class, the
`maxUplinkDutyCycle-PC2-FR1` and `maxUplinkDutyCycle-PC1dot5-MPE-FR1`
capabilities and its P-Max. -/
structure BandDuty where
  duty : Nat
  cls : PowerClass
  capPc2 : Option Nat := none
  capPc15 : Option Nat := none
  pMax : Option Db := none
  deriving DecidableEq, Repr

/-- P-Max is provided and at most 23 dBm, or the band is of power class 3. -/
def BandDuty.limitedTo23 (b : BandDuty) : Bool :=
  b.cls == .pc3 || b.pMax.any (· ≤ 230)

/-- `maxDuty` of a power class 2 combination, in percent. -/
def BandDuty.maxDutyPc2 (b : BandDuty) : Nat :=
  if b.limitedTo23 then 100 else b.capPc2.getD 50

-- see AMB-3810107
/-- `maxDuty` of a power class 1.5 combination, in percent. -/
def BandDuty.maxDutyPc15 (b : BandDuty) : Nat :=
  if b.limitedTo23 then 100
  else if b.cls == .pc1_5 then
    let base := match b.capPc2.map (· / 2), b.capPc15 with
      | none, none => 25
      | some a, none => a
      | none, some c => c
      | some a, some c => min a c
    if b.pMax.any (fun p => 230 < p ∧ p ≤ 260) then 2 * base else base
  else b.capPc2.getD 50

/-- The average uplink share of the two bands, as a fraction
`num / den` of 1. -/
def averageShare (maxDuty : BandDuty → Nat) (x y : BandDuty) : Nat × Nat :=
  (x.duty * maxDuty y + y.duty * maxDuty x, 2 * maxDuty x * maxDuty y)

/-- The average share is above `percent / scale` percent. -/
def shareAbove (s : Nat × Nat) (percent scale : Nat) : Bool :=
  decide (percent * s.2 < 100 * scale * s.1)

/-- The capability `maxUplinkDutyCycle-interBandCA-PC2` and the total
P-Max (`10 log10 ∑ p_EMAX,c` or P_EMAX,CA). -/
structure CaLimits where
  capInterBand : Option Nat := none
  pTotal : Option Db := none
  deriving DecidableEq, Repr

/-- The capability is present and the share is above its `1/scale`. -/
def CaLimits.shareExceeds (l : CaLimits) (s : Nat × Nat) (scale : Nat) : Bool :=
  l.capInterBand.any fun c => shareAbove s c scale

/-- The total P-Max is provided and at most `limit`. -/
def CaLimits.pTotalAtMost (l : CaLimits) (limit : Db) : Bool := l.pTotal.any (· ≤ limit)

/-- A UE supporting power class 2 for the combination falls back to the default
class above the duty capability, or when the P-Max limits to 23 dBm. -/
def interBandPc2Fallback (dflt : PowerClass) (l : CaLimits) (x y : BandDuty) : PowerClass :=
  if l.shareExceeds (averageShare BandDuty.maxDutyPc2 x y) 1 || l.pTotalAtMost 230 then dflt
  else .pc2

/-- A UE supporting power class 1.5 falls back to the default class above the
capability, to power class 2 above half of it or with P-Max up to 26 dBm. -/
def interBandPc15Fallback (dflt : PowerClass) (l : CaLimits) (x y : BandDuty) : PowerClass :=
  let s := averageShare BandDuty.maxDutyPc15 x y
  if l.shareExceeds s 1 || l.pTotalAtMost 230 then dflt
  else if l.shareExceeds s 2 || l.pTotalAtMost 260 then .pc2
  else .pc1_5

/-- Inter-band uplink CA with UL MIMO, power class 2. -/
@[req "REQ-38101-1-6.2H.3.1-003" "REQ-38101-1-6.2H.3.1-004"]
def mimoCaPc2Class := interBandPc2Fallback

/-- Inter-band uplink CA with UL MIMO, power class 1.5. -/
@[req "REQ-38101-1-6.2H.3.1-005" "REQ-38101-1-6.2H.3.1-006" "REQ-38101-1-6.2H.3.1-007"]
def mimoCaPc15Class := interBandPc15Fallback

/-- Inter-band uplink CA with Tx diversity, power class 2. -/
@[req "REQ-38101-1-6.2L.3.1-002" "REQ-38101-1-6.2L.3.1-003"]
def txdCaPc2Class := interBandPc2Fallback

/-- Inter-band uplink CA with Tx diversity, power class 1.5. -/
@[req "REQ-38101-1-6.2L.3.1-004" "REQ-38101-1-6.2L.3.1-005" "REQ-38101-1-6.2L.3.1-006"]
def txdCaPc15Class := interBandPc15Fallback

/-- The fallback is the default class, power class 2 or power class 1.5. -/
theorem interBandPc15Fallback_cases (dflt : PowerClass) (l : CaLimits) (x y : BandDuty) :
    interBandPc15Fallback dflt l x y = dflt ∨ interBandPc15Fallback dflt l x y = .pc2 ∨
      interBandPc15Fallback dflt l x y = .pc1_5 := by
  unfold interBandPc15Fallback
  dsimp only
  split
  · exact .inl rfl
  · split
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)

/-- With a total P-Max of at most 23 dBm the default class applies. -/
theorem interBandFallback_pmax (dflt : PowerClass) (l : CaLimits) (x y : BandDuty) (p : Db)
    (h : l.pTotal = some p) (hp : p ≤ 230) :
    interBandPc2Fallback dflt l x y = dflt ∧ interBandPc15Fallback dflt l x y = dflt := by
  have : l.pTotalAtMost 230 = true := by
    simp [CaLimits.pTotalAtMost, h, hp]
  simp [interBandPc2Fallback, interBandPc15Fallback, this]

/-! ## SUL combinations (clause 6.2C.1) -/

/-- `∆P_PowerClass` of a SUL combination whose supported class gives more power
than the default one: 3 dB above `maxUplinkDutyCycle-SULcombination-PC2` or with
P-Max of at most 23 dBm, 0 dB otherwise. -/
@[req "REQ-38101-1-6.2C.1-001" "REQ-38101-1-6.2C.1-002"]
def sulDeltaP (capSul : Option Nat) (x y : BandDuty) (pMax : Option Db) : Db :=
  if capSul.any (fun c => shareAbove (averageShare BandDuty.maxDutyPc2 x y) c 1) ||
      pMax.any (· ≤ 230) then 30 else 0

theorem sulDeltaP_cases (capSul : Option Nat) (x y : BandDuty) (pMax : Option Db) :
    sulDeltaP capSul x y pMax = 30 ∨ sulDeltaP capSul x y pMax = 0 := by
  unfold sulDeltaP
  split
  · exact .inl rfl
  · exact .inr rfl

end FiveGLean.TS38101
