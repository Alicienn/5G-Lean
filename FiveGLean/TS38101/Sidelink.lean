/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38101.NrDc

/-!
# TS 38.101-1 clauses 6.2E.4, 6.2E.4A, 6.2E.4F: sidelink configured power

Sidelink with NR uplink on another band (V2X and SL-U share the equations), on
the same band (intra-band concurrent operation) and sidelink carrier
aggregation. The total power is added in linear units with the same parametric
conversion as for uplink CA.

Table 6.2E.4.3-2 prints an empty range, so the intra-band concurrent window is
never satisfied when the upper bound is above 23 dBm and at most 26 dBm
(`slConcurrentPumaxWithin_gap`, AMB-3810104).
-/

namespace FiveGLean.TS38101

/-! ## Non-concurrent operation -/

/-- Sidelink without NR uplink: the measured power rule of clause 6.2.4. -/
@[req "REQ-38101-1-6.2E.4.1-001" "REQ-38101-1-6.2E.4F.1-001"]
def slNonConcurrentPumaxWithin : PcmaxInput → Db → Db → Bool := pumaxWithin

/-! ## Inter-band concurrent operation (6.2E.4.2, 6.2E.4F.2) -/

/-- The NR uplink carrier with its bounds of clause 6.2.4 and the upper bound of
the sidelink carrier of clause 6.2E.4.1 or 6.2E.4F.1. -/
structure SlInterBand where
  nr : PcmaxInput
  slHigh : Db
  deriving DecidableEq, Repr

/-- The bounds of the NR uplink carrier in a slot. -/
@[req "REQ-38101-1-6.2E.4.2-001" "REQ-38101-1-6.2E.4F.2-001"]
def slNrBounds (i : SlInterBand) : Db × Db := (i.nr.low, i.nr.high)

/-- The sidelink carrier has an upper bound only. -/
@[req "REQ-38101-1-6.2E.4.2-002" "REQ-38101-1-6.2E.4F.2-002"]
def slCarrierOk (i : SlInterBand) (power : Db) : Bool := decide (power ≤ i.slHigh)

/-- The total bounds of an overlapping pair of slots: the NR lower bound alone,
and the sum of the two upper bounds. -/
@[req "REQ-38101-1-6.2E.4.2-003" "REQ-38101-1-6.2E.4F.2-003"]
def slInterBandTotal (L : Linear) (i : SlInterBand) : Nat × Nat :=
  (L.lin i.nr.low, L.lin i.nr.high + L.lin i.slHigh)

theorem slInterBandTotal_le (L : Linear) (i : SlInterBand) (hc : 0 ≤ i.nr.dTc)
    (hp : 0 ≤ i.nr.pmpr) : (slInterBandTotal L i).1 ≤ (slInterBandTotal L i).2 := by
  have := L.mono _ _ (pcmaxLow_le_high i.nr hc hp)
  exact Nat.le_trans this (Nat.le_add_right _ _)

/-- On an overlapping portion of slots the lower bound may be replaced. -/
@[req "REQ-38101-1-6.2E.4.2-004" "REQ-38101-1-6.2E.4F.2-004"]
def slEffectiveLow (overlapping : Bool) (modified nominal : Db) : Db :=
  if overlapping then modified else nominal

/-! ## Intra-band concurrent operation (6.2E.4.3) -/

/-- A serving cell of intra-band concurrent operation in overlap: MPR of clause
6.2E.2.3, A-MPR of clause 6.2E.3.4 and the single P-MPR of the UE. -/
@[req "REQ-38101-1-6.2E.4.3-001"]
def slConcurrentCell (i : PcmaxInput) (mpr aMpr pmpr : Db) : PcmaxInput :=
  { i with mpr := mpr, aMpr := aMpr, pmpr := pmpr }

/-- The total bounds with one slot pattern: CA equations without `p-Max` of the
combination, the class being `P_PowerClass,concurrent`. -/
@[req "REQ-38101-1-6.2E.4.3-002"]
def slConcurrentTotal (L : Linear) (i : IntraCaInput) : Nat × Nat :=
  intraContiguousCaBounds L { i with pEmaxCa := none, dTrxSrs := 0 }

/-- With different slot patterns each cell has the bounds of clause 6.2.4. -/
@[req "REQ-38101-1-6.2E.4.3-003"]
def slConcurrentCellBounds (i : PcmaxInput) : Db × Db := (i.low, i.high)

/-- A pair of overlapping slots: the linear sum capped by
`P_PowerClass,concurrent`. -/
@[req "REQ-38101-1-6.2E.4.3-004"]
def slConcurrentPair (L : Linear) (p q : PcmaxInput) (pPowerClass : Db) : Nat × Nat :=
  overlapBounds L p q pPowerClass none

/-- `P_PowerClass,concurrent` is never exceeded. -/
@[req "REQ-38101-1-6.2E.4.3-005"]
def slNeverExceeded (L : Linear) (pPowerClass : Db) (power : Nat) : Bool :=
  caNeverExceeded L pPowerClass none power

/-- The measured power with one slot pattern, with Table 6.2E.4.3-2. -/
@[req "REQ-38101-1-6.2E.4.3-006"]
def slConcurrentPumaxWithin (low high tl pumax : Db) : Bool :=
  windowWithin slConcurrentTolerance low high tl pumax

/-- With different slot patterns, the window uses the lowest lower bound and the
highest upper bound of the overlapping slots. -/
@[req "REQ-38101-1-6.2E.4.3-007"]
def slMixedPumaxWithin (lows highs : List Db) (tl pumax : Db) : Bool :=
  match slotEnvelope lows highs with
  | some (l, h) => slConcurrentPumaxWithin l h tl pumax
  | none => false

/-- Because of the empty row of the table, no measurement passes when the upper
bound is above 23 dBm and at most 26 dBm. -/
theorem slConcurrentPumaxWithin_gap (low high tl pumax : Db) (h1 : 230 < high)
    (h2 : high ≤ 260) : slConcurrentPumaxWithin low high tl pumax = false := by
  unfold slConcurrentPumaxWithin windowWithin
  rw [slConcurrentTolerance_gap high h1 h2]
  cases toleranceRow slConcurrentTolerance low <;> rfl

/-- RRC state of the UE, as far as sidelink power sharing depends on it. -/
inductive SlRrcState
  | connected
  | inactive
  | idle
  deriving DecidableEq, Repr

/-- The bounds that apply: sidelink and Uu each on their own, or the concurrent
ones of clause 6.2E.4.3. -/
inductive SlBoundsChoice
  | separate
  | concurrent
  deriving DecidableEq, Repr

/-- Which bounds apply, for resource allocation mode 2 when not connected, and
for both modes when connected: separate bounds need no overlap and a sidelink
preparation time available before `T_proc,2`. -/
@[req "REQ-38101-1-6.2E.4.3-008" "REQ-38101-1-6.2E.4.3-009"]
def slBoundsChoice (rrc : SlRrcState) (preparedBeforeTproc2 overlap uuSupportsSdt : Bool) :
    SlBoundsChoice :=
  match rrc with
  | .connected => if preparedBeforeTproc2 && !overlap then .separate else .concurrent
  | .inactive => if uuSupportsSdt then .concurrent else .separate
  | .idle => .separate

/-! ## Sidelink carrier aggregation (6.2E.4A) -/

/-- `P_Regulatory`: 10 dBm minus the post connector gain inside the CEN DSRC
protected zone on band n47, 33 dBm minus it otherwise. -/
def slRegulatory (band : Nat) (inCenDsrcZone : Bool) (gPost : Db) : Db :=
  (if inCenDsrcZone && band == 47 then 100 else 330) - gPost

/-- The equations of uplink CA, further capped by `P_Regulatory`. -/
@[req "REQ-38101-1-6.2E.4A-001"]
def slCaTotal (L : Linear) (i : IntraCaInput) (pRegulatory : Db) : Nat × Nat :=
  intraContiguousCaBounds L
    { i with pEmaxCa := minLimit i.pEmaxCa (some pRegulatory), dTrxSrs := 0 }

theorem slCaTotal_le (L : Linear) (i : IntraCaInput) (pRegulatory : Db) (hc : 0 ≤ i.dTc)
    (hp : 0 ≤ i.pmpr) : (slCaTotal L i pRegulatory).1 ≤ (slCaTotal L i pRegulatory).2 := by
  unfold slCaTotal intraContiguousCaBounds
  exact intraCa_low_le_high L _ hc hp

/-- With different slot patterns, the rules of clause 6.2E.4.3 apply. -/
@[req "REQ-38101-1-6.2E.4A-002"]
def slCaPair : Linear → PcmaxInput → PcmaxInput → Db → Nat × Nat := slConcurrentPair

@[req "REQ-38101-1-6.2E.4A-003"]
def slCaPumaxWithin : List Db → List Db → Db → Db → Bool := slMixedPumaxWithin

end FiveGLean.TS38101
