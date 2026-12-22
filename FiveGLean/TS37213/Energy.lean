/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS37213.Access

/-!
# TS 37.213 clauses 4.1.5, 4.2.3, 4.4.7 and 4.5.5: energy detection threshold

Powers are integers in thousandths of a dB (milli-dBm). The logarithms are not
computed: the caller passes `bwLog = 10 log10(BW_MHz / 20)` (clauses 4.1.5,
4.2.3, 4.5.5) or `logBw = 10 log10(BW_MHz)` (clause 4.4.7) in milli-dB.

`T_max = 10 log10(3.16228e-8 mW/MHz * BW_MHz)`, and since `3.16228e-8 = 10^-7.5`
this is `-75 dBm + 10 log10(BW_MHz)`, that is `-61.990 dBm + bwLog`
(`10 log10(20) = 13.010 dB`).

Proofs: the threshold actually used never exceeds the maximum, and in the shared
spectrum case the maximum is never below `X_reg`.
-/

namespace FiveGLean.TS37213

/-- A power in thousandths of a dBm, or a power difference in thousandths of a
dB. -/
abbrev MilliDb := Int

/-- `T_max` for a channel of bandwidth `20 MHz * 10^(bwLog/10000)`. -/
@[req "REQ-37213-4.1.5-028" "REQ-37213-4.1.5-029" "REQ-37213-4.2.3.1-025" "REQ-37213-4.2.3.1-026"]
def tMax (bwLog : MilliDb) : MilliDb := -61990 + bwLog

/-- `T_max` of the SL clause, the same formula. -/
@[req "REQ-37213-4.5.5.1-025" "REQ-37213-4.5.5.1-026"]
def slTMax (bwLog : MilliDb) : MilliDb := tMax bwLog

/-- `X_reg = -72 dBm` (or `-67 dBm` where allowed) `+ 10 log10(BW/20)`. -/
@[req "REQ-37213-4.1.5-019" "REQ-37213-4.1.5-023" "REQ-37213-4.2.3.1-017" "REQ-37213-4.2.3.1-021"]
def xReg (allowedRegion : Bool) (bwLog : MilliDb) : MilliDb :=
  (if allowedRegion then -67000 else -72000) + bwLog

/-- `P_H = 23 dBm`, or `24 dBm` where regulations allow it. -/
@[req "REQ-37213-4.1.5-021" "REQ-37213-4.1.5-025" "REQ-37213-4.2.3.1-019" "REQ-37213-4.2.3.1-023"]
def pH (allows24 : Bool) : MilliDb := if allows24 then 24000 else 23000

/-- `T_A` of the DL: 5 dB for everything where `X_reg = -67 dBm` is allowed;
otherwise 5 dB with discovery burst and 10 dB without. -/
@[req "REQ-37213-4.1.5-018" "REQ-37213-4.1.5-020" "REQ-37213-4.1.5-024"]
def dlTa (allowedRegion hasDiscovery : Bool) : MilliDb :=
  if allowedRegion || hasDiscovery then 5000 else 10000

/-- `T_A` of the UL: 5 dB where allowed, else 10 dB. -/
@[req "REQ-37213-4.2.3.1-016" "REQ-37213-4.2.3.1-018" "REQ-37213-4.2.3.1-020" "REQ-37213-4.2.3.1-022"]
def ulTa (allowedRegion : Bool) : MilliDb := if allowedRegion then 5000 else 10000

/-- `T_A` of the SL: 5 dB where allowed or for a Type 2A S-SSB-only
transmission that initiates an occupancy, else 10 dB. -/
@[req "REQ-37213-4.5.5.1-018" "REQ-37213-4.5.5.1-022"]
def slTa (allowedRegion initiatingSsbOnlyType2a : Bool) : MilliDb :=
  if allowedRegion || initiatingSsbOnlyType2a then 5000 else 10000

/-- `X_Thresh_max` with other technologies possible:
`max(X_reg, min(T_max, T_max - T_A + (P_H + bwLog - P_TX)))`. -/
@[req "REQ-37213-4.1.5-010" "REQ-37213-4.1.5-012" "REQ-37213-4.1.5-014"]
def sharedMax (xreg ta ph pTx bwLog : MilliDb) : MilliDb :=
  max xreg (min (tMax bwLog) (tMax bwLog - ta + (ph + bwLog - pTx)))

theorem xReg_le_sharedMax (xreg ta ph pTx bwLog : MilliDb) :
    xreg ≤ sharedMax xreg ta ph pTx bwLog := Int.le_max_left _ _

theorem sharedMax_le (xreg ta ph pTx bwLog : MilliDb) :
    sharedMax xreg ta ph pTx bwLog ≤ max xreg (tMax bwLog) :=
  Int.max_le.mpr ⟨Int.le_max_left _ _,
    Int.le_trans (Int.min_le_left _ _) (Int.le_max_right _ _)⟩

/-- `X_Thresh_max` when the absence of other technologies is guaranteed:
`min(T_max + 10 dB, X_r)`, where `X_r` defaults to `T_max + 10 dB`. -/
@[req "REQ-37213-4.1.5-004" "REQ-37213-4.1.5-008" "REQ-37213-4.2.3.1-002" "REQ-37213-4.2.3.1-006"]
def clearedMax (xr : Option MilliDb) (bwLog : MilliDb) : MilliDb :=
  min (tMax bwLog + 10000) (xr.getD (tMax bwLog + 10000))

theorem clearedMax_default (bwLog : MilliDb) : clearedMax none bwLog = tMax bwLog + 10000 := by
  simp [clearedMax]

/-- The DL maximum (clause 4.1.5). `P_TX` is the maximum output power for the
channel; the same single channel value is used for multi channel
transmissions. -/
@[req "REQ-37213-4.1.5-002" "REQ-37213-4.1.5-003" "REQ-37213-4.1.5-026" "REQ-37213-4.1.5-027"]
def dlMax (noOtherTech : Bool) (xr : Option MilliDb) (allowedRegion allows24 hasDiscovery : Bool)
    (pTxSingleChannel bwLog : MilliDb) : MilliDb :=
  if noOtherTech then clearedMax xr bwLog
  else sharedMax (xReg allowedRegion bwLog) (dlTa allowedRegion hasDiscovery) (pH allows24)
    pTxSingleChannel bwLog

/-- The default UL maximum `X'_Thresh_max` (clause 4.2.3.1). `P_TX` is
`P_CMAX_H,c` or `P_CMAX_H,f,c`. -/
@[req "REQ-37213-4.2.3.1-001" "REQ-37213-4.2.3.1-008" "REQ-37213-4.2.3.1-024"]
def ulDefaultMax (noOtherTech : Bool) (xr : Option MilliDb) (allowedRegion allows24 : Bool)
    (pCmax bwLog : MilliDb) : MilliDb :=
  if noOtherTech then clearedMax xr bwLog
  else sharedMax (xReg allowedRegion bwLog) (ulTa allowedRegion) (pH allows24) pCmax bwLog

/-- The default SL maximum (clause 4.5.5.1). -/
@[req "REQ-37213-4.5.5.1-001" "REQ-37213-4.5.5.1-002" "REQ-37213-4.5.5.1-008" "REQ-37213-4.5.5.1-024"]
def slDefaultMax (noOtherTech : Bool) (xr : Option MilliDb) (allowedRegion allows24 ssbInit : Bool)
    (pCmax bwLog : MilliDb) : MilliDb :=
  if noOtherTech then clearedMax xr bwLog
  else sharedMax (xReg allowedRegion bwLog) (slTa allowedRegion ssbInit) (pH allows24) pCmax bwLog

/-- With a configured maximum it is used as is; otherwise the default, adjusted
by the configured offset if any. -/
@[req "REQ-37213-4.2.3-004" "REQ-37213-4.2.3-006" "REQ-37213-4.2.3-008" "REQ-37213-4.2.3-010"]
def ulMax (configured offset : Option MilliDb) (default' : MilliDb) : MilliDb :=
  match configured with
  | some v => v
  | none => default' + offset.getD 0

/-- The conditions of `ulMax`: configured value, else default, then offset. -/
@[req "REQ-37213-4.2.3-002" "REQ-37213-4.2.3-003" "REQ-37213-4.2.3-007"]
def ulMaxConfiguredWins (v : MilliDb) (offset : Option MilliDb) (d : MilliDb) : Bool :=
  ulMax (some v) offset d == v

/-- The SL equivalent. -/
@[req "REQ-37213-4.5.5-004" "REQ-37213-4.5.5-006" "REQ-37213-4.5.5-008" "REQ-37213-4.5.5-010"]
def slMax (configured offset : Option MilliDb) (default' : MilliDb) : MilliDb :=
  ulMax configured offset default'

/-- A node sets `X_Thresh` to at most the maximum. -/
@[req "REQ-37213-4.1.5-001" "REQ-37213-4.2.3-001" "REQ-37213-4.5.5-001" "REQ-37213-4.5.5-002"]
def usedThreshold (wanted xmax : MilliDb) : MilliDb := min wanted xmax

theorem usedThreshold_le (w m : MilliDb) : usedThreshold w m ≤ m := Int.min_le_right _ _

/-- With a threshold for COT sharing configured, it is the UL maximum when
CG-UCI is absent, or present and not "COT sharing not available". -/
@[req "REQ-37213-4.2.3-013"]
def ulSharingMax (cgUciSaysNotAvailable : Option Bool) (sharingThreshold : Option MilliDb)
    (otherwise' : MilliDb) : MilliDb :=
  match sharingThreshold, cgUciSaysNotAvailable with
  | some t, none => t
  | some t, some false => t
  | _, _ => otherwise'

/-- The threshold configured for COT sharing is not expected with semi-static
access. -/
@[req "REQ-37213-4.2.3-011"]
def ulSharingConfigValid (semiStatic hasSharingThreshold : Bool) : Bool :=
  !(semiStatic && hasSharingThreshold)

/-- When the UE shares a COT and other technologies may be present, the gNB
determines the configured sharing threshold from its own transmit power. -/
@[req "REQ-37213-4.2.3-012"]
def ulToDlSharingThreshold (gnbTxPower allowedRegionLog : MilliDb) : MilliDb :=
  sharedMax (xReg false allowedRegionLog) 10000 (pH false) gnbTxPower allowedRegionLog

/-- SL: a UE that initiates a shared occupancy, and the UE that shares it, use
the configured UE-to-UE sharing threshold when other technologies may be
present. -/
@[req "REQ-37213-4.5.5-011" "REQ-37213-4.5.5-012"]
def slSharingMax (noOtherTech sharesOrIndicates : Bool) (ueToUe otherwise' : MilliDb) : MilliDb :=
  if sharesOrIndicates && !noOtherTech then ueToUe else otherwise'

/-- `absenceOfAnyOtherTechnology-r18` is not expected on channels shared with
LAA SCells or gNB/UE DL/UL transmissions. -/
@[req "REQ-37213-4.5.5.1-027"]
def slAbsenceConfigValid (noOtherTech overlapsNrOrLaa : Bool) : Bool :=
  !(noOtherTech && overlapsNrOrLaa)

/-- FR2-2 maximum: `-80 dBm + P_max - P_out + 10 log10(BW)`, where
`P_out ≤ P_max` is the maximum EIRP of the transmissions of the occupancy. -/
@[req "REQ-37213-4.4.7-002" "REQ-37213-4.4.7-005" "REQ-37213-4.4.7-006" "REQ-37213-4.4.7-008"]
def fr22Max (pMax pOut logBw : MilliDb) : MilliDb := -80000 + pMax - pOut + logBw

/-- The initiating node limits the EIRP during the occupancy to `P_out`. -/
@[req "REQ-37213-4.4.7-007"]
def fr22EirpOk (pOut used : MilliDb) : Bool := decide (used ≤ pOut)

/-- The FR2-2 threshold set by a node accessing the channel. -/
@[req "REQ-37213-4.4.7-001"]
def fr22Threshold (wanted pMax pOut logBw : MilliDb) : MilliDb :=
  usedThreshold wanted (fr22Max pMax pOut logBw)

/-- A higher EIRP lowers the FR2-2 threshold. -/
theorem fr22Max_antitone (pMax p q logBw : MilliDb) (h : p ≤ q) :
    fr22Max pMax q logBw ≤ fr22Max pMax p logBw :=
  Int.add_le_add_right (Int.sub_le_sub_left h _) _

end FiveGLean.TS37213
