/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36331.Fields.Basic

/-!
# TS 36.331 clause 6.7: NB-IoT field constraints

What E-UTRAN may configure for NB-IoT and the values that depend on each other.
-/

namespace FiveGLean.TS36331.Fields.NetworkNb

open FiveGLean.TS36331.Fields

/-! ## Messages and system information -/

/-- The release cause should not be `loadBalancingTAURequired` with an extended
wait time or towards 5GC. -/
@[req "REQ-36331-6.7.2-005"]
def releaseCauseOk (loadBalancingTau extendedWaitTime connectedTo5gc : Bool) : Bool :=
  !(loadBalancingTau && (extendedWaitTime || connectedTo5gc))

/-- `dedicatedInfoNAS` of `RRCConnectionSetup-NB` only for a response to an
early data request with establishment cause `mt-Access`. -/
@[req "REQ-36331-6.7.2-006"]
def setupNasAllowed (answersEarlyDataRequestMtAccess nasIncluded : Bool) : Bool :=
  !nasIncluded || answersEarlyDataRequestMtAccess

/-- A UE does not include both GUMMEI types. -/
@[req "REQ-36331-6.7.2-007"]
def gummeiTypesExclusive (r14 v1610 : Option Nat) : Bool := r14.isNone || v1610.isNone

/-- With `schedulingInfoList-v1530`, `sib-MappingInfo-v1530` and
`sib-MappingInfo-r13` have at most `maxSIB - 1` entries together. -/
@[req "REQ-36331-6.7.2-013"]
def nbMappingEntriesOk (schedulingV1530Present : Bool) (sibMappingV1530 sibMapping : Nat) : Bool :=
  !schedulingV1530Present || sibMappingV1530 + sibMapping ≤ 31

/-- `numGroupsList` is present in `resourceConfigDRX`. -/
@[req "REQ-36331-6.7.3.2-015"]
def groupsListPresent (numGroupsList : Option (List Nat)) : Bool := numGroupsList.isSome

/-- The secondary wake-up signal resource only with a single entry of
`numGroupsList` and `wus-Config` in SIB2-NB. -/
@[req "REQ-36331-6.7.3.2-016"]
def secondaryResourceOk (secondary : Bool) (numGroups : List Nat) (wusInSib2 : Bool) : Bool :=
  !secondary || (numGroups.length == 1 && wusInSib2)

/-! ## Carrier and gap configuration -/

/-- `dl-GapNonAnchor-v1530` only when the gap configuration is explicit. -/
@[req "REQ-36331-6.7.3.2-001" "REQ-36331-6.7.3.2-009"]
def gapV1530Ok (v1530Configured explicitGap : Bool) : Bool := !v1530Configured || explicitGap

/-- With an in-band mode in MIB-NB, `eutraControlRegionSize` should be the value
broadcast in SIB1-NB. -/
@[req "REQ-36331-6.7.3.2-002" "REQ-36331-6.7.3.2-010"]
def controlRegionSizeOk (inbandMode : Bool) (signalled sib1Value : Nat) : Bool :=
  !inbandMode || signalled == sib1Value

/-- The downlink gap periodicities that depend on the duplex mode: `sf64` in
FDD only, `sf1024` in TDD only. -/
@[req "REQ-36331-6.7.3.2-012"]
def gapPeriodicityOk (duplex : Duplex) (subframes : Nat) : Bool :=
  (subframes != 64 || duplex == .fdd) && (subframes != 1024 || duplex == .tdd)

/-- Carrier frequency offsets in half units of 1 (`-17` is `v-8dot5`): the four
listed are for TDD bands only. -/
@[req "REQ-36331-6.7.3.2-005"]
def carrierOffsetOk (duplex : Duplex) (halfUnits : Int) : Bool :=
  duplex == .tdd || ![-17, -9, 7, 15].contains halfUnits

/-- Search space start subframe in tenths of the period (`v1dot5` is 15, `v96`
is 960): small values in FDD only, large ones in TDD only. -/
@[req "REQ-36331-6.7.3.2-020"]
def startSfOk (duplex : Duplex) (tenths : Nat) : Bool :=
  ((tenths != 15 && tenths != 20) || duplex == .fdd) &&
  ((tenths != 960 && tenths != 1280) || duplex == .tdd)

/-- The `msX-v1530` values are for TDD only. -/
@[req "REQ-36331-6.7.3.2-057"]
def msXv1530Ok (duplex : Duplex) (used : Bool) : Bool := !used || duplex == .tdd

/-- `t-ReorderingExt` only with two HARQ processes. -/
@[req "REQ-36331-6.7.3.2-059"]
def reorderingExtOk (configured twoHarqProcesses : Bool) : Bool := !configured || twoHarqProcesses

/-! ## Random access and power -/

/-- Some NPRACH resource with a repetition number other than 32, 64 or 128 has
a non-zero `nprach-SubcarrierMSG3-RangeStart`: `resources` gives repetitions
and range start. -/
@[req "REQ-36331-6.7.3.2-029"]
def msg3RangeStartOk (resources : List (Nat × Nat)) : Bool :=
  let others := resources.filter fun r => ![32, 64, 128].contains r.1
  others.isEmpty || others.any (·.2 != 0)

/-- The RSRP threshold to apply (dBm): a UE that supports power class 14 dBm
corrects the signalled one using `p-Max` of the SIB1. -/
def correctedThreshold (powerClass14dBm : Bool) (signalled pMax : Int) : Int :=
  if powerClass14dBm then signalled - min 0 (14 - min 23 pMax) else signalled

/-- The same for the LTE power class (`powerClass-14dBm`, SIB1-BR). -/
@[req "REQ-36331-6.3.2-113"]
def lteThreshold (powerClass14dBm : Bool) (signalled pMax : Int) : Int :=
  correctedThreshold powerClass14dBm signalled pMax

/-- NB-IoT: SIB22-NB. -/
@[req "REQ-36331-6.7.3.1-014"]
def sib22Threshold (powerClass14dBm : Bool) (signalled pMax : Int) : Int :=
  correctedThreshold powerClass14dBm signalled pMax

/-- NB-IoT: `NPRACH-ConfigSIB-NB`. -/
@[req "REQ-36331-6.7.3.2-030"]
def nprachThreshold (powerClass14dBm : Bool) (signalled pMax : Int) : Int :=
  correctedThreshold powerClass14dBm signalled pMax

theorem threshold_not_lowered (c : Bool) (s p : Int) : s ≤ correctedThreshold c s p := by
  simp only [correctedThreshold]
  omega

/-- A `p-Max` of 14 dBm or less leaves the threshold unchanged. -/
theorem threshold_unchanged_low_power (c : Bool) (s p : Int) (h : p ≤ 14) :
    correctedThreshold c s p = s := by
  simp only [correctedThreshold]
  omega

/-- Without a CB-Msg3-EDT resource on the anchor carrier for a repetition
level, the anchor probability is zero whatever is signalled. -/
@[req "REQ-36331-6.7.3.1-010"]
def cbMsg3AnchorProbability (anchorResource : Bool) (signalled : Nat) : Nat :=
  if anchorResource then signalled else 0

/-- The same for the NPRACH resources and `nprach-ProbabilityAnchor`. -/
@[req "REQ-36331-6.7.3.1-012"]
def nprachAnchorProbability (anchorResource : Bool) (signalled : Nat) : Nat :=
  cbMsg3AnchorProbability anchorResource signalled

/-- `pagingDistribution` applies only with a `dl-ConfigListMixed` in which some
carrier is configured for paging; otherwise the UE ignores it. The list holds,
for each carrier, whether it is configured for paging. -/
@[req "REQ-36331-6.7.3.1-011"]
def pagingDistribution {α : Type} (dlConfigListMixed : Option (List Bool)) (field : Option α) :
    Option α :=
  if (dlConfigListMixed.map fun l => l.any id).getD false then field else none

/-- `nprach-Distribution`: the same with `ul-ConfigListMixed` and random
access. -/
@[req "REQ-36331-6.7.3.1-015"]
def nprachDistribution {α : Type} (ulConfigListMixed : Option (List Bool)) (field : Option α) :
    Option α :=
  pagingDistribution ulConfigListMixed field

/-- The paging weights: `nB` times the total weight `W` of the paging carriers
(TS 36.304) is at most 16384. -/
@[req "REQ-36331-6.7.3.1-013"]
def pagingWeightsOk (nB : Nat) (weights : List Nat) : Bool := nB * weights.sum ≤ 16384

/-- The BCCH modification period is at least 40.96 s. -/
@[req "REQ-36331-6.7.3.2-053"]
def modificationPeriodOk (periodMs : Nat) : Bool := 40960 ≤ periodMs

/-! ## Physical channels and bearers -/

/-- 16QAM uplink for preconfigured resources: no `singleTone`, a signalled
`multiTone` value of at most 7 gives the MCS `signalled + 14`. -/
@[req "REQ-36331-6.7.3.2-047"]
def pur16QamMcs (singleTone : Bool) (signalled : Nat) : Option Nat :=
  if singleTone || 7 < signalled then none else some (signalled + 14)

theorem pur16Qam_range (b : Bool) (s m : Nat) (h : pur16QamMcs b s = some m) :
    14 ≤ m ∧ m ≤ 21 := by
  unfold pur16QamMcs at h
  split at h
  · cases h
  · next hc =>
    injection h with h
    have h7 : ¬ 7 < s := by
      intro h7
      exact hc (by simp [h7])
    omega

/-- HARQ feedback bits of processes that are not configured are ignored. -/
def ignoreUnconfigured (configured : List Nat) (bitmap : Nat → Bool) (process : Nat) : Bool :=
  configured.contains process && bitmap process

/-- In `NPDSCH-Config-NB`. -/
@[req "REQ-36331-6.7.3.2-022"]
def npdschHarqDisabled := ignoreUnconfigured

/-- In `NPUSCH-Config-NB`. -/
@[req "REQ-36331-6.7.3.2-035"]
def npuschHarqMode := ignoreUnconfigured

/-- With `npusch-AllSymbols` TRUE, all symbols of the slot carry NPUSCH. -/
@[req "REQ-36331-6.7.3.2-034"]
def npuschSymbols (allSymbols : Bool) (symbols : List Nat) (punctured : Nat → Bool) : List Nat :=
  if allSymbols then symbols else symbols.filter fun s => !punctured s

/-- `cipheringDisabled` only for a UE connected to 5GC. -/
@[req "REQ-36331-6.7.3.2-036"]
def cipheringDisabledOk (included connectedTo5gc : Bool) : Bool := !included || connectedTo5gc

/-- The ROHC context identifiers do not exceed the number the UE indicated. -/
@[req "REQ-36331-6.7.3.2-037"]
def rohcContextsOk (maxSessions : Nat) (maxCidPerBearer : List Nat) : Bool :=
  maxCidPerBearer.sum ≤ maxSessions

/-- Profile `0x0000` is always supported with ROHC. -/
@[req "REQ-36331-6.7.3.2-038"]
def rohcProfiles (supported : List Nat) : List Nat :=
  if supported.contains 0 then supported else 0 :: supported

/-- Of two profile identifiers with the same 8 least significant bits the
higher one applies. -/
@[req "REQ-36331-6.7.3.2-039"]
def appliedRohcProfiles (supported : List Nat) : List Nat :=
  supported.filter fun p => supported.all fun q => q % 256 != p % 256 || q ≤ p

/-! ## Measurement and NSSS -/

/-- `NRSRQ-Range-NB`: the UE does not report the values 0 and 34. -/
@[req "REQ-36331-6.7.3.5-001"]
def reportableNrsrq (value : Nat) : Bool := value ≠ 0 && value ≠ 34

/-- What a UE may assume about the NSSS precoders over consecutive NSSS
occasions: the number of different ones; with `n1` always the same. -/
@[req "REQ-36331-6.7.3.5-002" "REQ-36331-6.7.3.5-003"]
def nsssPrecoder (numDifferent occasion : Nat) : Nat :=
  if numDifferent ≤ 1 then 0 else occasion % numDifferent

theorem nsss_n1_same (a b : Nat) : nsssPrecoder 1 a = nsssPrecoder 1 b := rfl

/-- The number of DRX cycles without serving cell measurements when the UE
synchronises with the wake-up signal stays within the configured maximum. -/
@[req "REQ-36331-6.7.3.2-063"]
def relaxedDrxCycles (maximum skipped : Nat) : Bool := skipped ≤ maximum

/-- A UE supporting WUS in a cell that uses it attempts to receive paging when
the wake-up signal indicates it; otherwise it monitors paging as usual. -/
@[req "REQ-36331-6.7.3.2-062"]
def nbWusAttemptsPaging (supportsWus networkUsesWus wusIndicates : Bool) : Bool :=
  if supportsWus && networkUsesWus then wusIndicates else true

/-- The same for GWUS. -/
@[req "REQ-36331-6.7.3.2-014"]
def nbGwusAttemptsPaging (supportsGwus networkUsesGwus gwusIndicates : Bool) : Bool :=
  nbWusAttemptsPaging supportsGwus networkUsesGwus gwusIndicates

/-- A UE may include a timing advance report on a preconfigured uplink resource
when configured to. -/
@[req "REQ-36331-6.7.3.2-054"]
def mayReportTaOnPur (configured usingPur : Bool) : Bool := configured && usingPur

end FiveGLean.TS36331.Fields.NetworkNb
