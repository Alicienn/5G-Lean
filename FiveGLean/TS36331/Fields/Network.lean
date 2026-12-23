/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36331.Fields.Basic

/-!
# TS 36.331 clause 6: what the network may configure

Constraints that the field descriptions put on E-UTRAN, as executable checks of
a configuration.
-/

namespace FiveGLean.TS36331.Fields.Network

open FiveGLean.TS36331.Fields

/-! ## Messages -/

/-- `affectedCarrierFreqCombList-r11` is not included together with the Release
13 list. -/
@[req "REQ-36331-6.2.2-006"]
def affectedCombListsExclusive {α : Type} (r11 r13 : Option α) : Bool := r11.isNone || r13.isNone

/-- `drx-Offset` is smaller than the DRX cycle length. -/
@[req "REQ-36331-6.2.2-007"]
def drxOffsetValid (offset cycleLength : Nat) : Bool := offset < cycleLength

/-- A subframe pattern that follows the HARQ time line: for every subframe set
to 1, the subframes of the UL grant, retransmission and feedback that depend on
it (the relation of TS 36.213) are set to 1 too. -/
@[req "REQ-36331-6.2.2-008"]
def followsHarqTimeline (dependent : Nat → List Nat) (pattern : List Nat) : Bool :=
  pattern.all fun s => (dependent s).all pattern.contains

theorem followsHarqTimeline_closed {d : Nat → List Nat} {p : List Nat}
    (h : followsHarqTimeline d p = true) (s : Nat) (hs : s ∈ p) : ∀ t ∈ d s, t ∈ p := by
  intro t ht
  have := List.all_eq_true.mp (List.all_eq_true.mp h s hs) t ht
  simpa using this

/-- The original frequency field is set to `maxEARFCN` when the extension is
used. -/
@[req "REQ-36331-6.2.2-009" "REQ-36331-6.2.2-079"]
def originalFreqValue (freq : Nat) (extensionUsed : Bool) : Nat :=
  if extensionUsed then 65535 else freq

/-- The extension field of a `measObjectEUTRA` sets `carrierFreq` to
`maxEARFCN`. -/
@[req "REQ-36331-6.3.5-014"]
def measCarrierFreq (freq : Nat) (r13Used : Bool) : Nat := originalFreqValue freq r13Used

/-- The release cause should not be `loadBalancingTAURequired` or
`cs-FallbackHighPriority` with an extended wait time. -/
@[req "REQ-36331-6.2.2-039"]
def releaseCauseWithWaitTimeOk (loadBalancingOrCsfbHigh extendedWaitTime : Bool) : Bool :=
  !(loadBalancingOrCsfbHigh && extendedWaitTime)

/-- A UE connected to 5GC should not get `loadBalancingTAURequired`. -/
@[req "REQ-36331-6.2.2-040"]
def releaseCauseIn5gcOk (loadBalancingTau connectedTo5gc : Bool) : Bool :=
  !(loadBalancingTau && connectedTo5gc)

/-- The `dedicatedInfoNAS` of `RRCConnectionSetup` is only for a response to
`RRCEarlyDataRequest` with establishment cause `mt-Access`. -/
@[req "REQ-36331-6.2.2-046"]
def setupNasAllowed (answersEarlyDataRequestMtAccess nasIncluded : Bool) : Bool :=
  !nasIncluded || answersEarlyDataRequestMtAccess

/-- The GUMMEI type `mappedFrom5G` comes with `gummei-Type-r10` set to
native. -/
@[req "REQ-36331-6.2.2-048"]
def gummeiTypeOk (v1540MappedFrom5g : Bool) (r10Native : Option Bool) : Bool :=
  !v1540MappedFrom5g || r10Native == some true

/-! ## System information -/

/-- The extension of the scheduling list and the list itself have at most
`maxSI-Message` entries together. -/
@[req "REQ-36331-6.2.2-061"]
def schedulingEntriesOk (maxSiMessage base ext : Nat) : Bool := base + ext ≤ maxSiMessage

/-- With `schedulingInfoList-v12j0`, `sib-MappingInfo-v12j0` and
`sib-MappingInfo` together have at most `maxSIB - 1` entries. -/
@[req "REQ-36331-6.2.2-062"]
def mappingEntriesOk (schedulingV12j0Present : Bool) (sibMappingV12j0 sibMapping : Nat) : Bool :=
  !schedulingV12j0Present || sibMappingV12j0 + sibMapping ≤ 31

theorem mappingEntries_within_maxSib (a b : Nat) (h : mappingEntriesOk true a b = true) :
    a + b < 32 := by
  simp only [mappingEntriesOk, Bool.not_true, Bool.false_or, decide_eq_true_iff] at h
  omega

/-- The radio frames by which positioning SI messages are offset from those of
`SchedulingInfoList`: 8 with `si-posOffset`, which may be present only if the
shortest SI message periodicity of that list is 80 ms. `none` is a
configuration that is not allowed. -/
@[req "REQ-36331-6.2.2-063"]
def posSiOffsetFrames (siPosOffset : Bool) (periodicitiesMs : List Nat) : Option Nat :=
  if !siPosOffset then some 0
  else if periodicitiesMs.contains 80 && periodicitiesMs.all (80 ≤ ·) then some 8
  else none

/-- `subframeAllocation` includes the additional non-MBSFN subframes of
`MasterInformationBlock-MBMS` as non-MBSFN. -/
@[req "REQ-36331-6.2.2-071"]
def mbmsAllocationOk (additionalNonMbsfn mbsfnSubframes : List Nat) : Bool :=
  additionalNonMbsfn.all fun s => !mbsfnSubframes.contains s

/-! ## Extended value ranges (6.3.4, 6.3.5) -/

/-- With an extended additional spectrum emission value the original E-UTRA
field is 32. -/
@[req "REQ-36331-6.3.4-001"]
def originalEmission (extended : Option Nat) (original : Nat) : Nat :=
  if extended.isSome then 32 else original

/-- With an extended NR additional spectrum emission value the original field
is 7. -/
@[req "REQ-36331-6.3.4-002"]
def originalNrEmission (extended : Option Nat) (original : Nat) : Nat :=
  if extended.isSome then 7 else original

/-- An extended `RSRP-Range-v1360` field needs the original field set to 0. -/
@[req "REQ-36331-6.3.5-067"]
def rsrpExtensionOk (original : Int) (extended : Option Int) : Bool :=
  extended.isNone || original == 0

/-- An extended `RSRQ-Range-v1250` field needs the original set to 0 or 34. -/
@[req "REQ-36331-6.3.5-068"]
def rsrqExtensionOk (original : Int) (extended : Option Int) : Bool :=
  extended.isNone || original == 0 || original == 34

/-- Only a UE indicating the extended lower RSRQ range or RSRQ on all symbols
reports `RSRQ-Range-v1250`, without any configuration. -/
@[req "REQ-36331-6.3.5-069"]
def mayReportRsrqV1250 (lowerRange onAllSymbols : Bool) : Bool := lowerRange || onAllSymbols

/-! ## Measurement configuration (6.3.5) -/

/-- The RMTC subframe offset is smaller than the RMTC period. -/
@[req "REQ-36331-6.3.5-018"]
def rmtcOffsetValid (offset period : Nat) : Bool := offset < period

/-- Without a configured offset the UE picks one between 0 and the period, each
with equal probability: the admissible choices. -/
@[req "REQ-36331-6.3.5-019" "REQ-36331-6.3.5-025"]
def rmtcOffsetChoices (configured : Option Nat) (period : Nat) : List Nat :=
  match configured with
  | some o => [o]
  | none => List.range period

theorem chosen_rmtc_offset_valid (period o : Nat) (h : o ∈ rmtcOffsetChoices none period) :
    rmtcOffsetValid o period = true := by
  simp only [rmtcOffsetChoices, List.mem_range] at h
  simp [rmtcOffsetValid, h]

/-- `eventC1` or `eventC2` only with a DS measurement configuration of the
associated object that has CSI-RS resources. -/
@[req "REQ-36331-6.3.5-031"]
def csiRsEventOk (eventC1OrC2 : Bool) (csiRsResources : Option Nat) : Bool :=
  !eventC1OrC2 || (csiRsResources.map fun n => decide (0 < n)).getD false

/-- `ue-RxTxTimeDiffPeriodicalTDD` needs `ue-RxTxTimeDiffPeriodical`. -/
@[req "REQ-36331-6.3.5-040"]
def rxTxTddOk (tddField periodicalField : Option Bool) : Bool :=
  tddField.isNone || periodicalField.isSome

/-- The measurement cycle of an SCell is configured whenever an SCell is on the
frequency of the object; it may also be configured without one. -/
@[req "REQ-36331-6.3.5-016"]
def measCycleSCellOk (scellOnFrequency configured : Bool) : Bool := !scellOnFrequency || configured

/-! ## Physical layer configuration (6.3.2) -/

/-- The 4 TX codebook only with 4 non-zero power CSI-RS ports. -/
@[req "REQ-36331-6.3.2-030"]
def fourTxCodebookOk (configured : Bool) (nzpPorts : Nat) : Bool := !configured || nzpPorts == 4

/-- The second aperiodic CQI process uses the same report mode as the first. -/
@[req "REQ-36331-6.3.2-031"]
def aperiodicModesAgree (proc proc2 : Option Nat) : Bool :=
  match proc, proc2 with
  | some a, some b => a == b
  | _, _ => true

/-- `ce-PDSCH-14HARQ-Config` is set up only without DL multi-TB scheduling and
without PUCCH repetition with HARQ-ACK bundling. -/
@[req "REQ-36331-6.3.2-083"]
def pdsch14HarqOk (setup multiTbScheduling pucchRepetitionWithBundling : Bool) : Bool :=
  !setup || (!multiTbScheduling && !pucchRepetitionWithBundling)

/-- If an SCell of a PUCCH group uses short TTI, the PUCCH cell does too. -/
@[req "REQ-36331-6.3.2-093"]
def shortTtiGroupOk (pucchCellShort : Bool) (scellsShort : List Bool) : Bool :=
  !scellsShort.any id || pucchCellShort

/-- The transmit power on a serving cell does not exceed the configured
maximum output power of that cell (dBm). -/
@[req "REQ-36331-6.3.2-107"]
def limitedPower (configuredMaximum requested : Int) : Int := min configuredMaximum requested

theorem limitedPower_le (m p : Int) : limitedPower m p ≤ m := by
  simp only [limitedPower]
  omega

/-- A CC set for SRS carrier switching has at most 8 carriers. -/
@[req "REQ-36331-6.3.2-193"]
def ccSetOk (set : List Nat) : Bool := set.length ≤ 8

/-- DCI format 7 candidates: at most 2 at aggregation levels 4 and 8, at most 6
at levels 1 and 2. -/
@[req "REQ-36331-6.3.2-187" "REQ-36331-6.3.2-204" "REQ-36331-6.3.2-205"]
def dci7CandidatesOk (aggregationLevel candidates : Nat) : Bool :=
  if aggregationLevel == 4 || aggregationLevel == 8 then candidates ≤ 2 else candidates ≤ 6

/-! ## Radio bearers (6.3.2) -/

/-- The total number of ROHC context identifiers does not exceed what the UE
indicated. -/
@[req "REQ-36331-6.3.2-071"]
def rohcContextsOk (maxSessions : Nat) (maxCidPerBearer : List Nat) : Bool :=
  maxCidPerBearer.sum ≤ maxSessions

/-- The same for Ethernet header compression contexts. -/
@[req "REQ-36331-6.3.2-072"]
def ehcContextsOk (maxContexts : Nat) (maxCidPerBearer : List Nat) : Bool :=
  maxCidPerBearer.sum ≤ maxContexts

/-- With ROHC configured, profile `0x0000` is always supported. -/
@[req "REQ-36331-6.3.2-073"]
def rohcProfiles (supported : List Nat) : List Nat :=
  if supported.contains 0 then supported else 0 :: supported

theorem rohc_profile_zero (s : List Nat) : 0 ∈ rohcProfiles s := by
  simp only [rohcProfiles]
  split
  · next h => simpa using h
  · exact List.mem_cons_self

/-- Of two ROHC profile identifiers with the same 8 least significant bits only
the higher one applies: the profiles to apply. -/
@[req "REQ-36331-6.3.2-074"]
def appliedRohcProfiles (supported : List Nat) : List Nat :=
  supported.filter fun p => supported.all fun q => q % 256 != p % 256 || q ≤ p

theorem appliedRohc_has_no_higher_twin (s : List Nat) (p q : Nat) (hp : p ∈ appliedRohcProfiles s)
    (hq : q ∈ s) (h : q % 256 = p % 256) : q ≤ p := by
  simp only [appliedRohcProfiles, List.mem_filter, List.all_eq_true] at hp
  have := hp.2 q hq
  simpa [h] using this

/-- How a DRB is handed over. -/
inductive DrbHandover where
  | daps
  | ordinary
  deriving Repr, DecidableEq

/-- With `daps-HO` the handover triggered by the same reconfiguration is a DAPS
handover for the DRB; `daps-HO` is not configured with sidelink, so `none` is a
configuration that is not allowed. -/
@[req "REQ-36331-6.3.2-152"]
def drbHandover (dapsHo sidelinkConfigured : Bool) : Option DrbHandover :=
  if dapsHo then
    if sidelinkConfigured then none else some .daps
  else some .ordinary

/-- A secondary RLC bearer serves PDCP duplication in the same cell group, for
SRB1, SRB2 and DRBs. -/
@[req "REQ-36331-6.3.2-163"]
def secondaryRlcBearerAllowed (bearer : String) : Bool :=
  bearer == "SRB1" || bearer == "SRB2" || bearer.startsWith "DRB"

/-- Which RLC parameters E-UTRAN reconfigures, and when. The RLC mode of a DRB
only changes with full configuration; sequence number and length indicator
field sizes only on handover, at the first reconfiguration after
re-establishment or on SCG change (SCG and split DRBs). -/
structure RlcChange where
  modeChanged : Bool
  sizesChanged : Bool
  fullConfig : Bool
  handover : Bool
  firstAfterReestablishment : Bool
  scgChangeForScgOrSplit : Bool

@[req "REQ-36331-6.3.2-164"]
def RlcChange.allowed (c : RlcChange) : Bool :=
  (!c.modeChanged || c.fullConfig) &&
  (!c.sizesChanged || c.handover || c.firstAfterReestablishment || c.scgChangeForScgOrSplit)

/-! ## Sidelink (6.3.8) -/

/-- A pool list uses one pool selection method. -/
@[req "REQ-36331-6.3.8-015"]
def sameSelectionMethod (methods : List Nat) : Bool := methods.all (some · == methods.head?)

/-- The RSRP thresholds are such that at most one pool is selected: the
intervals `[threshLow, threshHigh)` are pairwise disjoint. -/
@[req "REQ-36331-6.3.8-016"]
def poolsDisjoint (intervals : List (Int × Int)) : Bool :=
  intervals.Pairwise fun a b => decide (a.2 ≤ b.1 ∨ b.2 ≤ a.1)

/-- Pools selected by a measured RSRP. -/
def selectedPools (intervals : List (Int × Int)) (rsrp : Int) : List (Int × Int) :=
  intervals.filter fun i => decide (i.1 ≤ rsrp ∧ rsrp < i.2)

theorem at_most_one_pool (l : List (Int × Int)) (h : poolsDisjoint l = true) (r : Int) :
    (selectedPools l r).length ≤ 1 := by
  induction l with
  | nil => simp [selectedPools]
  | cons a t ih =>
    have h' : (∀ b ∈ t, (a.2 ≤ b.1 ∨ b.2 ≤ a.1)) ∧ poolsDisjoint t = true := by
      simpa [poolsDisjoint, List.pairwise_cons] using h
    by_cases ha : a.1 ≤ r ∧ r < a.2
    · have htail : selectedPools t r = [] := by
        simp only [selectedPools, List.filter_eq_nil_iff, decide_eq_true_iff]
        intro b hb hb'
        have := h'.1 b hb
        omega
      simp only [selectedPools] at htail ⊢
      rw [List.filter_cons_of_pos (by simpa using ha), htail]
      simp
    · simp only [selectedPools]
      rw [List.filter_cons_of_neg (by simpa using ha)]
      simpa [selectedPools] using ih h'.2

/-- E-UTRAN should not set values `v0dot2` and `v0dot5` for a transmission pool
of P2X related V2X communication. -/
@[req "REQ-36331-6.3.8-023"]
def p2xPeriodOk (p2xTransmissionPool : Bool) (tenths : Nat) : Bool :=
  !p2xTransmissionPool || (tenths != 2 && tenths != 5)

/-- `syncOffsetIndicator` equals `syncOffsetIndicator1` or `2` of
`preconfigSync`, when preconfigured. -/
@[req "REQ-36331-6.3.8-024"]
def syncOffsetMatchesPreconfig (offset : Nat) (preconfig1 preconfig2 : Option Nat) : Bool :=
  (preconfig1.isNone && preconfig2.isNone) || preconfig1 == some offset ||
    preconfig2 == some offset

/-- For V2X communication the three sync offset indicators equal the matching
ones of `v2x-CommPreconfigSync`, when configured. -/
@[req "REQ-36331-6.3.8-026" "REQ-36331-6.3.8-027" "REQ-36331-6.3.8-028"]
def v2xSyncOffsetsMatch (configured preconfigured : List (Option Nat)) : Bool :=
  (configured.zip preconfigured).all fun (c, p) => p.isNone || c == p

/-- All values of `syncOffsetIndicator` are the same across the carriers of a
UE with V2X communication on several of them. -/
@[req "REQ-36331-6.3.8-029" "REQ-36331-6.3.8-030"]
def syncOffsetsSameAcrossCarriers (offsets : List Nat) : Bool :=
  offsets.all (some · == offsets.head?)

/-- `mcs-r14` and `mcs-r15` are both configured when the field is present. -/
@[req "REQ-36331-6.3.8-032"]
def bothMcsConfigured (present : Bool) (mcsR14 mcsR15 : Option Nat) : Bool :=
  !present || (mcsR14.isSome && mcsR15.isSome)

/-- The two allowed carrier sets for packet duplication share no carrier. -/
@[req "REQ-36331-6.3.8-034"]
def duplicationSetsDisjoint (set1 set2 : List Nat) : Bool := set1.all fun c => !set2.contains c

theorem duplication_sets_disjoint {a b : List Nat} (h : duplicationSetsDisjoint a b = true)
    (c : Nat) (hc : c ∈ a) : c ∉ b := by
  have := List.all_eq_true.mp h c hc
  simpa using this

end FiveGLean.TS36331.Fields.Network
