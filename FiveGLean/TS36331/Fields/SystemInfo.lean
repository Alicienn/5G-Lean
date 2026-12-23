/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36331.Fields.Basic

/-!
# TS 36.331 clause 6.3.1: fields of the system information blocks

How the UE uses, ignores or excludes the fields of the system information
blocks, and the band selection rules they share with the dedicated messages.
-/

namespace FiveGLean.TS36331.Fields.SystemInfo

open FiveGLean.TS36331.Fields

/-! ## SIB2 -/

/-- Whether the UE performs idle and inactive measurements while camping, and
reports their availability when it establishes or resumes a connection. -/
@[req "REQ-36331-6.3.1-002"]
def performsIdleMeasEutra (configured indicated : Bool) : Bool := configured && indicated

@[req "REQ-36331-6.3.1-003"]
def performsIdleMeasNr (configured indicated : Bool) : Bool := configured && indicated

/-- `udt-Restricting`: the UE indicates the restriction of unattended data
traffic to the higher layers, unless it holds a valid access class 11..15. -/
@[req "REQ-36331-6.3.1-004" "REQ-36331-6.3.1-005"]
def indicatesUdtRestriction (restricting : Bool) (validAccessClasses : List Nat) : Bool :=
  restricting && !validAccessClasses.any fun c => 11 ≤ c && c ≤ 15

theorem privileged_class_not_restricted (r : Bool) : indicatesUdtRestriction r [3, 11] = false := by
  simp [indicatesUdtRestriction]

/-! ## SIB3, SIB4 and SIB5 -/

/-- With CRS interference mitigation in a neighbour cell, a supporting BL UE
measures intra-frequency neighbours in the center 6 PRBs. -/
@[req "REQ-36331-6.3.1-006"]
def intraFreqMeasPrbs (blWithSupport enabled : Bool) (otherwise : Nat) : Nat :=
  if blWithSupport && enabled then 6 else otherwise

/-- A redistribution capable UE waits for paging to trigger the inter-frequency
redistribution when `redistrOnPagingOnly` is present. -/
@[req "REQ-36331-6.3.1-007"]
def startsRedistribution (capable pagingOnly pagingReceived : Bool) : Bool :=
  capable && (!pagingOnly || pagingReceived)

theorem redistribution_waits_for_paging : startsRedistribution true true false = false := rfl

/-- How the UE measures RSRQ. -/
structure RsrqMeasurement where
  allSymbols : Bool
  wideband : Bool
  deriving Repr, DecidableEq

/-- `q-QualMinRSRQ-OnAllSymbols` and `q-QualMinWB` apply when present and
supported. -/
@[req "REQ-36331-6.3.1-008" "REQ-36331-6.3.1-009"]
def rsrqMeasurementSib3 (allSymbolsPresent widebandPresent supportsAll supportsWide : Bool) :
    RsrqMeasurement :=
  ⟨allSymbolsPresent && supportsAll, widebandPresent && supportsWide⟩

@[req "REQ-36331-6.3.1-013" "REQ-36331-6.3.1-014"]
def rsrqMeasurementSib5 (allSymbolsPresent widebandPresent supportsAll supportsWide : Bool) :
    RsrqMeasurement :=
  rsrqMeasurementSib3 allSymbolsPresent widebandPresent supportsAll supportsWide

/-- A stored `csg-PhysCellIdRange` is not applied in a cell selection state. -/
@[req "REQ-36331-6.3.1-010"]
def appliedCsgRange {α : Type} (stored : Option α) (inCellSelection : Bool) : Option α :=
  if inCellSelection then none else stored

/-- A carrier list and its extension: the extension entries count whether or
not the list without suffix is full. -/
@[req "REQ-36331-6.3.1-012" "REQ-36331-6.3.1-018" "REQ-36331-6.3.1-019"]
def carrierList {α : Type} (base ext : List α) : List α := base ++ ext

theorem extension_counts_when_base_not_full {α : Type} (base ext : List α) (x : α) (h : x ∈ ext) :
    x ∈ carrierList base ext := by
  simp [carrierList, h]

/-! ## Fields excluded from the estimation of changes (SIB8, SIB16) -/

/-- Fields left out of the estimation of changes. -/
def excludedFromChange : List String := ["longCodeState1XRTT", "systemTimeInfo", "timeInfoUTC"]

/-- Whether a change of the listed fields is a system information change, one
that gives a change notification and a new `systemInfoValueTag`: the excluded
fields do not count. -/
@[req "REQ-36331-6.3.1-022" "REQ-36331-6.3.1-024" "REQ-36331-6.3.1-030"]
def isSystemInformationChange (changed : List String) : Bool :=
  changed.any fun f => !excludedFromChange.contains f

theorem time_updates_are_no_change :
    isSystemInformationChange ["systemTimeInfo", "timeInfoUTC"] = false := by
  decide

/-! ## SIB13, SIB15 and SIB16 -/

/-- `notificationConfig` is ignored with a 6 PRB downlink bandwidth. -/
@[req "REQ-36331-6.3.1-026"]
def notificationConfigUsed {α : Type} (dlBandwidthPrbs : Nat) (field : Option α) : Option α :=
  if dlBandwidthPrbs == 6 then none else field

/-- The MBMS frequencies of interest come from all listed SAIs. -/
@[req "REQ-36331-6.3.1-027" "REQ-36331-6.7.3.1-008"]
def frequenciesOfInterest (sais : List Nat) (frequencyOfSai : Nat → List Nat) : List Nat :=
  sais.flatMap frequencyOfSai

theorem every_listed_sai_counts (sais : List Nat) (f : Nat → List Nat) (s x : Nat)
    (hs : s ∈ sais) (hx : x ∈ f s) : x ∈ frequenciesOfInterest sais f := by
  simp only [frequenciesOfInterest, List.mem_flatMap]
  exact ⟨s, hs, hx⟩

/-- NB-IoT `mbms-SAI-IntraFreq`: the first repeated identity marks itself and all
following ones as offered only by neighbour cells. The first component holds the
identities this cell offers. -/
def splitSais (seen : List Nat) : List Nat → List Nat × List Nat
  | [] => ([], [])
  | s :: rest =>
    if seen.contains s then ([], s :: rest)
    else
      let r := splitSais (s :: seen) rest
      (s :: r.1, r.2)

def nbSaiOffers (listed : List Nat) : List Nat × List Nat := splitSais [] listed

/-- Nothing is dropped from the list. -/
theorem splitSais_append (seen l : List Nat) :
    (splitSais seen l).1 ++ (splitSais seen l).2 = l := by
  induction l generalizing seen with
  | nil => rfl
  | cons s rest ih =>
    by_cases h : s ∈ seen
    · simp [splitSais, h]
    · simp [splitSais, h, ih]

/-- The identities offered by this cell are distinct and none was already
seen. -/
theorem splitSais_offered (seen l : List Nat) :
    (splitSais seen l).1.Nodup ∧ ∀ x ∈ (splitSais seen l).1, x ∉ seen := by
  induction l generalizing seen with
  | nil => simp [splitSais]
  | cons s rest ih =>
    by_cases h : s ∈ seen
    · simp [splitSais, h]
    · obtain ⟨hd, hn⟩ := ih (s :: seen)
      simp only [splitSais, List.contains_eq_mem, h, decide_false, Bool.false_eq_true, ite_false,
        List.nodup_cons, List.mem_cons]
      refine ⟨⟨fun hm => hn s hm List.mem_cons_self, hd⟩, fun x hx => ?_⟩
      rcases hx with rfl | hx
      · exact h
      · exact fun hc => hn x hx (List.mem_cons_of_mem _ hc)

/-- `additionalNonMBSFNSubframes`: that many further non-MBSFN subframes follow
each subframe with PBCH. -/
@[req "REQ-36331-6.2.2-012"]
def additionalNonMbsfn (pbchSubframe additional : Nat) : List Nat :=
  (List.range additional).map (pbchSubframe + 1 + ·)

theorem additionalNonMbsfn_after_pbch (p n s : Nat) (h : s ∈ additionalNonMbsfn p n) :
    p < s ∧ s ≤ p + n := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
  have := List.mem_range.mp hi
  omega

/-- In an NTN cell the indicated time holds at the uplink time synchronization
reference point: the UE adds the propagation delay from that point
(microseconds). -/
@[req "REQ-36331-6.3.1-029"]
def utcAtUe (timeAtReferencePoint propagationDelay : Nat) : Nat :=
  timeAtReferencePoint + propagationDelay

/-! ## Sidelink related blocks (SIB18, SIB19, SIB21) -/

/-- SIB18 and SIB19 each indicate that E-UTRAN supports the sidelink UE
information procedure. -/
@[req "REQ-36331-6.3.1-031" "REQ-36331-6.3.1-032"]
def supportsSidelinkUeInformation (sib18Broadcast sib19Broadcast : Bool) : Bool :=
  sib18Broadcast || sib19Broadcast

/-- The idle mode discovery transmission on another frequency: a pool, or an
indication whether it is allowed and how to get resources. -/
inductive InterFreqDiscTx where
  | pool (id : Nat)
  | allowedByDedicated
  | allowedByCarrierSib
  | notAllowed
  deriving Repr, DecidableEq

/-- How the UE may get discovery transmission resources on the concerned
frequency. -/
inductive DiscAccess where
  /-- Use the broadcast pool while in RRC_IDLE. -/
  | usePool (id : Nat)
  | requestByDedicatedSignalling
  | acquireFromCarrierSib
  deriving Repr, DecidableEq

/-- `discTxResourcesInterFreq`: a pool to use in RRC_IDLE, or whether such
transmission is allowed and how the resources are obtained; `none` is not
allowed. -/
@[req "REQ-36331-6.3.1-034"]
def discTxAccess : InterFreqDiscTx → Option DiscAccess
  | .pool id => some (.usePool id)
  | .allowedByDedicated => some .requestByDedicatedSignalling
  | .allowedByCarrierSib => some .acquireFromCarrierSib
  | .notAllowed => none

/-- Where a relay or remote UE in coverage gets discovery resources. -/
inductive DiscResource where
  | broadcastPool
  | dedicatedRequest
  | none
  deriving Repr, DecidableEq

/-- Within the thresholds: the broadcast PS pool when there is one, a dedicated
request otherwise. -/
@[req "REQ-36331-6.3.1-036"]
def relayDiscoveryResource (withinThresholds poolBroadcast : Bool) : DiscResource :=
  if withinThresholds then
    if poolBroadcast then .broadcastPool else .dedicatedRequest
  else .none

/-- The sidelink prioritisation threshold: the dedicated value overwrites the
SIB21 value, which overwrites the preconfigured one. -/
@[req "REQ-36331-6.3.1-046" "REQ-36331-6.3.8-033"]
def thresSlTxPrioritization (dedicated sib21 preconfigured : Option Nat) : Option Nat :=
  dedicated <|> sib21 <|> preconfigured

theorem sib21_overwrites_preconfiguration (s : Nat) (p : Option Nat) :
    thresSlTxPrioritization none (some s) p = some s := rfl

/-! ## SC-PTM (SIB20) -/

/-- The subframes of an SC-MCCH window: `duration` subframes from the first
one. -/
@[req "REQ-36331-6.3.1-040" "REQ-36331-6.3.1-041"]
def inScMcchWindow (first duration subframe : Nat) : Bool :=
  first ≤ subframe && subframe < first + duration

/-! ## NR neighbour information (SIB24, SIB26a, SIB28) -/

/-- An SSB based cell: its frequency, subcarrier spacing and identity. -/
structure SsbCell where
  frequency : Nat
  spacingKHz : Nat
  id : Nat
  deriving Repr, DecidableEq

/-- Whether the UE may use the timing of `detected` to derive the SSB index of
`target`. -/
@[req "REQ-36331-6.3.1-047"]
def mayUseTimingOf (deriveFromCell : Bool) (detected target : SsbCell) : Bool :=
  detected == target ||
    (deriveFromCell && detected.frequency == target.frequency &&
      detected.spacingKHz == target.spacingKHz)

/-- `highSpeedCarrierNR`: the enhanced high speed measurement requirements
apply to the carrier. -/
@[req "REQ-36331-6.3.1-048"]
def usesHighSpeedRequirements (field : Option Unit) : Bool := field.isSome

/-- The UE selects the first listed band that it supports. -/
@[req "REQ-36331-6.3.1-050" "REQ-36331-6.3.1-051" "REQ-36331-6.3.1-052"]
def selectBand (listed : List Nat) (supported : Nat → Bool) : Option Nat :=
  listed.find? supported

theorem selectBand_supported (listed : List Nat) (supported : Nat → Bool) (b : Nat)
    (h : selectBand listed supported = some b) : b ∈ listed ∧ supported b = true :=
  ⟨List.mem_of_find?_eq_some h, List.find?_some h⟩

/-- `nr-BandList`: the bits without a corresponding band in `bandListENDC` are
zero; the first bit is the leading bit. -/
@[req "REQ-36331-6.3.1-054"]
def nrBandListValid (bits : List Bool) (bands : Nat) : Bool := (bits.drop bands).all (!·)

/-- A SIB28 segment leaves the SIB within the LTE limit of 2216 bits. -/
@[req "REQ-36331-6.3.1-057"]
def sibSegmentFits (sibBits : Nat) : Bool := sibBits ≤ 2216

end FiveGLean.TS36331.Fields.SystemInfo
