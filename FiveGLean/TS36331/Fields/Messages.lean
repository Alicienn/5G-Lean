/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36331.Fields.SystemInfo

/-!
# TS 36.331 clauses 6.2.2 and 6.7.2: frequency bands and further fields of the
broadcast and dedicated messages
-/

namespace FiveGLean.TS36331.Fields.Messages

open FiveGLean.TS36331.Fields
open FiveGLean.TS36331.Fields.SystemInfo

/-! ## Frequency band selection -/

/-- The default rule: the band of `freqBandIndicator` when supported, otherwise
the first supported band of `multiBandInfoList`. -/
@[req "REQ-36331-6.2.2-056" "REQ-36331-6.2.2-057"]
def bandByIndicator (indicator : Nat) (multi : List Nat) (supported : Nat → Bool) : Option Nat :=
  if supported indicator then some indicator else selectBand multi supported

/-- With `freqBandIndicatorPriority` present and supported, the list comes
first and the default rule is ignored; `freqBandIndicator` is used only when no
listed band is supported. -/
@[req "REQ-36331-6.2.2-054" "REQ-36331-6.2.2-055" "REQ-36331-6.2.2-058"]
def bandSib1 (priority : Bool) (indicator : Nat) (multi : List Nat) (supported : Nat → Bool) :
    Option Nat :=
  if priority then
    match selectBand multi supported with
    | some b => some b
    | none => if supported indicator then some indicator else none
  else bandByIndicator indicator multi supported

theorem bandSib1_supported (priority : Bool) (i : Nat) (multi : List Nat) (supported : Nat → Bool)
    (b : Nat) (h : bandSib1 priority i multi supported = some b) : supported b = true := by
  have d : ∀ b, bandByIndicator i multi supported = some b → supported b = true := by
    intro b hb
    unfold bandByIndicator at hb
    split at hb
    · next hi => exact Option.some.inj hb ▸ hi
    · exact (selectBand_supported _ _ _ hb).2
  unfold bandSib1 at h
  split at h
  · split at h
    · next x hx => exact Option.some.inj h ▸ (selectBand_supported _ _ _ hx).2
    · split at h
      · next hi => exact Option.some.inj h ▸ hi
      · cases h
  · exact d b h

/-- The same default rule in `SystemInformationBlockType1-MBMS`. -/
@[req "REQ-36331-6.2.2-069" "REQ-36331-6.2.2-070"]
def bandSib1Mbms (indicator : Nat) (multi : List Nat) (supported : Nat → Bool) : Option Nat :=
  bandByIndicator indicator multi supported

/-- The same default rule in NB-IoT. -/
@[req "REQ-36331-6.7.2-011" "REQ-36331-6.7.2-012"]
def bandSib1Nb (indicator : Nat) (multi : List Nat) (supported : Nat → Bool) : Option Nat :=
  bandByIndicator indicator multi supported

/-! ## Other fields -/

/-- RSRQ measurement as configured by `SystemInformationBlockType1`. -/
@[req "REQ-36331-6.2.2-059" "REQ-36331-6.2.2-060"]
def rsrqMeasurementSib1 (allSymbolsPresent widebandPresent supportsAll supportsWide : Bool) :
    RsrqMeasurement :=
  rsrqMeasurementSib3 allSymbolsPresent widebandPresent supportsAll supportsWide

/-- A BL UE or a UE in coverage enhancement ignores `phich-Config`. -/
@[req "REQ-36331-6.2.2-011"]
def phichConfigUsed {α : Type} (blOrCe : Bool) (field : α) : Option α :=
  if blOrCe then none else some field

/-- `pmch-InfoListExt` counts whether or not `pmch-InfoList` is full. -/
@[req "REQ-36331-6.2.2-014"]
def pmchList {α : Type} (base ext : List α) : List α := carrierList base ext

/-- When SIB1-BR arrives in a reconfiguration without
`systemInformationBlockType2Dedicated`, the UE may assume that its valid
subframes are not MBSFN subframes. -/
@[req "REQ-36331-6.2.2-053"]
def mayAssumeNotMbsfn (sib1BrInReconfiguration sib2Dedicated : Bool) : Bool :=
  sib1BrInReconfiguration && !sib2Dedicated

/-- The reduced downlink and uplink categories form a supported combination. -/
@[req "REQ-36331-6.2.2-072"]
def reducedCategoriesValid (combinations : List (Nat × Nat)) (downlink uplink : Nat) : Bool :=
  combinations.contains (downlink, uplink)

end FiveGLean.TS36331.Fields.Messages
