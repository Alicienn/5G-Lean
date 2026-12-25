/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38331.SibReception

/-!
# TS 38.331 clauses 5.2.2.4.3 and 5.2.2.4.5: uplink emission and power

What the UE applies from SIB2 and SIB4, stated under the conditions of the
clauses: the UE is camping, a band of the normal uplink has a supported value
and, for SIB4, the inter-frequency carrier is considered.
-/

namespace FiveGLean.TS38331.SibRx

open FiveGLean.Spec
open FiveGLean.TS38331.Si (Mode NsPmax UlPower selectEmission uplinkPower)

/-- One inter-frequency carrier of SIB4, taken into account by a camping UE. -/
def sib4CarrierOn (mode : Mode) (kind : InterFreqUe)
    (redcapAllowed eredcapAllowed xrAllowed : Option Bool) (supported : List Nat)
    (aerialUe downlinkOnly : Bool) (b : BandEmissions) (sul : Option BandEmissions) :
    Option (UlPower × Option UlPower) :=
  if mode.camping then
    sib4Carrier supported aerialUe (entryConsidered kind redcapAllowed eredcapAllowed xrAllowed)
      downlinkOnly b sul
  else none

variable (mode : Mode) (kind : InterFreqUe) (redcap eredcap xr : Option Bool)
  (supported : List Nat) (aerialUe : Bool) (b : BandEmissions) (sul : Option BandEmissions)

/-! ## SIB2 -/

/-- An aerial UE that supports a value of the aerial list applies the first one,
any other UE the first supported value of `nr-NS-PmaxList`. -/
@[req "REQ-38331-5.2.2.4.3-002" "REQ-38331-5.2.2.4.3-003"]
theorem sib2_applies_emission (hm : mode.camping = true) :
    ∃ normal sulPower, sib2Uplink mode supported aerialUe b sul = some (normal, sulPower) ∧
      (aerialUe = true → (selectEmission supported b.aerialList).isSome = true →
        normal.emission = (selectEmission supported b.aerialList).map (·.emission)) ∧
      (aerialUe = false ∨ selectEmission supported b.aerialList = none →
        normal.emission = (selectEmission supported b.list).map (·.emission)) := by
  refine ⟨sib2Normal supported aerialUe b, _, by simp only [sib2Uplink, hm, ite_true]; rfl,
    fun a s => ?_, fun c => ?_⟩
  · simp [sib2Normal, bandEntry, bandList, a, s]
  · rcases c with c | c <;> simp [sib2Normal, bandEntry, bandList, c]

/-- The `additionalPmax` of the selected entry is applied when present, else
`p-Max`. -/
@[req "REQ-38331-5.2.2.4.3-004" "REQ-38331-5.2.2.4.3-005"]
theorem sib2_applies_power (hm : mode.camping = true) (e : NsPmax)
    (he : bandEntry supported aerialUe b = some e) :
    ∃ normal sulPower, sib2Uplink mode supported aerialUe b sul = some (normal, sulPower) ∧
      (∀ p, e.additionalPmax = some p → normal.pMax = some p) ∧
      (e.additionalPmax = none → normal.pMax = b.pMax) := by
  refine ⟨sib2Normal supported aerialUe b, _, by simp only [sib2Uplink, hm, ite_true]; rfl,
    fun p hp => ?_, fun hn => ?_⟩
  · simp [sib2Normal, appliedPmax, he, hp]
  · simp [sib2Normal, appliedPmax, he, hn]

/-- With a selected supplementary uplink band, its own list gives the emission
value and the power, `p-Max` being shared with the normal uplink. -/
@[req "REQ-38331-5.2.2.4.3-006" "REQ-38331-5.2.2.4.3-007" "REQ-38331-5.2.2.4.3-008"
  "REQ-38331-5.2.2.4.3-009"]
theorem sib2_applies_supplementary (hm : mode.camping = true)
    (h : (bandEntry supported aerialUe b).isSome = true) (s : BandEmissions) :
    ∃ normal sulPower,
      sib2Uplink mode supported aerialUe b (some s) = some (normal, some sulPower) ∧
      sulPower.emission = (selectEmission supported s.list).map (·.emission) ∧
      (∀ e p, selectEmission supported s.list = some e → e.additionalPmax = some p →
        sulPower.pMax = some p) ∧
      (∀ e, selectEmission supported s.list = some e → e.additionalPmax = none →
        sulPower.pMax = b.pMax) ∧
      (selectEmission supported s.list = none → sulPower = ⟨none, b.pMax⟩) := by
  refine ⟨sib2Normal supported aerialUe b, sib2Supplementary supported s b.pMax,
    by simp [sib2Uplink, hm, h], rfl, fun e p he hp => ?_, fun e he hn => ?_, fun hn => ?_⟩
  · simp [sib2Supplementary, uplinkPower, he, hp]
  · simp [sib2Supplementary, uplinkPower, he, hn]
  · simp [sib2Supplementary, uplinkPower, hn]

/-! ## SIB4 -/

variable (hm : mode.camping = true)
  (hc : entryConsidered kind redcap eredcap xr = true)
include hm hc

/-- The same choice of emission value for a considered carrier of SIB4 that is
not downlink only. -/
@[req "REQ-38331-5.2.2.4.5-002" "REQ-38331-5.2.2.4.5-003"]
theorem sib4_applies_emission :
    ∃ normal sulPower,
      sib4CarrierOn mode kind redcap eredcap xr supported aerialUe false b sul =
        some (normal, sulPower) ∧
      (aerialUe = true → (selectEmission supported b.aerialList).isSome = true →
        normal.emission = (selectEmission supported b.aerialList).map (·.emission)) ∧
      (aerialUe = false ∨ selectEmission supported b.aerialList = none →
        normal.emission = (selectEmission supported b.list).map (·.emission)) := by
  refine ⟨sib2Normal supported aerialUe b, _,
    by simp only [sib4CarrierOn, sib4Carrier, hm, hc, ite_true, Bool.not_true, Bool.or_self,
      Bool.false_eq_true, ite_false]; rfl,
    fun a s => ?_, fun c => ?_⟩
  · simp [sib2Normal, bandEntry, bandList, a, s]
  · rcases c with c | c <;> simp [sib2Normal, bandEntry, bandList, c]

/-- The `additionalPmax` of the selected entry, else `p-Max`, on SIB4. -/
@[req "REQ-38331-5.2.2.4.5-004" "REQ-38331-5.2.2.4.5-005"]
theorem sib4_applies_power (e : NsPmax) (he : bandEntry supported aerialUe b = some e) :
    ∃ normal sulPower,
      sib4CarrierOn mode kind redcap eredcap xr supported aerialUe false b sul =
        some (normal, sulPower) ∧
      (∀ p, e.additionalPmax = some p → normal.pMax = some p) ∧
      (e.additionalPmax = none → normal.pMax = b.pMax) := by
  refine ⟨sib2Normal supported aerialUe b, _,
    by simp only [sib4CarrierOn, sib4Carrier, hm, hc, ite_true, Bool.not_true, Bool.or_self,
      Bool.false_eq_true, ite_false]; rfl,
    fun p hp => ?_, fun hn => ?_⟩
  · simp [sib2Normal, appliedPmax, he, hp]
  · simp [sib2Normal, appliedPmax, he, hn]

/-- With `frequencyBandListSUL` and a supported value in it, the supplementary
uplink takes its values from that list, else only `p-Max` applies. -/
@[req "REQ-38331-5.2.2.4.5-006" "REQ-38331-5.2.2.4.5-007" "REQ-38331-5.2.2.4.5-008"
  "REQ-38331-5.2.2.4.5-009"]
theorem sib4_applies_supplementary (h : (bandEntry supported aerialUe b).isSome = true) :
    ∃ normal sulPower,
      sib4CarrierOn mode kind redcap eredcap xr supported aerialUe false b sul =
        some (normal, some sulPower) ∧
      (∀ s, sul = some s →
        sulPower.emission = (selectEmission supported s.list).map (·.emission) ∧
        (∀ e p, selectEmission supported s.list = some e → e.additionalPmax = some p →
          sulPower.pMax = some p) ∧
        (∀ e, selectEmission supported s.list = some e → e.additionalPmax = none →
          sulPower.pMax = b.pMax)) ∧
      (sul = none ∨ (∃ s, sul = some s ∧ selectEmission supported s.list = none) →
        sulPower = ⟨none, b.pMax⟩) := by
  refine ⟨sib2Normal supported aerialUe b, sib4Supplementary supported sul b.pMax,
    by simp [sib4CarrierOn, sib4Carrier, hm, hc, h], fun s hs => ?_, fun c => ?_⟩
  · subst hs
    refine ⟨rfl, fun e p he hp => ?_, fun e he hn => ?_⟩
    · simp [sib4Supplementary, uplinkPower, he, hp]
    · simp [sib4Supplementary, uplinkPower, he, hn]
  · rcases c with c | ⟨s, hs, hn⟩
    · simp [sib4Supplementary, c]
    · simp [sib4Supplementary, uplinkPower, hs, hn]

/-- Without a supported value in either list, only `p-Max` applies. -/
@[req "REQ-38331-5.2.2.4.5-010"]
theorem sib4_applies_pmax_only (h : bandEntry supported aerialUe b = none) :
    sib4CarrierOn mode kind redcap eredcap xr supported aerialUe false b sul =
      some (⟨none, b.pMax⟩, none) := by
  simp [sib4CarrierOn, sib4Carrier, hm, hc, h, sib2Normal, appliedPmax]

end FiveGLean.TS38331.SibRx
