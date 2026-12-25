/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38331.Sib1Use

/-!
# TS 38.331 clause 5.2.2.4.2: each step under the conditions of the clause

`Sib1Use.lean` models the procedure. The statements here say what `useSib1`
does under the conditions that govern each step: whether the UE is camping,
whether the cell can be used and whether it is barred for the role of the UE.
`useSib1 ... = .used acts` with a camping mode means that no earlier step of the
clause barred the cell.
-/

namespace FiveGLean.TS38331.Sib1Use

open FiveGLean.Spec
open FiveGLean.TS38331.Si (Mode selectEmission uplinkPower)

variable (mode : Mode) (u : Ue) (s : Sib1) (i : Inactive) (needed neededPos : List Needed)

/-! ## RRC_CONNECTED while T311 is not running -/

/-- The common configuration is applied, stored required SIBs and posSIBs are
used and the others are acquired. -/
@[req "REQ-38331-5.2.2.4.2-029" "REQ-38331-5.2.2.4.2-030" "REQ-38331-5.2.2.4.2-031"]
theorem connected_gets_required (hm : mode.camping = false) :
    ∃ acts, useSib1 mode u s i needed neededPos = .used acts ∧
      .applyServingCellConfigCommon ∈ acts ∧
      (∀ n ∈ needed, (n.stored = true → .useStored n.sib false ∈ acts) ∧
        (n.stored = false → .acquireRequiredSib n.sib false ∈ acts)) ∧
      ∀ n ∈ neededPos, (n.stored = true → .useStored n.sib true ∈ acts) ∧
        (n.stored = false → .acquireRequiredSib n.sib true ∈ acts) := by
  refine ⟨connected s needed neededPos, by simp [useSib1, hm], by simp [connected], ?_, ?_⟩
  · intro n hn
    refine ⟨fun h => ?_, fun h => ?_⟩ <;>
    · simp only [connected, List.mem_append]
      exact Or.inl (Or.inr (List.mem_map.mpr ⟨n, hn, by simp [h]⟩))
  · intro n hn
    refine ⟨fun h => ?_, fun h => ?_⟩ <;>
    · simp only [connected, List.mem_append]
      exact Or.inr (List.mem_map.mpr ⟨n, hn, by simp [h]⟩)

/-! ## Camping: the cell is barred -/

/-- A cell the UE cannot use is barred, and reselection is as if
`intraFreqReselection` were `notAllowed`. -/
@[req "REQ-38331-5.2.2.4.2-087" "REQ-38331-5.2.2.4.2-088"]
theorem unsupported_cell_barred (hm : mode.camping = true) (h : supportsCell u s = false) :
    useSib1 mode u s i needed neededPos = .barred .asNotAllowed := by
  simp [useSib1, hm, camping, h]

@[req "REQ-38331-5.2.2.4.2-036" "REQ-38331-5.2.2.4.2-037"]
theorem no_tracking_area_barred (hm : mode.camping = true) (hs : supportsCell u s = true)
    (h : noneFor u s.trackingAreaFor = true) :
    useSib1 mode u s i needed neededPos = .barred .asBroadcast := by
  simp [useSib1, hm, camping, hs, roleBarred, h]

@[req "REQ-38331-5.2.2.4.2-038" "REQ-38331-5.2.2.4.2-039"]
theorem no_iab_support_barred (hm : mode.camping = true) (hs : supportsCell u s = true)
    (hi : u.iabMt = true) (hn : u.mobileIab = false)
    (h : noneFor u s.iabSupportFor = true) :
    useSib1 mode u s i needed neededPos = .barred .asBroadcast := by
  simp [useSib1, hm, camping, hs, roleBarred, hi, hn, h]

@[req "REQ-38331-5.2.2.4.2-040" "REQ-38331-5.2.2.4.2-041"]
theorem no_ncr_support_barred (hm : mode.camping = true) (hs : supportsCell u s = true)
    (hn : u.ncrMt = true) (h : s.ncrSupport = false) :
    useSib1 mode u s i needed neededPos = .barred .asBroadcast := by
  simp [useSib1, hm, camping, hs, roleBarred, hn, h]

@[req "REQ-38331-5.2.2.4.2-042" "REQ-38331-5.2.2.4.2-043"]
theorem no_mobile_iab_support_barred (hm : mode.camping = true)
    (hs : supportsCell u s = true) (hi : u.mobileIab = true)
    (h : noneFor u s.mobileIabSupportFor = true) :
    useSib1 mode u s i needed neededPos = .barred .asBroadcast := by
  simp [useSib1, hm, camping, hs, roleBarred, hi, h]

/-- An aerial UE bars a cell that lists aerial bands none of which it can
select, with reselection as if `intraFreqReselection` were `notAllowed`. -/
@[req "REQ-38331-5.2.2.4.2-052" "REQ-38331-5.2.2.4.2-053"]
theorem no_usable_aerial_band_barred (hm : mode.camping = true)
    (hs : supportsCell u s = true) (hr : roleBarred u s = false) (ha : u.aerial = true)
    (h1 : aerialOwnList u s = none) (h2 : aerialTerrestrialList u s = none)
    (h3 : s.aerialBands ≠ []) :
    useSib1 mode u s i needed neededPos = .barred .asNotAllowed := by
  simp [useSib1, hm, camping, hs, hr, selectBand, ha, h1, h2, h3]

/-! ## Camping: the UE goes on with the cell -/

/-- A camping UE that goes on with the cell performs `campingActions` on the
selected band. -/
theorem camped_actions (acts : List Act) (hm : mode.camping = true)
    (h : useSib1 mode u s i needed neededPos = .used acts) :
    ∃ band, selectBand u s = .ok band ∧ supportsCell u s = true ∧
      acts = campingActions mode u s i band needed neededPos := by
  unfold useSib1 camping at h
  simp only [hm, ↓reduceIte] at h
  split at h
  · rename_i hs
    split at h
    · simp at h
    · split at h
      · simp at h
      · rename_i band hb
        exact ⟨band, hb, hs, (Outcome.used.inj h).symm⟩
  · simp at h

variable (acts : List Act) (hm : mode.camping = true)
  (h : useSib1 mode u s i needed neededPos = .used acts)
include hm h

/-- The identities, and the posSIB mapping when included, are forwarded. -/
@[req "REQ-38331-5.2.2.4.2-055" "REQ-38331-5.2.2.4.2-056" "REQ-38331-5.2.2.4.2-057"
  "REQ-38331-5.2.2.4.2-058"]
theorem camped_forwards_cell :
    .forwardCellIdentity s.cellIdentity ∈ acts ∧
      .forwardTrackingAreaCode s.trackingAreaCode ∈ acts ∧
      (∀ l, s.trackingAreaList = some l → .forwardTrackingAreaList l ∈ acts) ∧
      (s.posSibMapping = true → .forwardPosSibMapping ∈ acts) := by
  obtain ⟨band, _, _, rfl⟩ := camped_actions mode u s i needed neededPos acts hm h
  refine ⟨by simp [campingActions, forwardedCamping],
    by simp [campingActions, forwardedCamping],
    fun l hl => by simp [campingActions, forwardedCamping, hl],
    fun hp => by simp [campingActions, forwardedCamping, hp]⟩

/-- The network identity is forwarded; an inactive UE whose forwarded
information triggers no message updates its notification area or resumes for
multicast. -/
@[req "REQ-38331-5.2.2.4.2-059" "REQ-38331-5.2.2.4.2-060" "REQ-38331-5.2.2.4.2-061"]
theorem camped_identity_and_inactive :
    .forwardIdentity s.identity ∈ acts ∧
      (mode = .inactive → i.triggersUpperLayers = false →
        i.inNotificationArea = false → .rnaUpdate ∈ acts) ∧
      (mode = .inactive → i.triggersUpperLayers = false → i.multicast = true →
        i.sib24Missing = true ∨ i.ptmMissing = true → .resumeForMulticast ∈ acts) := by
  obtain ⟨band, _, _, rfl⟩ := camped_actions mode u s i needed neededPos acts hm h
  refine ⟨by simp [campingActions, identityAndInactive], fun a b c => ?_,
    fun a b c d => ?_⟩
  · simp [campingActions, identityAndInactive, a, b, c]
  · rcases d with d | d <;> simp [campingActions, identityAndInactive, a, b, c, d]

/-- The service indications of SIB1 reach the upper layers. -/
@[req "REQ-38331-5.2.2.4.2-062" "REQ-38331-5.2.2.4.2-063" "REQ-38331-5.2.2.4.2-064"
  "REQ-38331-5.2.2.4.2-065"]
theorem camped_forwards_indications :
    (s.emergencySupport = true → .forwardEmergencySupport ∈ acts) ∧
      (s.eCallSupport = true → .forwardECallSupport ∈ acts) ∧
      (∀ c, s.uacSelection = some c → c ≤ 2 → .forwardAccessSelection c ∈ acts) ∧
      (u.snpnMode = true → ∀ a ∈ s.snpnAccess, .forwardSnpnAccess a.1 a.2 ∈ acts) := by
  obtain ⟨band, _, _, rfl⟩ := camped_actions mode u s i needed neededPos acts hm h
  refine ⟨fun a => by simp [campingActions, serviceIndications, a],
    fun a => by simp [campingActions, serviceIndications, a],
    fun c a b => by simp [campingActions, serviceIndications, a, Option.filter, b],
    fun a x hx => ?_⟩
  have : .forwardSnpnAccess x.1 x.2 ∈ serviceIndications u s := by
    simp only [serviceIndications, a, ite_true, List.mem_append]
    exact Or.inr (List.mem_map.mpr ⟨x, hx, rfl⟩)
  simp [campingActions, this]

@[req "REQ-38331-5.2.2.4.2-066" "REQ-38331-5.2.2.4.2-067"]
theorem camped_applies_common_configuration :
    .applyServingCellConfigCommon ∈ acts ∧ .applyPcchConfig ∈ acts := by
  obtain ⟨band, _, _, rfl⟩ := camped_actions mode u s i needed neededPos acts hm h
  simp [campingActions, commonConfiguration]

/-- A required SIB is taken from store when a valid version is stored, else
its SI message is acquired or requested. -/
@[req "REQ-38331-5.2.2.4.2-068" "REQ-38331-5.2.2.4.2-069" "REQ-38331-5.2.2.4.2-070"]
theorem camped_gets_required_sib (n : Needed) (hn : n ∈ needed) :
    (n.stored = true → .useStored n.sib false ∈ acts) ∧
      (n.stored = false → n.broadcasting = true → .acquireSiMessage n.sib false ∈ acts) ∧
      (n.stored = false → n.broadcasting = false → .requestSi n.sib ∈ acts) := by
  obtain ⟨band, _, _, rfl⟩ := camped_actions mode u s i needed neededPos acts hm h
  have m : requiredSib n ∈ campingActions mode u s i band needed neededPos := by
    have : requiredSib n ∈ needed.map requiredSib := List.mem_map_of_mem hn
    simp [campingActions, this]
  refine ⟨fun a => ?_, fun a b => ?_, fun a b => ?_⟩
  · simpa [requiredSib, a] using m
  · simpa [requiredSib, a, b] using m
  · simpa [requiredSib, a, b] using m

/-- The same for a required posSIB, with its own request procedure. -/
@[req "REQ-38331-5.2.2.4.2-071" "REQ-38331-5.2.2.4.2-072" "REQ-38331-5.2.2.4.2-073"]
theorem camped_gets_required_pos_sib (n : Needed) (hn : n ∈ neededPos) :
    (n.stored = true → .useStored n.sib true ∈ acts) ∧
      (n.stored = false → n.broadcasting = true → .acquireSiMessage n.sib true ∈ acts) ∧
      (n.stored = false → n.broadcasting = false → .requestPosSi n.sib ∈ acts) := by
  obtain ⟨band, _, _, rfl⟩ := camped_actions mode u s i needed neededPos acts hm h
  have m : requiredPosSib n ∈ campingActions mode u s i band needed neededPos := by
    have : requiredPosSib n ∈ neededPos.map requiredPosSib := List.mem_map_of_mem hn
    simp [campingActions, this]
  refine ⟨fun a => ?_, fun a b => ?_, fun a b => ?_⟩
  · simpa [requiredPosSib, a] using m
  · simpa [requiredPosSib, a, b] using m
  · simpa [requiredPosSib, a, b] using m

/-! ### Channel bandwidths -/

omit hm h in
/-- Only `applyBandwidths` and the supplementary uplink apply a bandwidth. -/
theorem bandwidth_in_camping_actions (band : Option Band) (ul sul : Bool) (w : Nat)
    (h : .applyBandwidth ul sul w ∈ campingActions mode u s i band needed neededPos) :
    .applyBandwidth ul sul w ∈ applyBandwidths u s ∨
      .applyBandwidth ul sul w ∈ sulActions u s := by
  have hsib : .applyBandwidth ul sul w ∉ needed.map requiredSib := by
    intro c
    obtain ⟨n, _, hn⟩ := List.mem_map.mp c
    unfold requiredSib at hn
    split at hn
    · cases hn
    · split at hn <;> cases hn
  have hpos : .applyBandwidth ul sul w ∉ neededPos.map requiredPosSib := by
    intro c
    obtain ⟨n, _, hn⟩ := List.mem_map.mp c
    unfold requiredPosSib at hn
    split at hn
    · cases hn
    · split at hn <;> cases hn
  have hia : .applyBandwidth ul sul w ∉ identityAndInactive mode s i := by
    unfold identityAndInactive
    split
    · cases i.inNotificationArea <;>
        cases i.multicast && (i.sib24Missing || i.ptmMissing) <;> simp
    · simp
  have hfw : .applyBandwidth ul sul w ∉ forwardedCamping s := by
    unfold forwardedCamping
    cases s.trackingAreaList <;> cases s.posSibMapping <;> simp
  have hsv : .applyBandwidth ul sul w ∉ serviceIndications u s := by
    unfold serviceIndications
    cases s.emergencySupport <;> cases s.eCallSupport <;> cases u.snpnMode <;>
      cases s.uacSelection.filter (· ≤ 2) <;> simp
  simp only [campingActions, List.mem_append] at h
  rcases h with (((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h)
  · exact Or.inl h
  · cases band <;> simp at h
  · exact absurd h hfw
  · exact absurd h hia
  · exact absurd h hsv
  · simp [commonConfiguration] at h
  · exact absurd h hsib
  · exact absurd h hpos
  · cases band <;> simp at h
  · exact Or.inr h

/-- A supported uplink bandwidth inside the carrier and covering the initial
bandwidth part is applied. -/
@[req "REQ-38331-5.2.2.4.2-044" "REQ-38331-5.2.2.4.2-045" "REQ-38331-5.2.2.4.2-046"]
theorem camped_applies_uplink_bandwidth :
    (∃ w, .applyBandwidth true false w ∈ acts) ∧
      ∀ w, .applyBandwidth true false w ∈ acts →
        w ∈ u.ulBandwidths ∧ w ≤ s.ul.carrier ∧ s.ul.bwp ≤ w := by
  obtain ⟨band, _, hs, rfl⟩ := camped_actions mode u s i needed neededPos acts hm h
  refine ⟨?_, fun w hw => ?_⟩
  · have : (usableBandwidth u.ulBandwidths s.ul).isSome = true := by
      simp only [supportsCell, Bool.and_eq_true] at hs
      exact hs.1.1.1.2
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp this
    exact ⟨w, by simp [campingActions, applyBandwidths, hw]⟩
  · rcases bandwidth_in_camping_actions mode u s i needed neededPos _ _ _ _ hw with c | c
    · simp [applyBandwidths] at c
      exact chosen_bandwidth_fits _ _ _ c
    · unfold sulActions at c
      split at c
      · simp at c
      · split at c <;> simp at c

/-- The same on the downlink. -/
@[req "REQ-38331-5.2.2.4.2-047" "REQ-38331-5.2.2.4.2-048" "REQ-38331-5.2.2.4.2-049"]
theorem camped_applies_downlink_bandwidth :
    (∃ w, .applyBandwidth false false w ∈ acts) ∧
      ∀ w, .applyBandwidth false false w ∈ acts →
        w ∈ u.dlBandwidths ∧ w ≤ s.dl.carrier ∧ s.dl.bwp ≤ w := by
  obtain ⟨band, _, hs, rfl⟩ := camped_actions mode u s i needed neededPos acts hm h
  refine ⟨?_, fun w hw => ?_⟩
  · have : (usableBandwidth u.dlBandwidths s.dl).isSome = true := by
      simp only [supportsCell, Bool.and_eq_true] at hs
      exact hs.1.1.2
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp this
    exact ⟨w, by simp [campingActions, applyBandwidths, hw]⟩
  · rcases bandwidth_in_camping_actions mode u s i needed neededPos _ _ _ _ hw with c | c
    · simp [applyBandwidths] at c
      exact chosen_bandwidth_fits _ _ _ c
    · unfold sulActions at c
      split at c
      · simp at c
      · split at c <;> simp at c

/-! ### Frequency band -/

/-- The first aerial band with its own emission list is selected. -/
@[req "REQ-38331-5.2.2.4.2-050"]
theorem camped_selects_aerial_own_list (ha : u.aerial = true) (b : Band)
    (hb : aerialOwnList u s = some b) : .selectBand false b.band ∈ acts := by
  obtain ⟨band, hsel, _, rfl⟩ := camped_actions mode u s i needed neededPos acts hm h
  have : band = some b := by
    simp [selectBand, ha, hb] at hsel
    exact hsel.symm
  simp [campingActions, this]

/-- Failing that, the first aerial band with a supported value in
`nr-NS-PmaxList`. -/
@[req "REQ-38331-5.2.2.4.2-051"]
theorem camped_selects_aerial_terrestrial_list (ha : u.aerial = true) (b : Band)
    (hn : aerialOwnList u s = none) (hb : aerialTerrestrialList u s = some b) :
    .selectBand false b.band ∈ acts := by
  obtain ⟨band, hsel, _, rfl⟩ := camped_actions mode u s i needed neededPos acts hm h
  have : band = some b := by
    simp [selectBand, ha, hn, hb] at hsel
    exact hsel.symm
  simp [campingActions, this]

/-- In every other case the band comes from `frequencyBandList`. -/
@[req "REQ-38331-5.2.2.4.2-054"]
theorem camped_selects_terrestrial_band
    (hc : u.aerial = false ∨
      (aerialOwnList u s = none ∧ aerialTerrestrialList u s = none ∧ s.aerialBands = []))
    (b : Band) (hb : terrestrialBand u s = some b) : .selectBand false b.band ∈ acts := by
  obtain ⟨band, hsel, _, rfl⟩ := camped_actions mode u s i needed neededPos acts hm h
  have : band = some b := by
    rcases hc with ha | ⟨h1, h2, h3⟩
    · simp [selectBand, ha, hb] at hsel
      exact hsel.symm
    · cases ha : u.aerial <;> simp [selectBand, ha, h1, h2, h3, hb] at hsel <;>
        exact hsel.symm
  simp [campingActions, this]

/-! ### Emission and power -/

omit mode i needed neededPos acts hm h in
/-- The emission list of a band. -/
def emissionsOn (bands : List Band) (band : Nat) : List Si.NsPmax :=
  ((bands.find? (·.band == band)).bind (·.emissions)).getD []

/-- On the selected band the first supported value of the aerial list is applied
by an aerial UE that has one, else the first one of `nr-NS-PmaxList`. -/
@[req "REQ-38331-5.2.2.4.2-074" "REQ-38331-5.2.2.4.2-075"]
theorem camped_uplink_emission (b : Band) (hb : selectBand u s = .ok (some b)) :
    (u.aerial = true →
      (selectEmission (u.emissions b.band) (emissionsOn s.aerialBands b.band)).isSome = true →
      .applyUplinkPower false (uplinkPower (u.emissions b.band)
        (emissionsOn s.aerialBands b.band) s.pMax) ∈ acts) ∧
    (u.aerial = false ∨
      selectEmission (u.emissions b.band) (emissionsOn s.aerialBands b.band) = none →
      .applyUplinkPower false (uplinkPower (u.emissions b.band)
        (emissionsOn s.bands b.band) s.pMax) ∈ acts) := by
  obtain ⟨band, hsel, _, rfl⟩ := camped_actions mode u s i needed neededPos acts hm h
  have hband : band = some b := Except.ok.inj (hsel.symm.trans hb)
  have m : .applyUplinkPower false (uplinkEmission u s b.band) ∈
      campingActions mode u s i band needed neededPos := by
    simp [campingActions, hband]
  refine ⟨fun a c => ?_, fun c => ?_⟩
  · have e : uplinkEmission u s b.band = uplinkPower (u.emissions b.band)
        (emissionsOn s.aerialBands b.band) s.pMax := by
      unfold emissionsOn at c ⊢
      simp only [uplinkEmission]
      simp [a, c]
    rwa [e] at m
  · have e : uplinkEmission u s b.band = uplinkPower (u.emissions b.band)
        (emissionsOn s.bands b.band) s.pMax := by
      unfold emissionsOn at c ⊢
      simp only [uplinkEmission]
      rcases c with c | c <;> simp [c]
    rwa [e] at m

/-- The `additionalPmax` of the selected entry limits the power when present,
else `p-Max` of `uplinkConfigCommon`. -/
@[req "REQ-38331-5.2.2.4.2-076" "REQ-38331-5.2.2.4.2-077"]
theorem camped_uplink_power (b : Band) (hb : selectBand u s = .ok (some b)) :
    ∃ (list : List Si.NsPmax) (power : Si.UlPower),
      (list = emissionsOn s.aerialBands b.band ∨ list = emissionsOn s.bands b.band) ∧
      .applyUplinkPower false power ∈ acts ∧
      (∀ e p, selectEmission (u.emissions b.band) list = some e →
        e.additionalPmax = some p → power.pMax = some p) ∧
      ((selectEmission (u.emissions b.band) list).bind (·.additionalPmax) = none →
        power.pMax = s.pMax) := by
  have em := camped_uplink_emission mode u s i needed neededPos acts hm h b hb
  have key : ∀ list, (∀ e p, selectEmission (u.emissions b.band) list = some e →
        e.additionalPmax = some p →
        (uplinkPower (u.emissions b.band) list s.pMax).pMax = some p) ∧
      ((selectEmission (u.emissions b.band) list).bind (·.additionalPmax) = none →
        (uplinkPower (u.emissions b.band) list s.pMax).pMax = s.pMax) := by
    intro list
    refine ⟨fun e p he hp => by simp [uplinkPower, he, hp], fun hn => ?_⟩
    simp [uplinkPower, hn]
  by_cases c : u.aerial = true ∧
      (selectEmission (u.emissions b.band) (emissionsOn s.aerialBands b.band)).isSome = true
  · exact ⟨_, _, Or.inl rfl, em.1 c.1 c.2, key _⟩
  · refine ⟨_, _, Or.inr rfl, em.2 ?_, key _⟩
    cases ha : u.aerial
    · exact Or.inl rfl
    · right
      cases hs : selectEmission (u.emissions b.band) (emissionsOn s.aerialBands b.band)
      · rfl
      · exact absurd ⟨ha, by simp [hs]⟩ c

/-! ### Supplementary uplink -/

/-- The supplementary uplink is configured on the first band the UE can select,
with a bandwidth applied. -/
@[req "REQ-38331-5.2.2.4.2-079" "REQ-38331-5.2.2.4.2-080" "REQ-38331-5.2.2.4.2-081"]
theorem camped_configures_sul (sul : Sul) (hs : s.sul = some sul) (b : Band)
    (hb : sulBand u s sul = some b) (width : Nat)
    (hw : usableBandwidth u.sulBandwidths sul.uplink = some width) :
    .considerSulConfigured ∈ acts ∧ .selectBand true b.band ∈ acts ∧
      .applyBandwidth true true width ∈ acts := by
  obtain ⟨band, _, _, rfl⟩ := camped_actions mode u s i needed neededPos acts hm h
  simp [campingActions, sulActions, hs, hb, hw]

/-- A bandwidth applied on the supplementary uplink is one the UE supports,
inside its carrier and covering its initial bandwidth part. -/
@[req "REQ-38331-5.2.2.4.2-078" "REQ-38331-5.2.2.4.2-082" "REQ-38331-5.2.2.4.2-083"]
theorem camped_sul_bandwidth_fits (width : Nat)
    (hw : .applyBandwidth true true width ∈ acts) :
    ∃ sul, s.sul = some sul ∧ width ∈ u.sulBandwidths ∧ width ≤ sul.uplink.carrier ∧
      sul.uplink.bwp ≤ width := by
  obtain ⟨band, _, _, rfl⟩ := camped_actions mode u s i needed neededPos acts hm h
  rcases bandwidth_in_camping_actions mode u s i needed neededPos _ _ _ _ hw with c | c
  · simp [applyBandwidths] at c
  · unfold sulActions at c
    split at c
    · simp at c
    · rename_i sul hs
      split at c
      · rename_i b w hb hu
        simp only [List.mem_cons, reduceCtorEq, Act.applyBandwidth.injEq, true_and,
          List.not_mem_nil, or_false, false_or] at c
        subst c
        exact ⟨sul, hs, chosen_bandwidth_fits _ _ _ hu⟩
      · simp at c

/-- Emission and power on the supplementary uplink come from its own list, the
`additionalPmax` of the selected entry replacing its `p-Max`. -/
@[req "REQ-38331-5.2.2.4.2-084" "REQ-38331-5.2.2.4.2-085" "REQ-38331-5.2.2.4.2-086"]
theorem camped_sul_power (sul : Sul) (hs : s.sul = some sul) (b : Band)
    (hb : sulBand u s sul = some b) (width : Nat)
    (hw : usableBandwidth u.sulBandwidths sul.uplink = some width) :
    .applyUplinkPower true (uplinkPower (u.emissions b.band) (b.emissions.getD []) sul.pMax)
      ∈ acts := by
  obtain ⟨band, _, _, rfl⟩ := camped_actions mode u s i needed neededPos acts hm h
  have := sul_power u s sul b width hs hb hw
  simp [campingActions, this]

end FiveGLean.TS38331.Sib1Use
