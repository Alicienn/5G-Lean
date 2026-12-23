/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38321.RestCommon

/-!
# TS 38.321 clause 5.27: small data transmission (SDT)

In plain words: a UE in RRC_INACTIVE can send a small amount of data without going back to
RRC_CONNECTED. Mobile-originated SDT (MO-SDT) is allowed when the pending data is small enough
and the signal is good enough; mobile-terminated SDT (MT-SDT) answers a paging. The data can go
in a configured grant of Type 1 (CG-SDT) when the timing advance is still valid, a good SSB is
configured for it and the next grant occasion is near enough, or through Random Access (RA-SDT,
2-step or 4-step). This module computes the two variables of the clause
(`MAX_DURATION_TO_NEXT_CG_OCCASION`, `RSRP_THRESHOLD`), the initiation decision, the beam failure
recovery rule during RA-SDT and the validity of the timing advance for CG-SDT.

Main theorems: `sdtDecide_mo_volume` (MO-SDT never proceeds above the data volume threshold),
`sdtDecide_rsrp` (nor below the RSRP threshold), `sdtDecide_cg_sound`, `sdtMaxDurationMo_le`
(the shortest configured value is chosen), `cgSdtTaValid_iff`.
-/

namespace FiveGLean.TS38321

open FiveGLean.Core FiveGLean.Spec

inductive SdtKind where
  | mo
  | mt
  deriving Repr, DecidableEq

inductive SdtCarrier where
  | nul
  | sul
  deriving Repr, DecidableEq

/-- A logical channel with data for transmission among the RBs configured for SDT. -/
structure SdtLc where
  /-- `cg-SDT-MaxDurationToNextCG-Occasion` of the logical channel, if configured (ms). -/
  maxDurationToNextCg : Option Nat := none
  /-- `configuredGrantType1Allowed` of the logical channel, if configured for CG-SDT. -/
  cgType1Allowed : Option Bool := none
  deriving Repr, DecidableEq

structure SdtConfig where
  /-- `sdt-DataVolumeThreshold` (bytes). -/
  dataVolumeThreshold : Nat := 0
  /-- `sdt-RSRP-Threshold`. -/
  sdtRsrpThreshold : Option Int := none
  /-- `mt-SDT-RSRP-Threshold`. -/
  mtSdtRsrpThreshold : Option Int := none
  /-- `cg-MT-SDT-MaxDurationToNextCG-Occasion` (ms). -/
  cgMtSdtMaxDuration : Option Nat := none
  /-- The Serving Cell is configured with supplementary uplink. -/
  hasSul : Bool := false
  /-- `rsrp-ThresholdSSB-SUL`. -/
  rsrpThresholdSsbSul : Int := 0
  deriving Repr

/-- The shortest `cg-SDT-MaxDurationToNextCG-Occasion` among the logical channels configured with
it and having data for transmission (`MAX_DURATION_TO_NEXT_CG_OCCASION` for MO-SDT). -/
@[req "REQ-38321-5.27.1-003"]
def sdtMaxDurationMo (lcs : List SdtLc) : Option Nat :=
  (lcs.filterMap (·.maxDurationToNextCg)).min?

/-- `MAX_DURATION_TO_NEXT_CG_OCCASION` for an SDT procedure. -/
@[req "REQ-38321-5.27.1-005"]
def sdtMaxDuration (cfg : SdtConfig) (k : SdtKind) (lcs : List SdtLc) : Option Nat :=
  match k with
  | .mo => sdtMaxDurationMo lcs
  | .mt => cfg.cgMtSdtMaxDuration

/-- `RSRP_THRESHOLD`: `sdt-RSRP-Threshold` for MO-SDT; for MT-SDT `mt-SDT-RSRP-Threshold` if
configured, otherwise `sdt-RSRP-Threshold` if configured. Unset (`none`) otherwise; the variable
is assumed unset at the start of each initiation (AMB-9904). -/
@[req "REQ-38321-5.27.1-004" "REQ-38321-5.27.1-006" "REQ-38321-5.27.1-007"]
def sdtRsrpThreshold (cfg : SdtConfig) (k : SdtKind) : Option Int :=
  match k with
  | .mo => cfg.sdtRsrpThreshold
  | .mt => match cfg.mtSdtRsrpThreshold with
    | some t => some t
    | none => cfg.sdtRsrpThreshold

/-- Facts at the initiation of an SDT procedure. -/
structure SdtFacts where
  kind : SdtKind
  /-- Logical channels with data available for transmission. -/
  lcs : List SdtLc := []
  /-- Data volume of the pending UL data across all RBs configured for SDT (suspended RBs
  included; the CCCH message is not counted). -/
  dataVolume : Nat := 0
  /-- RSRP of the downlink pathloss reference. -/
  rsrp : Int := 0
  /-- CG-SDT is configured on the NUL / SUL carrier. -/
  cgOnNul : Bool := false
  cgOnSul : Bool := false
  /-- The TA for CG-SDT is valid (clause 5.27.2) in the first available CG occasion. -/
  taValid : Bool := false
  /-- At least one SSB configured for CG-SDT with SS-RSRP above `cg-SDT-RSRP-ThresholdSSB` is
  available. -/
  ssbAvailable : Bool := false
  /-- Time gap (ms) between the initiation and the first available CG occasion for the initial
  CG-SDT transmission with CCCH message. -/
  gapToCgOccasion : Nat := 0
  /-- A set of Random Access resources for RA-SDT is configured and can be selected (clause
  5.1.1b) on the selected UL carrier on the initial UL BWP. -/
  raSdtSelectable : Bool := false
  /-- `cg-SDT-TimeAlignmentTimer` is running. -/
  cgSdtTatRunning : Bool := false
  deriving Repr

inductive SdtResult where
  /-- Conditions fulfilled; perform the CG-SDT procedure on the selected UL carrier
  (clause 5.8.2). -/
  | cgSdt (carrier : SdtCarrier)
  /-- Conditions fulfilled; Random Access is used (RA-SDT, or MT-SDT without CG-SDT). When
  `cg-SDT-TimeAlignmentTimer` is running it is considered expired (clause 5.2 actions). -/
  | randomAccess (expireCgTat : Bool)
  /-- Indicate to upper layers that the conditions for initiating the SDT procedure are not
  fulfilled. -/
  | notFulfilled
  deriving Repr, DecidableEq

/-- First two conditions of the initiation: MO-SDT with a data volume not above
`sdt-DataVolumeThreshold` or MT-SDT; and the RSRP of the downlink pathloss reference higher than
`RSRP_THRESHOLD` or `RSRP_THRESHOLD` not set. -/
def sdtEligible (cfg : SdtConfig) (f : SdtFacts) : Bool :=
  (f.kind == .mt || decide (f.dataVolume ≤ cfg.dataVolumeThreshold)) &&
  (match sdtRsrpThreshold cfg f.kind with | some t => decide (t < f.rsrp) | none => true)

/-- The selected UL carrier: SUL when the cell has supplementary uplink and the RSRP is less than
`rsrp-ThresholdSSB-SUL`, NUL otherwise. -/
def sdtCarrier (cfg : SdtConfig) (f : SdtFacts) : SdtCarrier :=
  if cfg.hasSul && decide (f.rsrp < cfg.rsrpThresholdSsbSul) then .sul else .nul

/-- The conditions for CG-SDT on the selected carrier: CG-SDT configured on it, TA valid, for
MO-SDT every RB with data allows configured grant Type 1 (when configured), a good SSB is
available and the next CG occasion is closer than `MAX_DURATION_TO_NEXT_CG_OCCASION` (or it is
not set). -/
def sdtCgOk (cfg : SdtConfig) (f : SdtFacts) : Bool :=
  (match sdtCarrier cfg f with | .nul => f.cgOnNul | .sul => f.cgOnSul) &&
  f.taValid &&
  (f.kind == .mt || f.lcs.all fun l => l.cgType1Allowed != some false) &&
  f.ssbAvailable &&
  (match sdtMaxDuration cfg f.kind f.lcs with | some m => decide (f.gapToCgOccasion < m) | none => true)

/-- The decision of clause 5.27.1 when initiated by the upper layers. -/
def sdtDecide (cfg : SdtConfig) (f : SdtFacts) : SdtResult :=
  if sdtEligible cfg f then
    if sdtCgOk cfg f then .cgSdt (sdtCarrier cfg f)
    else if f.raSdtSelectable || f.kind == .mt then .randomAccess f.cgSdtTatRunning
    else .notFulfilled
  else .notFulfilled

/-- MO-SDT is never started above `sdt-DataVolumeThreshold`. -/
theorem sdtDecide_mo_volume (cfg : SdtConfig) (f : SdtFacts) (hk : f.kind = .mo)
    (hv : cfg.dataVolumeThreshold < f.dataVolume) : sdtDecide cfg f = .notFulfilled := by
  have : sdtEligible cfg f = false := by simp [sdtEligible, hk, Nat.not_le.2 hv]
  simp [sdtDecide, this]

/-- No SDT is started when the RSRP is not higher than a set `RSRP_THRESHOLD`. -/
theorem sdtDecide_rsrp (cfg : SdtConfig) (f : SdtFacts) (t : Int)
    (ht : sdtRsrpThreshold cfg f.kind = some t) (hr : f.rsrp ≤ t) :
    sdtDecide cfg f = .notFulfilled := by
  have : ¬ t < f.rsrp := Int.not_lt.2 hr
  have h2 : sdtEligible cfg f = false := by simp [sdtEligible, ht, this]
  simp [sdtDecide, h2]

/-- CG-SDT is only selected when CG-SDT is configured on the carrier, the TA is valid and a good
SSB is available. -/
theorem sdtDecide_cg_sound (cfg : SdtConfig) (f : SdtFacts) (c : SdtCarrier)
    (h : sdtDecide cfg f = .cgSdt c) :
    f.taValid = true ∧ f.ssbAvailable = true ∧
      (c = .nul → f.cgOnNul = true) ∧ (c = .sul → f.cgOnSul = true) := by
  by_cases he : sdtEligible cfg f = true
  · by_cases hc : sdtCgOk cfg f = true
    · simp only [sdtDecide, he, hc, ite_true, SdtResult.cgSdt.injEq] at h
      subst h
      unfold sdtCgOk at hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨⟨⟨hcg, hta⟩, _⟩, hssb⟩, _⟩ := hc
      refine ⟨hta, hssb, ?_, ?_⟩ <;> intro hh <;> simp [hh] at hcg <;> exact hcg
    · simp [sdtDecide, he, hc] at h
      split at h <;> cases h
  · simp [sdtDecide, he] at h

/-- MT-SDT is never refused on the data volume: when eligible and CG-SDT is not used, it goes
through Random Access. -/
theorem sdtDecide_mt_ra (cfg : SdtConfig) (f : SdtFacts) (hk : f.kind = .mt)
    (he : sdtEligible cfg f = true) (hc : sdtCgOk cfg f = false) :
    sdtDecide cfg f = .randomAccess f.cgSdtTatRunning := by
  simp [sdtDecide, he, hc, hk]

/-- The shortest configured value is used: it is at most any configured value of a logical
channel having data. -/
theorem sdtMaxDurationMo_le (lcs : List SdtLc) (l : SdtLc) (d : Nat) (hl : l ∈ lcs)
    (hd : l.maxDurationToNextCg = some d) : ∃ m, sdtMaxDurationMo lcs = some m ∧ m ≤ d := by
  have hmem : d ∈ lcs.filterMap (·.maxDurationToNextCg) :=
    List.mem_filterMap.2 ⟨l, hl, hd⟩
  cases hmin : (lcs.filterMap (·.maxDurationToNextCg)).min? with
  | none =>
    have := List.min?_eq_none_iff.1 hmin
    simp [this] at hmem
  | some m =>
    refine ⟨m, ?_, ?_⟩
    · simp [sdtMaxDurationMo, hmin]
    · exact (List.min?_eq_some_iff.1 hmin).2 d hmem

/-! ## Beam failure recovery during RA-SDT -/

/-- During RA-SDT, or MT-SDT with Random Access, if `sdt-BeamFailureRecoveryProhibitTimer` is
configured and not running and the SS-RSRP of the SSB selected in the last successfully completed
Random Access procedure is less than `rsrp-ThresholdSSB`: start the timer and initiate Random
Access. -/
def sdtBfrDecision (timerConfigured timerRunning raSdtOngoing : Bool) (ssRsrp rsrpThresholdSsb : Int) : Bool :=
  timerConfigured && !timerRunning && raSdtOngoing && decide (ssRsrp < rsrpThresholdSsb)

/-- The actions taken when `sdtBfrDecision` holds. -/
inductive SdtBfrAction where
  | startProhibitTimer
  | initiateRandomAccess
  deriving Repr, DecidableEq

@[req "REQ-38321-5.27.1-009" "REQ-38321-5.27.1-010"]
def sdtBfrActions (timerConfigured timerRunning raSdtOngoing : Bool) (ssRsrp thr : Int) : List SdtBfrAction :=
  if sdtBfrDecision timerConfigured timerRunning raSdtOngoing ssRsrp thr then
    [.startProhibitTimer, .initiateRandomAccess]
  else []

theorem sdtBfr_prohibited (c o : Bool) (a b : Int) : sdtBfrActions c true o a b = [] := by
  simp [sdtBfrActions, sdtBfrDecision]

/-! ## 5.27.2: validity of the TA for CG-SDT -/

/-- The actions upon reception of a CG-SDT configuration. -/
inductive CgSdtAction where
  /-- Store the current RSRP of the downlink pathloss reference for TA validation. -/
  | storeRsrp (rsrp : Int)
  deriving Repr, DecidableEq

/-- Upon reception of a CG-SDT configuration, the current RSRP of the downlink pathloss reference
is stored. -/
@[req "REQ-38321-5.27.2-002"]
def onCgSdtConfigured (current : Int) : List CgSdtAction := [.storeRsrp current]

/-- The TA of the initial CG-SDT transmission with CCCH message is valid when the stored and
current RSRP values are valid (TS 38.133), the RSRP has not moved by more than
`cg-SDT-RSRP-ChangeThreshold` (if configured), and `cg-SDT-TimeAlignmentTimer` is running. -/
@[req "REQ-38321-5.27.2-003" "REQ-38321-5.27.2-004" "REQ-38321-5.27.2-005" "REQ-38321-5.27.2-006"]
def cgSdtTaValid (stored : Option Int) (current : Int) (valuesValid : Bool) (changeThreshold : Option Nat)
    (tatRunning : Bool) : Bool :=
  match stored with
  | none => false
  | some r =>
    valuesValid &&
    (match changeThreshold with | some t => decide ((current - r).natAbs ≤ t) | none => true) &&
    tatRunning

theorem cgSdtTaValid_iff (stored : Option Int) (current : Int) (v : Bool) (t : Option Nat) (r : Bool) :
    cgSdtTaValid stored current v t r = true ↔
      ∃ s, stored = some s ∧ v = true ∧ r = true ∧ ∀ th, t = some th → (current - s).natAbs ≤ th := by
  cases stored with
  | none => simp [cgSdtTaValid]
  | some s =>
    cases t
    · simp [cgSdtTaValid]
    · simp only [cgSdtTaValid, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨hv, hc⟩, hr⟩
        exact ⟨s, rfl, hv, hr, fun th h => by cases h; exact hc⟩
      · rintro ⟨s', hs', hv, hr, hc⟩
        cases hs'
        exact ⟨⟨hv, hc _ rfl⟩, hr⟩

end FiveGLean.TS38321
