/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38331.Reception

/-!
# TS 38.331 clause 5.3.7: RRC connection re-establishment

The procedures act on the dedicated configuration of `Reception`:

* `initiate` releases the dedicated configuration when the procedure starts,
  unless a conditional reconfiguration or LTM recovery keeps it (5.3.7.2);
* `onSelectedCell` and `onSelectedRelay` recover on the selected cell or relay
  (5.3.7.3, 5.3.7.3a);
* `request` builds the content of `RRCReestablishmentRequest` and `resumeSrb1`
  prepares SRB1 (5.3.7.4);
* `onAnswer` and `completion` handle `RRCReestablishment` (5.3.7.5).

The UE state machine (`UE`) runs the timers and state changes; `Dedicated`
connects the two.
-/

namespace FiveGLean.TS38331.Reest

open FiveGLean.Spec
open FiveGLean.TS38331.Reception (Config Suspended)

/-! ## Releasing the assistance functions -/

/-- The functions to release, each with the timers that stop with it. -/
abbrev Releases := List (OtherConfig.Feature × List OtherConfig.Timer)

/-- Release the listed functions, if configured, and stop their timers, if
running. -/
def release (l : Releases) (s : OtherConfig.State) : OtherConfig.State :=
  { s with
    configured := s.configured.filter (fun f => f ∉ l.map (·.1)),
    running := s.running.filter (fun t => t ∉ l.flatMap (·.2)) }

/-- None of the functions is configured and none of their timers runs. -/
def Released (s : OtherConfig.State) (l : Releases) : Prop :=
  ∀ p ∈ l, p.1 ∉ s.configured ∧ ∀ t ∈ p.2, t ∉ s.running

theorem released_release {l sub : Releases} (h : ∀ p ∈ sub, p ∈ l) (s : OtherConfig.State) :
    Released (release l s) sub := by
  intro p hp
  have hf : p.1 ∈ l.map (·.1) := List.mem_map_of_mem (h p hp)
  refine ⟨fun hc => ?_, fun t ht hr => ?_⟩
  · have := (List.mem_filter.mp hc).2
    simp [hf] at this
  · have ht' : t ∈ l.flatMap (·.2) := List.mem_flatMap.mpr ⟨p, h p hp, ht⟩
    have := (List.mem_filter.mp hr).2
    simp [ht'] at this

theorem released_mono {s : OtherConfig.State} {sub : Releases} (h : Released s sub)
    (l : Releases) : Released (release l s) sub := fun p hp =>
  ⟨fun hc => (h p hp).1 (List.mem_filter.mp hc).1,
    fun t ht hr => (h p hp).2 t ht (List.mem_filter.mp hr).1⟩

/-- Delay budget, overheating and IDC assistance, Bluetooth names. -/
def budgetToBt : Releases :=
  [(.delayBudget, [.t342]), (.overheating, [.t345]), (.idc, []), (.btNameList, [])]

/-- WLAN and sensor names, DRX and bandwidth preferences. -/
def namesToBandwidth : Releases :=
  [(.wlanNameList, []), (.sensorNameList, []), (.drxPreference, [.t346a]),
    (.cellDtxDrxPreference, []), (.maxBandwidth, [.t346b])]

/-- Carrier, MIMO layer, scheduling offset preferences and RLM relaxation. -/
def carriersToRlm : Releases :=
  [(.maxCc, [.t346c]), (.maxMimo, [.t346d]), (.minSchedulingOffset, [.t346e]),
    (.rlmRelaxation, [.t346j])]

/-- BFD relaxation, release preference, on demand SIB and reference time. -/
def bfdToReferenceTime : Releases :=
  [(.bfdRelaxation, [.t346k]), (.releasePreference, [.t346f]), (.onDemandSibRequest, [.t350]),
    (.referenceTimePreference, [])]

/-- Sidelink assistance, common location and the first MUSIM items. -/
def sidelinkToMusim : Releases :=
  [(.slAssistance, []), (.obtainCommonLocation, []), (.musimGapAssistance, [.t346h]),
    (.musimGapPriority, [])]

/-- MUSIM leave and capability, FR2 uplink gap and SCG deactivation. -/
def musimToScg : Releases :=
  [(.musimLeave, []), (.musimCapability, [.t346n]), (.ulGapFr2Preference, []),
    (.scgDeactivation, [.t346i])]

/-- Propagation delay report, RRM relaxation and the FR2-2 preferences. -/
def delayToFr22 : Releases :=
  [(.propDelayDiffReport, []), (.rrmMeasRelaxation, []), (.maxBandwidthFr22, []),
    (.maxMimoFr22, [])]

/-- Extended offset, multi-Rx, flight path and uplink traffic information. -/
def offsetToTraffic : Releases :=
  [(.minSchedulingOffsetExt, []), (.multiRx, [.t346m]), (.flightPathAvailability, []),
    (.ulTraffic, [.t346l])]

/-- Gap cancellation ratio, LP-WUS offset and logged data collection. -/
def gapToLogging : Releases :=
  [(.gapOccasionCancelRatio, [.t346o]), (.lpwusOffset, [.t346p]), (.loggedDataCollection, [])]

/-- Applicability, data collection, SSB and fast beam sweeping preferences. -/
def applicabilityToSweeping : Releases :=
  [(.applicabilityReport, []), (.dataCollectionPreference, []), (.assistedSsbMtcMg, []),
    (.fastBeamSweeping, [.t346q])]

/-- Every assistance configuration of `otherConfig` that the procedure releases
with the dedicated configuration. -/
def assistance : Releases :=
  budgetToBt ++ namesToBandwidth ++ carriersToRlm ++ bfdToReferenceTime ++ sidelinkToMusim
    ++ musimToScg ++ delayToFr22 ++ offsetToTraffic ++ gapToLogging ++ applicabilityToSweeping

/-- The successful handover and PSCell configurations, released in any case. -/
def successConfigs : Releases := [(.successHo, []), (.successPsCell, [])]

/-! ## Outputs -/

/-- Instructions of the re-establishment procedures. -/
inductive Out where
  | reception (o : Reception.Out)
  | resetMac
  | releaseSpCell
  | releaseSCells
  | ncrCeaseForwarding
  | releaseSlIndirectPc5
  | n3cNotUsed
  | triggerPc5Release
  | keepConnectedRelay
  | selectCell
  | selectCellOrRelay
  | ensureSystemInformation
  | stopT390
  | barringAlleviation
  | stopRelaySelection
  | stopCellSelection
  | stopT311
  | startT301
  | applyStoredReconfiguration (condReconfigId : Nat)
  | ltmCellSwitch (candidate : Nat)
  | triggerPc5Establishment
  | releaseSrb0Rlc
  | establishSrap
  | applySlRlc0
  | applySrb0SdapPdcp
  | releaseSlRlc0
  /-- The default L1 values, as pairs of parameter and value. -/
  | defaultL1 (values : List (Nat × Nat))
  | defaultMac
  | ccchConfiguration
  | timeAlignmentTimerCommon (timer : Nat)
  | sendRequest
  | reestablishSrb1Pdcp
  | establishSlRlcSrb1
  | defaultSlRlc1
  | defaultSrb1Pdcp
  | defaultSrap
  | reestablishSrb1Rlc
  | defaultSrb1
  | suspendSrb1Security
  | resumeSrb1
  | taReport
  | submitRequest
  | currentCellIsPcell
  | key (a : KeyUpdate.Action)
  | verifyIntegrity
  | resumeSrb1Integrity
  | resumeSrb1Ciphering
  | relayRemote (a : RelayConfig.Action)
  | upperReleaseAppLayer (id : Nat)

abbrev Step := Config × List Out
abbrev Stage := Config → Step

/-- Run `f`, then `g` on the configuration that `f` returns. -/
def Stage.then (f g : Stage) : Stage := fun d =>
  let r1 := f d
  let r2 := g r1.1
  (r2.1, r1.2 ++ r2.2)

/-- A stage of `Reception` as a stage of this procedure. -/
def lift (f : Reception.Stage) : Stage := fun d =>
  ((f d).1, (f d).2.map .reception)

/-! ## Initiation (5.3.7.2) -/

/-- What the initiation reads of the UE configuration and context. -/
structure Ctx where
  /-- `attemptCondReconfig` and `attemptLTM-Switch` are configured. -/
  attemptCondReconfig : Bool := false
  attemptLtmSwitch : Bool := false
  iabMt : Bool := false
  ncrMt : Bool := false
  /-- L2 U2N Relay UE in single hop, or L2 Last U2N Relay UE. -/
  relayChannelsSuspend : Bool := false
  l2Remote : Bool := false
  /-- Multi-path through an L2 U2N Relay UE is configured. -/
  mpRelay : Bool := false
  intermediateRelay : Bool := false
  /-- The PC5-RRC connection with the relay is determined to be released. -/
  pc5Released : Bool := false
  remoteCapable : Bool := false
  reception : Reception.Ctx

/-- The dedicated configuration is kept until a cell is selected. -/
def Ctx.attempts (c : Ctx) : Bool := c.attemptCondReconfig || c.attemptLtmSwitch

/-- Release the MCG radio configuration: MAC reset, `spCellConfig`, the SCells
and, in MR-DC, the SCG. -/
def releaseRadio (c : Ctx) : Stage :=
  Stage.then
    (fun d => ({ d with spCell := false, mcg := { d.mcg with sCells := [] } },
      [.resetMac, .releaseSpCell, .releaseSCells]))
    (fun d => if d.scgConfigured then lift (Reception.mrdcRelease c.reception) d else (d, []))

/-- Suspend every radio bearer except SRB0 (there are no broadcast MRBs among
the dedicated bearers), the BH RLC channels of an IAB-MT and, when asked, the
Uu relay RLC channels. -/
def suspendBearers (iabMt relayChannels : Bool) : Stage := fun d =>
  ({ d with suspended :=
      { srbs := d.bearers.srbs.filter (· ≠ 0),
        drbs := d.bearers.drbs.map (·.id),
        mrbs := d.bearers.mrbs.map (·.id),
        bhChannels := if iabMt then d.mcg.bhChannels ++ d.scg.bhChannels else [],
        relayChannels := if relayChannels then d.mcg.relayChannels else [] } }, [])

/-- `s` suspends every SRB of `d` but SRB0, every DRB and MRB of `d`, the BH RLC
channels on an IAB-MT and the Uu relay RLC channels when asked. -/
def Suspends (iabMt relayChannels : Bool) (s : Suspended) (d : Config) : Prop :=
  s.srbs = d.bearers.srbs.filter (· ≠ 0) ∧ s.drbs = d.bearers.drbs.map (·.id) ∧
    s.mrbs = d.bearers.mrbs.map (·.id) ∧
    (iabMt = true → s.bhChannels = d.mcg.bhChannels ++ d.scg.bhChannels) ∧
    (relayChannels = true → s.relayChannels = d.mcg.relayChannels)

theorem suspendBearers_suspends (iabMt relayChannels : Bool) (d : Config) :
    Suspends iabMt relayChannels (suspendBearers iabMt relayChannels d).1.suspended d :=
  ⟨rfl, rfl, rfl, fun h => by simp [suspendBearers, h], fun h => by simp [suspendBearers, h]⟩

/-- The LTM configuration release procedure for the MCG, then for the SCG. -/
def releaseLtm : Stage :=
  (lift (Reception.ltmRelease false)).then (lift Reception.ltmReleaseScg)

/-- Release the assistance configurations, and discard the logged CSI
measurements. -/
def releaseAssistance : Stage := fun d =>
  ({ d with other := release assistance d.other, csiLog := [] }, [])

/-- The release that a UE without conditional or LTM recovery does at once. -/
def strip (c : Ctx) : Stage :=
  (releaseRadio c).then <|
  (suspendBearers c.iabMt c.relayChannelsSuspend).then <|
  releaseLtm.then releaseAssistance

/-- With a DAPS bearer, the source MAC, RLC and PDCP entities, physical
channels and keys are released. -/
def releaseDapsSource : Stage := fun d =>
  if d.mcg.bearers.any (·.daps) then
    (lift (Reception.dapsReleaseBearers.then Reception.dapsReleaseSource)) d
  else (d, [])

/-- `sl-L2RelayUE-Config`, `sl-L2RemoteUE-Config`, the SRAP entity and NCR
forwarding. -/
def releaseRelay (ncrMt : Bool) : Stage := fun d =>
  ({ d with relayUeConfig := false, remoteUeConfig := false, srapRemote := false,
            mcg := { d.mcg with ncrForwarding := false } },
    if ncrMt then [.ncrCeaseForwarding] else [])

/-- The SL indirect path: identity released and PC5 link released. -/
def releaseSlIndirect : Stage := fun d =>
  if d.indirectRelay.isSome then ({ d with indirectRelay := none }, [.releaseSlIndirectPc5])
  else (d, [])

/-- The N3C indirect path of a remote UE, and the configuration of an N3C
relay UE. -/
def releaseN3c : Stage :=
  Stage.then
    (fun d => if d.n3cIndirect.isSome then ({ d with n3cIndirect := none }, [.n3cNotUsed])
      else (d, []))
    (fun d => if d.n3cRelayConfig then ({ d with n3cRelayConfig := false }, [.n3cNotUsed])
      else (d, []))

/-- What is released whatever the recovery configuration. -/
def releaseAlways (c : Ctx) : Stage :=
  Stage.then (fun d => ({ d with other := release successConfigs d.other }, [])) <|
  releaseDapsSource.then <|
  (releaseRelay c.ncrMt).then <|
  releaseSlIndirect.then releaseN3c

/-- How the UE goes on: a remote or intermediate relay UE keeps a PC5 link that
is not released; otherwise it selects a cell, or a relay if it can. -/
def nextSelection (c : Ctx) : List Out :=
  if (c.l2Remote && !c.mpRelay) || c.intermediateRelay then
    if c.pc5Released then [.triggerPc5Release, .selectCellOrRelay] else [.keepConnectedRelay]
  else if c.remoteCapable then [.selectCellOrRelay] else [.selectCell]

/-- Initiation of the procedure (the timers are those of the UE machine). -/
def initiate (c : Ctx) : Stage :=
  Stage.then (fun d => if c.attempts then (d, []) else strip c d) <|
  (releaseAlways c).then fun d => (d, nextSelection c)

/-! ### What the initiation guarantees -/

/-- Initiation keeps the radio link failure report. -/
theorem initiate_rlfReport (c : Ctx) (d : Config) : (initiate c d).1.rlfReport = d.rlfReport := by
  have daps : ∀ y, (releaseDapsSource y).1.rlfReport = y.rlfReport := fun y => by
    unfold releaseDapsSource
    split <;> rfl
  have sl : ∀ y, (releaseSlIndirect y).1.rlfReport = y.rlfReport := fun y => by
    unfold releaseSlIndirect
    split <;> rfl
  have n3c : ∀ y, (releaseN3c y).1.rlfReport = y.rlfReport := fun y => by
    unfold releaseN3c Stage.then
    dsimp only
    split <;> split <;> rfl
  have always : ∀ y, (releaseAlways c y).1.rlfReport = y.rlfReport := fun y => by
    simp only [releaseAlways, Stage.then]
    rw [n3c, sl]
    exact daps _
  have radio : ∀ y, (releaseRadio c y).1.rlfReport = y.rlfReport := fun y => by
    cases h : y.scgConfigured <;>
      simp [releaseRadio, Stage.then, lift, Reception.mrdcRelease, h]
  have rest : ∀ y, ((suspendBearers c.iabMt c.relayChannelsSuspend).then
      (releaseLtm.then releaseAssistance) y).1.rlfReport = y.rlfReport := fun _ => rfl
  have strips : ∀ y, (strip c y).1.rlfReport = y.rlfReport := fun y =>
    (rest _).trans (radio y)
  unfold initiate Stage.then
  dsimp only
  rw [always]
  split
  · rfl
  · exact strips d

/-- A stage that leaves the radio configuration, the logs, the LTM state and the
suspensions unchanged. -/
def Untouched (f : Stage) : Prop :=
  ∀ d, (f d).1.spCell = d.spCell ∧ (f d).1.mcg.sCells = d.mcg.sCells ∧ (f d).1.csiLog = d.csiLog ∧
    (f d).1.scgConfigured = d.scgConfigured ∧ (f d).1.ltm = d.ltm ∧ (f d).1.suspended = d.suspended

theorem Untouched.seq {f g : Stage} (hf : Untouched f) (hg : Untouched g) :
    Untouched (f.then g) := by
  intro d
  obtain ⟨a, b, c, e, k, l⟩ := hf d
  obtain ⟨a', b', c', e', k', l'⟩ := hg (f d).1
  exact ⟨a'.trans a, b'.trans b, c'.trans c, e'.trans e, k'.trans k, l'.trans l⟩

private theorem untouched_daps : Untouched releaseDapsSource := by
  intro d
  unfold releaseDapsSource
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem untouched_relay (b : Bool) : Untouched (releaseRelay b) :=
  fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem untouched_slIndirect : Untouched releaseSlIndirect := by
  intro d
  unfold releaseSlIndirect
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem untouched_n3c : Untouched releaseN3c := by
  refine Untouched.seq (fun d => ?_) (fun d => ?_) <;> split <;>
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem untouched_always (c : Ctx) : Untouched (releaseAlways c) :=
  .seq (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
    (.seq untouched_daps (.seq (untouched_relay _) (.seq untouched_slIndirect untouched_n3c)))

private theorem always_other (c : Ctx) (x : Config) :
    (releaseAlways c x).1.other = release successConfigs x.other := by
  have daps : ∀ y, (releaseDapsSource y).1.other = y.other := fun y => by
    unfold releaseDapsSource
    split <;> rfl
  have sl : ∀ y, (releaseSlIndirect y).1.other = y.other := fun y => by
    unfold releaseSlIndirect
    split <;> rfl
  have n3c : ∀ y, (releaseN3c y).1.other = y.other := fun y => by
    unfold releaseN3c Stage.then
    dsimp only
    split <;> split <;> rfl
  simp only [releaseAlways, Stage.then]
  rw [n3c, sl]
  exact daps _

private theorem releaseRadio_mrdc (c : Ctx) (d : Config) (hs : d.scgConfigured = true)
    (o : Reception.Out) (ho : o ∈ (Reception.mrdcRelease c.reception d).2) :
    Out.reception o ∈ (releaseRadio c d).2 := by
  unfold releaseRadio Stage.then
  dsimp only
  rw [ite_eq_left hs]
  exact List.mem_append_right _ (List.mem_map_of_mem ho)

/-- What the immediate release leaves. -/
private theorem strip_fields (c : Ctx) (d : Config) :
    (strip c d).1.spCell = false ∧ (strip c d).1.mcg.sCells = [] ∧ (strip c d).1.csiLog = [] ∧
    (strip c d).1.scgConfigured = false ∧ (strip c d).1.ltm.candidates = [] ∧
    (strip c d).1.ltm.configured = false ∧
    (strip c d).1.other = release assistance d.other ∧
    (∀ s ∈ (strip c d).1.suspended.srbs, s ≠ 0) := by
  have key : ∀ x : Config, x.spCell = false → x.mcg.sCells = [] → x.scgConfigured = false →
      x.other = d.other →
      let r := ((suspendBearers c.iabMt c.relayChannelsSuspend).then
        (releaseLtm.then releaseAssistance)) x
      r.1.spCell = false ∧ r.1.mcg.sCells = [] ∧ r.1.csiLog = [] ∧ r.1.scgConfigured = false ∧
      r.1.ltm.candidates = [] ∧ r.1.ltm.configured = false ∧
      r.1.other = release assistance d.other ∧ (∀ s ∈ r.1.suspended.srbs, s ≠ 0) := by
    intro x h1 h2 h3 h4
    refine ⟨h1, h2, rfl, h3, rfl, rfl, congrArg (release assistance) h4, fun s hs => ?_⟩
    exact of_decide_eq_true (List.mem_filter.mp hs).2
  have radio : (releaseRadio c d).1.spCell = false ∧ (releaseRadio c d).1.mcg.sCells = [] ∧
      (releaseRadio c d).1.scgConfigured = false ∧ (releaseRadio c d).1.other = d.other := by
    cases h : d.scgConfigured <;>
      simp [releaseRadio, Stage.then, lift, Reception.mrdcRelease, h]
  exact key _ radio.1 radio.2.1 radio.2.2.1 radio.2.2.2

private theorem initiate_strips (c : Ctx) (d : Config) (h : c.attempts = false) :
    (initiate c d).1 = (releaseAlways c (strip c d).1).1 := by
  simp [initiate, Stage.then, h]

private theorem initiate_other (c : Ctx) (d : Config) (h : c.attempts = false) :
    (initiate c d).1.other = release successConfigs (release assistance d.other) := by
  rw [initiate_strips c d h, always_other, (strip_fields c d).2.2.2.2.2.2.1]

private theorem initiate_released (c : Ctx) (d : Config) (h : c.attempts = false)
    {sub : Releases} (hs : ∀ p ∈ sub, p ∈ assistance) :
    Released (initiate c d).1.other sub := by
  rw [initiate_other c d h]
  exact released_mono (released_release hs _) _

@[req "REQ-38331-5.3.7.2-014" "REQ-38331-5.3.7.2-015" "REQ-38331-5.3.7.2-016"
  "REQ-38331-5.3.7.2-017"]
theorem initiate_releases_budget_to_bt (c : Ctx) (d : Config) (h : c.attempts = false) :
    Released (initiate c d).1.other budgetToBt :=
  initiate_released c d h fun _ hp => by simp [assistance, hp]

@[req "REQ-38331-5.3.7.2-018" "REQ-38331-5.3.7.2-019" "REQ-38331-5.3.7.2-020"
  "REQ-38331-5.3.7.2-021"]
theorem initiate_releases_names_to_bandwidth (c : Ctx) (d : Config) (h : c.attempts = false) :
    Released (initiate c d).1.other namesToBandwidth :=
  initiate_released c d h fun _ hp => by simp [assistance, hp]

@[req "REQ-38331-5.3.7.2-022" "REQ-38331-5.3.7.2-023" "REQ-38331-5.3.7.2-024"
  "REQ-38331-5.3.7.2-025"]
theorem initiate_releases_carriers_to_rlm (c : Ctx) (d : Config) (h : c.attempts = false) :
    Released (initiate c d).1.other carriersToRlm :=
  initiate_released c d h fun _ hp => by simp [assistance, hp]

@[req "REQ-38331-5.3.7.2-026" "REQ-38331-5.3.7.2-027" "REQ-38331-5.3.7.2-028"
  "REQ-38331-5.3.7.2-029"]
theorem initiate_releases_bfd_to_reference_time (c : Ctx) (d : Config) (h : c.attempts = false) :
    Released (initiate c d).1.other bfdToReferenceTime :=
  initiate_released c d h fun _ hp => by simp [assistance, hp]

@[req "REQ-38331-5.3.7.2-030" "REQ-38331-5.3.7.2-031" "REQ-38331-5.3.7.2-032"
  "REQ-38331-5.3.7.2-033"]
theorem initiate_releases_sidelink_to_musim (c : Ctx) (d : Config) (h : c.attempts = false) :
    Released (initiate c d).1.other sidelinkToMusim :=
  initiate_released c d h fun _ hp => by simp [assistance, hp]

@[req "REQ-38331-5.3.7.2-034" "REQ-38331-5.3.7.2-035" "REQ-38331-5.3.7.2-036"
  "REQ-38331-5.3.7.2-037"]
theorem initiate_releases_musim_to_scg (c : Ctx) (d : Config) (h : c.attempts = false) :
    Released (initiate c d).1.other musimToScg :=
  initiate_released c d h fun _ hp => by simp [assistance, hp]

@[req "REQ-38331-5.3.7.2-038" "REQ-38331-5.3.7.2-039" "REQ-38331-5.3.7.2-040"
  "REQ-38331-5.3.7.2-041"]
theorem initiate_releases_delay_to_fr22 (c : Ctx) (d : Config) (h : c.attempts = false) :
    Released (initiate c d).1.other delayToFr22 :=
  initiate_released c d h fun _ hp => by simp [assistance, hp]

@[req "REQ-38331-5.3.7.2-042" "REQ-38331-5.3.7.2-043" "REQ-38331-5.3.7.2-044"
  "REQ-38331-5.3.7.2-045"]
theorem initiate_releases_offset_to_traffic (c : Ctx) (d : Config) (h : c.attempts = false) :
    Released (initiate c d).1.other offsetToTraffic :=
  initiate_released c d h fun _ hp => by simp [assistance, hp]

@[req "REQ-38331-5.3.7.2-046" "REQ-38331-5.3.7.2-047" "REQ-38331-5.3.7.2-048"]
theorem initiate_releases_gap_to_logging (c : Ctx) (d : Config) (h : c.attempts = false) :
    Released (initiate c d).1.other gapToLogging :=
  initiate_released c d h fun _ hp => by simp [assistance, hp]

@[req "REQ-38331-5.3.7.2-050" "REQ-38331-5.3.7.2-051" "REQ-38331-5.3.7.2-052"
  "REQ-38331-5.3.7.2-053"]
theorem initiate_releases_applicability (c : Ctx) (d : Config) (h : c.attempts = false) :
    Released (initiate c d).1.other applicabilityToSweeping :=
  initiate_released c d h fun _ hp => by simp [assistance, hp]

private theorem initiate_eq (c : Ctx) (d : Config) :
    let x := if c.attempts then (d, []) else strip c d
    (initiate c d).1 = (releaseAlways c x.1).1 ∧
      (initiate c d).2 = x.2 ++ ((releaseAlways c x.1).2 ++ nextSelection c) := ⟨rfl, rfl⟩

/-- Whatever the recovery configuration, the successful handover and PSCell
addition or change configurations are released at initiation. -/
@[req "REQ-38331-5.3.7.2-054" "REQ-38331-5.3.7.2-055"]
theorem initiate_releases_success_configs (c : Ctx) (d : Config) :
    Released (initiate c d).1.other successConfigs := by
  rw [(initiate_eq c d).1, always_other]
  exact released_release (fun _ hp => hp) _

/-- MAC reset, `spCellConfig`, SCells and the logged CSI measurements go at once
when no recovery keeps them. -/
@[req "REQ-38331-5.3.7.2-008" "REQ-38331-5.3.7.2-009" "REQ-38331-5.3.7.2-011"
  "REQ-38331-5.3.7.2-049"]
theorem initiate_releases_radio (c : Ctx) (d : Config) (h : c.attempts = false) :
    .resetMac ∈ (initiate c d).2 ∧ (initiate c d).1.spCell = false ∧
      (initiate c d).1.mcg.sCells = [] ∧ (initiate c d).1.csiLog = [] := by
  obtain ⟨a, b, e, _⟩ := strip_fields c d
  obtain ⟨u1, u2, u3, _⟩ := untouched_always c (strip c d).1
  rw [initiate_strips c d h]
  refine ⟨?_, u1.trans a, u2.trans b, u3.trans e⟩
  simp [initiate, Stage.then, h, strip, releaseRadio]

/-- Every SRB but SRB0 is suspended, with every DRB and multicast MRB, the BH
RLC channels of an IAB-MT and, on an L2 U2N Relay UE, the Uu relay RLC
channels. -/
@[req "REQ-38331-5.3.7.2-010"]
theorem initiate_suspends (c : Ctx) (d : Config) (h : c.attempts = false) :
    Suspends c.iabMt c.relayChannelsSuspend (initiate c d).1.suspended (releaseRadio c d).1 := by
  have e : (initiate c d).1.suspended
      = (suspendBearers c.iabMt c.relayChannelsSuspend (releaseRadio c d).1).1.suspended := by
    rw [initiate_strips c d h]
    exact (untouched_always c _).2.2.2.2.2
  rw [e]
  exact suspendBearers_suspends ..

private theorem always_scgLtm (c : Ctx) (x : Config) :
    (releaseAlways c x).1.scgLtm = x.scgLtm := by
  have daps : ∀ y, (releaseDapsSource y).1.scgLtm = y.scgLtm := fun y => by
    unfold releaseDapsSource
    split <;> rfl
  have sl : ∀ y, (releaseSlIndirect y).1.scgLtm = y.scgLtm := fun y => by
    unfold releaseSlIndirect
    split <;> rfl
  have n3c : ∀ y, (releaseN3c y).1.scgLtm = y.scgLtm := fun y => by
    unfold releaseN3c Stage.then
    dsimp only
    split <;> split <;> rfl
  simp only [releaseAlways, Stage.then]
  rw [n3c, sl]
  exact daps _

/-- In MR-DC the initiation performs the MR-DC release and leaves no SCG. -/
@[req "REQ-38331-5.3.7.2-012"]
theorem initiate_performs_mrdc_release (c : Ctx) (d : Config) (h : c.attempts = false)
    (hs : d.scgConfigured = true) :
    (∀ o ∈ (Reception.mrdcRelease c.reception d).2, Out.reception o ∈ (initiate c d).2) ∧
      (initiate c d).1.scgConfigured = false := by
  refine ⟨fun o ho => ?_, ?_⟩
  · rw [(initiate_eq c d).2, h]
    exact List.mem_append_left _ (List.mem_append_left _ (releaseRadio_mrdc c d hs o ho))
  · obtain ⟨_, _, _, a, _⟩ := strip_fields c d
    obtain ⟨_, _, _, u4, _⟩ := untouched_always c (strip c d).1
    rw [initiate_strips c d h]
    exact u4.trans a

private theorem strip_ltm (c : Ctx) (d : Config) :
    (strip c d).1.ltm = (Ltm.releaseConfiguration false d.ltm).1 ∧
      (strip c d).1.scgLtm = (Ltm.releaseConfiguration true d.scgLtm).1 := by
  cases h : d.scgConfigured <;>
    simp [strip, Stage.then, releaseRadio, lift, Reception.mrdcRelease, releaseLtm,
      Reception.ltmRelease, Reception.ltmReleaseScg, suspendBearers, releaseAssistance, h]

/-- The initiation performs the LTM configuration release procedure for the MCG
and for the SCG. -/
@[req "REQ-38331-5.3.7.2-013"]
theorem initiate_releases_ltm (c : Ctx) (d : Config) (h : c.attempts = false) :
    (initiate c d).1.ltm = (Ltm.releaseConfiguration false d.ltm).1 ∧
      (initiate c d).1.scgLtm = (Ltm.releaseConfiguration true d.scgLtm).1 := by
  obtain ⟨_, _, _, _, u5, _⟩ := untouched_always c (strip c d).1
  rw [initiate_strips c d h]
  exact ⟨u5.trans (strip_ltm c d).1, (always_scgLtm c _).trans (strip_ltm c d).2⟩

/-- With recovery configured nothing of the radio configuration is released at
initiation. -/
theorem recovery_keeps (c : Ctx) (d : Config) (h : c.attempts = true) :
    (initiate c d).1.spCell = d.spCell ∧ (initiate c d).1.ltm = d.ltm ∧
      (initiate c d).1.suspended = d.suspended := by
  have e : (initiate c d).1 = (releaseAlways c d).1 := by simp [initiate, Stage.then, h]
  obtain ⟨u1, _, _, _, u5, u6⟩ := untouched_always c d
  rw [e]
  exact ⟨u1, u5, u6⟩

/-- With a DAPS bearer the source cell is released: the source MAC is reset and
the source keys discarded. -/
@[req "REQ-38331-5.3.7.2-056" "REQ-38331-5.3.7.2-061" "REQ-38331-5.3.7.2-062"]
theorem daps_source_released (d : Config) (h : d.mcg.bearers.any (·.daps) = true) :
    .reception .resetSourceMac ∈ (releaseDapsSource d).2 ∧
      .reception .releaseSourceMacConfig ∈ (releaseDapsSource d).2 ∧
      .reception .releaseSourcePhysical ∈ (releaseDapsSource d).2 ∧
      .reception (.discardSourceKeys Reception.sourceKeys) ∈ (releaseDapsSource d).2 := by
  simp [releaseDapsSource, h, lift, Reception.Stage.then, Reception.dapsReleaseBearers,
    Reception.dapsReleaseSource]

/-- For each DAPS bearer the source RLC entity and logical channel are released
and PDCP leaves DAPS. -/
@[req "REQ-38331-5.3.7.2-057" "REQ-38331-5.3.7.2-058"]
theorem daps_bearers_released (d : Config) (b : CellGroup.RlcBearer) (hb : b ∈ d.mcg.bearers)
    (h : b.daps = true) :
    .reception (.releaseSourceRlc b.lcid) ∈ (releaseDapsSource d).2 ∧
      .reception (.releaseDapsPdcp b.lcid) ∈ (releaseDapsSource d).2 := by
  have ha : d.mcg.bearers.any (·.daps) = true := List.any_eq_true.mpr ⟨b, hb, h⟩
  have hm : ∀ o, o = Reception.Out.releaseSourceRlc b.lcid ∨
      o = Reception.Out.releaseDapsPdcp b.lcid →
      o ∈ (Reception.dapsReleaseBearers d).2 := by
    intro o ho
    refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_flatMap.mpr ⟨b, List.mem_filter.mpr ⟨hb, h⟩, ?_⟩))
    rcases ho with rfl | rfl <;> simp
  simp only [releaseDapsSource, ha, ite_true, lift, Reception.Stage.then]
  exact ⟨List.mem_map_of_mem (List.mem_append_left _ (hm _ (.inl rfl))),
    List.mem_map_of_mem (List.mem_append_left _ (hm _ (.inr rfl)))⟩

private theorem daps_srbs_released (d : Config) (h : d.mcg.bearers.any (·.daps) = true)
    (s : Fin 7) (hs : s ∈ d.bearers.srbs) (o : Reception.Out)
    (ho : o = .releaseSourceSrbPdcp s ∨ o = .releaseSourceSrbRlc s ∨
      o = .releaseSourceSrbLch s) : .reception o ∈ (releaseDapsSource d).2 := by
  have hm : o ∈ (Reception.dapsReleaseSource (Reception.dapsReleaseBearers d).1).2 := by
    refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨s, hs, ?_⟩)
    rcases ho with rfl | rfl | rfl <;> simp
  simp only [releaseDapsSource, h, ite_true, lift, Reception.Stage.then]
  exact List.mem_map_of_mem (List.mem_append_right _ hm)

/-- What the releases made at every initiation do not read of the earlier stages. -/
private theorem initiate_start (c : Ctx) (d : Config) :
    let x := (if c.attempts then (d, []) else strip c d).1
    x.mcg.bearers = d.mcg.bearers ∧ x.bearers = d.bearers ∧
      x.indirectRelay = d.indirectRelay ∧ x.n3cIndirect = d.n3cIndirect ∧
      x.n3cRelayConfig = d.n3cRelayConfig := by
  cases c.attempts
  · cases h : d.scgConfigured <;>
      simp [strip, Stage.then, releaseRadio, lift, Reception.mrdcRelease, releaseLtm,
        Reception.ltmRelease, Reception.ltmReleaseScg, suspendBearers, releaseAssistance, h]
  · simp

private theorem initiate_always_mem (c : Ctx) (d : Config) (o : Out)
    (h : o ∈ (releaseAlways c (if c.attempts then (d, []) else strip c d).1).2) :
    o ∈ (initiate c d).2 := by
  rw [(initiate_eq c d).2]
  exact List.mem_append_right _ (List.mem_append_left _ h)

/-- With a DAPS bearer the initiation releases, for each SRB, the source PDCP
entity, the source RLC entity and its logical channel. -/
@[req "REQ-38331-5.3.7.2-059" "REQ-38331-5.3.7.2-060"]
theorem initiate_releases_daps_srbs (c : Ctx) (d : Config)
    (h : d.mcg.bearers.any (·.daps) = true) (s : Fin 7) (hs : s ∈ d.bearers.srbs) :
    .reception (.releaseSourceSrbPdcp s) ∈ (initiate c d).2 ∧
      .reception (.releaseSourceSrbRlc s) ∈ (initiate c d).2 ∧
      .reception (.releaseSourceSrbLch s) ∈ (initiate c d).2 := by
  have k := initiate_start c d
  have m : ∀ o, o = .releaseSourceSrbPdcp s ∨ o = .releaseSourceSrbRlc s ∨
      o = .releaseSourceSrbLch s → Out.reception o ∈ (initiate c d).2 := by
    intro o ho
    refine initiate_always_mem c d _ ?_
    simp only [releaseAlways, Stage.then, List.nil_append]
    refine List.mem_append_left _ (daps_srbs_released _ ?_ s ?_ o ho)
    · simpa only [k.1] using h
    · simpa only [k.2.1] using hs
  exact ⟨m _ (.inl rfl), m _ (.inr (.inl rfl)), m _ (.inr (.inr rfl))⟩

private theorem daps_paths (y : Config) :
    (releaseDapsSource y).1.indirectRelay = y.indirectRelay ∧
      (releaseDapsSource y).1.n3cIndirect = y.n3cIndirect ∧
      (releaseDapsSource y).1.n3cRelayConfig = y.n3cRelayConfig := by
  unfold releaseDapsSource
  split <;> exact ⟨rfl, rfl, rfl⟩

private theorem n3c_keeps (y : Config) :
    (releaseN3c y).1.indirectRelay = y.indirectRelay ∧
      (releaseN3c y).1.relayUeConfig = y.relayUeConfig ∧
      (releaseN3c y).1.remoteUeConfig = y.remoteUeConfig ∧
      (releaseN3c y).1.srapRemote = y.srapRemote ∧
      (releaseN3c y).1.mcg.ncrForwarding = y.mcg.ncrForwarding := by
  unfold releaseN3c Stage.then
  dsimp only
  split <;> split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem sl_keeps (y : Config) :
    (releaseSlIndirect y).1.n3cIndirect = y.n3cIndirect ∧
      (releaseSlIndirect y).1.n3cRelayConfig = y.n3cRelayConfig ∧
      (releaseSlIndirect y).1.relayUeConfig = y.relayUeConfig ∧
      (releaseSlIndirect y).1.remoteUeConfig = y.remoteUeConfig ∧
      (releaseSlIndirect y).1.srapRemote = y.srapRemote ∧
      (releaseSlIndirect y).1.mcg.ncrForwarding = y.mcg.ncrForwarding := by
  unfold releaseSlIndirect
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem later_relay (y : Config) :
    ((releaseSlIndirect.then releaseN3c) y).1.relayUeConfig = y.relayUeConfig ∧
      ((releaseSlIndirect.then releaseN3c) y).1.remoteUeConfig = y.remoteUeConfig ∧
      ((releaseSlIndirect.then releaseN3c) y).1.srapRemote = y.srapRemote ∧
      ((releaseSlIndirect.then releaseN3c) y).1.mcg.ncrForwarding = y.mcg.ncrForwarding := by
  have a := n3c_keeps (releaseSlIndirect y).1
  have b := sl_keeps y
  exact ⟨a.2.1.trans b.2.2.1, a.2.2.1.trans b.2.2.2.1, a.2.2.2.1.trans b.2.2.2.2.1,
    a.2.2.2.2.trans b.2.2.2.2.2⟩

/-- The initiation releases the L2 U2N relay and remote UE configurations, the
SRAP entity and `ncr-FwdConfig`. -/
@[req "REQ-38331-5.3.7.2-063" "REQ-38331-5.3.7.2-064" "REQ-38331-5.3.7.2-065"
  "REQ-38331-5.3.7.2-066"]
theorem initiate_releases_relay (c : Ctx) (d : Config) :
    (initiate c d).1.relayUeConfig = false ∧ (initiate c d).1.remoteUeConfig = false ∧
      (initiate c d).1.srapRemote = false ∧ (initiate c d).1.mcg.ncrForwarding = false := by
  rw [(initiate_eq c d).1]
  exact later_relay _

/-- An NCR-MT tells the NCR-Fwd to cease forwarding at initiation. -/
@[req "REQ-38331-5.3.7.2-067"]
theorem initiate_ceases_ncr (c : Ctx) (d : Config) (h : c.ncrMt = true) :
    .ncrCeaseForwarding ∈ (initiate c d).2 := by
  refine initiate_always_mem c d _ ?_
  simp only [releaseAlways, Stage.then, List.nil_append]
  refine List.mem_append_right _ (List.mem_append_left _ ?_)
  simp [releaseRelay, h]

private theorem later_sl (y : Config) :
    ((releaseSlIndirect.then releaseN3c) y).1.indirectRelay = none ∧
      (y.indirectRelay.isSome = true →
        .releaseSlIndirectPc5 ∈ ((releaseSlIndirect.then releaseN3c) y).2) := by
  have a : (releaseSlIndirect y).1.indirectRelay = none ∧
      (y.indirectRelay.isSome = true → .releaseSlIndirectPc5 ∈ (releaseSlIndirect y).2) := by
    unfold releaseSlIndirect
    split
    · exact ⟨rfl, fun _ => List.mem_singleton_self _⟩
    · rename_i h
      exact ⟨by simpa using h, fun k => absurd k h⟩
  exact ⟨(n3c_keeps _).1.trans a.1, fun h => List.mem_append_left _ (a.2 h)⟩

private theorem later_n3c (y : Config) :
    ((releaseSlIndirect.then releaseN3c) y).1.n3cIndirect = none ∧
      ((releaseSlIndirect.then releaseN3c) y).1.n3cRelayConfig = false ∧
      (y.n3cIndirect.isSome = true ∨ y.n3cRelayConfig = true →
        .n3cNotUsed ∈ ((releaseSlIndirect.then releaseN3c) y).2) := by
  have a : ∀ z : Config, (releaseN3c z).1.n3cIndirect = none ∧
      (releaseN3c z).1.n3cRelayConfig = false ∧
      (z.n3cIndirect.isSome = true ∨ z.n3cRelayConfig = true →
        .n3cNotUsed ∈ (releaseN3c z).2) := by
    intro z
    unfold releaseN3c Stage.then
    cases h : z.n3cIndirect <;> cases k : z.n3cRelayConfig <;> simp [h, k]
  have k := a (releaseSlIndirect y).1
  have b := sl_keeps y
  refine ⟨k.1, k.2.1, fun h => List.mem_append_right _ (k.2.2 ?_)⟩
  rw [b.1, b.2.1]
  exact h

private theorem later_mem (c : Ctx) (d : Config) (o : Out) :
    let x := (if c.attempts then (d, []) else strip c d).1
    let y := (releaseRelay c.ncrMt (releaseDapsSource
      { x with other := release successConfigs x.other }).1).1
    o ∈ ((releaseSlIndirect.then releaseN3c) y).2 → o ∈ (initiate c d).2 := by
  intro x y h
  refine initiate_always_mem c d _ ?_
  simp only [releaseAlways, Stage.then, List.nil_append]
  exact List.mem_append_right _ (List.mem_append_right _ h)

/-- With an SL indirect path, the initiation releases its cell and relay UE
identities and has the PC5 unicast link released. -/
@[req "REQ-38331-5.3.7.2-068" "REQ-38331-5.3.7.2-069"]
theorem initiate_releases_sl_indirect (c : Ctx) (d : Config) :
    (initiate c d).1.indirectRelay = none ∧
      (d.indirectRelay.isSome = true → .releaseSlIndirectPc5 ∈ (initiate c d).2) := by
  refine ⟨?_, fun h => later_mem c d _ ((later_sl _).2 ?_)⟩
  · rw [(initiate_eq c d).1]
    exact (later_sl _).1
  · show (releaseDapsSource _).1.indirectRelay.isSome = true
    rw [(daps_paths _).1]
    simpa only [(initiate_start c d).2.2.1] using h

/-- The initiation releases the N3C indirect path of a remote UE and the
configuration of an N3C relay UE; the non-3GPP connection is then not used. -/
@[req "REQ-38331-5.3.7.2-070" "REQ-38331-5.3.7.2-071" "REQ-38331-5.3.7.2-072"
  "REQ-38331-5.3.7.2-073"]
theorem initiate_releases_n3c (c : Ctx) (d : Config) :
    (initiate c d).1.n3cIndirect = none ∧ (initiate c d).1.n3cRelayConfig = false ∧
      (d.n3cIndirect.isSome = true ∨ d.n3cRelayConfig = true →
        .n3cNotUsed ∈ (initiate c d).2) := by
  refine ⟨?_, ?_, fun h => later_mem c d _ ((later_n3c _).2.2 ?_)⟩
  · rw [(initiate_eq c d).1]
    exact (later_n3c _).1
  · rw [(initiate_eq c d).1]
    exact (later_n3c _).2.1
  · show (releaseDapsSource _).1.n3cIndirect.isSome = true ∨
      (releaseDapsSource _).1.n3cRelayConfig = true
    rw [(daps_paths _).2.1, (daps_paths _).2.2]
    simpa only [(initiate_start c d).2.2.2.1, (initiate_start c d).2.2.2.2] using h

/-- A remote or intermediate relay UE whose PC5-RRC connection is released has
the PC5 unicast link released and selects a cell or a relay. -/
@[req "REQ-38331-5.3.7.2-074" "REQ-38331-5.3.7.2-075"]
theorem initiate_relay_releases_pc5 (c : Ctx) (d : Config)
    (h : (c.l2Remote && !c.mpRelay || c.intermediateRelay) = true) (hp : c.pc5Released = true) :
    .triggerPc5Release ∈ (initiate c d).2 ∧ .selectCellOrRelay ∈ (initiate c d).2 := by
  rw [(initiate_eq c d).2]
  have e : nextSelection c = [.triggerPc5Release, .selectCellOrRelay] := by
    simp [nextSelection, h, hp]
  rw [e]
  exact ⟨List.mem_append_right _ (List.mem_append_right _ (by simp)),
    List.mem_append_right _ (List.mem_append_right _ (by simp))⟩

/-- Every other UE selects a cell, or a relay as well if it is capable of being
a remote or intermediate relay UE. -/
@[req "REQ-38331-5.3.7.2-077" "REQ-38331-5.3.7.2-078"]
theorem initiate_selects (c : Ctx) (d : Config)
    (h : (c.l2Remote && !c.mpRelay || c.intermediateRelay) = false) :
    (c.remoteCapable = true → .selectCellOrRelay ∈ (initiate c d).2) ∧
      (c.remoteCapable = false → .selectCell ∈ (initiate c d).2) := by
  rw [(initiate_eq c d).2]
  refine ⟨fun k => ?_, fun k => ?_⟩ <;>
    exact List.mem_append_right _ (List.mem_append_right _ (by simp [nextSelection, h, k]))

/-! ## On selecting a cell (5.3.7.3) -/

/-- What triggered the re-establishment. -/
inductive Trigger where
  | radioLinkFailure
  | reconfigurationFailure
  | syncFailure
  /-- Failure of the reconfiguration with sync of an LTM cell switch, with the
  `ltm-NoSecurityChangeID` of the candidate. -/
  | ltmSyncFailure (candidateSecurityId : Option Nat)
  | mobilityFromNr (voiceFallback : Bool)
  | other
  deriving Repr, DecidableEq

structure CellCtx where
  base : Ctx
  trigger : Trigger := .radioLinkFailure
  t390Running : Bool := false
  relaySelectionOngoing : Bool := false
  /-- The `condReconfigId` for which the selected cell is a candidate with a
  stored `reconfigurationWithSync`, no `condExecutionCondPSCell` and, for
  `CondEventT1`, the leaving condition not fulfilled. -/
  condCandidate : Option Nat := none
  /-- The selected cell is an LTM candidate of the MCG: its identity and
  `ltm-NoSecurityChangeID`. -/
  ltmCandidate : Option (Nat × Option Nat) := none
  /-- The default L1 values of the physical layer specifications. -/
  l1Defaults : List (Nat × Nat) := []
  /-- The L1 parameters for which `SIB1` provides a value. -/
  l1FromSib1 : List Nat := []
  /-- `timeAlignmentTimerCommon` of `SIB1`. -/
  timeAlignmentCommon : Nat := 0

/-- The triggers for which the stored conditional reconfiguration applies. -/
def Trigger.allowsCondRecovery : Trigger → Bool
  | .radioLinkFailure | .syncFailure | .mobilityFromNr _ => true
  | _ => false

/-- LTM recovery is allowed when the keys need no change: no identity on either
side; or, after a radio link failure, the same as the stored one; or, after a
failed LTM switch, the same as that of the failed candidate. -/
@[req "REQ-38331-5.3.7.3-023" "REQ-38331-5.3.7.3-024"]
def keepsSecurity (t : Trigger) (cell stored : Option Nat) : Bool :=
  cell.isNone && stored.isNone ||
    match t with
    | .radioLinkFailure => cell.isSome && cell == stored
    | .ltmSyncFailure c => cell.isSome && cell == c
    | _ => false

/-- How the UE recovers on the selected cell. -/
inductive Recovery where
  | conditional (condReconfigId : Nat)
  | ltm (candidate : Nat)
  | request
  deriving Repr, DecidableEq

def recovery (c : CellCtx) (d : Config) : Recovery :=
  let ltm : Recovery := match c.ltmCandidate with
    | some (cand, sec) =>
      if c.base.attemptLtmSwitch && (c.trigger == .radioLinkFailure ||
            c.trigger matches .ltmSyncFailure _) &&
          keepsSecurity c.trigger sec d.ltm.noSecurityChangeId then .ltm cand
      else .request
    | none => .request
  match c.condCandidate with
  | some i =>
    if c.base.attemptCondReconfig && c.trigger.allowsCondRecovery then .conditional i else ltm
  | none => ltm

/-- Steps on every selected cell or relay: system information, and T390 with
the barring alleviation. -/
def onSelection (t390 : Bool) : List Out :=
  .ensureSystemInformation :: (if t390 then [.stopT390, .barringAlleviation] else [])

/-- The `measId`s whose reporting configuration is a `condTriggerConfig`. -/
def isCondTrigger (s : MeasCfg.VarMeas) (m : MeasCfg.MeasId) : Bool :=
  s.reports.any fun r => r.id == m.report && r.type == .condTrigger

/-- Remove the conditional measurement identities with their reporting
configurations, and the objects that only they use. -/
def removeCondMeas (s : MeasCfg.VarMeas) : MeasCfg.VarMeas :=
  let cond := s.measIds.filter (isCondTrigger s)
  let kept := s.dropWhere (isCondTrigger s)
  { kept with
    reports := s.reports.filter fun r => !cond.any (·.report == r.id),
    objects := s.objects.filter fun o =>
      !(cond.any (·.obj == o.id)) || kept.measIds.any (·.obj == o.id) }

/-- Entries of `VarConditionalReconfig`, LTM configuration, conditional
measurements and `servingSecurityCellSetId` go; SL-RLC0 is released. -/
def cleanUp : Stage :=
  Stage.then (fun d => ({ d with cond := { d.cond with entries := [] } }, [])) <|
  releaseLtm.then fun d =>
    ({ d with
        meas := removeCondMeas d.meas,
        cond := { d.cond with servingSecurityCellSetId := none } }, [.releaseSlRlc0])

/-- The defaults applied before the request is sent. -/
def defaults (c : CellCtx) : List Out :=
  [.defaultL1 (c.l1Defaults.filter fun d => !c.l1FromSib1.contains d.1), .defaultMac,
    .ccchConfiguration, .timeAlignmentTimerCommon c.timeAlignmentCommon, .sendRequest]

/-- Recovery by the request: the configuration kept for a conditional or LTM
attempt is released now, the conditional state cleaned, the defaults applied. -/
def requestRecovery (c : CellCtx) : Stage :=
  Stage.then (fun d => if c.base.attempts then
      ((releaseRadio c.base).then <| releaseAssistance.then (suspendBearers c.base.iabMt false)) d
    else (d, [])) <|
  cleanUp.then fun d => (d, defaults c)

/-- Selecting a suitable NR cell while T311 runs. -/
def onSelectedCell (c : CellCtx) : Stage :=
  Stage.then (fun d => (d, onSelection c.t390Running ++
    (if c.relaySelectionOngoing then [.stopRelaySelection] else []))) fun d =>
    match recovery c d with
    | .conditional i => (d, [.applyStoredReconfiguration i])
    | .ltm cand => (d, [.ltmCellSwitch cand])
    | .request => requestRecovery c d

/-! ### What the selection guarantees -/

/-- T390 is stopped, and so is the relay selection. -/
@[req "REQ-38331-5.3.7.3-004" "REQ-38331-5.3.7.3-006"]
theorem selection_steps (c : CellCtx) (d : Config) :
    .ensureSystemInformation ∈ (onSelectedCell c d).2 ∧
      (c.t390Running = true →
        .stopT390 ∈ (onSelectedCell c d).2 ∧ .barringAlleviation ∈ (onSelectedCell c d).2) ∧
      (c.relaySelectionOngoing = true → .stopRelaySelection ∈ (onSelectedCell c d).2) := by
  simp only [onSelectedCell, Stage.then, onSelection]
  refine ⟨by simp, fun h => ?_, fun h => ?_⟩ <;> simp [h]

/-- A candidate with a stored reconfiguration is applied; no request is sent. -/
theorem conditional_applies (c : CellCtx) (d : Config) (i : Nat)
    (h : recovery c d = .conditional i) :
    .applyStoredReconfiguration i ∈ (onSelectedCell c d).2 ∧
      (onSelectedCell c d).1 = d := by
  simp [onSelectedCell, Stage.then, h]

/-- A candidate that keeps security is switched to. -/
theorem ltm_switches (c : CellCtx) (d : Config) (cand : Nat) (h : recovery c d = .ltm cand) :
    .ltmCellSwitch cand ∈ (onSelectedCell c d).2 ∧ (onSelectedCell c d).1 = d := by
  simp [onSelectedCell, Stage.then, h]

/-- What the release on the selected cell leaves, when recovery was
configured. -/
private theorem requestRecovery_fields (c : CellCtx) (d : Config) (h : c.base.attempts = true) :
    (requestRecovery c d).1.spCell = false ∧ (requestRecovery c d).1.mcg.sCells = [] ∧
    (requestRecovery c d).1.csiLog = [] ∧ (requestRecovery c d).1.scgConfigured = false ∧
    (requestRecovery c d).1.other = release assistance d.other ∧
    (∀ s ∈ (requestRecovery c d).1.suspended.srbs, s ≠ 0) := by
  have radio : (releaseRadio c.base d).1.spCell = false ∧
      (releaseRadio c.base d).1.mcg.sCells = [] ∧ (releaseRadio c.base d).1.scgConfigured = false ∧
      (releaseRadio c.base d).1.other = d.other := by
    cases k : d.scgConfigured <;>
      simp [releaseRadio, Stage.then, lift, Reception.mrdcRelease, k]
  have key : ∀ x : Config, x.spCell = false → x.mcg.sCells = [] → x.scgConfigured = false →
      x.other = d.other →
      let r := (cleanUp.then fun d => (d, defaults c))
        (((releaseAssistance.then (suspendBearers c.base.iabMt false))) x).1
      r.1.spCell = false ∧ r.1.mcg.sCells = [] ∧ r.1.csiLog = [] ∧ r.1.scgConfigured = false ∧
      r.1.other = release assistance d.other ∧ (∀ s ∈ r.1.suspended.srbs, s ≠ 0) := by
    intro x h1 h2 h3 h4
    refine ⟨h1, h2, rfl, h3, congrArg (release assistance) h4, fun s hs => ?_⟩
    exact of_decide_eq_true (List.mem_filter.mp hs).2
  have e : (requestRecovery c d).1 = ((cleanUp.then fun d => (d, defaults c))
      (((releaseAssistance.then (suspendBearers c.base.iabMt false)))
        (releaseRadio c.base d).1).1).1 := by
    simp only [requestRecovery, Stage.then, h, ite_true]
  rw [e]
  exact key _ radio.1 radio.2.1 radio.2.2.1 radio.2.2.2

private theorem selected_released (c : CellCtx) (d : Config) (h : c.base.attempts = true)
    (hr : recovery c d = .request) {sub : Releases} (hs : ∀ p ∈ sub, p ∈ assistance) :
    Released (onSelectedCell c d).1.other sub := by
  have e : (onSelectedCell c d).1 = (requestRecovery c d).1 := by
    simp only [onSelectedCell, Stage.then, hr]
  rw [e, (requestRecovery_fields c d h).2.2.2.2.1]
  exact released_release hs _

/-- With recovery configured, the MAC, `spCellConfig` and the SCells are
released when the request is chosen. -/
@[req "REQ-38331-5.3.7.3-026" "REQ-38331-5.3.7.3-027" "REQ-38331-5.3.7.3-028"
  "REQ-38331-5.3.7.3-065"]
theorem selected_releases_radio (c : CellCtx) (d : Config) (h : c.base.attempts = true)
    (hr : recovery c d = .request) :
    .resetMac ∈ (onSelectedCell c d).2 ∧ (onSelectedCell c d).1.spCell = false ∧
      (onSelectedCell c d).1.mcg.sCells = [] ∧ (onSelectedCell c d).1.csiLog = [] := by
  have e : (onSelectedCell c d).1 = (requestRecovery c d).1 := by
    simp only [onSelectedCell, Stage.then, hr]
  obtain ⟨a, b, k, _⟩ := requestRecovery_fields c d h
  rw [e]
  refine ⟨?_, a, b, k⟩
  simp [onSelectedCell, Stage.then, hr, requestRecovery, h, releaseRadio]

/-- In MR-DC the MR-DC release is performed and leaves no SCG. -/
@[req "REQ-38331-5.3.7.3-031"]
theorem selected_releases_scg (c : CellCtx) (d : Config) (h : c.base.attempts = true)
    (hr : recovery c d = .request) (hs : d.scgConfigured = true) :
    (∀ o ∈ (Reception.mrdcRelease c.base.reception d).2,
        Out.reception o ∈ (onSelectedCell c d).2) ∧
      (onSelectedCell c d).1.scgConfigured = false := by
  have e : (onSelectedCell c d).1 = (requestRecovery c d).1 := by
    simp only [onSelectedCell, Stage.then, hr]
  refine ⟨fun o ho => ?_, by rw [e]; exact (requestRecovery_fields c d h).2.2.2.1⟩
  have m := releaseRadio_mrdc c.base d hs o ho
  simp only [onSelectedCell, Stage.then, hr, requestRecovery, h, ite_true]
  exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ m))

@[req "REQ-38331-5.3.7.3-029" "REQ-38331-5.3.7.3-030" "REQ-38331-5.3.7.3-032"
  "REQ-38331-5.3.7.3-033"]
theorem selected_releases_budget_to_bt (c : CellCtx) (d : Config) (h : c.base.attempts = true)
    (hr : recovery c d = .request) : Released (onSelectedCell c d).1.other budgetToBt :=
  selected_released c d h hr fun _ hp => by simp [assistance, hp]

@[req "REQ-38331-5.3.7.3-034" "REQ-38331-5.3.7.3-035" "REQ-38331-5.3.7.3-036"
  "REQ-38331-5.3.7.3-037"]
theorem selected_releases_names_to_bandwidth (c : CellCtx) (d : Config)
    (h : c.base.attempts = true) (hr : recovery c d = .request) :
    Released (onSelectedCell c d).1.other namesToBandwidth :=
  selected_released c d h hr fun _ hp => by simp [assistance, hp]

@[req "REQ-38331-5.3.7.3-038" "REQ-38331-5.3.7.3-039" "REQ-38331-5.3.7.3-040"
  "REQ-38331-5.3.7.3-041"]
theorem selected_releases_carriers_to_rlm (c : CellCtx) (d : Config)
    (h : c.base.attempts = true) (hr : recovery c d = .request) :
    Released (onSelectedCell c d).1.other carriersToRlm :=
  selected_released c d h hr fun _ hp => by simp [assistance, hp]

@[req "REQ-38331-5.3.7.3-042" "REQ-38331-5.3.7.3-043" "REQ-38331-5.3.7.3-044"
  "REQ-38331-5.3.7.3-045"]
theorem selected_releases_bfd_to_reference_time (c : CellCtx) (d : Config)
    (h : c.base.attempts = true) (hr : recovery c d = .request) :
    Released (onSelectedCell c d).1.other bfdToReferenceTime :=
  selected_released c d h hr fun _ hp => by simp [assistance, hp]

/-- Here the gap assistance comes after the SCG deactivation preference. -/
@[req "REQ-38331-5.3.7.3-046" "REQ-38331-5.3.7.3-047" "REQ-38331-5.3.7.3-049"
  "REQ-38331-5.3.7.3-050"]
theorem selected_releases_sidelink_to_musim (c : CellCtx) (d : Config)
    (h : c.base.attempts = true) (hr : recovery c d = .request) :
    Released (onSelectedCell c d).1.other sidelinkToMusim :=
  selected_released c d h hr fun _ hp => by simp [assistance, hp]

@[req "REQ-38331-5.3.7.3-048" "REQ-38331-5.3.7.3-051" "REQ-38331-5.3.7.3-052"
  "REQ-38331-5.3.7.3-054"]
theorem selected_releases_musim_to_scg (c : CellCtx) (d : Config)
    (h : c.base.attempts = true) (hr : recovery c d = .request) :
    Released (onSelectedCell c d).1.other musimToScg :=
  selected_released c d h hr fun _ hp => by simp [assistance, hp]

@[req "REQ-38331-5.3.7.3-053" "REQ-38331-5.3.7.3-055" "REQ-38331-5.3.7.3-056"
  "REQ-38331-5.3.7.3-057"]
theorem selected_releases_delay_to_fr22 (c : CellCtx) (d : Config)
    (h : c.base.attempts = true) (hr : recovery c d = .request) :
    Released (onSelectedCell c d).1.other delayToFr22 :=
  selected_released c d h hr fun _ hp => by simp [assistance, hp]

@[req "REQ-38331-5.3.7.3-058" "REQ-38331-5.3.7.3-059" "REQ-38331-5.3.7.3-060"
  "REQ-38331-5.3.7.3-061"]
theorem selected_releases_offset_to_traffic (c : CellCtx) (d : Config)
    (h : c.base.attempts = true) (hr : recovery c d = .request) :
    Released (onSelectedCell c d).1.other offsetToTraffic :=
  selected_released c d h hr fun _ hp => by simp [assistance, hp]

@[req "REQ-38331-5.3.7.3-062" "REQ-38331-5.3.7.3-063" "REQ-38331-5.3.7.3-064"]
theorem selected_releases_gap_to_logging (c : CellCtx) (d : Config)
    (h : c.base.attempts = true) (hr : recovery c d = .request) :
    Released (onSelectedCell c d).1.other gapToLogging :=
  selected_released c d h hr fun _ hp => by simp [assistance, hp]

@[req "REQ-38331-5.3.7.3-066" "REQ-38331-5.3.7.3-067" "REQ-38331-5.3.7.3-068"
  "REQ-38331-5.3.7.3-069"]
theorem selected_releases_applicability (c : CellCtx) (d : Config)
    (h : c.base.attempts = true) (hr : recovery c d = .request) :
    Released (onSelectedCell c d).1.other applicabilityToSweeping :=
  selected_released c d h hr fun _ hp => by simp [assistance, hp]

/-- The bearers except SRB0 and the BH RLC channels of an IAB-MT are
suspended. -/
@[req "REQ-38331-5.3.7.3-070"]
theorem selected_suspends (c : CellCtx) (d : Config) (h : c.base.attempts = true)
    (hr : recovery c d = .request) :
    Suspends c.base.iabMt false (onSelectedCell c d).1.suspended
      (releaseAssistance (releaseRadio c.base d).1).1 := by
  have e : (onSelectedCell c d).1.suspended
      = (suspendBearers c.base.iabMt false
          (releaseAssistance (releaseRadio c.base d).1).1).1.suspended := by
    simp only [onSelectedCell, Stage.then, hr, requestRecovery, h, ite_true]
    rfl
  rw [e]
  exact suspendBearers_suspends ..

/-- Conditional entries, both LTM configurations and the serving security cell
set are gone whenever the request is used. -/
theorem cleanUp_clears (d : Config) :
    (cleanUp d).1.cond.entries = [] ∧ (cleanUp d).1.ltm.candidates = [] ∧
      (cleanUp d).1.cond.servingSecurityCellSetId = none ∧ .releaseSlRlc0 ∈ (cleanUp d).2 := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  simp [cleanUp, Stage.then]

/-- No conditional measurement identity remains. -/
theorem cond_measIds_removed (s : MeasCfg.VarMeas) :
    ∀ m ∈ (removeCondMeas s).measIds, isCondTrigger s m = false := fun m h =>
  (MeasCfg.mem_dropWhere s (isCondTrigger s) m h).2

/-- The reporting configuration of a conditional identity is removed. -/
theorem cond_reports_removed (s : MeasCfg.VarMeas) (m : MeasCfg.MeasId) (hm : m ∈ s.measIds)
    (h : isCondTrigger s m = true) : ∀ r ∈ (removeCondMeas s).reports, r.id ≠ m.report := by
  intro r hr he
  have hf := (List.mem_filter.mp hr).2
  have : (s.measIds.filter (isCondTrigger s)).any (·.report == r.id) = true :=
    List.any_eq_true.mpr ⟨m, List.mem_filter.mpr ⟨hm, h⟩, by simp [he]⟩
  simp [this] at hf

/-- An object used by conditional identities only is removed; one that another
identity uses stays. -/
theorem cond_only_objects_removed (s : MeasCfg.VarMeas) (o : MeasCfg.MeasObject)
    (ho : o ∈ s.objects) :
    o ∈ (removeCondMeas s).objects ↔
      (∀ m ∈ s.measIds, m.obj = o.id → isCondTrigger s m = false) ∨
        ∃ m ∈ (removeCondMeas s).measIds, m.obj = o.id := by
  simp only [removeCondMeas, List.mem_filter, ho, true_and, Bool.or_eq_true,
    Bool.not_eq_true', List.any_eq_false, List.any_eq_true, beq_iff_eq]
  refine or_congr ⟨fun h m hm he => ?_, fun h m hm he => ?_⟩ Iff.rfl
  · cases k : isCondTrigger s m
    · rfl
    · exact absurd he (h m ⟨hm, k⟩)
  · exact absurd hm.2 (by rw [h m hm.1 he]; simp)

/-- What using the request leaves of the conditional entries, the serving
security cell set, the LTM configurations and the measurements. -/
private theorem selected_request (c : CellCtx) (d : Config) (hr : recovery c d = .request) :
    (onSelectedCell c d).1.cond.entries = [] ∧
      (onSelectedCell c d).1.cond.servingSecurityCellSetId = none ∧
      (onSelectedCell c d).1.ltm = (Ltm.releaseConfiguration false d.ltm).1 ∧
      (onSelectedCell c d).1.scgLtm = (Ltm.releaseConfiguration true d.scgLtm).1 ∧
      (onSelectedCell c d).1.meas = removeCondMeas d.meas ∧
      .releaseSlRlc0 ∈ (onSelectedCell c d).2 := by
  have e : (onSelectedCell c d).1 = (requestRecovery c d).1 := by
    simp only [onSelectedCell, Stage.then, hr]
  have o : .releaseSlRlc0 ∈ (onSelectedCell c d).2 := by
    simp [onSelectedCell, Stage.then, hr, requestRecovery, cleanUp]
  rw [e]
  refine ⟨?_, ?_, ?_, ?_, ?_, o⟩ <;>
    cases h : c.base.attempts <;> cases k : d.scgConfigured <;>
    simp [requestRecovery, Stage.then, h, k, releaseRadio, lift, Reception.mrdcRelease,
      releaseAssistance, suspendBearers, cleanUp, releaseLtm, Reception.ltmRelease,
      Reception.ltmReleaseScg]

/-- Using the request removes the entries of `VarConditionalReconfig` and the
serving security cell set and releases the PC5 RLC entity of SL-RLC0. -/
@[req "REQ-38331-5.3.7.3-071" "REQ-38331-5.3.7.3-076" "REQ-38331-5.3.7.3-077"]
theorem selected_clears (c : CellCtx) (d : Config) (hr : recovery c d = .request) :
    (onSelectedCell c d).1.cond.entries = [] ∧
      (onSelectedCell c d).1.cond.servingSecurityCellSetId = none ∧
      .releaseSlRlc0 ∈ (onSelectedCell c d).2 :=
  have k := selected_request c d hr
  ⟨k.1, k.2.1, k.2.2.2.2.2⟩

/-- Using the request performs the LTM configuration release procedure for the
MCG and for the SCG. -/
@[req "REQ-38331-5.3.7.3-072"]
theorem selected_releases_ltm (c : CellCtx) (d : Config) (hr : recovery c d = .request) :
    (onSelectedCell c d).1.ltm = (Ltm.releaseConfiguration false d.ltm).1 ∧
      (onSelectedCell c d).1.scgLtm = (Ltm.releaseConfiguration true d.scgLtm).1 :=
  have k := selected_request c d hr
  ⟨k.2.2.1, k.2.2.2.1⟩

/-- Using the request removes the reporting configuration of every conditional
identity. -/
@[req "REQ-38331-5.3.7.3-073"]
theorem selected_removes_cond_reports (c : CellCtx) (d : Config) (hr : recovery c d = .request)
    (m : MeasCfg.MeasId) (hm : m ∈ d.meas.measIds) (h : isCondTrigger d.meas m = true) :
    ∀ r ∈ (onSelectedCell c d).1.meas.reports, r.id ≠ m.report := by
  rw [(selected_request c d hr).2.2.2.2.1]
  exact cond_reports_removed _ m hm h

/-- Using the request removes the objects that only conditional identities use
and keeps those that another identity uses. -/
@[req "REQ-38331-5.3.7.3-074"]
theorem selected_removes_cond_objects (c : CellCtx) (d : Config) (hr : recovery c d = .request)
    (o : MeasCfg.MeasObject) (ho : o ∈ d.meas.objects) :
    o ∈ (onSelectedCell c d).1.meas.objects ↔
      (∀ m ∈ d.meas.measIds, m.obj = o.id → isCondTrigger d.meas m = false) ∨
        ∃ m ∈ (onSelectedCell c d).1.meas.measIds, m.obj = o.id := by
  rw [(selected_request c d hr).2.2.2.2.1]
  exact cond_only_objects_removed _ o ho

/-- Using the request removes every conditional measurement identity. -/
@[req "REQ-38331-5.3.7.3-075"]
theorem selected_removes_cond_measIds (c : CellCtx) (d : Config) (hr : recovery c d = .request) :
    ∀ m ∈ (onSelectedCell c d).1.meas.measIds, isCondTrigger d.meas m = false := by
  rw [(selected_request c d hr).2.2.2.2.1]
  exact cond_measIds_removed _

/-- Removing the conditional identities again changes nothing. -/
theorem removeCondMeas_idem (s : MeasCfg.VarMeas) :
    removeCondMeas (removeCondMeas s) = removeCondMeas s := by
  have none_left : ∀ m ∈ (removeCondMeas s).measIds, isCondTrigger (removeCondMeas s) m = false := by
    intro m hm
    have h := (MeasCfg.mem_dropWhere s (isCondTrigger s) m hm).2
    refine List.any_eq_false.mpr fun r hr => ?_
    exact List.any_eq_false.mp h r (List.mem_filter.mp hr).1
  have e1 : (removeCondMeas s).measIds.filter (isCondTrigger (removeCondMeas s)) = [] :=
    List.filter_eq_nil_iff.mpr fun m hm => by simp [none_left m hm]
  have e2 : (removeCondMeas s).dropWhere (isCondTrigger (removeCondMeas s)) = removeCondMeas s := by
    have i : (removeCondMeas s).idsWhere (isCondTrigger (removeCondMeas s)) = [] := by
      rw [MeasCfg.VarMeas.idsWhere, e1, List.map_nil]
    have t : ∀ n : List Nat, n.filter (fun i => !([] : List Nat).contains i) = n :=
      fun n => List.filter_eq_self.mpr fun _ _ => rfl
    unfold MeasCfg.VarMeas.dropWhere MeasCfg.VarMeas.forget
    have v : ∀ n : List (Nat × MeasCfg.MeasTimer),
        n.filter (fun x => !([] : List Nat).contains x.1) = n :=
      fun n => List.filter_eq_self.mpr fun _ _ => rfl
    have w : ∀ n : List MeasCfg.MeasId,
        n.filter (fun x => !([] : List Nat).contains x.id) = n :=
      fun n => List.filter_eq_self.mpr fun _ _ => rfl
    simp only [i, t, v, w]
  generalize hs : removeCondMeas s = x at e1 e2 ⊢
  unfold removeCondMeas
  dsimp only
  rw [e1, e2]
  cases x
  congr 1 <;> exact List.filter_eq_self.mpr fun _ _ => rfl

theorem removeCondMeas_wf (s : MeasCfg.VarMeas) (h : s.Wf) : (removeCondMeas s).Wf := by
  have kept : ∀ m ∈ (removeCondMeas s).measIds, m ∈ s.measIds ∧ isCondTrigger s m = false :=
    fun m hm => MeasCfg.mem_dropWhere s _ m hm
  have sub : ∀ i ∈ (s.dropWhere (isCondTrigger s)).reportList,
      ∃ m ∈ (s.dropWhere (isCondTrigger s)).measIds, m.id = i := by
    intro i hi
    obtain ⟨hr, hn⟩ := List.mem_filter.mp hi
    obtain ⟨m, hm, rfl⟩ := h.entry i hr
    exact ⟨m, List.mem_filter.mpr ⟨hm, hn⟩, rfl⟩
  have tim : ∀ t ∈ (s.dropWhere (isCondTrigger s)).timers,
      ∃ m ∈ (s.dropWhere (isCondTrigger s)).measIds, m.id = t.1 := by
    intro t ht
    obtain ⟨hr, hn⟩ := List.mem_filter.mp ht
    obtain ⟨m, hm, he⟩ := h.timer t hr
    exact ⟨m, List.mem_filter.mpr ⟨hm, by rw [he]; exact hn⟩, he⟩
  refine ⟨fun m hm => ?_, fun m hm => ?_, sub, tim⟩
  · obtain ⟨hs, _⟩ := kept m hm
    obtain ⟨o, ho, he⟩ := h.obj m hs
    refine ⟨o, List.mem_filter.mpr ⟨ho, ?_⟩, he⟩
    refine Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr ⟨m, hm, ?_⟩))
    simp [he]
  · obtain ⟨hs, hc⟩ := kept m hm
    obtain ⟨r, hr, he⟩ := h.report m hs
    refine ⟨r, List.mem_filter.mpr ⟨hr, ?_⟩, he⟩
    cases k : (s.measIds.filter (isCondTrigger s)).any (·.report == r.id)
    · rfl
    · obtain ⟨m', hm', e⟩ := List.any_eq_true.mp k
      obtain ⟨_, hc'⟩ := List.mem_filter.mp hm'
      have : isCondTrigger s m = true := by
        have e' : m'.report = m.report := (beq_iff_eq.mp e).trans he
        simpa [isCondTrigger, e'] using hc'
      simp [hc] at this

/-- When the request is used, the defaults are applied and it is sent. -/
@[req "REQ-38331-5.3.7.3-079" "REQ-38331-5.3.7.3-080" "REQ-38331-5.3.7.3-081"
  "REQ-38331-5.3.7.3-082"]
theorem request_applies_defaults (c : CellCtx) (d : Config) (hr : recovery c d = .request) :
    .defaultL1 (c.l1Defaults.filter fun p => !c.l1FromSib1.contains p.1)
        ∈ (onSelectedCell c d).2 ∧
      .defaultMac ∈ (onSelectedCell c d).2 ∧ .ccchConfiguration ∈ (onSelectedCell c d).2 ∧
      .timeAlignmentTimerCommon c.timeAlignmentCommon ∈ (onSelectedCell c d).2 := by
  simp [onSelectedCell, Stage.then, hr, requestRecovery, defaults]

theorem request_is_sent (c : CellCtx) (d : Config) (hr : recovery c d = .request) :
    .sendRequest ∈ (onSelectedCell c d).2 := by
  simp [onSelectedCell, Stage.then, hr, requestRecovery, defaults]

/-! ## On selecting a relay (5.3.7.3a) -/

/-- Selecting a suitable L2 U2N Relay UE while T311 runs. -/
def onSelectedRelay (newRelay t390 cellSelectionOngoing : Bool) : Stage := fun d =>
  ({ d with srapRemote := true },
    (if newRelay then [.triggerPc5Establishment] else []) ++ onSelection t390 ++
      (if cellSelectionOngoing then [.stopCellSelection] else []) ++
      [.stopT311, .startT301, .releaseSrb0Rlc] ++ (if d.srapRemote then [] else [.establishSrap]) ++
      [.applySlRlc0, .applySrb0SdapPdcp, .sendRequest])

@[req "REQ-38331-5.3.7.3-011" "REQ-38331-5.3.7.3-014"]
theorem relay_selection_steps (n t s : Bool) (d : Config) :
    (.triggerPc5Establishment ∈ (onSelectedRelay n t s d).2 ↔ n = true) ∧
      .ensureSystemInformation ∈ (onSelectedRelay n t s d).2 ∧
      (t = true → .stopT390 ∈ (onSelectedRelay n t s d).2 ∧
        .barringAlleviation ∈ (onSelectedRelay n t s d).2) := by
  cases n <;> cases t <;> cases s <;> cases h : d.srapRemote <;>
    simp [onSelectedRelay, onSelection, h]

@[req "REQ-38331-5.3.7.3-016"]
theorem relay_setup (n t : Bool) (d : Config) :
    .stopCellSelection ∈ (onSelectedRelay n t true d).2 ∧
      .releaseSrb0Rlc ∈ (onSelectedRelay n t true d).2 ∧
      (.establishSrap ∈ (onSelectedRelay n t true d).2 ↔ d.srapRemote = false) ∧
      .applySlRlc0 ∈ (onSelectedRelay n t true d).2 := by
  cases n <;> cases t <;> cases h : d.srapRemote <;> simp [onSelectedRelay, onSelection, h]

/-- On selecting a relay the RLC entity of SRB0 is released, a SRAP entity
established if there is none and the configuration of SL-RLC0 applied. -/
@[req "REQ-38331-5.3.7.3-018" "REQ-38331-5.3.7.3-019" "REQ-38331-5.3.7.3-020"]
theorem relay_srb0 (n t s : Bool) (d : Config) :
    .releaseSrb0Rlc ∈ (onSelectedRelay n t s d).2 ∧
      (.establishSrap ∈ (onSelectedRelay n t s d).2 ↔ d.srapRemote = false) ∧
      .applySlRlc0 ∈ (onSelectedRelay n t s d).2 := by
  cases n <;> cases t <;> cases s <;> cases h : d.srapRemote <;>
    simp [onSelectedRelay, onSelection, h]

/-- The relay recovery stops T311 and starts T301. -/
@[req "REQ-38331-5.3.7.3-013" "REQ-38331-5.3.7.3-017"]
theorem relay_timers (n t s : Bool) (d : Config) :
    .stopT311 ∈ (onSelectedRelay n t s d).2 ∧ .startT301 ∈ (onSelectedRelay n t s d).2 := by
  simp [onSelectedRelay]

@[req "REQ-38331-5.3.7.3-021"]
theorem relay_request (n t s : Bool) (d : Config) :
    .applySrb0SdapPdcp ∈ (onSelectedRelay n t s d).2 ∧
      .sendRequest ∈ (onSelectedRelay n t s d).2 := by
  simp [onSelectedRelay]

/-! ## The request (5.3.7.4) -/

inductive Cause where
  | reconfigurationFailure
  | handoverFailure
  | otherFailure
  deriving Repr, DecidableEq

@[req "REQ-38331-5.3.7.4-008" "REQ-38331-5.3.7.4-009" "REQ-38331-5.3.7.4-010"]
def causeOf : Trigger → Cause
  | .reconfigurationFailure => .reconfigurationFailure
  | .syncFailure | .ltmSyncFailure _ | .mobilityFromNr _ => .handoverFailure
  | .radioLinkFailure | .other => .otherFailure

/-- Whether the cell is recorded as `reestablishmentCellId` in
`VarRLF-Report`. -/
def recordsCell : Trigger → Bool
  | .radioLinkFailure | .syncFailure | .ltmSyncFailure _ => true
  | .mobilityFromNr voiceFallback => voiceFallback
  | _ => false

@[req "REQ-38331-5.3.7.4-002"]
def recordCell (t : Trigger) (cell : Nat) (d : Config) : Config :=
  if recordsCell t then
    { d with rlfReport := { d.rlfReport with reestablishmentCellId := some cell } }
  else d

/-- The source PCell is used after reconfiguration with sync or mobility from
NR failure. -/
def usesSource : Trigger → Bool
  | .syncFailure | .ltmSyncFailure _ | .mobilityFromNr _ => true
  | _ => false

/-- A PCell as the identity of the request sees it. -/
structure PCell where
  cRnti : Nat
  physCellId : Nat
  /-- `KRRCint` and the integrity protection algorithm in use there. -/
  krrcInt : Nat
  integrityAlgorithm : Nat
  deriving Repr, DecidableEq

structure Request where
  cRnti : Nat
  physCellId : Nat
  shortMacI : Nat
  cause : Cause
  deriving Repr, DecidableEq

/-- The padding of `VarShortMAC-Input` to a multiple of 8 bits. -/
@[req "REQ-38331-5.3.7.4-005"]
def shortMacInput (encoded : List Bool) : List Bool :=
  encoded ++ List.replicate ((8 - encoded.length % 8) % 8) false

theorem short_mac_input_octets (e : List Bool) : (shortMacInput e).length % 8 = 0 := by
  simp only [shortMacInput, List.length_append, List.length_replicate]
  omega

/-- The integrity algorithm: key, algorithm, input, COUNT, BEARER and
DIRECTION to the MAC-I. -/
abbrev Mac := Nat → Nat → List Bool → Nat → Nat → Nat → Nat

/-- The content of `RRCReestablishmentRequest`: identity and keys of the source
PCell or of the PCell of the failure, `shortMAC-I` the 16 least significant bits
of the MAC-I over `VarShortMAC-Input` with COUNT, BEARER and DIRECTION all
ones. -/
@[req "REQ-38331-5.3.7.4-003" "REQ-38331-5.3.7.4-004" "REQ-38331-5.3.7.4-006"
  "REQ-38331-5.3.7.4-007"]
def request (mac : Mac) (t : Trigger) (source trigger : PCell) (encoded : List Bool) : Request :=
  let cell := if usesSource t then source else trigger
  { cRnti := cell.cRnti, physCellId := cell.physCellId,
    shortMacI := mac cell.krrcInt cell.integrityAlgorithm (shortMacInput encoded)
      (2 ^ 32 - 1) (2 ^ 5 - 1) 1 % 2 ^ 16,
    cause := causeOf t }

theorem short_mac_is_16_bits (mac : Mac) (t : Trigger) (s c : PCell) (e : List Bool) :
    (request mac t s c e).shortMacI < 2 ^ 16 := Nat.mod_lt _ (by decide)

/-- PDCP of SRB1 is re-established, the default configurations applied, security
suspended, SRB1 resumed, the TA report started when asked and supported, and the
request submitted. -/
def resumeSrb1 (l2Remote taEnabled taSupported : Bool) : Stage := fun d =>
  ({ d with suspended := { d.suspended with srbs := d.suspended.srbs.filter (· ≠ 1) } },
    .reestablishSrb1Pdcp ::
      (if l2Remote then [.establishSlRlcSrb1, .defaultSlRlc1, .defaultSrb1Pdcp, .defaultSrap]
       else [.reestablishSrb1Rlc, .defaultSrb1]) ++
      [.suspendSrb1Security, .resumeSrb1] ++
      (if taEnabled && taSupported then [.taReport] else []) ++ [.submitRequest])

/-- PDCP of SRB1 is re-established on every UE. -/
@[req "REQ-38331-5.3.7.4-011"]
theorem srb1_pdcp_reestablished (l2Remote a b : Bool) (d : Config) :
    .reestablishSrb1Pdcp ∈ (resumeSrb1 l2Remote a b d).2 := by
  cases l2Remote <;> cases a <;> cases b <;> simp [resumeSrb1]

@[req "REQ-38331-5.3.7.4-012" "REQ-38331-5.3.7.4-013"
  "REQ-38331-5.3.7.4-014"]
theorem srb1_remote (a b : Bool) (d : Config) :
    let o := (resumeSrb1 true a b d).2
    .reestablishSrb1Pdcp ∈ o ∧ .establishSlRlcSrb1 ∈ o ∧ .defaultSlRlc1 ∈ o ∧
      .defaultSrb1Pdcp ∈ o := by
  cases a <;> cases b <;> simp [resumeSrb1]

@[req "REQ-38331-5.3.7.4-015" "REQ-38331-5.3.7.4-016" "REQ-38331-5.3.7.4-017"]
theorem srb1_defaults (a b : Bool) (d : Config) :
    .defaultSrap ∈ (resumeSrb1 true a b d).2 ∧
      .reestablishSrb1Rlc ∈ (resumeSrb1 false a b d).2 ∧
      .defaultSrb1 ∈ (resumeSrb1 false a b d).2 := by
  cases a <;> cases b <;> simp [resumeSrb1]

@[req "REQ-38331-5.3.7.4-018" "REQ-38331-5.3.7.4-019" "REQ-38331-5.3.7.4-020"
  "REQ-38331-5.3.7.4-021"]
theorem srb1_resumed_and_submitted (r a b : Bool) (d : Config) :
    let o := (resumeSrb1 r a b d)
    .suspendSrb1Security ∈ o.2 ∧ (1 : Fin 7) ∉ o.1.suspended.srbs ∧
      (.taReport ∈ o.2 ↔ a = true ∧ b = true) ∧ o.2.getLast? = some .submitRequest := by
  cases r <;> cases a <;> cases b <;> simp [resumeSrb1]

/-- Recovering on the selected cell by the request initiates the transmission of
`RRCReestablishmentRequest` in accordance with 5.3.7.4: the message is built and
SRB1 prepared. -/
@[req "REQ-38331-5.3.7.3-083"]
def requestOnSelectedCell (mac : Mac) (c : CellCtx) (source trigger : PCell)
    (encoded : List Bool) (l2Remote taEnabled taSupported : Bool) (d : Config) :
    Option (Request × Step) :=
  if recovery c d = .request then
    some (request mac c.trigger source trigger encoded,
      resumeSrb1 l2Remote taEnabled taSupported (onSelectedCell c d).1)
  else none

/-- Recovering on the selected relay initiates the transmission of the request
in accordance with 5.3.7.4, as an L2 U2N Remote UE. -/
@[req "REQ-38331-5.3.7.3-022"]
def requestOnSelectedRelay (mac : Mac) (t : Trigger) (source trigger : PCell)
    (encoded : List Bool) (newRelay t390 cellSelectionOngoing taEnabled taSupported : Bool)
    (d : Config) : Request × Step :=
  (request mac t source trigger encoded,
    resumeSrb1 true taEnabled taSupported
      (onSelectedRelay newRelay t390 cellSelectionOngoing d).1)

/-! ## The answer (5.3.7.5) -/

structure AnswerCtx where
  /-- `nextHopChainingCount` of the received message. -/
  ncc : Nat
  /-- The received `sl-L2RemoteUE-Config`. -/
  remote : Option (Option RelayConfig.RemoteConfig) := none
  rplmn : Nat := 0

/-- The keys: `KgNB` from the current one or NH, then the RRC and UP keys with
the previously configured algorithms. -/
def keyUpdate (ncc : Nat) : List KeyUpdate.Action :=
  [.deriveKgNBFromKgNBOrNh ncc, .storeNcc ncc, .derive .rrcEnc .current,
    .derive .upEnc .current, .derive .rrcInt .current, .derive .upInt .current]

/-- The accepted `RRCReestablishment` (a failed integrity check is handled by
the UE machine): keys, verification, resumption of integrity protection and
ciphering on SRB1 before anything is sent, release of the measurement, MUSIM and
FR2 uplink gaps, the remote UE configuration, and the application layer
configurations outside the RPLMN. -/
def onAnswer (c : AnswerCtx) : Stage :=
  Stage.then (fun d => (d, .currentCellIsPcell :: (keyUpdate c.ncc).map .key ++
    [.verifyIntegrity, .resumeSrb1Integrity, .resumeSrb1Ciphering])) <|
  Stage.then (fun d => ({ d with
      measSettings := { d.measSettings with gaps := none }, musimGap := none,
      ulGapFr2 := none }, [])) <|
  Stage.then (fun d => match c.remote with
    | some r => ({ d with remoteUeConfig := r.isSome, srapRemote := d.srapRemote ||
        (r.any (·.srapConfig)) }, (RelayConfig.remoteConfig d.srapRemote false r).map .relayRemote)
    | none => (d, [])) <|
  fun d =>
    let a := ReconfigContent.releaseOutsidePlmn c.rplmn d.app
    ({ d with app := a }, (a.released.drop d.app.released.length).map .upperReleaseAppLayer)

@[req "REQ-38331-5.3.7.5-003" "REQ-38331-5.3.7.5-004" "REQ-38331-5.3.7.5-006"
  "REQ-38331-5.3.7.5-007"]
theorem answer_updates_keys (c : AnswerCtx) (d : Config) :
    .currentCellIsPcell ∈ (onAnswer c d).2 ∧
      .key (.deriveKgNBFromKgNBOrNh c.ncc) ∈ (onAnswer c d).2 ∧
      .key (.derive .rrcEnc .current) ∈ (onAnswer c d).2 ∧
      .key (.derive .upEnc .current) ∈ (onAnswer c d).2 ∧
      .key (.derive .rrcInt .current) ∈ (onAnswer c d).2 ∧
      .key (.derive .upInt .current) ∈ (onAnswer c d).2 := by
  simp [onAnswer, Stage.then, keyUpdate]

/-- The answer is verified, then integrity protection and ciphering resume on
SRB1 before the other steps. -/
@[req "REQ-38331-5.3.7.5-008" "REQ-38331-5.3.7.5-010" "REQ-38331-5.3.7.5-011"]
theorem answer_resumes_security (c : AnswerCtx) (d : Config) :
    ∃ post, (onAnswer c d).2 = .currentCellIsPcell :: (keyUpdate c.ncc).map .key ++
      [.verifyIntegrity, .resumeSrb1Integrity, .resumeSrb1Ciphering] ++ post := by
  exact ⟨_, rfl⟩

@[req "REQ-38331-5.3.7.5-012" "REQ-38331-5.3.7.5-013" "REQ-38331-5.3.7.5-014"]
theorem answer_releases_gaps (c : AnswerCtx) (d : Config) :
    (onAnswer c d).1.measSettings.gaps = none ∧ (onAnswer c d).1.musimGap = none ∧
      (onAnswer c d).1.ulGapFr2 = none := by
  simp only [onAnswer, Stage.then]
  cases c.remote <;> simp

@[req "REQ-38331-5.3.7.5-015"]
theorem answer_configures_remote (c : AnswerCtx) (d : Config)
    (r : Option RelayConfig.RemoteConfig) (h : c.remote = some r) :
    (onAnswer c d).1.remoteUeConfig = r.isSome ∧
      ∀ a ∈ RelayConfig.remoteConfig d.srapRemote false r, .relayRemote a ∈ (onAnswer c d).2 := by
  refine ⟨by simp [onAnswer, Stage.then, h], fun a ha => ?_⟩
  simp [onAnswer, Stage.then, h, ha]

/-- Application layer configurations for idle and inactive whose PLMN list does
not contain the RPLMN are released, with their pending reports. -/
@[req "REQ-38331-5.3.7.5-016" "REQ-38331-5.3.7.5-017" "REQ-38331-5.3.7.5-018"
  "REQ-38331-5.3.7.5-019"]
theorem answer_releases_app_layer (c : AnswerCtx) (d : Config) (a : ReconfigContent.AppConfig)
    (ha : a ∈ d.app.configs) (hi : a.idleInactive = true)
    (hp : c.rplmn ∉ a.plmns) :
    .upperReleaseAppLayer a.id ∈ (onAnswer c d).2 ∧ a ∉ (onAnswer c d).1.app.configs ∧
      (∀ r ∈ (onAnswer c d).1.app.pending, r.1 ≠ a.id) ∧
      a.id ∈ (onAnswer c d).1.app.released := by
  have e : (onAnswer c d).1.app = ReconfigContent.releaseOutsidePlmn c.rplmn d.app := by
    simp only [onAnswer, Stage.then]
    cases c.remote <;> rfl
  have gone : a.id ∈ (d.app.configs.filter fun x =>
      x.idleInactive && !x.plmns.contains c.rplmn).map (·.id) :=
    List.mem_map_of_mem (List.mem_filter.mpr ⟨ha, by simp [hi, hp]⟩)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : a.id ∈ (ReconfigContent.releaseOutsidePlmn c.rplmn d.app).released.drop
        d.app.released.length := by
      simp only [ReconfigContent.releaseOutsidePlmn, ReconfigContent.releaseApp,
        List.drop_left]
      exact gone
    simp only [onAnswer, Stage.then]
    refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ ?_))
    cases c.remote <;> exact List.mem_map_of_mem this
  · rw [e]
    intro h
    have := (List.mem_filter.mp h).2
    simp [hi, hp] at this
  · rw [e]
    intro r hr k
    have := (List.mem_filter.mp hr).2
    rw [k] at this
    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at this
    exact this gone
  · rw [e]
    exact List.mem_append_right _ gone

/-! ### The content of `RRCReestablishmentComplete` -/

/-- A report variable with the PLMNs and SNPNs it was collected for. -/
structure Report where
  plmns : List Nat := []
  snpns : List Nat := []
  deriving Repr, DecidableEq

/-- The report belongs to the registered network. -/
def Report.matches (r : Report) (rplmn : Nat) (snpn : Option Nat) : Bool :=
  r.plmns.contains rplmn || snpn.any r.snpns.contains

/-- A stored application layer measurement configuration. -/
structure StoredApp where
  /-- `appLayerIdleInactiveConfig` is configured. -/
  idleInactive : Bool
  transmittedSinceConnected : Bool
  deriving Repr, DecidableEq

/-- `VarLogMeasReport`. -/
structure LogReport extends Report where
  /-- There are logged measurements. -/
  entries : Bool := false
  bluetooth : Bool := false
  wlan : Bool := false
  signallingType : Bool := false
  deriving Repr, DecidableEq

structure Stored where
  log : LogReport := {}
  /-- The LTE `VarLogMeasReport` has `sigLoggedMeasType` and entries. -/
  lteSignallingType : Bool := false
  lteEntries : Bool := false
  /-- The UE supports the override protection for inter-RAT logged MDT. -/
  overrideProtection : Bool := false
  t330Running : Bool := false
  connEstFail : List Report := []
  multipleCef : Bool := false
  rlf : Option Report := none
  lteRlf : Option Report := none
  crossRatRlf : Bool := false
  successHo : Option Report := none
  successPsCell : Option Report := none
  flightPath : Bool := false
  appConfigs : List StoredApp := []

structure Completion where
  logMeas : Bool
  logMeasBt : Bool
  logMeasWlan : Bool
  sigLogMeasConfig : Option Bool
  connEstFail : Bool
  rlfInfo : Bool
  successHo : Bool
  successPsCell : Bool
  flightPath : Bool
  appLayerReports : Bool
  deriving Repr, DecidableEq

def completion (rplmn : Nat) (snpn : Option Nat) (s : Stored) : Completion :=
  let log := s.log.entries && s.log.toReport.matches rplmn snpn
  { logMeas := log,
    logMeasBt := log && s.log.bluetooth,
    logMeasWlan := log && s.log.wlan,
    sigLogMeasConfig :=
      if s.log.signallingType || (s.overrideProtection && s.lteSignallingType) then
        if s.t330Running then some true
        else if s.log.entries || s.lteEntries then some false else none
      else none,
    connEstFail := s.connEstFail.any fun r =>
      r.plmns.contains rplmn || s.multipleCef && snpn.any r.snpns.contains,
    rlfInfo := s.rlf.any (·.matches rplmn snpn) ||
      (s.crossRatRlf && s.lteRlf.any (·.plmns.contains rplmn)),
    successHo := s.successHo.any (·.matches rplmn snpn),
    successPsCell := s.successPsCell.any (·.matches rplmn snpn),
    flightPath := s.flightPath,
    appLayerReports := s.appConfigs.any fun a => a.idleInactive && !a.transmittedSinceConnected }

@[req "REQ-38331-5.3.7.5-020" "REQ-38331-5.3.7.5-021" "REQ-38331-5.3.7.5-022"]
theorem completion_log (p : Nat) (n : Option Nat) (s : Stored) :
    ((completion p n s).logMeas = true ↔
      s.log.entries = true ∧ s.log.toReport.matches p n = true) ∧
    ((completion p n s).logMeasBt = true ↔
      (completion p n s).logMeas = true ∧ s.log.bluetooth = true) ∧
    ((completion p n s).logMeasWlan = true ↔
      (completion p n s).logMeas = true ∧ s.log.wlan = true) := by
  simp [completion]

@[req "REQ-38331-5.3.7.5-023" "REQ-38331-5.3.7.5-024"]
theorem completion_signalling (p : Nat) (n : Option Nat) (s : Stored)
    (h : s.log.signallingType = true ∨
      (s.overrideProtection = true ∧ s.lteSignallingType = true)) :
    (completion p n s).sigLogMeasConfig =
      if s.t330Running then some true
      else if s.log.entries || s.lteEntries then some false else none := by
  rcases h with h | ⟨h, k⟩ <;> simp [completion, *]

@[req "REQ-38331-5.3.7.5-025" "REQ-38331-5.3.7.5-026" "REQ-38331-5.3.7.5-027"
  "REQ-38331-5.3.7.5-028"]
theorem completion_reports (p : Nat) (n : Option Nat) (s : Stored) :
    ((completion p n s).connEstFail = true ↔
      ∃ r ∈ s.connEstFail, p ∈ r.plmns ∨ s.multipleCef = true ∧ ∃ x, n = some x ∧ x ∈ r.snpns) ∧
    ((completion p n s).rlfInfo = true ↔
      (∃ r, s.rlf = some r ∧ r.matches p n = true) ∨
        s.crossRatRlf = true ∧ ∃ r, s.lteRlf = some r ∧ p ∈ r.plmns) ∧
    ((completion p n s).successHo = true ↔ ∃ r, s.successHo = some r ∧ r.matches p n = true) ∧
    ((completion p n s).successPsCell = true ↔
      ∃ r, s.successPsCell = some r ∧ r.matches p n = true) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [completion, Option.any_eq_true]

@[req "REQ-38331-5.3.7.5-029" "REQ-38331-5.3.7.5-030"]
theorem completion_late (p : Nat) (n : Option Nat) (s : Stored) :
    (completion p n s).flightPath = s.flightPath ∧
      ((completion p n s).appLayerReports = true ↔
        ∃ a ∈ s.appConfigs, a.idleInactive = true ∧ a.transmittedSinceConnected = false) := by
  simp [completion]

inductive Submission where
  | complete (c : Completion)
  | mbsInterestIndication
  deriving Repr, DecidableEq

/-- The completion is submitted; an MBS interest indication sent during the last
second before the radio link failure is repeated when SIB21 or
`nonServingCellMII` is provided. -/
@[req "REQ-38331-5.3.7.5-031" "REQ-38331-5.3.7.5-032"]
def submit (c : Completion) (sib21 nonServingMii : Bool) (indicationBeforeFailureMs : Option Nat) :
    List Submission :=
  .complete c ::
    if (sib21 || nonServingMii) && indicationBeforeFailureMs.any (· ≤ 1000) then
      [.mbsInterestIndication]
    else []

/-! ## Failure (5.3.7.6) -/

/-- On T311 expiry after a radio link, handover or LTM switch failure the report
records that no suitable cell was found. Handover failure includes every
mobility from NR failure, with or without voice fallback. The transition to
`RRC_IDLE` is in the UE machine. -/
@[req "REQ-38331-5.3.7.6-002"]
def onT311Expiry (t : Trigger) (d : Config) : Config :=
  if t = .radioLinkFailure ∨ causeOf t = .handoverFailure then
    { d with rlfReport := { d.rlfReport with noSuitableCellFound := true } }
  else d

/-! ## Examples -/

#guard causeOf .syncFailure = .handoverFailure
#guard (release assistance { configured := [.idc], running := [.t342, .t348] }).running = [.t348]
#guard (submit (completion 1 none {}) true false (some 400)).length = 2

end FiveGLean.TS38331.Reest
