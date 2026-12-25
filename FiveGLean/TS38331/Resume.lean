/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38331.ReestablishmentInvariants
import FiveGLean.TS38331.ResumeBearers

/-!
# TS 38.331 clauses 5.3.13.2 to 5.3.13.4: resume on the dedicated configuration

While the UE is in `RRC_INACTIVE`, the dedicated configuration of `Reception`
is what it keeps in the UE Inactive AS context. `initiate` releases from it what
the resume initiation releases, and tells lower layers the defaults to apply.
`receive` applies an `RRCResume`: what of the context comes back, the
configuration the message carries, and the bearers it resumes. The UE machine
(`UE`) runs the timers and state changes; `Dedicated` connects the two.
-/

namespace FiveGLean.TS38331.Resume

open FiveGLean.Spec
open FiveGLean.TS38331.Reception (Config Suspended Stage when_)

/-! ## Releases at initiation (5.3.13.2) -/

def delayAndOverheating : Reest.Releases :=
  [(.delayBudget, [.t342]), (.overheating, [.t345])]

def idcDrxAndBandwidth : Reest.Releases :=
  [(.idc, []), (.drxPreference, [.t346a]), (.cellDtxDrxPreference, []),
    (.maxBandwidth, [.t346b]), (.maxBandwidthFr22, [])]

def carriersAndLayers : Reest.Releases :=
  [(.maxBandwidth, [.t346b]), (.maxCc, [.t346c]), (.maxMimo, [.t346d]), (.maxMimoFr22, [])]

def offsetsAndRlm : Reest.Releases :=
  [(.maxMimo, [.t346d]), (.minSchedulingOffset, [.t346e]), (.minSchedulingOffsetExt, []),
    (.rlmRelaxation, [])]

def bfdAndRelease : Reest.Releases :=
  [(.rlmRelaxation, [.t346j]), (.bfdRelaxation, [.t346k]), (.releasePreference, [])]

def namesAndLocation : Reest.Releases :=
  [(.wlanNameList, []), (.btNameList, []), (.sensorNameList, []), (.obtainCommonLocation, [])]

def scgAndSidelink : Reest.Releases :=
  [(.releasePreference, [.t346f]), (.scgDeactivation, [.t346i]), (.referenceTimePreference, []),
    (.slAssistance, [])]

def musim : Reest.Releases :=
  [(.musimGapAssistance, [.t346h]), (.musimGapPriority, []), (.musimLeave, [])]

def capabilityAndRelaxation : Reest.Releases :=
  [(.musimCapability, [.t346n]), (.propDelayDiffReport, []), (.ulGapFr2Preference, []),
    (.rrmMeasRelaxation, [])]

def multiRxAndTraffic : Reest.Releases :=
  [(.multiRx, [.t346m]), (.flightPathAvailability, []), (.ulTraffic, []),
    (.applicabilityReport, [])]

def dataCollectionAndGaps : Reest.Releases :=
  [(.dataCollectionPreference, []), (.assistedSsbMtcMg, []), (.ulTraffic, [.t346l]),
    (.gapOccasionCancelRatio, [.t346o])]

def sweepingAndSuccess : Reest.Releases :=
  [(.fastBeamSweeping, [.t346q])] ++ Reest.successConfigs

def lpwus : Reest.Releases := [(.lpwusOffset, [.t346p])]

/-- Every release and timer stop of the initiation. -/
def releases : Reest.Releases :=
  delayAndOverheating ++ idcDrxAndBandwidth ++ carriersAndLayers ++ offsetsAndRlm
    ++ bfdAndRelease ++ namesAndLocation ++ scgAndSidelink ++ musim ++ capabilityAndRelaxation
    ++ multiRxAndTraffic ++ dataCollectionAndGaps ++ sweepingAndSuccess ++ lpwus

/-! ## Initiation -/

structure InitCtx where
  /-- The UE is in NE-DC or NR-DC. -/
  dualConnectivity : Bool := false
  /-- The UE supports maintaining the SCG configuration upon resumption. -/
  keepsScg : Bool := false
  /-- The UE supports maintaining the MCG SCell configurations. -/
  keepsMcgSCells : Bool := false
  /-- L2 U2N Remote UE or L2 Intermediate U2N Relay UE. -/
  sidelinkSrb1 : Bool := false
  hasSrap : Bool := false
  remoteUe : Bool := false
  /-- `sdt-MAC-PHY-CG-Config` is stored and was received in another PCell. -/
  staleCgSdt : Bool := false
  /-- `ncd-SSB-RedCapInitialBWP-SDT` is stored and was received in another
  PCell. -/
  staleNcdSsb : Bool := false
  /-- The conditions for initiating small data transmission are met. -/
  sdt : Bool := false
  /-- `ta-Report` or `ta-ReportATG` is enabled and supported. -/
  taReport : Bool := false
  /-- The stored `nextHopChainingCount` of the previous `RRCRelease`. -/
  ncc : Nat := 0
  /-- The bearers with their SDT and compression configuration, and where the
  resume is initiated. -/
  sdtBearers : List ResumeBearers.Bearer := []
  place : ResumeBearers.Place := {}
  reception : Reception.Ctx

/-- The keys derived for a resume. -/
inductive Key where
  | krrcEnc | krrcInt | kupInt | kupEnc
  deriving Repr, DecidableEq

inductive Out where
  | reception (o : Reception.Out)
  | establishSrap
  | defaultSlRlc1
  | defaultSrb1Pdcp
  | defaultSrap
  | defaultL1FromSib1
  | defaultSrb1
  | defaultMac
  | applySlRlc0
  | applySrb0SdapPdcp
  | ccchConfiguration
  | timeAlignmentTimerCommon
  | releaseCgSdt
  | stopCgSdtTat
  | releaseNcdSsb
  | initiatedForSdt
  | sdtOngoing
  | taReport
  /-- `KgNB` from the current one or the NH, with this
  `nextHopChainingCount`. -/
  | deriveKgnb (ncc : Nat)
  | deriveKey (key : Key)
  /-- Integrity protection with these keys, for every radio bearer except SRB0
  and the MRBs. -/
  | applyIntegrityExceptSrb0AndMrbs (keys : List Key)
  /-- Ciphering with these keys, for every radio bearer except SRB0 and the
  MRBs. -/
  | applyCipheringExceptSrb0AndMrbs (keys : List Key)
  | bearer (i : ResumeBearers.Indication)
  | sendRequest

/-- The defaults for SRB1: over sidelink for a relayed UE, else over Uu. -/
def srb1Defaults (c : InitCtx) : List Out :=
  if c.sidelinkSrb1 then
    (if c.hasSrap then [] else [.establishSrap])
      ++ [.defaultSlRlc1, .defaultSrb1Pdcp, .defaultSrap]
  else [.defaultL1FromSib1, .defaultSrb1, .defaultMac]

/-- The configuration for SRB0: sidelink for a Remote UE, else CCCH. -/
def srb0Setup (c : InitCtx) : List Out :=
  if c.remoteUe then [.applySlRlc0, .applySrb0SdapPdcp]
  else [.ccchConfiguration, .timeAlignmentTimerCommon]

/-- Keys, protection and bearers of the request (5.3.13.3): protection is on
before SRB1 is resumed. -/
def securitySteps (c : InitCtx) : List Out :=
  [.deriveKgnb c.ncc, .deriveKey .krrcEnc, .deriveKey .krrcInt, .deriveKey .kupInt,
    .deriveKey .kupEnc, .applyIntegrityExceptSrb0AndMrbs [.krrcInt, .kupInt],
    .applyCipheringExceptSrb0AndMrbs [.krrcEnc, .kupEnc]]

def requestSteps (c : InitCtx) : List Out :=
  securitySteps c
  ++ (ResumeBearers.steps c.place c.sdt 1 c.sdtBearers).map .bearer
  ++ [.sendRequest]

/-- What is told to lower layers, ending with the request. -/
def instructions (c : InitCtx) : List Out :=
  srb1Defaults c ++ srb0Setup c
  ++ (if c.staleCgSdt then [.releaseCgSdt, .stopCgSdtTat] else [])
  ++ (if c.staleNcdSsb then [.releaseNcdSsb] else [])
  ++ (if c.sdt then [.initiatedForSdt, .sdtOngoing] else [.stopCgSdtTat])
  ++ (if c.taReport then [.taReport] else [])
  ++ requestSteps c

/-- The MR-DC configuration and the MCG SCells that the UE cannot maintain are
released. -/
def releaseCellGroups (c : InitCtx) : Stage :=
  Stage.then
    (fun d => if c.dualConnectivity && !c.keepsScg then Reception.mrdcRelease c.reception d
      else (d, []))
    (fun d => if c.keepsMcgSCells then (d, [])
      else ({ d with mcg := { d.mcg with sCells := [] } }, []))

/-- Initiation of the resume procedure on the stored context. -/
def initiate (c : InitCtx) (d : Config) : Config × List Out :=
  let r := releaseCellGroups c d
  ({ r.1 with other := Reest.release releases r.1.other, musimGap := none },
    r.2.map .reception ++ instructions c)

/-- The initiation keeps the radio link failure report. -/
theorem initiate_rlfReport (c : InitCtx) (d : Config) :
    (initiate c d).1.rlfReport = d.rlfReport := by
  simp only [initiate, releaseCellGroups, Stage.then]
  split <;> split <;> simp [Reception.mrdcRelease]

/-! ### What the initiation guarantees -/

private theorem released_of (c : InitCtx) (d : Config) {sub : Reest.Releases}
    (h : ∀ p ∈ sub, p ∈ releases) : Reest.Released (initiate c d).1.other sub :=
  Reest.released_release h _

@[req "REQ-38331-5.3.13.2-031" "REQ-38331-5.3.13.2-032" "REQ-38331-5.3.13.2-033"
  "REQ-38331-5.3.13.2-034"]
theorem releases_delay (c : InitCtx) (d : Config) :
    Reest.Released (initiate c d).1.other delayAndOverheating :=
  released_of c d (by decide)

@[req "REQ-38331-5.3.13.2-035" "REQ-38331-5.3.13.2-036" "REQ-38331-5.3.13.2-037"
  "REQ-38331-5.3.13.2-038"]
theorem releases_drx (c : InitCtx) (d : Config) :
    Reest.Released (initiate c d).1.other idcDrxAndBandwidth :=
  released_of c d (by decide)

@[req "REQ-38331-5.3.13.2-039" "REQ-38331-5.3.13.2-040" "REQ-38331-5.3.13.2-041"
  "REQ-38331-5.3.13.2-042"]
theorem releases_carriers (c : InitCtx) (d : Config) :
    Reest.Released (initiate c d).1.other carriersAndLayers :=
  released_of c d (by decide)

@[req "REQ-38331-5.3.13.2-043" "REQ-38331-5.3.13.2-044" "REQ-38331-5.3.13.2-045"
  "REQ-38331-5.3.13.2-046"]
theorem releases_offsets (c : InitCtx) (d : Config) :
    Reest.Released (initiate c d).1.other offsetsAndRlm :=
  released_of c d (by decide)

@[req "REQ-38331-5.3.13.2-047" "REQ-38331-5.3.13.2-048" "REQ-38331-5.3.13.2-049"
  "REQ-38331-5.3.13.2-050"]
theorem releases_bfd (c : InitCtx) (d : Config) :
    Reest.Released (initiate c d).1.other bfdAndRelease :=
  released_of c d (by decide)

@[req "REQ-38331-5.3.13.2-051" "REQ-38331-5.3.13.2-052" "REQ-38331-5.3.13.2-053"
  "REQ-38331-5.3.13.2-054"]
theorem releases_names (c : InitCtx) (d : Config) :
    Reest.Released (initiate c d).1.other namesAndLocation :=
  released_of c d (by decide)

@[req "REQ-38331-5.3.13.2-055" "REQ-38331-5.3.13.2-056" "REQ-38331-5.3.13.2-057"
  "REQ-38331-5.3.13.2-058"]
theorem releases_scg (c : InitCtx) (d : Config) :
    Reest.Released (initiate c d).1.other scgAndSidelink :=
  released_of c d (by decide)

@[req "REQ-38331-5.3.13.2-059" "REQ-38331-5.3.13.2-060" "REQ-38331-5.3.13.2-061"
  "REQ-38331-5.3.13.2-062"]
theorem releases_musim (c : InitCtx) (d : Config) :
    Reest.Released (initiate c d).1.other musim ∧ (initiate c d).1.musimGap = none :=
  ⟨released_of c d (by decide), rfl⟩

@[req "REQ-38331-5.3.13.2-063" "REQ-38331-5.3.13.2-064" "REQ-38331-5.3.13.2-065"
  "REQ-38331-5.3.13.2-066"]
theorem releases_capability (c : InitCtx) (d : Config) :
    Reest.Released (initiate c d).1.other capabilityAndRelaxation :=
  released_of c d (by decide)

@[req "REQ-38331-5.3.13.2-067" "REQ-38331-5.3.13.2-068" "REQ-38331-5.3.13.2-069"
  "REQ-38331-5.3.13.2-070"]
theorem releases_multiRx (c : InitCtx) (d : Config) :
    Reest.Released (initiate c d).1.other multiRxAndTraffic :=
  released_of c d (by decide)

@[req "REQ-38331-5.3.13.2-071" "REQ-38331-5.3.13.2-072" "REQ-38331-5.3.13.2-073"
  "REQ-38331-5.3.13.2-074"]
theorem releases_dataCollection (c : InitCtx) (d : Config) :
    Reest.Released (initiate c d).1.other dataCollectionAndGaps :=
  released_of c d (by decide)

@[req "REQ-38331-5.3.13.2-075" "REQ-38331-5.3.13.2-090" "REQ-38331-5.3.13.2-091"
  "REQ-38331-5.3.13.2-092"]
theorem releases_sweeping (c : InitCtx) (d : Config) :
    Reest.Released (initiate c d).1.other sweepingAndSuccess :=
  released_of c d (by decide)

@[req "REQ-38331-5.3.13.2-093" "REQ-38331-5.3.13.2-094"]
theorem releases_lpwus (c : InitCtx) (d : Config) :
    Reest.Released (initiate c d).1.other lpwus :=
  released_of c d (by decide)

/-- Without the capability to keep them, the SCG and the MCG SCells are gone. -/
@[req "REQ-38331-5.3.13.2-022" "REQ-38331-5.3.13.2-023"]
theorem releases_cell_groups (c : InitCtx) (d : Config) :
    (c.dualConnectivity = true → c.keepsScg = false →
      (initiate c d).1.scgConfigured = false ∧ (initiate c d).1.scgMeas = {}) ∧
    (c.keepsMcgSCells = false → (initiate c d).1.mcg.sCells = []) := by
  refine ⟨fun h k => ?_, fun h => ?_⟩
  · cases hm : c.keepsMcgSCells <;>
      simp [initiate, releaseCellGroups, Stage.then, h, k, hm, Reception.mrdcRelease]
  · simp [initiate, releaseCellGroups, Stage.then, h]

@[req "REQ-38331-5.3.13.2-024" "REQ-38331-5.3.13.2-025" "REQ-38331-5.3.13.2-026"
  "REQ-38331-5.3.13.2-027"]
theorem sidelink_srb1 (c : InitCtx) (d : Config) (h : c.sidelinkSrb1 = true) :
    (c.hasSrap = false → .establishSrap ∈ (initiate c d).2) ∧
      .defaultSlRlc1 ∈ (initiate c d).2 ∧ .defaultSrb1Pdcp ∈ (initiate c d).2 ∧
      .defaultSrap ∈ (initiate c d).2 := by
  refine ⟨fun k => ?_, ?_, ?_, ?_⟩ <;> simp [initiate, instructions, srb1Defaults, *]

@[req "REQ-38331-5.3.13.2-029" "REQ-38331-5.3.13.2-030"]
theorem uu_srb1 (c : InitCtx) (d : Config) (h : c.sidelinkSrb1 = false) :
    .defaultL1FromSib1 ∈ (initiate c d).2 ∧ .defaultSrb1 ∈ (initiate c d).2 ∧
      .defaultMac ∈ (initiate c d).2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [initiate, instructions, srb1Defaults, h]

/-- The default L1 parameter values applied at the resume of a UE that is not
relayed: those for which `SIB1` does not provide a value. -/
@[req "REQ-38331-5.3.13.2-028"]
def resumeL1Defaults (c : InitCtx) (l1Defaults : List (Nat × Nat)) (sib1Provided : List Nat) :
    List (Nat × Nat) :=
  if c.sidelinkSrb1 then [] else l1Defaults.filter fun p => !sib1Provided.contains p.1

@[req "REQ-38331-5.3.13.2-076" "REQ-38331-5.3.13.2-077" "REQ-38331-5.3.13.2-078"
  "REQ-38331-5.3.13.2-079"]
theorem srb0_setup (c : InitCtx) (d : Config) :
    if c.remoteUe then .applySlRlc0 ∈ (initiate c d).2 ∧ .applySrb0SdapPdcp ∈ (initiate c d).2
    else .ccchConfiguration ∈ (initiate c d).2 ∧
      .timeAlignmentTimerCommon ∈ (initiate c d).2 := by
  cases h : c.remoteUe <;> simp [initiate, instructions, srb0Setup, h]

@[req "REQ-38331-5.3.13.2-080" "REQ-38331-5.3.13.2-081" "REQ-38331-5.3.13.2-082"]
theorem stale_sdt_released (c : InitCtx) (d : Config) :
    (c.staleCgSdt = true → .releaseCgSdt ∈ (initiate c d).2 ∧
      .stopCgSdtTat ∈ (initiate c d).2) ∧
    (c.staleNcdSsb = true → .releaseNcdSsb ∈ (initiate c d).2) := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> simp [initiate, instructions, h]

@[req "REQ-38331-5.3.13.2-083" "REQ-38331-5.3.13.2-085" "REQ-38331-5.3.13.2-087"
  "REQ-38331-5.3.13.2-088"]
theorem sdt_or_not (c : InitCtx) (d : Config) :
    (if c.sdt then .initiatedForSdt ∈ (initiate c d).2 ∧ .sdtOngoing ∈ (initiate c d).2
      else .stopCgSdtTat ∈ (initiate c d).2) ∧
      (c.taReport = true → .taReport ∈ (initiate c d).2) := by
  refine ⟨?_, fun h => ?_⟩
  · cases h : c.sdt <;> simp [initiate, instructions, h]
  · simp [initiate, instructions, h]

@[req "REQ-38331-5.3.13.2-095"]
theorem request_sent (c : InitCtx) (d : Config) : .sendRequest ∈ (initiate c d).2 := by
  simp [initiate, instructions, requestSteps]

/-- The initiation derives `KgNB` and the RRC and UP keys, then applies
integrity protection and ciphering to every radio bearer except SRB0 and the
MRBs, all before the request is submitted. -/
@[req "REQ-38331-5.3.13.3-012" "REQ-38331-5.3.13.3-013" "REQ-38331-5.3.13.3-014"
  "REQ-38331-5.3.13.3-015"]
theorem security_before_request (c : InitCtx) (d : Config) :
    ∃ before after, (initiate c d).2 =
      before ++ [.deriveKgnb c.ncc, .deriveKey .krrcEnc, .deriveKey .krrcInt,
        .deriveKey .kupInt, .deriveKey .kupEnc,
        .applyIntegrityExceptSrb0AndMrbs [.krrcInt, .kupInt],
        .applyCipheringExceptSrb0AndMrbs [.krrcEnc, .kupEnc]] ++ after ∧
      .sendRequest ∈ after := by
  refine ⟨(releaseCellGroups c d).2.map .reception ++ (srb1Defaults c ++ srb0Setup c
      ++ (if c.staleCgSdt then [.releaseCgSdt, .stopCgSdtTat] else [])
      ++ (if c.staleNcdSsb then [.releaseNcdSsb] else [])
      ++ (if c.sdt then [.initiatedForSdt, .sdtOngoing] else [.stopCgSdtTat])
      ++ (if c.taReport then [.taReport] else [])),
    (ResumeBearers.steps c.place c.sdt 1 c.sdtBearers).map .bearer ++ [.sendRequest],
    ?_, by simp⟩
  simp [initiate, instructions, requestSteps, securitySteps, List.append_assoc]

@[req "REQ-38331-5.3.13.3-027"]
theorem request_last (c : InitCtx) : (requestSteps c).getLast? = some .sendRequest := by
  have h : requestSteps c = (securitySteps c
      ++ (ResumeBearers.steps c.place c.sdt 1 c.sdtBearers).map .bearer) ++ [.sendRequest] := rfl
  rw [h, List.getLast?_concat]

/-! ## Reception of `RRCResume` (5.3.13.4) -/

/-- An `RRCResume`: the configuration it carries, read as the fields of an
`RRCReconfiguration` that it shares, and the restoration flags. -/
structure Message where
  content : Reception.Message := {}
  restoreMcgSCells : Bool := false
  restoreScg : Bool := false

/-- The restored SCells are considered deactivated. -/
def deactivate (g : CellGroup.Group) : CellGroup.Group :=
  { g with sCells := g.sCells.map fun s => { s with activated := false } }

/-- What comes back of the inactive context: with `fullConfig` the full
configuration procedure runs instead; otherwise the SCells and the SCG are
released unless the message restores them, and the SCells are deactivated. -/
def restore (c : Reception.Ctx) (m : Message) : Stage :=
  if m.content.fullConfig then Reception.fullConfiguration { c with restoring := true } m.content
  else
    Stage.then
      (fun d => if m.restoreMcgSCells then (d, [])
        else ({ d with mcg := { d.mcg with sCells := [] } }, [])) <|
    Stage.then (if m.restoreScg then fun d => (d, []) else Reception.mrdcRelease c)
      (fun d => ({ d with mcg := deactivate d.mcg, scg := deactivate d.scg }, []))

/-- Every bearer and channel that the context held suspended is resumed. -/
@[req "REQ-38331-5.3.13.4-044"]
def resumeBearers : Stage := fun d =>
  ({ d with suspended := {} }, [.resumeSuspendedBearers])

/-- `masterCellGroup`, `mrdc-SecondaryCellGroup` and `radioBearerConfig`, each
by its own procedure. -/
@[req "REQ-38331-5.3.13.4-020" "REQ-38331-5.3.13.4-021" "REQ-38331-5.3.13.4-022"
  "REQ-38331-5.3.13.4-023"]
def configureCells (c : Reception.Ctx) (m : Reception.Message) : Stage :=
  (when_ m.masterCellGroup (fun ie =>
    Reception.masterCellGroup c { ie with resumeOrScgActivation := true })).then <|
  (when_ m.mrdc (Reception.secondary c)).then <|
  when_ m.radioBearerConfig (Reception.radioBearers c false)

/-- The key update from `sk-Counter` and `radioBearerConfig2`. -/
@[req "REQ-38331-5.3.13.4-024" "REQ-38331-5.3.13.4-025"]
def configureSecondBearers (c : Reception.Ctx) (m : Reception.Message) : Stage :=
  (Reception.keys { m with masterKeyUpdate := none }).then <|
  when_ m.radioBearerConfig2 (Reception.radioBearers c false)

/-- The measurement gap requirement reporting that the message sets up or
releases. -/
@[req "REQ-38331-5.3.13.4-026" "REQ-38331-5.3.13.4-027" "REQ-38331-5.3.13.4-028"
  "REQ-38331-5.3.13.4-029"]
def configureNrGapReporting (m : Reception.Message) : Stage := fun d =>
  ({ d with reporting :=
      ReconfigContent.updateNrGapReporting m.needForGaps m.needForNcsg d.reporting }, [])

@[req "REQ-38331-5.3.13.4-030" "REQ-38331-5.3.13.4-031"]
def configureEutraGapReporting (m : Reception.Message) : Stage := fun d =>
  ({ d with reporting :=
      ReconfigContent.updateEutraGapReporting m.needForNcsgEutra d.reporting }, [])

/-- The idle and inactive application layer measurement configurations whose
PLMN list lacks the registered PLMN are released. -/
@[req "REQ-38331-5.3.13.4-032" "REQ-38331-5.3.13.4-033" "REQ-38331-5.3.13.4-034"
  "REQ-38331-5.3.13.4-035"]
def releaseForeignApp (c : Reception.Ctx) : Stage := fun d =>
  let a := ReconfigContent.releaseOutsidePlmn c.rplmn d.app
  ({ d with app := a },
    (a.released.drop d.app.released.length).map .upperReleaseAppLayer)

/-- `appLayerMeasConfig`: report the stored idle measurements when allowed,
otherwise release the idle and inactive configurations; then configure. -/
@[req "REQ-38331-5.3.13.4-036" "REQ-38331-5.3.13.4-037" "REQ-38331-5.3.13.4-038"
  "REQ-38331-5.3.13.4-039"]
def configureApp (c : Reception.Ctx) (m : Reception.Message) : Stage :=
  when_ m.appLayerMeasConfig (Reception.appLayer c)

/-- The application layer measurement configuration procedure runs; without
`idleInactiveReportAllowed` the idle and inactive configurations are released
first. -/
@[req "REQ-38331-5.3.13.4-040" "REQ-38331-5.3.13.4-041"]
theorem app_configured (c : Reception.Ctx) (m : Reception.Message) (d : Config) (allowed : Bool)
    (h : m.appLayerMeasConfig = some allowed) :
    .appLayer (.perform "5.3.5.13d") ∈ (configureApp c m d).2 ∧
      (allowed = false → (configureApp c m d).1.app =
        ReconfigContent.releaseNotAllowed false
          (ReconfigContent.releaseOutsidePlmn c.rplmn d.app)) := by
  refine ⟨?_, fun k => ?_⟩
  · simp [configureApp, h, Reception.when_, Reception.appLayer, ReconfigContent.appLayerFollowUp]
  · simp [configureApp, h, Reception.when_, Reception.appLayer, k]

/-- The remaining parts of the message, ending with the remote UE and sidelink
configurations. -/
@[req "REQ-38331-5.3.13.4-042" "REQ-38331-5.3.13.4-043"]
def configureSidelink (c : Reception.Ctx) (m : Reception.Message) : Stage :=
  Reception.sidelinkAndRelay c m

/-- The configuration of the message. -/
def configure (c : Reception.Ctx) (m : Reception.Message) : Stage :=
  (configureCells c m).then <|
  (configureSecondBearers c m).then <|
  (configureNrGapReporting m).then <|
  (configureEutraGapReporting m).then <|
  (releaseForeignApp c).then <|
  (configureApp c m).then <|
  configureSidelink c m

/-- The configuration after an accepted `RRCResume`: the bearers are resumed
and then the measurement configuration of the message is applied. -/
@[req "REQ-38331-5.3.13.4-046"]
def receive (c : Reception.Ctx) (m : Message) : Stage :=
  (restore c m).then <|
  (configure c m.content).then <|
  resumeBearers.then <|
  when_ m.content.measConfig (Reception.measConfig c)

/-- Lower layers are told to resume the suspended bearers. -/
theorem resumes_all (c : Reception.Ctx) (m : Message) (d : Config) :
    .resumeSuspendedBearers ∈ (receive c m d).2 := by
  simp [receive, resumeBearers, Stage.then]

/-- Without `restoreMCG-SCells` no SCell of the context is kept, and those kept
are deactivated. -/
@[req "REQ-38331-5.3.13.4-008" "REQ-38331-5.3.13.4-011"]
theorem restore_scells (c : Reception.Ctx) (m : Message) (d : Config)
    (h : m.content.fullConfig = false) :
    (m.restoreMcgSCells = false → (restore c m d).1.mcg.sCells = []) ∧
      (∀ s ∈ (restore c m d).1.mcg.sCells, s.activated = false) ∧
      (∀ s ∈ (restore c m d).1.scg.sCells, s.activated = false) := by
  have mrdc : ∀ x, (Reception.mrdcRelease c x).1.mcg = x.mcg := fun x => by
    unfold Reception.mrdcRelease
    rfl
  have : ∀ g : CellGroup.Group, ∀ s ∈ (deactivate g).sCells, s.activated = false := by
    intro g s hs
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp hs
    rfl
  refine ⟨fun k => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · cases hr : m.restoreScg <;> simp [restore, h, k, hr, Stage.then, deactivate, mrdc]
  · cases hk : m.restoreMcgSCells <;> cases hr : m.restoreScg <;>
      simp only [restore, h, hk, hr, Stage.then, Bool.false_eq_true, ite_false, ite_true] at hs <;>
      exact this _ s hs
  · cases hk : m.restoreMcgSCells <;> cases hr : m.restoreScg <;>
      simp only [restore, h, hk, hr, Stage.then, Bool.false_eq_true, ite_false, ite_true] at hs <;>
      exact this _ s hs

/-- Without a full configuration the master cell group of the context comes
back with the radio bearers and their `pdcp-Config`, and so does the stored
MR-DC cell group when `restoreSCG` keeps it. -/
@[req "REQ-38331-5.3.13.4-010"]
theorem restored (c : Reception.Ctx) (m : Message) (d : Config)
    (h : m.content.fullConfig = false) :
    (restore c m d).1.mcg.bearers = d.mcg.bearers ∧
      (restore c m d).1.bearers = d.bearers ∧
      (m.restoreScg = true → (restore c m d).1.scg.bearers = d.scg.bearers ∧
        (restore c m d).1.scgConfigured = d.scgConfigured) := by
  have mrdc : ∀ x, (Reception.mrdcRelease c x).1.mcg = x.mcg := fun x => by
    unfold Reception.mrdcRelease
    rfl
  have kept : ∀ x, (Reception.mrdcRelease c x).1.bearers = x.bearers := fun x => by
    unfold Reception.mrdcRelease
    rfl
  refine ⟨?_, ?_, fun b => ?_⟩
  · cases ha : m.restoreMcgSCells <;> cases hr : m.restoreScg <;>
      simp [restore, h, ha, hr, Stage.then, deactivate, mrdc]
  · cases ha : m.restoreMcgSCells <;> cases hr : m.restoreScg <;>
      simp [restore, h, ha, hr, Stage.then, deactivate, kept]
  · cases ha : m.restoreMcgSCells <;> simp [restore, h, ha, b, Stage.then, deactivate]

/-- Without `restoreSCG` the MR-DC configuration of the context is released. -/
@[req "REQ-38331-5.3.13.4-009"]
theorem restore_scg (c : Reception.Ctx) (m : Message) (d : Config)
    (h : m.content.fullConfig = false) (b : m.restoreScg = false) :
    (restore c m d).1.scgConfigured = false := by
  cases hk : m.restoreMcgSCells <;>
    simp [restore, h, b, hk, Stage.then, Reception.mrdcRelease]

/-- A full configuration replaces the restoration. -/
@[req "REQ-38331-5.3.13.4-007"]
theorem full_config (c : Reception.Ctx) (m : Message) (h : m.content.fullConfig = true) :
    restore c m = Reception.fullConfiguration { c with restoring := true } m.content := by
  simp [restore, h]

/-! ## The stored `suspendConfig` -/

/-- The parts of a stored `suspendConfig`. -/
inductive SuspendItem where
  | fullIRnti
  | shortIRnti
  | ranPagingCycle
  | ranNotificationAreaInfo
  | t380
  | nextHopChainingCount
  | other (name : String)
  deriving Repr, DecidableEq

/-- `RRCResume` releases the `suspendConfig` except the
`ran-NotificationAreaInfo`. -/
@[req "REQ-38331-5.3.13.4-019"]
def releaseSuspendConfig (stored : List SuspendItem) : List SuspendItem :=
  stored.filter (· == .ranNotificationAreaInfo)

#guard releaseSuspendConfig [.t380, .ranNotificationAreaInfo, .fullIRnti] =
  [.ranNotificationAreaInfo]

/-! ## What the answer tells -/

/-- What the UE runs and has stored when `RRCResume` arrives. -/
structure AnswerCtx where
  t319a : Bool := false
  t331 : Bool := false
  multicastInactive : Bool := false
  cgSdt : Bool := false
  /-- The `timeAlignmentTimer` of the PTAG of `tag-Id` is running. -/
  ptagTatRunning : Bool := false
  /-- `srs-PosRRC-Inactive` or `srs-PosTx-Hopping` is configured. -/
  posSrs : Bool := false
  validityNonPreConfigured : Bool := false
  validityPreConfigured : Bool := false
  /-- The cell is listed in `srs-PosConfigValidityArea`. -/
  cellInValidityArea : Bool := false
  t390 : Bool := false
  t320 : Bool := false
  l2Remote : Bool := false
  /-- `assisted-SSB-MTC-MG-Config` of the message: `setup` is `true`. -/
  closestLocation : Option Bool := none

inductive Action where
  | stopT319a
  | sdtNotOngoing
  | stopT331
  /-- The actions of 5.7.8.3 on a stopped T331. -/
  | releaseVarMeasIdleConfig
  | resetMac
  | stopCgSdtTat
  | startPtagTat
  | stopPosSrsTat
  | stopPosSrsValidityTat
  | stopT320
  | resumeMeasurements
  | closestLocationReporting (configured : Bool)
  | stopT390
  | barringAlleviation
  | stopCellReselection
  | stopRelayReselection
  | currentCellIsPcell
  deriving Repr, DecidableEq

def stopTimers (c : AnswerCtx) : List Action :=
  (if c.t319a then [.stopT319a, .sdtNotOngoing] else [])
  ++ (if c.t331 then [.stopT331, .releaseVarMeasIdleConfig] else [])

def lowerLayers (c : AnswerCtx) : List Action :=
  (if c.multicastInactive then [.resetMac] else [])
  ++ (if c.cgSdt then .stopCgSdtTat :: (if c.ptagTatRunning then [] else [.startPtagTat]) else [])
  ++ (if c.posSrs then [.stopPosSrsTat] else [])
  ++ (if c.validityNonPreConfigured || (c.validityPreConfigured && !c.cellInValidityArea) then
      [.stopPosSrsValidityTat]
    else [])

def closing (c : AnswerCtx) : List Action :=
  (if c.t320 then [.stopT320] else []) ++ [.resumeMeasurements]
  ++ c.closestLocation.elim [] (fun setup => [.closestLocationReporting setup])
  ++ (if c.t390 then [.stopT390, .barringAlleviation] else [])
  ++ [.stopCellReselection] ++ (if c.l2Remote then [.stopRelayReselection] else [])
  ++ [.currentCellIsPcell]

/-- What accompanies the configuration on the reception of `RRCResume`. -/
def answerActions (c : AnswerCtx) : List Action := stopTimers c ++ lowerLayers c ++ closing c

@[req "REQ-38331-5.3.13.4-003" "REQ-38331-5.3.13.4-005" "REQ-38331-5.3.13.4-006"]
theorem answer_stops_timers (c : AnswerCtx) :
    (c.t319a = true → .stopT319a ∈ answerActions c ∧ .sdtNotOngoing ∈ answerActions c) ∧
    (c.t331 = true →
      .stopT331 ∈ answerActions c ∧ .releaseVarMeasIdleConfig ∈ answerActions c) := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> simp [answerActions, stopTimers, h]

@[req "REQ-38331-5.3.13.4-014" "REQ-38331-5.3.13.4-015" "REQ-38331-5.3.13.4-016"
  "REQ-38331-5.3.13.4-017"]
theorem answer_lower_layers (c : AnswerCtx) :
    (c.multicastInactive = true → .resetMac ∈ answerActions c) ∧
    (c.cgSdt = true → .stopCgSdtTat ∈ answerActions c ∧
      (c.ptagTatRunning = false → .startPtagTat ∈ answerActions c)) ∧
    (c.posSrs = true → .stopPosSrsTat ∈ answerActions c) := by
  refine ⟨fun h => ?_, fun h => ⟨?_, fun k => ?_⟩, fun h => ?_⟩ <;>
    simp [answerActions, lowerLayers, *]

@[req "REQ-38331-5.3.13.4-018"]
theorem answer_validity_timer (c : AnswerCtx) (h : c.validityNonPreConfigured = true ∨
    (c.validityPreConfigured = true ∧ c.cellInValidityArea = false)) :
    .stopPosSrsValidityTat ∈ answerActions c := by
  rcases h with h | ⟨h, k⟩ <;> simp [answerActions, lowerLayers, *]

@[req "REQ-38331-5.3.13.4-045" "REQ-38331-5.3.13.4-047" "REQ-38331-5.3.13.4-050"
  "REQ-38331-5.3.13.4-051"]
theorem answer_measurements_and_barring (c : AnswerCtx) :
    (c.t320 = true → .stopT320 ∈ answerActions c) ∧ .resumeMeasurements ∈ answerActions c ∧
    (c.t390 = true → .stopT390 ∈ answerActions c ∧ .barringAlleviation ∈ answerActions c) := by
  refine ⟨fun h => ?_, ?_, fun h => ?_⟩ <;> simp [answerActions, closing, *]

@[req "REQ-38331-5.3.13.4-048" "REQ-38331-5.3.13.4-049"]
theorem answer_closest_location (c : AnswerCtx) (setup : Bool) (h : c.closestLocation = some setup) :
    .closestLocationReporting setup ∈ answerActions c := by
  simp [answerActions, closing, h]

@[req "REQ-38331-5.3.13.4-056" "REQ-38331-5.3.13.4-057" "REQ-38331-5.3.13.4-058"]
theorem answer_ends_reselection (c : AnswerCtx) :
    .stopCellReselection ∈ answerActions c ∧
    (c.l2Remote = true → .stopRelayReselection ∈ answerActions c) ∧
    .currentCellIsPcell ∈ answerActions c := by
  refine ⟨?_, fun h => ?_, ?_⟩ <;> simp [answerActions, closing, *]

/-! ## The configuration stays consistent -/

open FiveGLean.TS38331.Reception (WellFormed Preserves)

theorem initiate_wellFormed (c : InitCtx) (d : Config) (h : WellFormed d) :
    WellFormed (initiate c d).1 := by
  have groups : Preserves (releaseCellGroups c) := by
    refine .seq (fun d h => ?_) (fun d h => ?_)
    · split
      · exact Reception.preserves_mrdcRelease c.reception d h
      · exact h
    · split
      · exact h
      · exact { h with mcg := h.mcg }
  exact { groups d h with }

private theorem preserves_restore (c : Reception.Ctx) (m : Message) :
    Preserves (restore c m) := by
  unfold restore
  split
  · exact Reception.preserves_fullConfiguration _ m.content
  refine .seq (fun d h => ?_) (.seq (fun d h => ?_) (fun d h => ?_))
  · split
    · exact h
    · exact { h with mcg := h.mcg }
  · split
    · exact h
    · exact Reception.preserves_mrdcRelease c d h
  · exact { h with mcg := h.mcg, scg := h.scg }

theorem receive_wellFormed (c : Reception.Ctx) (m : Message)
    (hm : m.content.MeasConsistent c) (d : Config) (h : WellFormed d) :
    WellFormed (receive c m d).1 := by
  have conf : Preserves (configure c m.content) := by
    have cells : Preserves (configureCells c m.content) :=
      .seq (.opt fun _ _ => Reception.preserves_masterCellGroup c _)
        (.seq (.opt fun x e => Reception.preserves_secondary c x
          (fun r scg mc ex em => hm.2 r scg mc (ex ▸ e) em))
          (.opt fun _ _ => Reception.preserves_radioBearers c _ _))
    have second : Preserves (configureSecondBearers c m.content) :=
      .seq (fun _ h => h) (.opt fun _ _ => Reception.preserves_radioBearers c _ _)
    have side : Preserves (configureSidelink c m.content) :=
      .seq (.opt fun _ _ _ h => { h with })
        (.seq (.opt fun _ _ _ h => { h with })
          (.seq (.opt fun _ _ _ h => { h with }) (.opt fun _ _ _ h => { h with })))
    unfold configure
    refine .seq cells (.seq second (.seq (fun _ h => { h with }) (.seq (fun _ h => { h with })
      (.seq (fun _ h => { h with }) (.seq ?_ side)))))
    exact .opt fun _ _ _ h => { h with }
  have meas : Preserves (when_ m.content.measConfig (Reception.measConfig c)) :=
    .opt fun mc e _ h =>
      { h with meas := Reception.measLists_wf c mc _ h.meas (hm.1 mc e _ h.meas) }
  exact Preserves.seq (preserves_restore c m)
    (.seq conf (.seq (fun _ h => { h with }) meas)) d h

end FiveGLean.TS38331.Resume
