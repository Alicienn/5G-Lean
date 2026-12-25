import FiveGLean.TS38331.Reception
import FiveGLean.TS38331.Sib1Use
import FiveGLean.TS38331.PagingSteps
import FiveGLean.TS38331.ScgActivation
import FiveGLean.TS38331.IabAndPosInfo
import FiveGLean.TS38331.Completion
import FiveGLean.TS38331.UeInformation
import FiveGLean.TS38331.SetupSteps
import FiveGLean.TS38331.MeasLogging
import FiveGLean.TS38331.FailureInfo
import FiveGLean.TS38331.ReconfigFailure
import FiveGLean.TS38331.RlfReport
import FiveGLean.TS38331.SubsequentCpac
import FiveGLean.TS38331.KeyUpdate
import FiveGLean.TS38331.MobilityFromNr
import FiveGLean.TS38331.IdleMeas
import FiveGLean.TS38331.ReleaseContent
import FiveGLean.TS38331.AccessControl
import FiveGLean.TS38331.PagingRest
import FiveGLean.TS38331.Mbs
import FiveGLean.TS38331.LinkFailure
import FiveGLean.TS38331.SuccessHoContent
import FiveGLean.TS38331.McgRlfActions

/-!
# TS 38.331 clause 5.3.5.3: procedures run on the contents of an RRCReconfiguration

The reception model (`Reception`) only records that dedicated system information
was delivered. These definitions run the procedures that the contents call.
-/

namespace FiveGLean.TS38331.ReconfigSteps

open FiveGLean.Spec

/-- `dedicatedSIB1-Delivery`: when the message carries it, the UE, in
RRC_CONNECTED with T311 not running, performs the actions on reception of that
SIB1. -/
@[req "REQ-38331-5.3.5.3-026"]
def dedicatedSib1 (u : Sib1Use.Ue) (i : Sib1Use.Inactive) (needed neededPos : List Sib1Use.Needed)
    (delivery : Option Sib1Use.Sib1) : Option (Option Sib1Use.Sib1 × Sib1Use.Outcome) :=
  delivery.map fun s => Sib1Use.receiveSib1 (.connected false) u s i needed neededPos

/-- `dedicatedPagingDelivery`: the reception of the carried `Paging` message by a
single-hop or last L2 U2N Relay UE, which forwards it over Uu to each Remote UE
that a record names. -/
@[req "REQ-38331-5.3.5.3-048"]
def dedicatedPaging (singleHopOrLastRelay : Bool) (remotes : List (Nat × Nat))
    (delivery : Option (List Nat)) : List (Nat × SlRelayMsg.UuMessageTransfer) :=
  match delivery with
  | some paged => PagingRest.relayOnPaging singleHopOrLastRelay remotes paged
  | none => []

/-- `ul-GapFR2-Config` (5.3.5.13c): `setup` replaces the current FR2 UL gap
configuration with the received one, `release` removes it, and without the field
nothing changes. -/
@[req "REQ-38331-5.3.5.3-050"]
def dedicatedUlGap (ie : Option (Reception.SetupRelease ScgActivation.UlGap))
    (current : Option ScgActivation.UlGap) : Option ScgActivation.UlGap :=
  match ie with
  | some (.setup g) => some g
  | some .release => none
  | none => current

/-- `ue-TxTEG-RequestUL-TDOA-Config`: with `setup` the UE positioning assistance
information procedure runs, which builds the message with the TEG associations
and sends it once or on every period. -/
@[req "REQ-38331-5.3.5.3-062"]
def dedicatedPosAssistance (config : Option (Reception.SetupRelease IabPos.Reporting))
    (tegs : List (Nat × List Nat)) (now : Nat) (margin : Option Nat) (period periods : Nat) :
    Option (IabPos.Assistance × List Nat) :=
  match config with
  | some (.setup r) =>
    some (IabPos.assistanceMessage tegs now margin, IabPos.reportTimes r period periods)
  | _ => none

/-- The SCG activation (5.3.5.13a) and deactivation (5.3.5.13b) procedures that
the steps after an `RRCReconfiguration` order, run on the SCG state. -/
def runScgSteps (bfdAndRlm wasConnected srb3Configured srb3Released lowerNeedsRa : Bool)
    (steps : List Completion.Step) (s : ScgActivation.Scg) :
    ScgActivation.Scg × List ScgActivation.Action :=
  steps.foldl (fun st step =>
    match step with
    | .activateScg =>
      let r := ScgActivation.activate true st.1
      (r.1, st.2 ++ r.2)
    | .activateScgWithoutSn =>
      let r := ScgActivation.activateOnReconfiguration bfdAndRlm lowerNeedsRa st.1
      (r.1, st.2 ++ r.2)
    | .deactivateScg =>
      let r := ScgActivation.deactivate bfdAndRlm wasConnected srb3Configured srb3Released st.1
      (r.1, st.2 ++ r.2)
    | _ => st) (s, [])

/-- What the submission of the completion does to the SCG: without `scg-State`
it is activated, with it the SCG is deactivated, on every path on which the
message can arrive in MR-DC. -/
@[req "REQ-38331-5.3.5.3-125" "REQ-38331-5.3.5.3-128" "REQ-38331-5.3.5.3-132"
  "REQ-38331-5.3.5.3-136"]
def scgAfterCompletion (c : Completion.Ctx) (m : Reception.Message)
    (bfdAndRlm wasConnected srb3Configured srb3Released lowerNeedsRa : Bool)
    (s : ScgActivation.Scg) : ScgActivation.Scg × List ScgActivation.Action :=
  runScgSteps bfdAndRlm wasConnected srb3Configured srb3Released lowerNeedsRa
    (Completion.submission c m) s

/-- With `scg-State` the SCG ends deactivated: for an `nr-SCG` received on SRB1
or over SRB3, and, without `mrdc-SecondaryCellGroupConfig`, for a message over
SRB3 within `DLInformationTransferMRDC` or on SRB1 in NR-DC. -/
@[req "REQ-38331-5.3.5.3-140" "REQ-38331-5.3.5.3-146" "REQ-38331-5.3.5.3-149"
  "REQ-38331-5.3.5.3-154"]
theorem scg_deactivated_by_state (c : Completion.Ctx) (m : Reception.Message)
    (bfdAndRlm wasConnected srb3Configured srb3Released lowerNeedsRa : Bool)
    (s : ScgActivation.Scg) (st : c.scgState = true)
    (h : c.path = .nrScg ∨ c.path = .srb3Transfer true ∨
      (c.path = .srb3Transfer false ∧ m.mrdc = none) ∨
      (c.path = .srb1 ∧ c.nrDc = true ∧ m.mrdc = none)) :
    (scgAfterCompletion c m bfdAndRlm wasConnected srb3Configured srb3Released lowerNeedsRa
      s).1.activated = false := by
  have off : ∀ x : ScgActivation.Scg,
      (ScgActivation.deactivate bfdAndRlm wasConnected srb3Configured srb3Released
        x).1.activated = false := by
    intro x
    cases bfdAndRlm <;> simp [ScgActivation.deactivate, ScgActivation.deactivateMonitored,
      ScgActivation.deactivateUnmonitored]
  unfold scgAfterCompletion runScgSteps Completion.submission
  rcases h with p | p | ⟨p, k⟩ | ⟨p, n, k⟩
  · simp only [p, st, Completion.deactivation, Completion.when_]
    split <;> cases Completion.scgSync m <;> simp [off]
  · simp only [p, st, Completion.deactivation, Completion.when_]
    cases Completion.scgSync m <;> simp [off]
  · simp [p, st, k, Completion.when_, off]
  · simp only [p, st, n, k, Completion.when_]
    cases (Completion.mcgSync m && c.taReport) <;> cases c.firstAfterReestablishment <;>
      simp [off]

/-- SCG activation without SN message (5.3.5.13b1): on SRB1 in NR-DC, without
`mrdc-SecondaryCellGroupConfig` and `scg-State`, the SCG ends activated. -/
@[req "REQ-38331-5.3.5.3-155"]
theorem scg_activated_without_sn_message (c : Completion.Ctx) (m : Reception.Message)
    (bfdAndRlm wasConnected srb3Configured srb3Released lowerNeedsRa : Bool)
    (s : ScgActivation.Scg) (p : c.path = .srb1) (n : c.nrDc = true) (k : m.mrdc = none)
    (st : c.scgState = false) :
    (scgAfterCompletion c m bfdAndRlm wasConnected srb3Configured srb3Released lowerNeedsRa
      s).1.activated = true := by
  have on : ∀ x : ScgActivation.Scg,
      (ScgActivation.activateOnReconfiguration bfdAndRlm lowerNeedsRa x).1.activated = true := by
    intro x
    cases h : x.activated <;> simp [ScgActivation.activateOnReconfiguration,
      ScgActivation.resume, ScgActivation.activateMonitoring, h]
  unfold scgAfterCompletion runScgSteps Completion.submission
  simp only [p, st, n, k, Completion.when_]
  cases (Completion.mcgSync m && c.taReport) <;> cases c.firstAfterReestablishment <;>
    simp [on]

/-- Once the random access of the reconfiguration with sync of the SCG succeeds,
the successful PSCell change or addition report is determined (5.7.10.7) if the
completion ordered it. -/
@[req "REQ-38331-5.3.5.3-138" "REQ-38331-5.3.5.3-144" "REQ-38331-5.3.5.3-151"]
def pscellReportAfterRandomAccess (c : Completion.Ctx) (m : Reception.Message)
    (randomAccessSucceeded : Bool) (stored : Option UeInfo.SprReport) (t : UeInfo.PsTiming)
    (content : Nat) : Option UeInfo.SprReport :=
  if Completion.Step.determineSuccessPsCellAfterRa ∈ Completion.submission c m ∧
      randomAccessSucceeded = true then
    UeInfo.newSprReport stored t content
  else stored

#guard (scgAfterCompletion { path := .eutra false false } {} false false false false false
  { activated := false }).1.activated
#guard (scgAfterCompletion { path := .nrScg } {} false false false false false
  { activated := false }).1.activated
#guard !(scgAfterCompletion { path := .eutra false false, scgState := true } {} false false
  false false false {}).1.activated
#guard !(scgAfterCompletion { path := .eutraSrb3Transfer, scgState := true } {} false false
  false false false {}).1.activated

/-- After an MCG reconfiguration with sync, every running T390 stops and the
actions of 5.3.14.4 are performed for the categories it alleviates. -/
@[req "REQ-38331-5.3.5.3-175"]
def mcgSyncAlleviation (mcgSync : Bool) (st : Uac.State) (told : Nat → Bool)
    (multicast : Bool) : Uac.State × List Uac.Follow :=
  if mcgSync then SetupSteps.setupStopsT390 st told multicast else (st, [])

#guard (mcgSyncAlleviation true { t390 := [(3, 4000)] } (fun _ => true) false).2 =
  [.informUpperLayers 3]

/-- The MUSIM timers of the assistance information sent again: the leave without
response timer of `musim-LeaveAssistanceConfig` and the wait timer of
`musim-CapabilityRestrictionConfig`. -/
inductive MusimTimer where
  | leaveWithoutResponse (value : Nat)
  | wait (value : Nat)
  deriving Repr, DecidableEq

/-- For a cell group with reconfiguration with sync whose assistance information
is sent again, each configured MUSIM timer is started or restarted with its
configured value. -/
@[req "REQ-38331-5.3.5.3-187"]
def musimTimers (sync recent : Bool) (leave wait : Option Nat) : List MusimTimer :=
  if sync && recent then
    (leave.map .leaveWithoutResponse).toList ++ (wait.map .wait).toList
  else []

/-- The session status reports of a conditional reconfiguration, each paired
with the SRB that carries it: SRB4. -/
@[req "REQ-38331-5.3.5.3-192"]
def sessionStatusOverSrb (c : Completion.Ctx) (s : Completion.SyncSuccess)
    (r : Completion.Recent) : List (Nat × Completion.Resend) :=
  (Completion.resendSessionAndMbs c s r).filterMap fun
    | .appSessionStatus i => some (4, .appSessionStatus i)
    | _ => none

#guard musimTimers true true (some 10) (some 20) = [.leaveWithoutResponse 10, .wait 20]
#guard musimTimers false true (some 10) none = []
#guard sessionStatusOverSrb { path := .srb1, appliedCond := some (false, 1) } { mcg := true }
  { srb4InTarget := true, sessions := [(7, true, true)] } = [(4, .appSessionStatus 7)]

/-- The `csi-LoggedMeasurementConfigToAddModList` of the SpCell configuration:
each entry is stored as in 5.5c, and the result says for each identity whether
its logging runs. An absent list is empty and starts nothing. -/
@[req "REQ-38331-5.3.5.5.7-014"]
def spCellCsiLogging (configs : MeasLog.CsiConfigs) (received : List MeasLog.CsiConfig)
    (trigger : Nat → MeasLog.CsiTrigger) (memoryFull running : Bool) :
    MeasLog.CsiConfigs × List (Nat × Bool) :=
  received.foldl (fun st c =>
    let r := MeasLog.addModCsiConfig st.1 c
    (r.1, st.2 ++ [(r.2, MeasLog.csiLogging
      (if c.eventTriggered then some (trigger c.id) else none) memoryFull running)])) (configs, [])

#guard (spCellCsiLogging [] [{ id := 1, content := 0 }] (fun _ => ⟨false, false⟩) false false).2 =
  [(1, true)]
#guard (spCellCsiLogging [] [{ id := 2, content := 0, eventTriggered := true }]
  (fun _ => ⟨false, true⟩) false true).2 = [(2, false)]
#guard (spCellCsiLogging [] [] (fun _ => ⟨true, false⟩) false false).2 = []

/-- When the inability to comply leads to the SCG failure information procedure
(5.7.3), the failure it reports is the SCG reconfiguration error, encoded in the
failure type fields of the message. -/
@[req "REQ-38331-5.3.5.8.2-004" "REQ-38331-5.3.5.8.2-011"]
def scgReconfigErrorReport (c : ReconfigFailure.Context) :
    Option (FailInfo.Base × Option FailInfo.Extension) :=
  if (ReconfigFailure.enDcOverSrb3 c ++ ReconfigFailure.nrOverSrb3 c).contains
      .scgFailureInformation then
    some (FailInfo.encode (c.path == .enDc true) .reconfigFailure)
  else none

#guard scgReconfigErrorReport { path := .enDc true } = some (.scgReconfigFailure, none)
#guard scgReconfigErrorReport { path := .nr true } = some (.scgReconfigFailure, none)
#guard scgReconfigErrorReport { path := .nr true, mcgSuspended := true } = none

/-- When the expiry handling stores the handover failure information, with or
without DAPS fallback, the fields of `VarRLF-Report` are those of 5.3.10.5, with
the DAPS fields after a fallback to the source PCell. -/
@[req "REQ-38331-5.3.5.8.3-017" "REQ-38331-5.3.5.8.3-021"]
def handoverFailureReport (e : ReconfigFailure.Expiry) (c : ReconfigFailure.SyncContext)
    (h : RlfReport.Hof) (d : RlfReport.Daps) :
    Option (RlfReport.HofFields × Option RlfReport.DapsFields) :=
  if (ReconfigFailure.dapsReport e c ++ ReconfigFailure.revertAndReestablish e c).contains
      .storeHandoverFailure then
    some (RlfReport.handoverFailure h,
      if ReconfigFailure.fallsBack e c then some (RlfReport.handoverFailureDaps d) else none)
  else none

/-- When the expiry of T304 of the SCG leads to the SCG failure information
procedure (5.7.3), the failure it reports is the reconfiguration with sync
failure, encoded in the failure type fields of the message. -/
@[req "REQ-38331-5.3.5.8.3-025"]
def scgSyncFailureReport (e : ReconfigFailure.Expiry) (c : ReconfigFailure.SyncContext) :
    Option (FailInfo.Base × Option FailInfo.Extension) :=
  if (ReconfigFailure.scgT304Expiry e c).contains .scgFailureInformation then
    some (FailInfo.encode (!c.nrDc) .syncReconfigFailure)
  else none

#guard scgSyncFailureReport .scgT304 {} = some (.synchReconfigFailureScg, none)
#guard scgSyncFailureReport .scgT304 { mcgSuspended := true } = none

/-- What the UE holds when a subsequent CPAC candidate is executed. -/
structure CpacUe where
  items : List SubsequentCpac.Item := []
  bearers : List SubsequentCpac.Bearer := []
  sk : SubsequentCpac.SkState := {}
  deriving Repr, DecidableEq

/-- Execution of a selected entry that has a `subsequentCondReconfig`
(5.3.5.13.5): the configuration is reduced, the default values are taken, the
keys and bearers are handled as in 5.3.5.13.8 and the stored `condRRCReconfig`
is applied by the reconfiguration procedure. -/
@[req "REQ-38331-5.3.5.13.5-006" "REQ-38331-5.3.5.13.8-096"]
def subsequentCpacExecution (stored : List (Nat × Reception.Message)) (ctx : Reception.Ctx)
    (c : SubsequentCpac.Candidate) (e : Conditional.Entry) (u : CpacUe) (d : Reception.Config) :
    CpacUe × List SubsequentCpac.Defaults × List SubsequentCpac.Action × Reception.Step :=
  match Conditional.execute e with
  | .applyStored _ => (u, [], [], (d, []))
  | .subsequentCpac id =>
    let r := SubsequentCpac.execute { c with securitySet := e.securityCellSetId } u.sk
    ({ items := u.items.filter (SubsequentCpac.survives c.stored),
       bearers := u.bearers.map (SubsequentCpac.strip c.stored),
       sk := r.1 },
      [SubsequentCpac.mcgDefaults c.stored, SubsequentCpac.scgDefaults c.stored], r.2,
      Reception.when_ (stored.lookup id) (Reception.receive ctx) d)

/-- Execution of a selected entry without `subsequentCondReconfig`: the stored
`condRRCReconfig` is applied by the reconfiguration procedure. -/
@[req "REQ-38331-5.3.5.13.5-007"]
def applyStoredCondReconfiguration (stored : List (Nat × Reception.Message)) (c : Reception.Ctx)
    (e : Conditional.Entry) : Reception.Stage := fun d =>
  match Conditional.execute e with
  | .applyStored id =>
    match stored.lookup id with
    | some m => Reception.receive c m d
    | none => (d, [])
  | .subsequentCpac _ => (d, [])

/-- Selection of the `sk-Counter` value of a subsequent CPAC candidate
(5.3.5.13.8): the first value of a set other than the serving one is selected and
the security key update procedure of 5.3.5.7 is performed with it. -/
@[req "REQ-38331-5.3.5.13.8-024"]
def selectSkCounterAndUpdateKey (set : Option Nat) (s : SubsequentCpac.SkState) :
    SubsequentCpac.SkState × List KeyUpdate.Action :=
  let r := SubsequentCpac.skStep set s
  (r.1, r.2.flatMap fun a =>
    match a with
    | .selectSkCounter v => KeyUpdate.keyUpdate (.skCounter v)
    | _ => [])

#guard (selectSkCounterAndUpdateKey (some 2) { lists := [(2, [7])] }).2 =
  KeyUpdate.secondaryUpdate 7

/-- What the PDCP entity of an SRB is configured to apply with the keys of the
secondary key (`S-KgNB`). -/
inductive SrbProtection where
  /-- The integrity protection algorithm and `KRRCint`. -/
  | integrity (srb : Nat)
  /-- The ciphering algorithm and `KRRCenc`. -/
  | ciphering (srb : Nat)
  deriving Repr, DecidableEq

/-- With a new `sk-Counter` value, SRB3 and SRB5 of an MCG entry apply the
integrity protection and the ciphering of the secondary key (5.3.5.13.8). -/
@[req "REQ-38331-5.3.5.13.8-043" "REQ-38331-5.3.5.13.8-044"]
def snSrbProtection (st : SubsequentCpac.Stored) (newCounter : Bool) (srbs : List Nat) :
    List SrbProtection :=
  if newCounter then
    (SubsequentCpac.snSrbs st srbs).flatMap fun i => [.integrity i, .ciphering i]
  else []

#guard snSrbProtection .mcg true [1, 3] = [.integrity 3, .ciphering 3]

/-- On `RRCRelease` a running T316 is stopped: with fast MCG recovery reporting
its elapsed time and the PSCell, by global identity if available and else by
physical identity and frequency, go to `VarRLF-Report`. -/
@[req "REQ-38331-5.3.8.3-006" "REQ-38331-5.3.8.3-007"]
def releaseStopsT316 (s : MobNr.State) : MobNr.State := MobNr.stopT316 s

theorem release_records_t316 (s : MobNr.State) (elapsed : Nat) (h : s.t316 = some elapsed)
    (k : s.supportsFastMcgReport = true) :
    ((releaseStopsT316 s).rlfReport.map fun r => (r.elapsedT316, r.pscell)) =
      some (some elapsed,
        some (MobNr.psCellId s.pscellCgi s.pscellPci s.pscellFrequency)) := by
  simp [releaseStopsT316, MobNr.stopT316, h, k]

/-- On `RRCRelease` with `measIdleConfig`, a running T331 is stopped and the
actions of 5.7.8.3 release `VarMeasIdleConfig`. -/
@[req "REQ-38331-5.3.8.3-022"]
def releaseIdleConfig {α : Type} (t331Running : Bool) (config : Option α) : Option α :=
  IdleMeas.configAfterT331 t331Running config

/-- On `RRCRelease` with `suspendConfig` the preconfigured positioning SRS of
the validity areas is stored, and the actions of 5.7.20 apply the one of the
camped cell after a resume for SRS positioning. -/
@[req "REQ-38331-5.3.8.3-041"]
def storeSrsAreas (releaseAfterPosResume : Bool) (received : List (List Nat × Nat))
    (cell : Nat) : List (List Nat × Nat) × List IabPos.SrsAction :=
  (received, IabPos.srsForCell releaseAfterPosResume received cell)

/-- The LTM configuration release procedure of 5.3.5.18.7 for the MCG and then
for the SCG. -/
@[req "REQ-38331-5.3.8.3-043"]
def suspendReleasesLtm : Reest.Stage := Reest.releaseLtm

/-- Every entry of the MCG and of the SCG `VarConditionalReconfig` is removed. -/
@[req "REQ-38331-5.3.8.3-044"]
def suspendRemovesConditional (d : Reception.Config) : Reception.Config :=
  { d with cond := { d.cond with entries := [] },
           scgCond := { d.scgCond with entries := [] } }

/-- The conditional measurement identities of the MCG and of the SCG are removed
with their reporting configurations, and the objects that only they use. -/
@[req "REQ-38331-5.3.8.3-046" "REQ-38331-5.3.8.3-047" "REQ-38331-5.3.8.3-048"]
def suspendRemovesCondMeas (d : Reception.Config) : Reception.Config :=
  { d with meas := Reest.removeCondMeas d.meas, scgMeas := Reest.removeCondMeas d.scgMeas }

/-- `RRCRelease` with `suspendConfig` and `MobilityFromNRCommand` stop a running
T390 for every category in `running`; the alleviation actions of 5.3.14.4 then
run for each of them. `st` is the barring state at that point, with T302 already
started if a release carried `waitTime`. -/
@[req "REQ-38331-5.3.8.3-094" "REQ-38331-5.4.3.3-009"]
def releaseAlleviates (st : Uac.State) (running : List Nat) (upperToldBarred : Nat → Bool)
    (multicast : Bool) : List (Nat × List Uac.Follow) :=
  (running.filter (Uac.alleviatedByT390 st)).map fun c =>
    (c, Uac.onAlleviation c (upperToldBarred c) multicast)

/-- `resumeIndication`: the entered `RRC_INACTIVE` UE handles a paging record
with its stored full I-RNTI as in 5.3.2.3. -/
@[req "REQ-38331-5.3.8.3-098"]
def releaseResumeIndication (indicated : Bool) (u : PagingRest.Ue)
    (causeSupported accessType mtSdt : Bool) (g : PagingRest.GroupList) :
    List PagingRest.Outcome :=
  if indicated then
    PagingRest.record { u with inactive := true } causeSupported accessType mtSdt g
      (.fullIRnti u.iRnti)
  else []

/-- The multicast PTM configuration is applied when `multicastConfigInactive` is
set up for a session the UE still listens to and it stays on the same cell: each
configured MRB gets its entities as in 5.10.3, in place of those of the same
identity. -/
@[req "REQ-38331-5.3.8.3-099"]
def releaseAppliesPtm (m : ReleaseContent.Multicast) (s : Mbs.Established)
    (configured : List Mbs.MrbInfo) (cell : Nat) : Mbs.Established :=
  if m.setup && m.ptmForListenedSession && m.sameCell then
    configured.foldl (fun s i =>
      Mbs.establishMulticast
        { s with mrbs := Mbs.releaseEntities s.mrbs .multicast i.mrbId i.sessionId } i cell) s
  else s

/-- The bearers of the source MCG whose transmission and reception a source RLF
suspends: all DRBs and all multicast MRBs. -/
@[req "REQ-38331-5.3.10.3-003"]
def sourceRlfSuspends (sourceMcg : List ReleaseContent.Bearer) : List ReleaseContent.Bearer :=
  sourceMcg.filter fun b =>
    match b.kind with
    | .drb | .multicastMrb _ => true
    | _ => false

inductive ScgDetection where
  | ignored
  | reportRlcFailure
  | scgRlf (follow : List LinkFail.ScgFollow)
  deriving Repr, DecidableEq

/-- What an SCG trigger leads to: T310 or T312 expiry in the PSCell, a random
access problem or a consistent uplink LBT failure from the SCG MAC, the maximum
number of retransmissions from the SCG RLC, or a BH RLF indication from the SCG
at an IAB node. `scellDuplication` says that CA duplication is configured and
activated for the SCG and that the logical channel of an RLC indication may only
use SCells. -/
@[req "REQ-38331-5.3.10.3-015" "REQ-38331-5.3.10.3-016"]
def detectScg (c : LinkFail.ScgCtx) (iabNode scellDuplication : Bool)
    (t : LinkFail.Trigger) : ScgDetection :=
  if t = .bhRlf ∧ iabNode = false then .ignored
  else if t = .rlcMaxRetx ∧ scellDuplication = true then .reportRlcFailure
  else .scgRlf (LinkFail.afterScgRlf { c with duplicationReportOnly := false })

/-- The SCG failure cause of 5.7.3.5 for what the UE detected. -/
def scgReportCause : LinkFail.Trigger → FailInfo.ScgCause
  | .t310 => .t310Expiry
  | .t312 => .t312Expiry
  | .randomAccess true => .beamFailureRecovery
  | .randomAccess false => .randomAccess
  | .rlcMaxRetx => .rlcMaxRetx
  | .lbt => .lbtFailure
  | .bhRlf => .bhRlf

/-- `scg-FailureCause` of the `VarRLF-Report` for an SCG failure that follows the
MCG failure while T316 runs. -/
@[req "REQ-38331-5.3.10.3-021"]
def scgCauseAfterMcg (c : LinkFail.ScgCtx) (supported t316Running : Bool)
    (pscell : RlfReport.CellId) (t : LinkFail.Trigger) (mcgAt scgAt : Nat) :
    Option FailInfo.ScgCause :=
  (LinkFail.scgAfterMcg c supported t316Running pscell 0 mcgAt scgAt).map fun _ =>
    scgReportCause t

/-- The successful handover report determination of 5.7.10.6 at an inter-RAT
handover to E-UTRA, when it is due: the causes that make the UE store a report.
There is no reconfiguration with sync, so T304 gives no cause. -/
@[req "REQ-38331-5.4.3.4-002"]
def interRatSuccessReport (s : MobNr.Source) (target : MobNr.Target) (t316WasRunning : Bool)
    (timing : SuccessHoContent.Timing) : List SuccessHoContent.Cause :=
  if MobNr.successReportDue s target t316WasRunning then
    SuccessHoContent.causes { timing with syncReconfiguration := false }
  else []

/-- A failed mobility from NR towards E-UTRA makes a UE that supports the
inter-RAT report store the handover failure information of 5.3.10.5. -/
@[req "REQ-38331-5.4.3.5-002" "REQ-38331-5.4.3.5-008"]
def mobilityFailureReport (c : MobNr.Command) (supportsReport : Bool)
    (m : RlfReport.Mobility) : Option RlfReport.MobilityReport :=
  if MobNr.storesHoFailure c supportsReport then
    some (RlfReport.mobilityFailure
      { m with toEutra := true, eutraReport := true,
               voiceFallbackIndication := c.voiceFallback })
  else none

/-- After a fallback that did not connect, a selected E-UTRA cell makes the UE
perform the actions of 5.3.11 with release cause 'RRC connection failure'. -/
@[req "REQ-38331-5.4.3.5-003"]
def fallbackFailureGoesIdle (ctx : FiveGLean.Core.TCtx T) (search : MobNr.CellSearch)
    (sourceConfig : Nat) : Option Reaction :=
  match MobNr.afterFallbackSearch search sourceConfig with
  | .toIdle _ => some (goIdle ctx .rrcConnectionFailure none)
  | .revertAndReestablish _ => none

/-- At MCG radio link failure without AS security the UE performs the actions of
5.3.11 with release cause 'other'; with AS security but without the bearers that
`bearersSetUp` names, with release cause 'RRC connection failure'. -/
@[req "REQ-38331-5.3.10.3-026" "REQ-38331-5.3.10.3-028"]
def mcgRlfGoesIdle (ctx : FiveGLean.Core.TCtx T) (s : McgRlf.Situation) : Option Reaction :=
  match McgRlf.action s with
  | .idle _ =>
    some (goIdle ctx (if s.securityActivated then .rrcConnectionFailure else .other) none)
  | _ => none

/-- `scg-FailureCause` of the `VarRLF-Report` when the SCG transmission was
already suspended at the MCG failure: the cause of 5.7.3.5 for what the UE
detected on the SCG. -/
@[req "REQ-38331-5.3.10.3-035"]
def scgCauseBeforeMcg (s : McgRlf.Situation) (scgTrigger : LinkFail.Trigger) :
    Option FailInfo.ScgCause :=
  (McgRlf.report s).scgFailureCause.map fun _ => scgReportCause scgTrigger

/-- `elapsedTimeSCG-Failure`: the time from the SCG failure at `scgAt` to the
MCG failure at `mcgAt`, reported when the SCG was suspended by that failure. -/
@[req "REQ-38331-5.3.10.3-036"]
def scgToMcgElapsed (s : McgRlf.Situation) (scgAt mcgAt : Nat) : Option Nat :=
  (McgRlf.report s).elapsedScgFailure.map fun _ => mcgAt - scgAt

/-- What the initiation of the MCG failure information procedure suspends on the
MCG: all SRBs except SRB0, all DRBs and multicast MRBs, and the BH RLC channels
if any. -/
@[req "REQ-38331-5.7.3.5-037"]
def mcgSuspends (bearers : List ReleaseContent.Bearer) (bhRlcChannels : List Nat) :
    List ReleaseContent.Bearer × List Nat :=
  (bearers.filter fun b =>
    match b.kind with
    | .srb | .drb | .multicastMrb _ => true
    | .srb0 | .broadcastMrb => false,
   bhRlcChannels)

end FiveGLean.TS38331.ReconfigSteps
