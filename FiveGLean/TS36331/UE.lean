/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS36331.Messages
import FiveGLean.TS38331.UE

/-!
# TS 36.331 clause 5.3: the E-UTRA UE RRC state machine, with EN-DC

One executable timed machine (`docs/LTS.md`) for the connection control
procedures of the E-UTRA master node side, including what (NG)EN-DC adds to
them: the NR secondary cell group, NR radio bearers, MR-DC release, fast MCG
link recovery (T316) and NR SCG failure reporting.

| Procedure | Clauses |
|---|---|
| Connection establishment and reject | 5.3.3 |
| Reconfiguration without and with mobility, T304 expiry | 5.3.5.3 to 5.3.5.6 |
| Re-establishment | 5.3.7 |
| Connection resume | 5.3.3.3a, 5.3.3.4a, 5.3.3.8 |
| Connection release, leaving RRC_CONNECTED | 5.3.8, 5.3.12 |
| Radio link failure | 5.3.11 |
| NR SCG failure and MCG failure information | 5.6.13a, 5.6.26 |
| Handover to E-UTRA, mobility from E-UTRA | 5.4.2, 5.4.3 |

NR bearers are configured with the radio bearer procedure of TS 38.331
clause 5.3.5.6 (`FiveGLean.TS38331.Bearers.apply`). Lower layers and cell
selection are the environment. An event that the specification does not
expect in the current state is ignored (see `ambiguities.md`).
-/

namespace FiveGLean.TS36331

open FiveGLean.Core FiveGLean.Spec
open FiveGLean.TS38331 (Bearers RadioBearerConfig)

/-- The RRC state of the UE (clause 4.2.1). -/
inductive RrcState where
  | idle
  | inactive
  | connected
  deriving Repr, DecidableEq

/-- The procedure in progress, if any. -/
inductive Proc where
  | none
  | establishing
  | reestSelecting (cause : ReestablishmentCause)
  | reestWaiting
  | resuming
  deriving Repr, DecidableEq

/-- What (NG)EN-DC adds to the UE context. -/
structure EnDc where
  /-- An NR SCG is configured. -/
  scg : Bool := false
  scgDeactivated : Bool := false
  scgSuspended : Bool := false
  /-- A PSCell addition or change is ongoing (NR T304 running). -/
  pscellChange : Bool := false
  skCounter : Option (Fin 65536) := none
  deriving Repr, DecidableEq

/-- The radio configuration that a reconfiguration changes. It is saved before
a handover so that it can be restored if T304 expires. -/
structure RadioCfg where
  /-- Bearers with E-UTRA PDCP. -/
  eutra : Bearers := {}
  /-- Bearers configured with NR PDCP by `nr-RadioBearerConfig1/2`. -/
  nr : Bearers := {}
  endc : EnDc := {}
  /-- Configured value of T316. -/
  t316 : Option (Fin 10) := Option.none
  deriving Repr, DecidableEq

/-- The UE RRC entity. The default value is `RRC_IDLE` with nothing
configured. -/
structure UE where
  rrc : RrcState := .idle
  proc : Proc := .none
  security : Bool := false
  cfg : RadioCfg := {}
  /-- MCG transmission is suspended (fast MCG link recovery). -/
  mcgSuspended : Bool := false
  /-- Configuration used in the source PCell while a handover is ongoing. -/
  source : Option RadioCfg := Option.none
  outOfSync : Nat := 0
  inSync : Nat := 0
  firstAfterReest : Bool := false
  /-- A mobility from E-UTRA is ongoing. -/
  outgoing : Option MobilityCmd := Option.none
  /-- A handover to E-UTRA from another RAT is ongoing. -/
  incoming : Bool := false
  deriving Repr, DecidableEq

/-- Indications from lower layers and cell selection. -/
inductive LowerInd where
  | outOfSync
  | inSync
  | randomAccessProblem
  | rlcMaxRetx
  | integrityFailure
  /-- MAC completed the random access on the target PCell. -/
  | randomAccessSuccess
  /-- Cell selection picked a suitable E-UTRA cell. -/
  | eutraCellSelected
  /-- Cell selection picked a cell of another RAT. -/
  | interRatCellSelected
  /-- The cell selected for re-establishment is no longer suitable
  (TS 36.304). -/
  | selectedCellUnsuitable
  /-- NR RRC (TS 38.331) detected a failure of the NR SCG. -/
  | nrScgFailure
  /-- NR RRC completed the PSCell addition or change. -/
  | nrPscellChangeDone
  /-- The handover, cell change order or CS fallback to the target RAT
  succeeded. -/
  | mobilitySuccess
  /-- The UE could not connect to the target RAT, or could not comply with the
  command. -/
  | mobilityFailure
  deriving Repr, DecidableEq

/-- Requests from upper layers. -/
inductive UpperReq where
  | establish
  | abortEstablishment
  /-- Resume a suspended connection, or leave `RRC_INACTIVE`. -/
  | resume
  deriving Repr, DecidableEq

/-- Inputs. `ok` is the outcome of the UE-dependent check of the message:
integrity for `securityModeCommand`, ability to comply for a
reconfiguration. -/
inductive Input where
  | dl (m : DlMsg) (ok : Bool)
  | lower (i : LowerInd)
  | upper (r : UpperReq)
  /-- `RRCConnectionReconfiguration` received through another RAT: handover to
  E-UTRA. -/
  | handoverToEutra (type : HandoverType) (r : Reconfig) (t304 : Fin 8) (ok : Bool)
  deriving Repr, DecidableEq

/-- Why the UE left `RRC_CONNECTED` (clause 5.3.12). -/
inductive LeaveCause where
  | other
  | rrcConnectionFailure
  | loadBalancingTauRequired
  | csFallbackHighPriority
  | rrcSuspension
  deriving Repr, DecidableEq

/-- Indications to upper layers. -/
inductive UpperInd where
  | connected
  | establishmentFailure
  | released (cause : LeaveCause)
  | suspended
  /-- Access barring applies to all access categories except '0' and '2'. -/
  | accessBarred
  | barringAlleviated
  | csFallbackFailure
  /-- The resume request was answered by `RRCConnectionSetup`. -/
  | resumeFallback
  /-- Resume failed; `suspended` says whether the suspended context is kept. -/
  | resumeFailure (suspended : Bool)
  /-- The core network changed from 5GC to EPC. -/
  | cnChangedToEpc
  deriving Repr, DecidableEq

/-- Actions on lower layers that the specification orders. -/
inductive LowerCmd where
  | resetMac
  | resetMcgMac
  | resetScgMac
  | reestablishPdcpRlc
  | reestablishRlc
  /-- Apply integrity protection and ciphering with the configured algorithms and
  keys at once, to all subsequent messages. -/
  | applyAsSecurity
  | mrdcRelease
  | scgActivate
  | scgDeactivate
  | deriveAsKeys (type : HandoverType)
  | releaseAsContext
  | accessTargetRat (rat : TargetRat)
  deriving Repr, DecidableEq

inductive Output where
  | ul (m : UlMsg)
  | upper (i : UpperInd)
  | lower (c : LowerCmd)
  deriving Repr, DecidableEq

/-- Static parameters: the `UE-TimersAndConstants` of the serving cell and the
core network. -/
structure Config where
  tc : UETimersAndConstants
  /-- The UE is connected to 5GC (otherwise to EPC). -/
  fiveGc : Bool := false

/-- New state, timer commands, outputs. -/
abbrev Reaction := UE × List (TimerCmd T) × List Output

/-- Ignore an event. -/
def stay (s : UE) : Reaction := (s, [], [])

/-! ## Leaving RRC_CONNECTED and re-establishment -/

/-- The timers that clause 5.3.12 stops: all except T302 (the other
exceptions, T320 to T331, are not modelled). -/
def stopAllExceptT302 : List (TimerCmd T) :=
  [.stop .t300, .stop .t301, .stop .t304, .stop .t310, .stop .t311, .stop .t316]

/-- Clause 5.3.12: the handling of T302 on leaving. -/
@[req "REQ-36331-5.3.12-004" "REQ-36331-5.3.12-005" "REQ-36331-5.3.12-006"]
def t302OnLeave (fiveGc running : Bool) (waitTime : Option (Fin 16)) :
    List (TimerCmd T) × List Output :=
  match waitTime with
  | some w => ([.start .t302 (msOfWaitTime w)], [.upper .accessBarred])
  | Option.none =>
    if running then ([.stop .t302], if fiveGc then [.upper .barringAlleviated] else [])
    else ([], [])

/-- Leaving `RRC_CONNECTED` or `RRC_INACTIVE` without suspension (clause
5.3.12): reset MAC, stop the timers, discard the AS context and keys, release
all radio resources (the NR ones included) and enter `RRC_IDLE`. -/
@[req "REQ-36331-5.3.12-002" "REQ-36331-5.3.12-010"]
def leaveToIdle (cfg : Config) (ctx : TCtx T) (cause : LeaveCause) (waitTime : Option (Fin 16)) :
    Reaction :=
  let h := t302OnLeave cfg.fiveGc (ctx.timers.isRunning .t302) waitTime
  ({}, stopAllExceptT302 ++ h.1, .lower .resetMac :: h.2 ++ [.upper (.released cause)])

/-- All radio bearers except SRB0 are suspended. -/
def RadioCfg.suspendAll (c : RadioCfg) : RadioCfg :=
  { c with eutra := { c.eutra with suspended := true }, nr := { c.nr with suspended := true } }

/-- Leaving `RRC_CONNECTED` on suspension (clause 5.3.12): re-establish RLC,
keep the configuration as the UE AS context, suspend all bearers. -/
@[req "REQ-36331-5.3.12-012" "REQ-36331-5.3.12-023"]
def suspend (s : UE) (state : RrcState) : Reaction :=
  ({ s with rrc := state, proc := .none, cfg := s.cfg.suspendAll, mcgSuspended := false,
            source := Option.none, outOfSync := 0, inSync := 0, outgoing := Option.none,
            incoming := false },
    stopAllExceptT302,
    [.lower .resetMac, .lower .reestablishRlc, .upper .suspended])

/-- MR-DC release: the NR secondary cell group and its keys are released
(TS 38.331 clause 5.3.5.10). -/
def RadioCfg.mrdcRelease (c : RadioCfg) : RadioCfg := { c with endc := {} }

/-- Initiation of re-establishment (clause 5.3.7.2): stop T310 and T316, start
T311, suspend all bearers except SRB0, reset MAC, release the SCG and perform
MR-DC release, then select a cell. -/
@[req "REQ-36331-5.3.7.2-003" "REQ-36331-5.3.7.2-006" "REQ-36331-5.3.7.2-008"
  "REQ-36331-5.3.7.2-047"]
def initiateReestablishment (cfg : Config) (s : UE) (cause : ReestablishmentCause) : Reaction :=
  ({ s with proc := .reestSelecting cause, cfg := s.cfg.suspendAll.mrdcRelease,
            mcgSuspended := false, source := Option.none, outOfSync := 0, inSync := 0,
            outgoing := Option.none, incoming := false },
    [.stop .t310, .stop .t316, .stop .t304, .start .t311 (msOfT311 cfg.tc.t311)],
    .lower .resetMac :: if s.cfg.endc.scg then [.lower .mrdcRelease] else [])

/-- A failure that needs the connection to be recovered: before AS security is
activated the UE can only leave, with the given cause; otherwise it initiates
re-establishment (clauses 5.3.5.5, 5.3.11.3). -/
def recover (cfg : Config) (ctx : TCtx T) (s : UE) (cause : ReestablishmentCause)
    (idleCause : LeaveCause) : Reaction :=
  if s.security then initiateReestablishment cfg s cause
  else leaveToIdle cfg ctx idleCause Option.none

/-! ## Reconfiguration -/

/-- The E-UTRA dedicated radio resource configuration: release the listed DRBs,
add SRB2 and the new DRBs. -/
def applyEutra (r : Reconfig) (b : Bearers) : Bearers :=
  b.apply { srb2Add := r.srb2Add, drbToAdd := r.drbToAdd, drbToRelease := r.drbToRelease }

/-- `nr-Config` set to release, or `endc-ReleaseAndAdd`: MR-DC release (clause
5.3.5.3). -/
def releasesNr (r : Reconfig) : Bool :=
  r.nrConfig == some .release || r.endcReleaseAndAdd

/-- The (NG)EN-DC part of a reconfiguration, in the order of clause 5.3.5.3:
MR-DC release, then `sk-Counter`, then the NR secondary cell group, then the NR
radio bearer configurations. -/
def applyNr (r : Reconfig) (c : RadioCfg) : RadioCfg :=
  let c := if releasesNr r then c.mrdcRelease else c
  let e := c.endc
  let e := match r.skCounter with
    | some k => { e with skCounter := some k }
    | Option.none => e
  let e := match r.nrScg with
    | some g => { e with scg := true, scgDeactivated := r.scgStateDeactivated,
                         scgSuspended := false, pscellChange := g.withSync }
    | Option.none => if e.scg then { e with scgDeactivated := r.scgStateDeactivated } else e
  let nr := match r.nrRadioBearerConfig1 with
    | some b => c.nr.apply b
    | Option.none => c.nr
  let nr := match r.nrRadioBearerConfig2 with
    | some b => nr.apply b
    | Option.none => nr
  { c with endc := e, nr := nr }

/-- The whole configuration change of a reconfiguration message. -/
def applyReconfig (r : Reconfig) (c : RadioCfg) : RadioCfg :=
  let c := { c with eutra := applyEutra r c.eutra,
                    t316 := match r.t316 with | some v => some v | Option.none => c.t316 }
  applyNr r c

/-- The SCG (de)activation of an EN-DC reconfiguration that does not include
`nr-SecondaryCellGroupConfig` (clause 5.3.5.3). -/
@[req "REQ-36331-5.3.5.3-002" "REQ-36331-5.3.5.3-003"]
def scgStateCmds (r : Reconfig) (c : RadioCfg) : List Output :=
  if c.endc.scg && r.nrScg.isNone then
    [.lower (if r.scgStateDeactivated then .scgDeactivate else .scgActivate)]
  else []

/-- `RRCConnectionReconfiguration` without `mobilityControlInfo` (clause
5.3.5.3). After a re-establishment, the first one re-establishes PDCP and RLC
and resumes SRB2 and the DRBs. -/
@[req "REQ-36331-5.3.5.3-011" "REQ-36331-5.3.5.3-012" "REQ-36331-5.3.5.3-014"]
def onReconfiguration (s : UE) (r : Reconfig) : Reaction :=
  let c := applyReconfig r s.cfg
  let c := if s.firstAfterReest then
      { c with eutra := { c.eutra with suspended := false }, nr := { c.nr with suspended := false } }
    else c
  ({ s with cfg := c, firstAfterReest := false }, [],
    (if s.firstAfterReest then [.lower .reestablishPdcpRlc] else []) ++
    scgStateCmds r s.cfg ++
    (if releasesNr r && s.cfg.endc.scg then [.lower .mrdcRelease] else []) ++
    [.ul (.reconfigurationComplete r.nrScg.isSome)])

/-- `RRCConnectionReconfiguration` with `mobilityControlInfo` (handover, clause
5.3.5.4): without DAPS stop T310 and T316 and resume MCG transmission; start T304, reset MCG
and SCG MAC, re-establish PDCP and RLC, apply the configuration and answer. -/
@[req "REQ-36331-5.3.5.4-003" "REQ-36331-5.3.5.4-004" "REQ-36331-5.3.5.4-006"
  "REQ-36331-5.3.5.4-009"]
def onHandover (s : UE) (r : Reconfig) (t304 : Fin 8) : Reaction :=
  ({ s with cfg := applyReconfig r s.cfg, source := some s.cfg,
            mcgSuspended := r.daps && s.mcgSuspended, outOfSync := 0, inSync := 0 },
    (if r.daps then [] else [.stop .t310, .stop .t316]) ++ [.start .t304 (msOfT304 t304)],
    [.lower .resetMcgMac, .lower .resetScgMac, .lower .reestablishPdcpRlc] ++
    (if releasesNr r && s.cfg.endc.scg then [.lower .mrdcRelease] else []) ++
    [.ul (.reconfigurationComplete r.nrScg.isSome)])

/-! ## Connection resume -/

/-- `RRCConnectionResume` (clause 5.3.3.4a): stop T300, restore the stored AS
context, release the NR secondary cell group unless `restoreSCG` asks to keep
it, apply the dedicated configuration, resume all bearers and answer. -/
def onConnectionResume (s : UE) (restoreScg : Bool) (r : Reconfig) : Reaction :=
  let c := if restoreScg then s.cfg else s.cfg.mrdcRelease
  let c := applyReconfig r c
  ({ s with rrc := .connected, proc := .none, security := true,
            cfg := { c with eutra := { c.eutra with suspended := false },
                            nr := { c.nr with suspended := false } } },
    [.stop .t300],
    (if !restoreScg && s.cfg.endc.scg then [.lower .mrdcRelease] else []) ++
    [.upper .connected, .ul .resumeComplete])

/-- `RRCConnectionReject` in answer to a resume request (clause 5.3.3.8): start
T302. A UE in `RRC_IDLE` keeps its suspended context only if the message has
`rrc-SuspendIndication`; a UE in `RRC_INACTIVE` stays there. -/
@[req "REQ-36331-5.3.3.8-004"]
def onResumeReject (s : UE) (waitTime : Fin 16) (suspendIndication : Bool) : Reaction :=
  let timers : List (TimerCmd T) := [.stop .t300, .start .t302 (msOfWaitTime waitTime)]
  if s.rrc == .idle && !suspendIndication then
    ({}, timers, [.lower .resetMac, .upper .accessBarred, .upper (.resumeFailure false)])
  else ({ s with proc := .none }, timers,
    [.lower .resetMac, .upper .accessBarred, .upper (.resumeFailure true)])

/-! ## Inter-RAT and inter-system mobility -/

/-- Handover to E-UTRA from another RAT (clause 5.4.2.3): apply the
configuration, start T304, derive the AS keys, activate security and answer. A
message the UE cannot comply with is left to the source RAT (clause 5.4.2.4). -/
@[req "REQ-36331-5.4.2.3-014" "REQ-36331-5.4.2.3-031"]
def onHandoverToEutra (type : HandoverType) (r : Reconfig) (t304 : Fin 8) : Reaction :=
  ({ rrc := .connected, security := true, incoming := true,
     cfg := applyReconfig r { eutra := { srb1 := true } } },
    [.stop .t302, .start .t304 (msOfT304 t304)],
    (if type == .fivegcToEpc then [.upper .cnChangedToEpc] else []) ++
    [.lower (.deriveAsKeys type), .ul (.reconfigurationComplete r.nrScg.isSome)])

/-- `MobilityFromEUTRACommand` (clause 5.4.3.3): stop T310 and T316, start T304
when the command carries it, and access the target RAT. -/
@[req "REQ-36331-5.4.3.3-003" "REQ-36331-5.4.3.3-005" "REQ-36331-5.4.3.3-009"
  "REQ-36331-5.4.3.3-011"]
def onMobilityFromEutra (s : UE) (c : MobilityCmd) : Reaction :=
  ({ s with outgoing := some c, outOfSync := 0, inSync := 0 },
    [.stop .t310, .stop .t316] ++
    (match c.t304 with
      | some v => [.start .t304 (msOfT304 v)]
      | Option.none => []),
    [.lower (.accessTargetRat c.target)])

/-- Successful mobility from E-UTRA (clause 5.4.3.4). Towards E-UTRA of the
other core network the UE stays connected, on the target configuration. From
5GC towards NR it resets MAC, stops the timers and releases the AS security
context and the radio resources. Otherwise it leaves `RRC_CONNECTED`. -/
@[req "REQ-36331-5.4.3.4-002" "REQ-36331-5.4.3.4-004" "REQ-36331-5.4.3.4-005"
  "REQ-36331-5.4.3.4-007"]
def onMobilitySuccess (cfg : Config) (ctx : TCtx T) (s : UE) (c : MobilityCmd) : Reaction :=
  if c.target == .eutra then
    ({ s with outgoing := Option.none, mcgSuspended := false,
              cfg := applyReconfig c.reconfig { eutra := { srb1 := true } } },
      [.stop .t304], [.upper (.released .other)])
  else if cfg.fiveGc && c.target == .nr then
    ({}, .stop .t302 :: stopAllExceptT302, [.lower .resetMac, .lower .releaseAsContext])
  else leaveToIdle cfg ctx .other Option.none

/-- Failure of mobility from E-UTRA (clause 5.4.3.5): stop T304, report a failed
CS fallback, keep the source configuration and initiate re-establishment. -/
@[req "REQ-36331-5.4.3.5-002" "REQ-36331-5.4.3.5-003" "REQ-36331-5.4.3.5-004"
  "REQ-36331-5.4.3.5-006"]
def onMobilityFailure (cfg : Config) (s : UE) (c : MobilityCmd) : Reaction :=
  let r := initiateReestablishment cfg s .handoverFailure
  (r.1, r.2.1, (if c.csFallback then [.upper .csFallbackFailure] else []) ++ r.2.2)

/-- T304 expiry. A mobility from E-UTRA has failed (clause 5.4.3.5); a handover
to E-UTRA from another RAT has failed, so MAC is reset and the UE is left to the
source RAT (clause 5.4.2.5); otherwise an intra-E-UTRA handover has failed:
revert to the source configuration and initiate re-establishment (clause
5.3.5.6). -/
@[req "REQ-36331-5.4.2.5-003"]
def onT304Expiry (cfg : Config) (s : UE) : Reaction :=
  match s.outgoing, s.incoming, s.source with
  | some c, _, _ => onMobilityFailure cfg s c
  | Option.none, true, _ => ({}, [], [.lower .resetMac])
  | Option.none, false, some src =>
    initiateReestablishment cfg { s with cfg := src } .handoverFailure
  | Option.none, false, Option.none => stay s

/-! ## Radio link failure and failure information -/

/-- The conditions of clause 5.3.11.3 under which an MCG radio link failure is
reported through the SCG instead of causing re-establishment. -/
def fastMcgRecovery (s : UE) : Bool :=
  s.security && s.cfg.endc.scg && s.cfg.t316.isSome && !s.cfg.endc.scgSuspended &&
  !s.cfg.endc.scgDeactivated && !s.cfg.endc.pscellChange && !s.mcgSuspended

/-- MCG failure information (clause 5.6.26): stop T310, suspend MCG
transmission, reset MCG MAC, start T316 and send `MCGFailureInformation`. -/
@[req "REQ-36331-5.6.26.2-002" "REQ-36331-5.6.26.2-004" "REQ-36331-5.6.26.2-005"
  "REQ-36331-5.6.26.4-008"]
def mcgFailureInformation (s : UE) (t316 : Fin 10) : Reaction :=
  ({ s with mcgSuspended := true, outOfSync := 0, inSync := 0 },
    [.stop .t310, .start .t316 (msOfT316 t316)],
    [.lower .resetMcgMac, .ul .mcgFailureInformation])

/-- Radio link failure of the MCG (clause 5.3.11.3). -/
def mcgRadioLinkFailure (cfg : Config) (ctx : TCtx T) (s : UE) : Reaction :=
  match s.cfg.t316, fastMcgRecovery s with
  | some v, true => mcgFailureInformation s v
  | _, _ =>
    recover cfg ctx s .otherFailure (if s.security then .other else .rrcConnectionFailure)

/-- Failure of the NR SCG in EN-DC (clause 5.6.13a): if MCG transmission is not
suspended, suspend the SCG and report it with `SCGFailureInformationNR`;
otherwise initiate re-establishment (clause 5.3.7.2). -/
@[req "REQ-36331-5.6.13.5-008" "REQ-36331-5.6.13.5-011"]
def onNrScgFailure (cfg : Config) (s : UE) : Reaction :=
  if s.mcgSuspended then initiateReestablishment cfg s .otherFailure
  else if s.cfg.endc.scgSuspended then stay s
  else
    let e : EnDc := { s.cfg.endc with scgSuspended := true, pscellChange := false }
    ({ s with cfg := { s.cfg with endc := e } }, [],
      [.lower .resetScgMac, .ul .scgFailureInformationNr])

/-- Out-of-sync counting (clause 5.3.11.1): T310 starts after N310 consecutive
indications while none of T300, T301, T304, T311, T316 is running. -/
@[req "REQ-36331-5.3.11.1-003"]
def onOutOfSync (cfg : Config) (ctx : TCtx T) (s : UE) : Reaction :=
  if ctx.timers.isRunning .t300 || ctx.timers.isRunning .t301 || ctx.timers.isRunning .t304 ||
     ctx.timers.isRunning .t310 || ctx.timers.isRunning .t311 || ctx.timers.isRunning .t316 then
    ({ s with inSync := 0 }, [], [])
  else if countOfN310 cfg.tc.n310 ≤ s.outOfSync + 1 then
    ({ s with outOfSync := 0, inSync := 0 }, [.start .t310 (msOfT310 cfg.tc.t310)], [])
  else ({ s with outOfSync := s.outOfSync + 1, inSync := 0 }, [], [])

/-- In-sync counting (clause 5.3.11.2): N311 consecutive indications while T310
is running stop it. -/
@[req "REQ-36331-5.3.11.2-001" "REQ-36331-5.3.11.2-002"]
def onInSync (cfg : Config) (ctx : TCtx T) (s : UE) : Reaction :=
  if !ctx.timers.isRunning .t310 then ({ s with outOfSync := 0 }, [], [])
  else if countOfN311 cfg.tc.n311 ≤ s.inSync + 1 then
    ({ s with outOfSync := 0, inSync := 0 }, [.stop .t310], [])
  else ({ s with inSync := s.inSync + 1, outOfSync := 0 }, [], [])

/-! ## Messages -/

/-- `RRCConnectionSetup` while establishing (clause 5.3.3.4): apply the
configuration, stop T300 and T302, enter `RRC_CONNECTED` and answer. -/
@[req "REQ-36331-5.3.3.4-018" "REQ-36331-5.3.3.4-019" "REQ-36331-5.3.3.4-038"]
def onConnectionSetup : Reaction :=
  ({ rrc := .connected, cfg := { eutra := { srb1 := true } } },
    [.stop .t300, .stop .t302], [.upper .connected, .ul .connectionSetupComplete])

/-- `RRCConnectionReject` (clause 5.3.3.8): stop T300, reset MAC, start T302. -/
@[req "REQ-36331-5.3.3.8-002" "REQ-36331-5.3.3.8-004"]
def onConnectionReject (waitTime : Fin 16) : Reaction :=
  ({}, [.stop .t300, .start .t302 (msOfWaitTime waitTime)],
    [.lower .resetMac, .upper .accessBarred, .upper .establishmentFailure])

/-- `SecurityModeCommand` (clause 5.3.4.3): activate AS security if the
integrity check succeeds, otherwise keep the configuration and report the
failure. -/
@[req "REQ-36331-5.3.4.3-010" "REQ-36331-5.3.4.3-012" "REQ-36331-5.3.4.3-013"
  "REQ-36331-5.3.4.3-014"]
def onSecurityModeCommand (s : UE) (ok : Bool) : Reaction :=
  if ok then ({ s with security := true }, [], [.ul .securityModeComplete])
  else (s, [], [.ul .securityModeFailure])

/-- `RRCConnectionRelease` (clause 5.3.8.3). Connected to 5GC and without
AS security only `waitTime` is honoured; otherwise `rrc-Suspend` suspends the connection,
`rrc-InactiveConfig` moves the UE to `RRC_INACTIVE`, anything else releases
it. -/
def onRelease (cfg : Config) (ctx : TCtx T) (s : UE) (cause : ReleaseCauseIe) (inactive : Bool)
    (waitTime : Option (Fin 16)) : Reaction :=
  if !s.security && cfg.fiveGc then leaveToIdle cfg ctx .other waitTime
  else match cause with
    | .loadBalancingTauRequired => leaveToIdle cfg ctx .loadBalancingTauRequired waitTime
    | .csFallbackHighPriority => leaveToIdle cfg ctx .csFallbackHighPriority waitTime
    | .rrcSuspend => suspend s .idle
    | .other =>
      if inactive then suspend s .inactive else leaveToIdle cfg ctx .other waitTime

/-- `RRCConnectionReestablishment` (clause 5.3.7.5): stop T301, resume SRB1 and
answer. -/
@[req "REQ-36331-5.3.7.5-002" "REQ-36331-5.3.7.5-004" "REQ-36331-5.3.7.5-005"]
def onReestablishment (s : UE) : Reaction :=
  ({ s with proc := .none, firstAfterReest := true,
            cfg := { s.cfg with eutra := { s.cfg.eutra with srb1 := true } } },
    [.stop .t301], [.lower .applyAsSecurity, .ul .reestablishmentComplete])

/-- Downlink messages, by the state in which they are expected. -/
def onDl (cfg : Config) (ctx : TCtx T) (s : UE) (m : DlMsg) (ok : Bool) : Reaction :=
  match m with
  | .connectionSetup =>
    if s.proc == .establishing then onConnectionSetup
    else if s.proc == .resuming then
      let r := onConnectionSetup
      (r.1, r.2.1, .upper .resumeFallback :: r.2.2)
    else stay s
  | .connectionReject w ind =>
    if s.proc == .establishing then onConnectionReject w
    else if s.proc == .resuming then onResumeReject s w ind
    else stay s
  | .connectionResume restoreScg r =>
    if s.proc == .resuming then
      if ok then onConnectionResume s restoreScg r
      else leaveToIdle cfg ctx .rrcConnectionFailure Option.none
    else stay s
  | .securityModeCommand =>
    if s.rrc == .connected && s.proc == .none && !s.security then onSecurityModeCommand s ok
    else stay s
  | .reconfiguration r =>
    if s.rrc == .connected && s.proc == .none then
      if !ok then recover cfg ctx s .reconfigurationFailure .other
      else match r.mobility with
        | some t304 => if s.security then onHandover s r t304 else stay s
        | Option.none => onReconfiguration s r
    else stay s
  | .release cause inactive w =>
    if (s.rrc == .connected && s.proc == .none) || s.proc == .resuming then
      let r := onRelease cfg ctx s cause inactive w
      (r.1, .stop .t300 :: r.2.1, r.2.2)
    else stay s
  | .reestablishment =>
    if s.proc == .reestWaiting then onReestablishment s else stay s
  | .reestablishmentReject =>
    if s.proc == .reestWaiting then leaveToIdle cfg ctx .rrcConnectionFailure Option.none
    else stay s
  | .mobilityFromEutra c =>
    if s.rrc == .connected && s.proc == .none && s.security then
      if ok then onMobilityFromEutra s c else onMobilityFailure cfg s c
    else stay s

/-- T301 expired, or the cell selected for re-establishment is no longer
suitable (clause 5.3.7.7): leave `RRC_CONNECTED` with 'RRC connection
failure'. -/
@[req "REQ-36331-5.3.7.7-002"]
def onT301OrUnsuitable (cfg : Config) (ctx : TCtx T) (s : UE) : Reaction :=
  if s.proc == .reestWaiting then leaveToIdle cfg ctx .rrcConnectionFailure Option.none else stay s

/-- Lower layer indications. -/
def onLower (cfg : Config) (ctx : TCtx T) (s : UE) (i : LowerInd) : Reaction :=
  if s.rrc != .connected then stay s else
  match i with
  | .outOfSync => if s.proc == .none then onOutOfSync cfg ctx s else stay s
  | .inSync => if s.proc == .none then onInSync cfg ctx s else stay s
  | .randomAccessProblem =>
    if s.proc == .none && !ctx.timers.isRunning .t304 then mcgRadioLinkFailure cfg ctx s
    else stay s
  | .rlcMaxRetx => if s.proc == .none then mcgRadioLinkFailure cfg ctx s else stay s
  | .integrityFailure =>
    if s.proc == .none then recover cfg ctx s .otherFailure .other else stay s
  | .randomAccessSuccess =>
    if ctx.timers.isRunning .t304 && s.outgoing.isNone then
      ({ s with source := Option.none, incoming := false }, [.stop .t304], [])
    else stay s
  | .eutraCellSelected =>
    match s.proc with
    | .reestSelecting cause =>
      ({ s with proc := .reestWaiting }, [.stop .t311, .start .t301 (msOfT300 cfg.tc.t301)],
        [.ul (.reestablishmentRequest cause)])
    | _ => stay s
  | .interRatCellSelected =>
    match s.proc with
    | .reestSelecting _ => leaveToIdle cfg ctx .rrcConnectionFailure Option.none
    | _ => stay s
  | .selectedCellUnsuitable => onT301OrUnsuitable cfg ctx s
  | .nrScgFailure =>
    if s.proc == .none && s.security && s.cfg.endc.scg then onNrScgFailure cfg s else stay s
  | .nrPscellChangeDone =>
    ({ s with cfg := { s.cfg with endc := { s.cfg.endc with pscellChange := false } } }, [], [])
  | .mobilitySuccess =>
    match s.proc, s.outgoing with
    | .none, some c => onMobilitySuccess cfg ctx s c
    | _, _ => stay s
  | .mobilityFailure =>
    match s.outgoing with
    | some c => onMobilityFailure cfg s c
    | Option.none => stay s

/-- Upper layer requests (establishment: clauses 5.3.3.2 and 5.3.3.9). -/
@[req "REQ-36331-5.3.3.2-072" "REQ-36331-5.3.3.9-002" "REQ-36331-5.3.3.9-003"]
def onUpper (cfg : Config) (ctx : TCtx T) (s : UE) (r : UpperReq) : Reaction :=
  match r with
  | .establish =>
    if s.rrc == .idle && s.proc == .none then
      if ctx.timers.isRunning .t302 then (s, [], [.upper .establishmentFailure])
      else ({ s with proc := .establishing }, [.start .t300 (msOfT300 cfg.tc.t300)],
        [.ul .connectionRequest])
    else stay s
  | .abortEstablishment =>
    if s.proc == .establishing then
      ({}, [.stop .t300], [.lower .resetMac, .lower .reestablishRlc])
    else stay s
  | .resume =>
    if (s.rrc == .inactive || (s.rrc == .idle && s.security)) && s.proc == .none then
      if ctx.timers.isRunning .t302 then (s, [], [.upper (.resumeFailure true)])
      else ({ s with proc := .resuming }, [.start .t300 (msOfT300 cfg.tc.t300)],
        [.ul .resumeRequest])
    else stay s

/-- Timer expiries. -/
@[req "REQ-36331-5.3.7.6-002" "REQ-36331-5.6.26.5-002" "REQ-36331-5.3.3.6-002"]
def onExpiry (cfg : Config) (ctx : TCtx T) (s : UE) (t : T) : Reaction :=
  match t with
  | .t300 =>
    if s.proc == .establishing then
      ({}, [], [.lower .resetMac, .upper .establishmentFailure])
    else if s.proc == .resuming then
      ({ s with proc := .none }, [], [.lower .resetMac, .upper (.resumeFailure true)])
    else stay s
  | .t301 => onT301OrUnsuitable cfg ctx s
  | .t302 => (s, [], [.upper .barringAlleviated])
  | .t304 => onT304Expiry cfg s
  | .t310 => if s.proc == .none then mcgRadioLinkFailure cfg ctx s else stay s
  | .t311 =>
    match s.proc with
    | .reestSelecting _ => leaveToIdle cfg ctx .rrcConnectionFailure Option.none
    | _ => stay s
  | .t316 =>
    if s.proc == .none then recover cfg ctx s .otherFailure .other else stay s

/-- The handler of the timed machine. -/
def handle (cfg : Config) (ctx : TCtx T) (s : UE) : TEvent Input T → Reaction
  | .input (.dl m ok) => onDl cfg ctx s m ok
  | .input (.lower i) => onLower cfg ctx s i
  | .input (.upper r) => onUpper cfg ctx s r
  | .input (.handoverToEutra type r t304 ok) =>
    if ok && s.rrc == .idle && s.proc == .none then onHandoverToEutra type r t304 else stay s
  | .expiry t => onExpiry cfg ctx s t

/-- The E-UTRA UE RRC machine. -/
def machine (cfg : Config) : TimedMachine UE Input Output T where
  init := {}
  handle := handle cfg

end FiveGLean.TS36331
