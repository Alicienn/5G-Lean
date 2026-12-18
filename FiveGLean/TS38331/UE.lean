/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.Core.Timer
import FiveGLean.TS38331.Timers
import FiveGLean.TS38331.Messages

/-!
# TS 38.331 clauses 4.2.1 and 5.3: the UE RRC state machine

The three RRC states of the UE (`RRC_IDLE`, `RRC_INACTIVE`, `RRC_CONNECTED`,
clause 4.2.1) and the connection control procedures of clause 5.3 that move the
UE between them, as one executable timed machine (`docs/LTS.md`):

| Procedure | Clauses | Modelled here |
|---|---|---|
| Connection establishment | 5.3.3 | request, `RRCSetup`, T300 expiry, abortion |
| Connection reject | 5.3.15 | `RRCReject`, T302 |
| Initial AS security activation | 5.3.4 | `SecurityModeCommand` |
| Reconfiguration | 5.3.5.3, 5.3.5.6, 5.3.5.8 | radio bearers, reconfiguration with sync (T304), failures |
| Connection release and suspension | 5.3.8 | `RRCRelease` with and without `suspendConfig`, `waitTime` |
| Going to `RRC_IDLE` | 5.3.11 | all of the UE actions on timers, keys, bearers, contexts |
| Connection resume | 5.3.13 | request, `RRCResume`, T319 expiry, RNA update (T380) |
| Re-establishment | 5.3.7 | initiation, cell selection, T311, T301, `RRCReestablishment` |
| Radio link failure | 5.3.10 | N310/N311 counting, T310, RLF detection |
| Unified access control | 5.3.14 | the T302 rule; the barring draw of 5.3.14.5 is an input |

The machine works on the abstract message view of `FiveGLean.TS38331.Messages`.
Lower layers (MAC, RLC, PDCP, physical layer) and cell (re)selection
(TS 38.304, `FiveGLean.TS38304`) are the environment: their indications are
inputs. Implementation choices are inputs or parameters, never fixed: the
outcome of the integrity check of a message, the result of the access barring
draw of clause 5.3.14.5, the suitability of a selected cell, and the order of
simultaneous timer expiries.

Totality: an event that the specification does not expect in the current state
(for example an `RRCReconfiguration` in `RRC_IDLE`) is ignored. This is a
modelling choice recorded in `ambiguities.md` (AMB-0114), not a rule of the
specification.
-/

namespace FiveGLean.TS38331

open FiveGLean.Core FiveGLean.Spec

/-- The RRC state of the UE (clause 4.2.1). -/
inductive RrcState where
  | idle
  | inactive
  | connected
  deriving Repr, DecidableEq

/-- The UE-initiated procedure in progress, if any. -/
inductive Proc where
  | none
  /-- Connection establishment: `RRCSetupRequest` sent, T300 running. -/
  | establishing
  /-- Connection resume: `RRCResumeRequest` sent, T319 running. -/
  | resuming
  /-- Re-establishment initiated, cell selection in progress (T311 running). -/
  | reestSelecting (cause : ReestablishmentCause)
  /-- `RRCReestablishmentRequest` sent (T301 running). -/
  | reestWaiting
  deriving Repr, DecidableEq

/-- The radio bearers of the UE besides SRB0, which always exists. `suspended`
records that SRB2 and the DRBs are suspended (clause 5.3.7.2 until the first
reconfiguration after re-establishment). -/
structure Bearers where
  srb1 : Bool := false
  srb2 : Bool := false
  drbs : List DrbId := []
  suspended : Bool := false
  deriving Repr, DecidableEq

/-- Release cause given to upper layers when the UE goes to `RRC_IDLE`
(clause 5.3.11). -/
inductive ReleaseCause where
  | other
  | rrcConnectionFailure
  | rrcResumeFailure
  deriving Repr, DecidableEq

/-- The UE Inactive AS context (clause 5.3.8.3): the suspended radio bearers
and the security context, kept while in `RRC_INACTIVE`. -/
structure InactiveCtx where
  bearers : Bearers
  nextHopChainingCount : Fin 8
  deriving Repr, DecidableEq

/-- The state of the UE RRC entity. The default value is the state in
`RRC_IDLE` with no procedure, no AS security, no radio bearer except SRB0 and
no stored context: the state after power-on and after clause 5.3.11. -/
structure UE where
  rrc : RrcState := .idle
  proc : Proc := .none
  /-- AS security is activated (clause 5.3.4.3: "consider AS security to be
  activated"). -/
  security : Bool := false
  bearers : Bearers := {}
  inactive : Option InactiveCtx := none
  /-- Consecutive "out-of-sync" indications (clause 5.3.10.1). -/
  outOfSync : Nat := 0
  /-- Consecutive "in-sync" indications while T310 is running (clause
  5.3.10.2). -/
  inSync : Nat := 0
  /-- The next `RRCReconfiguration` is the first one after a successful
  re-establishment (clause 5.3.5.3). -/
  firstAfterReest : Bool := false
  /-- The resume procedure in progress was triggered by upper layers (and not
  by an RNA update). -/
  resumeByUpper : Bool := false
  /-- The variable `pendingRNA-Update` (clauses 5.3.13.2, 5.3.15.2). -/
  pendingRnaUpdate : Bool := false
  /-- The stored `nextHopChainingCount` (clauses 5.3.7.5, 5.3.13.4). -/
  nextHopChainingCount : Fin 8 := 0
  deriving Repr, DecidableEq

/-- Indications from lower layers and from cell selection. -/
inductive LowerInd where
  /-- One "out-of-sync" indication for the SpCell. -/
  | outOfSync
  /-- One "in-sync" indication for the SpCell. -/
  | inSync
  /-- Random access problem indication from MCG MAC. -/
  | randomAccessProblem
  /-- Indication from MCG RLC that the maximum number of retransmissions has
  been reached. -/
  | rlcMaxRetx
  /-- Integrity check failure indication concerning SRB1 or SRB2. -/
  | integrityFailure
  /-- Successful completion of the random access on the SpCell after a
  reconfiguration with sync. -/
  | randomAccessSuccess
  /-- Cell selection (TS 38.304) selected a cell; `suitable` is the outcome of
  the suitability check. -/
  | cellSelected (suitable : Bool)
  deriving Repr, DecidableEq

/-- Requests from upper layers (NAS). -/
inductive UpperReq where
  /-- Establish an RRC connection for `accessCategory` (`0..63`) with
  `establishmentCause`. `uacAllowed` is the outcome of the access barring check
  of clause 5.3.14.5, which involves a random draw: an input, not a
  parameter. -/
  | establish (accessCategory : Fin 64) (cause : Fin 16) (uacAllowed : Bool)
  /-- Resume the RRC connection (from `RRC_INACTIVE`). -/
  | resume (accessCategory : Fin 64) (cause : Fin 16) (uacAllowed : Bool)
  /-- Abort the connection establishment (clause 5.3.3.8). -/
  | abortEstablishment
  deriving Repr, DecidableEq

/-- Inputs of the UE RRC entity. `checkOk` is the outcome of the check that the
procedure performs on the message and that depends on the UE: the integrity
check by lower layers for `SecurityModeCommand` and `RRCReestablishment`
(clauses 5.3.4.3, 5.3.7.5), the ability to comply with the configuration for
`RRCReconfiguration` (clause 5.3.5.8.2), the integrity check for `RRCResume`
(clauses 5.3.13.3, 5.3.13.5). It is ignored for the other messages. The
protection flag of the PDU is read for `RRCReconfiguration`, `RRCRelease` and
`RRCResume` (see `onInput` and AMB-0124). -/
inductive Input where
  | dl (p : DlPdu) (checkOk : Bool)
  | lower (i : LowerInd)
  | upper (r : UpperReq)
  deriving Repr, DecidableEq

/-- Indications to upper layers. -/
inductive UpperInd where
  | connected
  | establishmentFailure
  | resumed
  | resumeFailure
  | fallback
  | released (cause : ReleaseCause)
  | suspended
  | accessBarred
  | barringAlleviated
  deriving Repr, DecidableEq

/-- Outputs of the UE RRC entity: uplink messages and indications to upper
layers. -/
inductive Output where
  | ul (m : UlMsg)
  | upper (i : UpperInd)
  deriving Repr, DecidableEq

/-- Static configuration of the model: the `UE-TimersAndConstants` of the
serving cell (SIB1). -/
structure Config where
  tc : UETimersAndConstants
  /-- Outcome of the access barring check (clause 5.3.14.5, a random draw) for
  an access attempt that the AS triggers itself (RNA update on T380 expiry),
  as a function of the time of the attempt. Left free in every theorem. -/
  asAccessAllowed : Nat → Bool

/-- The result of handling one event: new state, timer commands, outputs. -/
abbrev Reaction := UE × List (TimerCmd T) × List Output

/-! ## Helpers -/

-- see AMB-0115
/-- Apply a radio bearer configuration (clause 5.3.5.6.1): release the DRBs of
`drb-ToReleaseList` (5.3.5.6.4), then add SRB2 and the DRBs of
`drb-ToAddModList` that are not part of the current configuration (5.3.5.6.3,
5.3.5.6.5). -/
@[req "REQ-38331-5.3.5.6.1-001" "REQ-38331-5.3.5.6.1-004" "REQ-38331-5.3.5.6.1-005"
  "REQ-38331-5.3.5.6.4-002" "REQ-38331-5.3.5.6.5-002" "REQ-38331-5.3.5.6.3-005"]
def Bearers.apply (b : Bearers) (c : RadioBearerConfig) : Bearers :=
  let kept := b.drbs.filter (fun d => d ∉ c.drbToRelease)
  { b with
    srb2 := b.srb2 || c.srb2Add
    drbs := kept ++ (c.drbToAdd.filter (fun d => d ∉ kept)).eraseDups }

/-- Clause 5.3.14.2, for the access categories handled here (T390 is not
modelled): an access attempt is barred when T302 is running and the access
category is neither '0' nor '2'; otherwise category '0' is allowed and the other
categories follow the barring check of 5.3.14.5 (`uacAllowed`). -/
@[req "REQ-38331-5.3.14.2-001" "REQ-38331-5.3.14.2-003" "REQ-38331-5.3.14.2-004"]
def accessBarred (ctx : TCtx T) (cat : Fin 64) (uacAllowed : Bool) : Bool :=
  if ctx.timers.isRunning .t302 && cat.val ≠ 0 && cat.val ≠ 2 then true
  else if cat.val = 0 then false
  else !uacAllowed

/-- The timers that clause 5.3.11 stops: all running timers except T302 (the
other exceptions, T320, T325, T330, T331, T400 and T430, are not modelled). -/
def stopAllExceptT302 : List (TimerCmd T) :=
  [.stop .t300, .stop .t301, .stop .t304, .stop .t310, .stop .t311, .stop .t319, .stop .t380]

/-- UE actions upon going to `RRC_IDLE` (clause 5.3.11): reset MAC, handle
T302 (restart it with `waitTime` if the release carried one, otherwise stop it
and alleviate barring), stop all other timers, discard the UE Inactive AS
context and the AS keys, release all radio resources, enter `RRC_IDLE` and
inform upper layers with the release cause. The resulting state is the default
`UE`. -/
@[req "REQ-38331-5.3.11-001" "REQ-38331-5.3.11-002" "REQ-38331-5.3.11-005"
  "REQ-38331-5.3.11-006" "REQ-38331-5.3.11-007" "REQ-38331-5.3.11-008" "REQ-38331-5.3.11-009"
  "REQ-38331-5.3.11-015" "REQ-38331-5.3.11-016" "REQ-38331-5.3.11-025" "REQ-38331-5.3.11-032"
  "REQ-38331-5.3.14.4-001" "REQ-38331-5.3.14.4-004"]
def goIdle (ctx : TCtx T) (cause : ReleaseCause) (waitTime : Option (Fin 16)) : Reaction :=
  match waitTime with
  | some w =>
    ({}, stopAllExceptT302 ++ [.stop .t302, .start .t302 (msOfWaitTime w)],
      [.upper .accessBarred, .upper (.released cause)])
  | none =>
    if ctx.timers.isRunning .t302 then
      ({}, stopAllExceptT302 ++ [.stop .t302], [.upper .barringAlleviated, .upper (.released cause)])
    else
      ({}, stopAllExceptT302, [.upper (.released cause)])

/-- Initiation of the re-establishment procedure (clause 5.3.7.2): stop T310
and T304, start T311, suspend all radio bearers except SRB0, and start cell
selection. -/
@[req "REQ-38331-5.3.7.2-001" "REQ-38331-5.3.7.2-002" "REQ-38331-5.3.7.2-004"
  "REQ-38331-5.3.7.2-005" "REQ-38331-5.3.7.2-008" "REQ-38331-5.3.7.2-010"]
def initiateReestablishment (cfg : Config) (s : UE) (cause : ReestablishmentCause) : Reaction :=
  ({ s with proc := .reestSelecting cause, outOfSync := 0, inSync := 0,
            bearers := { s.bearers with suspended := true } },
    [.stop .t310, .stop .t304, .start .t311 (msOfT311 cfg.tc.t311)], [])

/-- Radio link failure of the MCG (clause 5.3.10.3, also used for the failure
cases of clauses 5.3.5.8.2 and 5.3.7.2): if AS security has not been activated,
go to `RRC_IDLE` with release cause 'other'; if it has been activated but SRB2
and at least one DRB have not been set up, go to `RRC_IDLE` with release cause
'RRC connection failure'; otherwise initiate the re-establishment procedure.
(The MCG failure information alternative, which needs T316, is not modelled.) -/
@[req "REQ-38331-5.3.10.3-001" "REQ-38331-5.3.10.3-008"]
def mcgFailure (cfg : Config) (ctx : TCtx T) (s : UE) (cause : ReestablishmentCause) :
    Reaction :=
  if !s.security then goIdle ctx .other none
  else if !(s.bearers.srb2 && !s.bearers.drbs.isEmpty) then goIdle ctx .rrcConnectionFailure none
  else initiateReestablishment cfg s cause

/-- "If T302 is running: stop timer T302 and perform the actions of clause
5.3.14.4" (barring alleviation). -/
@[req "REQ-38331-5.3.3.4-025" "REQ-38331-5.3.3.4-026" "REQ-38331-5.3.14.4-001"
  "REQ-38331-5.3.14.4-004"]
def stopT302 (ctx : TCtx T) : List (TimerCmd T) × List Output :=
  if ctx.timers.isRunning .t302 then ([.stop .t302], [.upper .barringAlleviated]) else ([], [])

/-- Reception of `RRCSetup` (clause 5.3.3.4), including the fallback cases:
in response to `RRCResumeRequest` (5.3.13.7) or `RRCReestablishmentRequest`
(5.3.7.8), first discard the UE Inactive AS context and the AS security
context, release the radio bearers except SRB0 and indicate fallback to upper
layers. Then stop T300, T301 and T319, configure the radio bearers (SRB1),
enter `RRC_CONNECTED` and send `RRCSetupComplete`. -/
@[req "REQ-38331-5.3.3.4-001" "REQ-38331-5.3.3.4-008" "REQ-38331-5.3.3.4-009"
  "REQ-38331-5.3.3.4-010" "REQ-38331-5.3.3.4-012" "REQ-38331-5.3.3.4-017" "REQ-38331-5.3.3.4-019"
  "REQ-38331-5.3.3.4-020" "REQ-38331-5.3.3.4-030" "REQ-38331-5.3.3.4-031"
  "REQ-38331-5.3.3.4-033" "REQ-38331-5.3.3.4-054" "REQ-38331-5.3.13.7-001"
  "REQ-38331-5.3.13.7-002" "REQ-38331-5.3.7.8-001" "REQ-38331-5.3.7.8-002"]
def onRrcSetup (ctx : TCtx T) (s : UE) (rb : RadioBearerConfig) : Reaction :=
  let fallback := s.proc != .establishing
  let st : UE := { rrc := .connected, bearers := ({ srb1 := true } : Bearers).apply rb }
  let (c302, o302) := stopT302 ctx
  (st, [.stop .t300, .stop .t301, .stop .t319] ++ (if fallback then [.stop .t380] else []) ++ c302,
    (if fallback then [.upper .fallback] else []) ++ o302 ++
      [.ul .rrcSetupComplete, .upper .connected])

/-- Reception of `RRCReject` (clause 5.3.15.2, via 5.3.3.5 and 5.3.13.10):
stop T300, T319 and T302, start T302 with `waitTime` if present; if the
request came from upper layers, inform them that access barring applies; then
inform upper layers of the failure to set up, or to resume (resume triggered by
upper layers), the RRC connection, or set `pendingRNA-Update` (resume triggered
by an RNA update). After a rejected resume the UE stays in `RRC_INACTIVE` with
its stored context. -/
@[req "REQ-38331-5.3.3.5-001" "REQ-38331-5.3.3.5-002" "REQ-38331-5.3.13.10-001"
  "REQ-38331-5.3.13.10-002" "REQ-38331-5.3.15.2-001" "REQ-38331-5.3.15.2-002"
  "REQ-38331-5.3.15.2-003" "REQ-38331-5.3.15.2-005" "REQ-38331-5.3.15.2-006"
  "REQ-38331-5.3.15.2-007" "REQ-38331-5.3.15.2-008" "REQ-38331-5.3.15.2-009"
  "REQ-38331-5.3.15.2-010" "REQ-38331-5.3.15.2-011" "REQ-38331-5.3.15.2-012"
  "REQ-38331-5.3.15.2-018"]
def onRrcReject (s : UE) (waitTime : Option (Fin 16)) : Reaction :=
  let byUpper := s.proc = .establishing || s.resumeByUpper
  let wcmds : List (TimerCmd T) := match waitTime with
    | some w => [.start .t302 (msOfWaitTime w)]
    | none => []
  let barred : List Output := if byUpper then [.upper .accessBarred] else []
  let failure : List Output :=
    if s.proc = .establishing then [.upper .establishmentFailure]
    else if s.resumeByUpper then [.upper .resumeFailure] else []
  ({ s with proc := .none, resumeByUpper := false,
            pendingRnaUpdate := s.pendingRnaUpdate || (s.proc = .resuming && !s.resumeByUpper) },
    [.stop .t300, .stop .t319, .stop .t302] ++ wcmds, barred ++ failure)

/-- Reception of `SecurityModeCommand` (clause 5.3.4.3). Key derivations are
the security layer's (TS 33.501, `FiveGLean.TS33501`); the outcome of the
integrity check is `integrityOk`. On success: consider AS security activated
and send `SecurityModeComplete`. Otherwise: continue with the previous
configuration and send `SecurityModeFailure`. -/
@[req "REQ-38331-5.3.4.3-001" "REQ-38331-5.3.4.3-002" "REQ-38331-5.3.4.3-003"
  "REQ-38331-5.3.4.3-004" "REQ-38331-5.3.4.3-005" "REQ-38331-5.3.4.3-006"
  "REQ-38331-5.3.4.3-007" "REQ-38331-5.3.4.3-008" "REQ-38331-5.3.4.3-009"
  "REQ-38331-5.3.4.3-010" "REQ-38331-5.3.4.3-011" "REQ-38331-5.3.4.3-012"]
def onSecurityModeCommand (s : UE) (integrityOk : Bool) : Reaction :=
  if integrityOk then ({ s with security := true }, [], [.ul .securityModeComplete])
  else (s, [], [.ul .securityModeFailure])

-- see AMB-0115
/-- Reception of `RRCReconfiguration` (clause 5.3.5.3). A reconfiguration with
sync is only accepted once AS security is activated (clause 5.3.1.1). When the
UE cannot comply (`canComply = false`, or a reconfiguration with sync without
AS security), clause 5.3.5.8.2 applies: `RRC_IDLE` with release cause 'other'
without AS security, `RRC_IDLE` with 'RRC connection failure' without SRB2 and
a DRB, re-establishment with cause `reconfigurationFailure` otherwise.
Otherwise: start T304 for a reconfiguration with sync,
configure the radio bearers (5.3.5.6), resume SRB2 and the DRBs if this is the
first reconfiguration after re-establishment, and send
`RRCReconfigurationComplete`. -/
@[req "REQ-38331-5.3.5.3-001" "REQ-38331-5.3.5.8.2-001" "REQ-38331-5.3.5.6.1-001"
  "REQ-38331-5.3.7.4-008"]
def onRrcReconfiguration (cfg : Config) (ctx : TCtx T) (s : UE) (rb : RadioBearerConfig)
    (withSync : Option (Fin 8)) (canComply : Bool) : Reaction :=
  if !canComply || (withSync.isSome && !s.security) then
    mcgFailure cfg ctx s .reconfigurationFailure
  else
    let b := s.bearers.apply rb
    let b := if s.firstAfterReest then { b with suspended := false } else b
    let tcmds : List (TimerCmd T) := match withSync with
      | some v => [.stop .t310, .start .t304 (msOfT304 v)]
      | none => []
    ({ s with bearers := b, firstAfterReest := false }, tcmds, [.ul .rrcReconfigurationComplete])

/-- Reception of `RRCRelease` (clause 5.3.8.3, via 5.3.13.9 in
`RRC_INACTIVE`). Stop T380. Without AS security, ignore every field except
`waitTime` and go to `RRC_IDLE` with release cause 'other'. With
`suspendConfig`: stop T319 (release in response to a resume request), store the
UE Inactive AS context (radio bearers, security context,
`nextHopChainingCount`), suspend all radio bearers except SRB0, start T380 if
configured, start T302 with `waitTime` and inform upper layers of barring,
indicate the suspension to upper layers and enter `RRC_INACTIVE`. Without
`suspendConfig`: go to `RRC_IDLE` with release cause 'other'. -/
@[req "REQ-38331-5.3.8.3-001" "REQ-38331-5.3.13.9-001" "REQ-38331-5.3.13.9-002"]
def onRrcRelease (ctx : TCtx T) (s : UE) (suspend : Option SuspendConfig)
    (waitTime : Option (Fin 16)) : Reaction :=
  -- While resuming, SRB1 is protected with the keys restored from the UE
  -- Inactive AS context (clause 5.3.13.3): AS security applies to the release.
  if !(s.security || s.proc = .resuming) then goIdle ctx .other waitTime
  else match suspend with
    | none => goIdle ctx .other waitTime
    | some sc =>
      let bearers : Bearers := match s.proc, s.inactive with
        | .resuming, some c => c.bearers
        | _, _ => { s.bearers with srb1 := true, suspended := true }
      let st : UE :=
        { rrc := .inactive, inactive := some ⟨bearers, sc.nextHopChainingCount⟩,
          pendingRnaUpdate := s.pendingRnaUpdate && s.proc != .resuming }
      let t380 : List (TimerCmd T) := match sc.t380 with
        | some v => [.start .t380 (msOfT380 v)]
        | none => []
      let (w302, wout) : List (TimerCmd T) × List Output := match waitTime with
        | some w => ([.start .t302 (msOfWaitTime w)], [.upper .accessBarred])
        | none => ([], [])
      (st, [.stop .t380, .stop .t319] ++ t380 ++ w302, wout ++ [.upper .suspended])

/-- Reception of `RRCResume` (clause 5.3.13.4): stop T319 and T380, restore
the radio bearers from the UE Inactive AS context, discard that context, store
the used `nextHopChainingCount`, stop T302 with barring alleviation if it runs,
clear `pendingRNA-Update`, apply the radio bearer configuration, resume SRB2 and
the DRBs, re-activate AS security, enter `RRC_CONNECTED`, indicate the resumption to upper layers and
send `RRCResumeComplete`. -/
@[req "REQ-38331-5.3.13.4-001" "REQ-38331-5.3.13.4-002" "REQ-38331-5.3.13.4-004"
  "REQ-38331-5.3.13.4-010" "REQ-38331-5.3.13.4-012" "REQ-38331-5.3.13.4-013"
  "REQ-38331-5.3.13.4-019" "REQ-38331-5.3.13.4-024" "REQ-38331-5.3.13.4-025"
  "REQ-38331-5.3.13.4-044"]
def onRrcResume (ctx : TCtx T) (ctxStored : InactiveCtx) (rb : RadioBearerConfig) : Reaction :=
  let b := { ctxStored.bearers with srb1 := true, suspended := false }.apply rb
  let (c302, o302) := stopT302 ctx
  ({ rrc := .connected, security := true, bearers := b,
     nextHopChainingCount := ctxStored.nextHopChainingCount },
    [.stop .t319, .stop .t380] ++ c302, o302 ++ [.upper .resumed, .ul .rrcResumeComplete])

/-- Reception of `RRCReestablishment` (clause 5.3.7.5): stop T301; if the
integrity check of the message fails, go to `RRC_IDLE` with release cause
'RRC connection failure'; otherwise resume integrity protection and ciphering
on SRB1 with the refreshed keys and send `RRCReestablishmentComplete`. SRB2
and the DRBs stay suspended until the next reconfiguration. -/
@[req "REQ-38331-5.3.7.5-001" "REQ-38331-5.3.7.5-002" "REQ-38331-5.3.7.5-003"
  "REQ-38331-5.3.7.5-004" "REQ-38331-5.3.7.5-005" "REQ-38331-5.3.7.5-006"
  "REQ-38331-5.3.7.5-007" "REQ-38331-5.3.7.5-008" "REQ-38331-5.3.7.5-009"
  "REQ-38331-5.3.7.5-010" "REQ-38331-5.3.7.5-011"]
def onRrcReestablishment (ctx : TCtx T) (s : UE) (ncc : Fin 8) (integrityOk : Bool) :
    Reaction :=
  if !integrityOk then goIdle ctx .rrcConnectionFailure none
  else
    ({ s with proc := .none, firstAfterReest := true, nextHopChainingCount := ncc },
      [.stop .t301],
      [.ul .rrcReestablishmentComplete])

/-- Initiation of the resume procedure (clause 5.3.13.2, 5.3.13.3): unified
access control; if the attempt is barred, the procedure ends (upper layers are
informed for a resume they requested; for an RNA update `pendingRNA-Update` is
set); otherwise start T319 and send `RRCResumeRequest`. -/
@[req "REQ-38331-5.3.13.2-001" "REQ-38331-5.3.13.2-002" "REQ-38331-5.3.13.2-004"]
def initiateResume (cfg : Config) (ctx : TCtx T) (s : UE) (cat : Fin 64) (cause : Fin 16)
    (uacAllowed byUpper : Bool) : Reaction :=
  if accessBarred ctx cat uacAllowed then
    if byUpper then (s, [], [.upper .accessBarred])
    else ({ s with pendingRnaUpdate := true }, [], [])
  else
    ({ s with proc := .resuming, resumeByUpper := byUpper, pendingRnaUpdate := false },
      [.start .t319 (msOfT300 cfg.tc.t319)], [.ul (.rrcResumeRequest cause)])

/-! ## The handler -/

/-- Integrity check failure indication from lower layers concerning SRB1 or
SRB2: in `RRC_CONNECTED` with AS security activated, initiate the
re-establishment procedure (clause 5.3.7.2), or go to `RRC_IDLE` with release
cause 'RRC connection failure' if SRB2 and at least one DRB are not set up
(clause 5.3.7.1, `mcgFailure`); while resuming, go to `RRC_IDLE` with release
cause 'RRC Resume failure' (clause 5.3.13.5). -/
@[req "REQ-38331-5.3.7.2-001" "REQ-38331-5.3.13.5-001"]
def onIntegrityFailure (cfg : Config) (ctx : TCtx T) (s : UE) : Reaction :=
  if s.rrc = .connected && s.proc = .none && s.security then
    mcgFailure cfg ctx s .otherFailure
  else if s.proc = .resuming then goIdle ctx .rrcResumeFailure none
  else (s, [], [])

-- see AMB-0124
/-- AS protection of a message received on SRB1 (clause 5.3.1.2): a protected
message that the UE cannot decipher (no AS security) is discarded; an
unprotected message received while AS security applies fails the integrity
check (`onIntegrityFailure`); otherwise the procedure `k` runs. `secure` is
whether AS security applies to SRB1 for this message. -/
def withProtection (cfg : Config) (ctx : TCtx T) (s : UE) (secure prot : Bool)
    (k : Reaction) : Reaction :=
  if prot && !secure then (s, [], [])
  else if !prot && secure then onIntegrityFailure cfg ctx s
  else k

-- see AMB-0114
/-- Inputs. -/
def onInput (cfg : Config) (ctx : TCtx T) (s : UE) : Input → Reaction
  -- 5.3.3.2, 5.3.3.3: establishment requested by upper layers in RRC_IDLE.
  | .upper (.establish cat cause uac) =>
    if s.rrc = .idle && s.proc = .none then
      if accessBarred ctx cat uac then (s, [], [.upper .accessBarred])
      else
        ({ s with proc := .establishing }, [.start .t300 (msOfT300 cfg.tc.t300)],
          [.ul (.rrcSetupRequest cause)])
    else (s, [], [])
  -- 5.3.13.2: resumption requested by upper layers in RRC_INACTIVE.
  | .upper (.resume cat cause uac) =>
    if s.rrc = .inactive && s.proc = .none then initiateResume cfg ctx s cat cause uac true
    else (s, [], [])
  -- 5.3.3.8: abortion of the establishment.
  | .upper .abortEstablishment =>
    if s.proc = .establishing then ({ s with proc := .none }, [.stop .t300], [])
    else (s, [], [])
  | .dl ⟨.rrcSetup rb, _⟩ _ =>
    if s.proc = .establishing || s.proc = .resuming || s.proc = .reestWaiting then
      onRrcSetup ctx s rb
    else (s, [], [])
  | .dl ⟨.rrcReject w, _⟩ _ =>
    if s.proc = .establishing || s.proc = .resuming then onRrcReject s w else (s, [], [])
  | .dl ⟨.securityModeCommand, _⟩ ok =>
    if s.rrc = .connected && s.proc = .none && !s.security then onSecurityModeCommand s ok
    else (s, [], [])
  | .dl ⟨.rrcReconfiguration rb sync, prot⟩ ok =>
    if s.rrc = .connected && s.proc = .none then
      withProtection cfg ctx s s.security prot (onRrcReconfiguration cfg ctx s rb sync ok)
    else (s, [], [])
  | .dl ⟨.rrcRelease sc w, prot⟩ _ =>
    if (s.rrc = .connected && s.proc = .none) || s.proc = .resuming then
      withProtection cfg ctx s (s.security || s.proc = .resuming) prot (onRrcRelease ctx s sc w)
    else (s, [], [])
  -- 5.3.13.3: SRB1 is protected with the keys restored from the UE Inactive
  -- AS context; an integrity check failure is handled by 5.3.13.5.
  | .dl ⟨.rrcResume rb, prot⟩ ok =>
    match s.proc, s.inactive with
    | .resuming, some c =>
      withProtection cfg ctx s true prot
        (if ok then onRrcResume ctx c rb else onIntegrityFailure cfg ctx s)
    | _, _ => (s, [], [])
  | .dl ⟨.rrcReestablishment ncc, _⟩ ok =>
    if s.proc = .reestWaiting then onRrcReestablishment ctx s ncc ok else (s, [], [])
  -- 5.3.10.1: N310 consecutive out-of-sync indications start T310, while none
  -- of T300, T301, T304, T311 and T319 is running.
  | .lower .outOfSync =>
    if s.rrc = .connected && s.proc = .none && !ctx.timers.isRunning .t304 &&
        !ctx.timers.isRunning .t310 then
      if s.outOfSync + 1 ≥ countOfN310 cfg.tc.n310 then
        ({ s with outOfSync := 0, inSync := 0 }, [.start .t310 (msOfT310 cfg.tc.t310)], [])
      else ({ s with outOfSync := s.outOfSync + 1, inSync := 0 }, [], [])
    -- An out-of-sync indication interrupts a run of consecutive in-sync ones.
    else ({ s with inSync := 0 }, [], [])
  -- 5.3.10.2: N311 consecutive in-sync indications while T310 runs stop it.
  | .lower .inSync =>
    if ctx.timers.isRunning .t310 then
      if s.inSync + 1 ≥ countOfN311 cfg.tc.n311 then
        ({ s with inSync := 0, outOfSync := 0 }, [.stop .t310], [])
      else ({ s with inSync := s.inSync + 1, outOfSync := 0 }, [], [])
    else ({ s with outOfSync := 0 }, [], [])
  -- 5.3.10.3: random access problem or RLC failure: radio link failure.
  | .lower .randomAccessProblem =>
    if s.rrc = .connected && s.proc = .none && !ctx.timers.isRunning .t304 then
      mcgFailure cfg ctx s .otherFailure
    else (s, [], [])
  | .lower .rlcMaxRetx =>
    if s.rrc = .connected && s.proc = .none then mcgFailure cfg ctx s .otherFailure
    else (s, [], [])
  -- 5.3.7.2 (integrity failure on SRB1/SRB2), 5.3.13.5 (while resuming).
  | .lower .integrityFailure => onIntegrityFailure cfg ctx s
  -- 5.3.5.3: random access completed after a reconfiguration with sync.
  | .lower .randomAccessSuccess =>
    if s.rrc = .connected then (s, [.stop .t304], []) else (s, [], [])
  -- 5.3.7.3 and 5.3.7.7: cell selection during re-establishment.
  | .lower (.cellSelected suitable) =>
    match s.proc with
    | .reestSelecting cause =>
      if suitable then
        ({ s with proc := .reestWaiting }, [.stop .t311, .start .t301 (msOfT300 cfg.tc.t301)],
          [.ul (.rrcReestablishmentRequest cause)])
      else (s, [], [])
    | .reestWaiting => if suitable then (s, [], []) else goIdle ctx .rrcConnectionFailure none
    | _ => (s, [], [])

-- see AMB-0114
/-- Timer expiries. -/
def onExpiry (cfg : Config) (ctx : TCtx T) (s : UE) : T → Reaction
  -- 5.3.3.7: inform upper layers about the failure to establish.
  | .t300 =>
    if s.proc = .establishing then ({ s with proc := .none }, [], [.upper .establishmentFailure])
    else (s, [], [])
  -- 5.3.7.7: go to RRC_IDLE.
  | .t301 => if s.proc = .reestWaiting then goIdle ctx .rrcConnectionFailure none else (s, [], [])
  -- 5.3.14.4: barring alleviation.
  -- 5.3.14.4 and 5.3.13.8: barring alleviation; a pending RNA update is
  -- resumed.
  | .t302 =>
    if s.rrc = .inactive && s.proc = .none && s.pendingRnaUpdate then
      let r := initiateResume cfg ctx s 8 resumeCauseRnaUpdate (cfg.asAccessAllowed ctx.now) false
      (r.1, r.2.1, [.upper .barringAlleviated] ++ r.2.2)
    else (s, [], [.upper .barringAlleviated])
  -- 5.3.5.8.3: reconfiguration with sync failure.
  -- (T304 only runs with AS security activated, since a reconfiguration with
  -- sync is refused without it; the `security` test makes this explicit.)
  | .t304 =>
    if s.rrc = .connected && s.proc = .none && s.security then
      initiateReestablishment cfg s .handoverFailure
    else (s, [], [])
  -- 5.3.10.3: radio link failure.
  | .t310 =>
    if s.rrc = .connected && s.proc = .none then mcgFailure cfg ctx s .otherFailure
    else (s, [], [])
  -- 5.3.7.6: go to RRC_IDLE.
  | .t311 =>
    match s.proc with
    | .reestSelecting _ => goIdle ctx .rrcConnectionFailure none
    | _ => (s, [], [])
  -- 5.3.13.5: failure to resume.
  | .t319 => if s.proc = .resuming then goIdle ctx .rrcResumeFailure none else (s, [], [])
  -- 5.3.13.8: periodic RNA update.
  | .t380 =>
    if s.rrc = .inactive && s.proc = .none then
      initiateResume cfg ctx s 8 resumeCauseRnaUpdate (cfg.asAccessAllowed ctx.now) false
    else (s, [], [])

/-- The UE RRC handler (clauses 5.3.3 to 5.3.15). -/
@[req "REQ-38331-5.3.3.2-001" "REQ-38331-5.3.3.2-002" "REQ-38331-5.3.3.2-003"
  "REQ-38331-5.3.3.3-004" "REQ-38331-5.3.3.7-001" "REQ-38331-5.3.3.7-002"
  "REQ-38331-5.3.3.8-001" "REQ-38331-5.3.3.8-002" "REQ-38331-5.3.3.8-003"
  "REQ-38331-5.3.5.8.3-001" "REQ-38331-5.3.5.8.3-022"
  "REQ-38331-5.3.7.3-001" "REQ-38331-5.3.7.3-003" "REQ-38331-5.3.7.4-001"
  "REQ-38331-5.3.7.4-008" "REQ-38331-5.3.7.4-009" "REQ-38331-5.3.7.4-010"
  "REQ-38331-5.3.7.6-001" "REQ-38331-5.3.7.6-003" "REQ-38331-5.3.7.7-001"
  "REQ-38331-5.3.7.7-002" "REQ-38331-5.3.10.1-001" "REQ-38331-5.3.10.1-003"
  "REQ-38331-5.3.10.2-001" "REQ-38331-5.3.10.2-002" "REQ-38331-5.3.13.5-001"
  "REQ-38331-5.3.13.8-001" "REQ-38331-5.3.13.8-002" "REQ-38331-5.3.13.8-003"
  "REQ-38331-5.3.14.4-006"]
def handle (cfg : Config) (ctx : TCtx T) (s : UE) : TEvent Input T → Reaction
  | .input i => onInput cfg ctx s i
  | .expiry t => onExpiry cfg ctx s t

/-- The UE RRC entity as a timed machine; it starts in `RRC_IDLE`. -/
def ueMachine (cfg : Config) : TimedMachine UE Input Output T :=
  { init := {}, handle := handle cfg }

/-- The executable UE RRC entity (one tick = 1 ms), for a given order of
simultaneous expiries. -/
def ueM (cfg : Config) (ord : ExpiryOrder T) : Machine (TState UE T) (TInput Input) Output :=
  (ueMachine cfg).toMachine ord

end FiveGLean.TS38331
