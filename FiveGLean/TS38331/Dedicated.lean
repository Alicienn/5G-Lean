/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38331.Invariants
import FiveGLean.TS38331.ReceptionInvariants
import FiveGLean.TS38331.ReestablishmentInvariants
import FiveGLean.TS38331.IdleCleanup
import FiveGLean.TS38331.Completion
import FiveGLean.TS38331.Resume

/-!
# The UE state machine with its dedicated configuration

`UE` (clauses 5.3.3 to 5.3.15) decides whether an `RRCReconfiguration` is
accepted, and what the UE does with timers, bearers and state. `Reception`
(clause 5.3.5.3) says what the accepted message does to the dedicated
configuration, `Reest` (clause 5.3.7) what re-establishment releases and
applies, `IdleCleanup` (clause 5.3.11) what going to `RRC_IDLE` releases, and
`Resume` (clause 5.3.13) what a resume releases, restores and configures.
This module runs them together: the content of an accepted reconfiguration is
applied; the initiation of re-establishment, the selection of a cell and the
reception of `RRCReestablishment` act on the configuration; suspension suspends
the bearers, and the resume initiation and `RRCResume` act on the stored
context; a radio link failure
of the MCG (clause 5.3.10) stores its cause in the failure report and notifies
relayed UEs; and the configuration is released when the UE goes to `RRC_IDLE` or
falls back to a new connection (clause 5.3.3.4).

The UE machine sends `RRCReestablishmentRequest` on every suitable cell; it has
no conditional or LTM recovery, so only the request recovery of
`Reest.onSelectedCell` is connected.

The combined machine is a refinement of the UE machine: erasing the
configuration gives exactly the run of the UE machine, so every invariant of the
UE machine holds for it. In addition, over all runs the configuration stays
consistent, and whenever the UE is in `RRC_IDLE` it holds only what clause
5.3.11 keeps.
-/

namespace FiveGLean.TS38331.Dedicated

open FiveGLean.Core FiveGLean.Spec

/-- The UE RRC state with its dedicated configuration. -/
structure State where
  ue : UE := {}
  cfg : Reception.Config := {}

/-- Inputs: an `RRCReconfiguration` or `RRCResume` with its content, or any
other input of the UE machine. -/
inductive In where
  | reconfiguration (m : Reception.Message) (protected_ canComply : Bool)
  | resume (m : Resume.Message) (protected_ checkOk : Bool)
  | other (i : Input)

/-- Outputs of the combined machine. -/
inductive Out where
  | ue (o : Output)
  | config (o : Reception.Out)
  | reest (o : Reest.Out)
  | idle (o : IdleCleanup.Out)
  | notice (o : LinkFail.Notice)
  | resume (o : Resume.Out)
  | answer (a : Resume.Action)
  | completion (o : Completion.Out)

/-- The context that the procedures on the configuration read in a state. -/
structure Env where
  reception : Reception.Ctx
  cell : Reest.CellCtx
  answer : Reest.AnswerCtx
  idle : IdleCleanup.Ctx := {}
  resume : Resume.InitCtx
  resumeAnswer : Resume.AnswerCtx := {}
  completion : Completion.Env := {}
  /-- A random access problem comes from a random access for beam failure
  recovery. -/
  beamFailureRecovery : Bool := false

/-- The part of a `RadioBearerConfig` that the UE machine reads: the addition
of SRB2 and the DRBs added and released. -/
def bearerView (c : Option Rbc.Config) : RadioBearerConfig :=
  match c with
  | some c =>
    { srb2Add := c.srbAddMod.any (fun s => s.id == 2),
      drbToAdd := c.drbAddMod.map (·.id), drbToRelease := c.drbRelease }
  | none => {}

/-- The `t304` index of a `reconfigurationWithSync`. -/
def t304Index (ms : Nat) : Fin 8 :=
  ((List.finRange 8).find? (fun i => msOfT304 i == ms)).getD 0

/-- The view of the MCG reconfiguration with sync that the UE machine reads. -/
def syncView (m : Reception.Message) : Option (Fin 8) :=
  (m.masterCellGroup.bind (·.sync)).map (fun s => t304Index s.t304)

/-- The input of the UE machine that an input of the combined machine carries. -/
def view : In → Input
  | .reconfiguration m p ok =>
    .dl ⟨.rrcReconfiguration (bearerView m.radioBearerConfig) (syncView m), p⟩ ok
  | .resume m p ok => .dl ⟨.rrcResume (bearerView m.content.radioBearerConfig), p⟩ ok
  | .other i => i

def viewEvent : TEvent In T → TEvent Input T
  | .input i => .input (view i)
  | .expiry t => .expiry t

/-- The radio link failure trigger that an input or expiry carries. -/
def rlfTrigger (bfr : Bool) : TEvent In T → Option LinkFail.Trigger
  | .expiry .t310 => some .t310
  | .expiry .t312 => some .t312
  | .input (.other (.lower .randomAccessProblem)) => some (.randomAccess bfr)
  | .input (.other (.lower .rlcMaxRetx)) => some .rlcMaxRetx
  | _ => none

/-- Whether the reaction releases the UE from `RRC_CONNECTED` or starts a
recovery: what a radio link failure does. -/
def isFailure (s : State) (r : Reaction) : Bool :=
  s.ue.rrc == .connected &&
    (((r.1.proc matches .reestSelecting _) && !(s.ue.proc matches .reestSelecting _))
      || r.1.rrc == .idle || r.2.2.any (· == .ul .mcgFailureInformation))

/-- The radio link failure of the MCG that the step detects, if any. -/
def detectedRlf (env : State → Env) (s : State) (e : TEvent In T) (r : Reaction) :
    Option LinkFail.Trigger :=
  if isFailure s r then rlfTrigger (env s).beamFailureRecovery e else none

/-- With AS security activated, the failure report is stored with its cause. -/
def recordRlf (s : State) (t : Option LinkFail.Trigger) : Reception.Config :=
  match t with
  | some t =>
    if s.ue.security then
      { s.cfg with rlfReport := { s.cfg.rlfReport with rlfCause := some (LinkFail.rlfCause t) } }
    else s.cfg
  | none => s.cfg

/-- What is told to other parts at a detected radio link failure. -/
def rlfNotices (cfg : Reception.Config) : Option LinkFail.Trigger → List Out
  | some _ => (LinkFail.notices cfg.relayUeConfig cfg.n3cRelayConfig).map .notice
  | none => []

def isReleased : Output → Bool
  | .upper (.released _) => true
  | _ => false

/-- The context of the actions upon going to `RRC_IDLE` that the machine knows. -/
def idleCtx (env : State → Env) (s : State) (e : TEvent In T) : IdleCleanup.Ctx :=
  { (env s).idle with
    leavingInactive := s.ue.rrc == .inactive,
    byRelease := e matches .input (.other (.dl ⟨.rrcRelease _ _, _⟩ _)) }

/-- Whether the reaction starts re-establishment. -/
def startsReestablishment (s : State) (r : Reaction) : Bool :=
  (r.1.proc matches .reestSelecting _) && !(s.ue.proc matches .reestSelecting _)

/-- The configuration as the release leaves it: on T311 expiry the report keeps
that no suitable cell was found. -/
def afterRelease (env : State → Env) (s : State) (e : TEvent In T) : Reception.Config :=
  match e with
  | .expiry t =>
    if t = .t311 && (s.ue.proc matches .reestSelecting _) then
      Reest.onT311Expiry (env s).cell.trigger s.cfg
    else s.cfg
  | _ => s.cfg

/-- The inputs of the completion: whether this is the first reconfiguration
after a re-establishment is known by the UE machine. -/
def completionEnv (env : State → Env) (s : State) : Completion.Env :=
  { (env s).completion with
    ctx := { (env s).completion.ctx with firstAfterReestablishment := s.ue.firstAfterReest } }

/-- An accepted reconfiguration is executed. -/
def onReconfiguration (env : State → Env) (s : State) (m : Reception.Message) (r : Reaction) :
    Reception.Config × List Out :=
  if r.2.2.any (· == .ul .rrcReconfigurationComplete) then
    let x := Reception.receive
      { (env s).reception with restoring := s.ue.firstAfterReest } m s.cfg
    let y := Completion.run (completionEnv env s) m x.1
    (y.1, x.2.map .config ++ y.2.map .completion)
  else (s.cfg, [])

/-- A suitable cell selected during re-establishment, recovered by the request. -/
def onCellSelected (env : State → Env) (s : State) : Reception.Config × List Out :=
  if s.ue.proc matches .reestSelecting _ then
    match Reest.recovery (env s).cell s.cfg with
    | .request =>
      let x := Reest.onSelectedCell (env s).cell s.cfg
      (x.1, x.2.map .reest)
    | _ => (s.cfg, [])
  else (s.cfg, [])

/-- An accepted `RRCReestablishment`. -/
def onReestablishmentAnswer (env : State → Env) (s : State) (ncc : Fin 8) (r : Reaction) :
    Reception.Config × List Out :=
  if r.2.2.any (· == .ul .rrcReestablishmentComplete) then
    let x := Reest.onAnswer { (env s).answer with ncc := ncc.val } s.cfg
    (x.1, x.2.map .reest)
  else (s.cfg, [])

/-- An accepted `RRCResume` is executed. -/
def onResume (env : State → Env) (s : State) (m : Resume.Message) (r : Reaction) :
    Reception.Config × List Out :=
  if r.2.2.any (· == .ul .rrcResumeComplete) then
    let x := Resume.receive (env s).reception m s.cfg
    (x.1, (Resume.answerActions (env s).resumeAnswer).map .answer ++ x.2.map .config)
  else (s.cfg, [])

/-- Whether the reaction initiates a resume. -/
def startsResume (s : State) (r : Reaction) : Bool :=
  (r.1.proc == .resuming) && s.ue.proc != .resuming

/-- Whether the reaction suspends the connection. -/
def suspends (s : State) (r : Reaction) : Bool :=
  s.ue.rrc == .connected && r.1.rrc == .inactive

/-- The random access of a reconfiguration with sync succeeded. -/
def onSyncSuccess (env : State → Env) (s : State) : Reception.Config × List Out :=
  if s.ue.rrc = .connected then
    let x := Completion.afterSuccess (completionEnv env s) { mcg := true } s.cfg
    (x.1, x.2.map .completion)
  else (s.cfg, [])

/-- The effect of an input on the configuration. -/
def onInput (env : State → Env) (s : State) (r : Reaction) : In → Reception.Config × List Out
  | .reconfiguration m _ _ => onReconfiguration env s m r
  | .resume m _ _ => onResume env s m r
  | .other (.lower (.cellSelected true)) => onCellSelected env s
  | .other (.lower .randomAccessSuccess) => onSyncSuccess env s
  | .other (.dl ⟨.rrcReestablishment ncc, _⟩ _) => onReestablishmentAnswer env s ncc r
  | .other _ => (s.cfg, [])

/-- The effect of the step on the configuration: going to `RRC_IDLE` releases it,
a fallback to a new connection empties it, re-establishment releases and applies,
and an accepted reconfiguration is executed. -/
def applyStep (env : State → Env) (s : State) (e : TEvent In T) (r : Reaction) :
    Reception.Config × List Out :=
  if r.1.rrc == .idle then
    if r.2.2.any isReleased then
      let x := IdleCleanup.release (idleCtx env s e) (afterRelease env s e)
      (x.1, x.2.map .idle)
    else (IdleCleanup.released (afterRelease env s e), [])
  else if r.2.2.any (· == .upper .fallback) then
    ({ rlfReport := (afterRelease env s e).rlfReport }, [])
  else if startsReestablishment s r then
    let x := Reest.initiate (env s).cell.base s.cfg
    (x.1, x.2.map .reest)
  else if startsResume s r then
    let x := Resume.initiate (env s).resume s.cfg
    (x.1, x.2.map .resume)
  else if suspends s r then
    ((Reest.suspendBearers false false s.cfg).1, [])
  else match e with
    | .input x => onInput env s r x
    | .expiry _ => (s.cfg, [])

/-- The new configuration and its instructions: a detected radio link failure is
recorded and notified, then the step acts on the configuration. -/
def configStep (env : State → Env) (s : State) (e : TEvent In T) (r : Reaction) :
    Reception.Config × List Out :=
  let t := detectedRlf env s e r
  let x := applyStep env { s with cfg := recordRlf s t } e r
  (x.1, rlfNotices s.cfg t ++ x.2)

/-- The handler of the combined machine. -/
def handle (cfg : Config) (env : State → Env) (ctx : TCtx T) (s : State)
    (e : TEvent In T) : State × List (TimerCmd T) × List Out :=
  let r := TS38331.handle cfg ctx s.ue (viewEvent e)
  let c := configStep env s e r
  (⟨r.1, c.1⟩, r.2.1, r.2.2.map .ue ++ c.2)

/-- The combined machine; `env` gives the context of the procedures in each
state. -/
def machine (cfg : Config) (env : State → Env) : TimedMachine State In Out T :=
  { init := {}, handle := handle cfg env }

/-! ## The UE machine is preserved -/

/-- Forget the dedicated configuration. -/
def erase (s : TState State T) : TState UE T := ⟨s.st.ue, s.timers, s.now⟩

variable (cfg : Config) (env : State → Env) (ord : ExpiryOrder T)

private theorem erase_handleEvent (s : TState State T) (e : TEvent In T) :
    erase ((machine cfg env).handleEvent s e).1 =
      ((ueMachine cfg).handleEvent (erase s) (viewEvent e)).1 := rfl

private theorem erase_touched (s : TState State T) (t : T) :
    ((machine cfg env).react s (.expiry t)).2.1.map TimerCmd.timer =
      ((ueMachine cfg).react (erase s) (.expiry t)).2.1.map TimerCmd.timer := rfl

private theorem erase_expiries (ts cancelled : List T) (s : TState State T) :
    erase ((machine cfg env).handleExpiriesAux s cancelled ts).1 =
      ((ueMachine cfg).handleExpiriesAux (erase s) cancelled ts).1 := by
  induction ts generalizing s cancelled with
  | nil => rfl
  | cons t ts ih =>
    simp only [TimedMachine.handleExpiriesAux]
    split
    · exact ih _ _
    · exact ih _ _

/-- The input of the UE machine carried by a timed input. -/
def viewTimed : TInput In → TInput Input
  | .input x => .input (view x)
  | .tick => .tick

/-- One step of the combined machine, with the configuration erased, is one step
of the UE machine on the corresponding input. -/
theorem erase_step (s : TState State T) (i : TInput In) :
    erase (((machine cfg env).toMachine ord).step s i).1 =
      (((ueMachine cfg).toMachine ord).step (erase s) (viewTimed i)).1 := by
  cases i with
  | input x => rfl
  | tick => exact erase_expiries cfg env _ _ _

/-- Every run of the combined machine, with the configuration erased, is the run
of the UE machine on the corresponding inputs. So every invariant of the UE
machine holds for the combined one. -/
theorem erase_run (s : TState State T) (is : List (TInput In)) :
    erase (((machine cfg env).toMachine ord).run s is).1 =
      (((ueMachine cfg).toMachine ord).run (erase s) (is.map viewTimed)).1 := by
  induction is generalizing s with
  | nil => rfl
  | cons i is ih =>
    simp only [List.map_cons, Machine.run]
    rw [ih, erase_step]

/-! ## Invariants of the configuration -/

/-- The configuration is consistent, and in `RRC_IDLE` releasing it again would
change nothing. -/
structure Inv (s : State) : Prop where
  wellFormed : Reception.WellFormed s.cfg
  idle : s.ue.rrc = .idle → IdleCleanup.released s.cfg = s.cfg

/-- A reconfiguration input respects the network requirement on measurement
identities in every context. -/
def Consistent : TEvent In T → Prop
  | .input (.reconfiguration m _ _) => ∀ s, m.MeasConsistent (env s).reception
  | .input (.resume m _ _) => ∀ s, m.content.MeasConsistent (env s).reception
  | _ => True

theorem inv_default : Inv {} := ⟨Reception.wellFormed_default, fun _ => rfl⟩

/-- In `RRC_IDLE` the UE holds no radio configuration: no cell group, bearer,
conditional or LTM configuration, nor indirect path. -/
theorem idle_holds_no_radio (s : State) (h : Inv s) (hi : s.ue.rrc = .idle) :
    s.cfg.mcg = {} ∧ s.cfg.bearers = {} ∧ s.cfg.cond = {} ∧
      s.cfg.ltm = { configured := false } ∧ s.cfg.indirectRelay = none := by
  rw [← h.idle hi]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

section
-- The procedures are large: keep them folded while the proofs split on the
-- step.
attribute [local irreducible] Completion.afterSuccess Completion.run Reception.receive Reest.initiate Reest.onSelectedCell
  Reest.onAnswer Reest.recovery Resume.initiate Resume.receive

private theorem reconfiguration_wellFormed (s : State) (m : Reception.Message) (r : Reaction)
    (hm : m.MeasConsistent (env s).reception) (h : Reception.WellFormed s.cfg) :
    Reception.WellFormed (onReconfiguration env s m r).1 := by
  unfold onReconfiguration
  split
  · exact Completion.run_wellFormed _ _ _ (Reception.receive_wellFormed
      { (env s).reception with restoring := s.ue.firstAfterReest } m hm _ h)
  · exact h

private theorem syncSuccess_wellFormed (s : State) (h : Reception.WellFormed s.cfg) :
    Reception.WellFormed (onSyncSuccess env s).1 := by
  unfold onSyncSuccess
  split
  · exact Completion.afterSuccess_wellFormed _ _ _ h
  · exact h

private theorem cellSelected_wellFormed (s : State) (h : Reception.WellFormed s.cfg) :
    Reception.WellFormed (onCellSelected env s).1 := by
  unfold onCellSelected
  by_cases hc : (s.ue.proc matches .reestSelecting _) = true
  · rw [ite_eq_left hc]
    cases Reest.recovery (env s).cell s.cfg with
    | request => exact Reest.keeps_onSelectedCell _ _ h
    | conditional _ => exact h
    | ltm _ => exact h
  · rw [ite_eq_right hc]
    exact h

private theorem answer_wellFormed (s : State) (ncc : Fin 8) (r : Reaction)
    (h : Reception.WellFormed s.cfg) :
    Reception.WellFormed (onReestablishmentAnswer env s ncc r).1 := by
  unfold onReestablishmentAnswer
  split
  · exact Reest.keeps_onAnswer _ _ h
  · exact h

private theorem afterRelease_wellFormed (s : State) (e : TEvent In T)
    (h : Reception.WellFormed s.cfg) : Reception.WellFormed (afterRelease env s e) := by
  unfold afterRelease
  cases e with
  | input _ => exact h
  | expiry t =>
    dsimp only
    repeat' split
    all_goals first | exact h | exact Reest.wellFormed_onT311Expiry _ _ h

private theorem resume_wellFormed (s : State) (m : Resume.Message) (r : Reaction)
    (hm : m.content.MeasConsistent (env s).reception) (h : Reception.WellFormed s.cfg) :
    Reception.WellFormed (onResume env s m r).1 := by
  unfold onResume
  split
  · exact Resume.receive_wellFormed _ _ hm _ h
  · exact h

private theorem apply_wellFormed (s : State) (e : TEvent In T) (r : Reaction)
    (he : Consistent env e) (h : Reception.WellFormed s.cfg)
    (hm : ∀ s', Reception.WellFormed s'.cfg → s'.ue = s.ue →
      ∀ m p ok, e = .input (.reconfiguration m p ok) → m.MeasConsistent (env s').reception)
    (hr : ∀ m p ok, e = .input (.resume m p ok) → m.content.MeasConsistent (env s).reception) :
    Reception.WellFormed (applyStep env s e r).1 := by
  unfold applyStep
  split
  · split <;> exact IdleCleanup.released_wellFormed _ (afterRelease_wellFormed env s e h)
  split
  · exact { Reception.wellFormed_default with }
  split
  · exact Reest.keeps_initiate _ _ h
  split
  · exact Resume.initiate_wellFormed _ _ h
  split
  · exact { h with }
  cases e with
  | expiry _ => exact h
  | input x =>
    cases x with
    | reconfiguration m p ok =>
      exact reconfiguration_wellFormed env s m r (hm s h rfl m p ok rfl) h
    | resume m p ok => exact resume_wellFormed env s m r (hr m p ok rfl) h
    | other i =>
      change Reception.WellFormed (onInput env s r (.other i)).1
      unfold onInput
      split
      all_goals first
        | exact cellSelected_wellFormed env s h
        | exact syncSuccess_wellFormed env s h
        | exact answer_wellFormed env s _ r h
        | exact h
        | (rename_i heq; cases heq)

private theorem record_wellFormed (s : State) (t : Option LinkFail.Trigger)
    (h : Reception.WellFormed s.cfg) : Reception.WellFormed (recordRlf s t) := by
  unfold recordRlf
  cases t with
  | none => exact h
  | some t =>
    dsimp only
    split
    · exact { h with }
    · exact h

private theorem config_wellFormed (s : State) (e : TEvent In T) (r : Reaction)
    (he : Consistent env e) (h : Reception.WellFormed s.cfg) :
    Reception.WellFormed (configStep env s e r).1 := by
  refine apply_wellFormed env _ e r he (record_wellFormed s _ h) (fun s' _ _ m p ok hx => ?_)
    (fun m p ok hx => ?_)
  · subst hx
    exact he s'
  · subst hx
    exact he _

end

private theorem idle_apply (s : State) (e : TEvent In T) (r : Reaction) (h : r.1.rrc = .idle) :
    IdleCleanup.released (applyStep env s e r).1 = (applyStep env s e r).1 := by
  have key : (applyStep env s e r).1 = IdleCleanup.released (afterRelease env s e) := by
    unfold applyStep
    rw [ite_eq_left (by simp [h])]
    split <;> rfl
  rw [key, IdleCleanup.released_idem]

theorem handle_inv (ctx : TCtx T) (s : State) (e : TEvent In T) (he : Consistent env e)
    (h : Inv s) : Inv (handle cfg env ctx s e).1 := by
  refine ⟨config_wellFormed env s e _ he h.wellFormed, fun hi => ?_⟩
  exact idle_apply env _ e _ hi

/-! ## Radio link failure -/

private theorem apply_keeps_cause (s : State) (e : TEvent In T) (r : Reaction)
    (t : LinkFail.Trigger) (b : Bool) (h : rlfTrigger b e = some t) :
    (applyStep env s e r).1.rlfReport.rlfCause = s.cfg.rlfReport.rlfCause := by
  have after : (afterRelease env s e).rlfReport.rlfCause = s.cfg.rlfReport.rlfCause := by
    unfold afterRelease
    cases e with
    | input _ => rfl
    | expiry x =>
      dsimp only
      repeat' split
      all_goals first
        | rfl
        | (unfold Reest.onT311Expiry
           repeat' split
           all_goals rfl)
  unfold applyStep
  split
  · split <;> exact after
  split
  · exact after
  split
  · exact congrArg (·.rlfCause) (Reest.initiate_rlfReport _ _)
  split
  · exact congrArg (·.rlfCause) (Resume.initiate_rlfReport _ _)
  split
  · rfl
  cases e with
  | expiry _ => rfl
  | input x =>
    cases x with
    | reconfiguration m p ok => simp [rlfTrigger] at h
    | resume m p ok => simp [rlfTrigger] at h
    | other i =>
      cases i with
      | lower l => cases l <;> first | rfl | simp [rlfTrigger] at h
      | dl p ok => simp [rlfTrigger] at h
      | upper u => simp [rlfTrigger] at h

/-- With AS security activated, the report of a detected radio link failure of
the MCG keeps its cause, whatever the failure then leads to. -/
@[req "REQ-38331-5.3.10.3-027" "REQ-38331-5.3.10.3-029"]
theorem rlf_recorded (ctx : TCtx T) (s : State) (e : TEvent In T) (t : LinkFail.Trigger)
    (h : detectedRlf env s e (TS38331.handle cfg ctx s.ue (viewEvent e)) = some t)
    (hs : s.ue.security = true) :
    (handle cfg env ctx s e).1.cfg.rlfReport.rlfCause = some (LinkFail.rlfCause t) := by
  have ht : rlfTrigger (env s).beamFailureRecovery e = some t := by
    unfold detectedRlf at h
    split at h
    · exact h
    · cases h
  change (configStep env s e (TS38331.handle cfg ctx s.ue (viewEvent e))).1.rlfReport.rlfCause = _
  unfold configStep
  rw [h, apply_keeps_cause env _ e _ t _ ht]
  simp [recordRlf, hs]

private theorem event_inv (s : TState State T) (e : TEvent In T) (he : Consistent env e)
    (h : Inv s.st) : Inv ((machine cfg env).handleEvent s e).1.st :=
  handle_inv cfg env ⟨s.timers, s.now⟩ s.st e he h

private theorem expiries_inv (ts : List T) (s : TState State T) (h : Inv s.st) :
    Inv ((machine cfg env).handleExpiries s ts).1.st :=
  TimedMachine.handleExpiries_preserve (m := machine cfg env) (P := fun s => Inv s.st)
    (fun s t h => event_inv cfg env s (.expiry t) trivial h) ts s h

/-- Over every run whose reconfigurations respect the network requirement, the
dedicated configuration stays consistent and `RRC_IDLE` holds none of it. -/
theorem run_inv (is : List (TInput In))
    (his : ∀ x, TInput.input x ∈ is → Consistent env (.input x)) (s : TState State T)
    (h : Inv s.st) : Inv (((machine cfg env).toMachine ord).run s is).1.st := by
  induction is generalizing s with
  | nil => exact h
  | cons i is ih =>
    simp only [Machine.run]
    refine ih (fun x hx => his x (List.mem_cons_of_mem _ hx)) _ ?_
    cases i with
    | input x => exact event_inv cfg env s (.input x) (his x List.mem_cons_self) h
    | tick => exact expiries_inv cfg env _ _ h

/-- From power-on: an idle UE holds no dedicated radio configuration, and the
configuration of a connected or inactive UE is consistent. -/
theorem invariant (is : List (TInput In))
    (his : ∀ x, TInput.input x ∈ is → Consistent env (.input x)) :
    Inv (((machine cfg env).toMachine ord).run ((machine cfg env).toMachine ord).init is).1.st :=
  run_inv cfg env ord is his _ inv_default

end FiveGLean.TS38331.Dedicated
