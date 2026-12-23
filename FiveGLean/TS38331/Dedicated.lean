/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38331.Invariants
import FiveGLean.TS38331.ReceptionInvariants
import FiveGLean.TS38331.ReestablishmentInvariants

/-!
# The UE state machine with its dedicated configuration

`UE` (clauses 5.3.3 to 5.3.15) decides whether an `RRCReconfiguration` is
accepted, and what the UE does with timers, bearers and state. `Reception`
(clause 5.3.5.3) says what the accepted message does to the dedicated
configuration, and `Reest` (clause 5.3.7) what re-establishment releases and
applies. This module runs them together: the content of an accepted
reconfiguration is applied; the initiation of re-establishment, the selection of
a cell and the reception of `RRCReestablishment` act on the configuration; and
it is released when the UE goes to `RRC_IDLE` (clause 5.3.11) or falls back to
a new connection (clause 5.3.3.4).

The UE machine sends `RRCReestablishmentRequest` on every suitable cell; it has
no conditional or LTM recovery, so only the request recovery of
`Reest.onSelectedCell` is connected.

The combined machine is a refinement of the UE machine: erasing the
configuration gives exactly the run of the UE machine, so every invariant of the
UE machine holds for it. In addition, over all runs the configuration stays
consistent, and it is empty whenever the UE is in `RRC_IDLE`.
-/

namespace FiveGLean.TS38331.Dedicated

open FiveGLean.Core FiveGLean.Spec

/-- The UE RRC state with its dedicated configuration. -/
structure State where
  ue : UE := {}
  cfg : Reception.Config := {}

/-- Inputs: an `RRCReconfiguration` with its content, or any other input of the
UE machine. -/
inductive In where
  | reconfiguration (m : Reception.Message) (protected_ canComply : Bool)
  | other (i : Input)

/-- Outputs of the combined machine. -/
inductive Out where
  | ue (o : Output)
  | config (o : Reception.Out)
  | reest (o : Reest.Out)

/-- The context that the procedures on the configuration read in a state. -/
structure Env where
  reception : Reception.Ctx
  cell : Reest.CellCtx
  answer : Reest.AnswerCtx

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
  | .other i => i

def viewEvent : TEvent In T → TEvent Input T
  | .input i => .input (view i)
  | .expiry t => .expiry t

/-- Whether the reaction releases all the dedicated radio configuration: the UE
goes to `RRC_IDLE`, or falls back to a new connection. -/
def releases (r : Reaction) : Bool :=
  r.1.rrc == .idle || r.2.2.any (· == .upper .fallback)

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

/-- An accepted reconfiguration is executed. -/
def onReconfiguration (env : State → Env) (s : State) (m : Reception.Message) (r : Reaction) :
    Reception.Config × List Out :=
  if r.2.2.any (· == .ul .rrcReconfigurationComplete) then
    let x := Reception.receive (env s).reception m s.cfg
    (x.1, x.2.map .config)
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

/-- The effect of an input on the configuration. -/
def onInput (env : State → Env) (s : State) (r : Reaction) : In → Reception.Config × List Out
  | .reconfiguration m _ _ => onReconfiguration env s m r
  | .other (.lower (.cellSelected true)) => onCellSelected env s
  | .other (.dl ⟨.rrcReestablishment ncc, _⟩ _) => onReestablishmentAnswer env s ncc r
  | .other _ => (s.cfg, [])

/-- The new configuration and its instructions: an accepted reconfiguration is
executed, re-establishment releases and applies, a release empties the dedicated
configuration. -/
def configStep (env : State → Env) (s : State) (e : TEvent In T) (r : Reaction) :
    Reception.Config × List Out :=
  if releases r then ({ rlfReport := (afterRelease env s e).rlfReport }, [])
  else if startsReestablishment s r then
    let x := Reest.initiate (env s).cell.base s.cfg
    (x.1, x.2.map .reest)
  else match e with
    | .input x => onInput env s r x
    | .expiry _ => (s.cfg, [])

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

/-- The configuration is consistent, and in `RRC_IDLE` nothing but the failure
report remains. -/
structure Inv (s : State) : Prop where
  wellFormed : Reception.WellFormed s.cfg
  idle : s.ue.rrc = .idle → s.cfg = { rlfReport := s.cfg.rlfReport }

/-- A reconfiguration input respects the network requirement on measurement
identities in every context. -/
def Consistent : TEvent In T → Prop
  | .input (.reconfiguration m _ _) => ∀ s, m.MeasConsistent (env s).reception
  | _ => True

theorem inv_default : Inv {} := ⟨Reception.wellFormed_default, fun _ => rfl⟩

section
-- The procedures are large: keep them folded while the proofs split on the
-- step.
attribute [local irreducible] Reception.receive Reest.initiate Reest.onSelectedCell
  Reest.onAnswer Reest.recovery

private theorem reconfiguration_wellFormed (s : State) (m : Reception.Message) (r : Reaction)
    (hm : m.MeasConsistent (env s).reception) (h : Reception.WellFormed s.cfg) :
    Reception.WellFormed (onReconfiguration env s m r).1 := by
  unfold onReconfiguration
  split
  · exact Reception.receive_wellFormed _ _ hm _ h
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

private theorem config_wellFormed (s : State) (e : TEvent In T) (r : Reaction)
    (he : Consistent env e) (h : Reception.WellFormed s.cfg) :
    Reception.WellFormed (configStep env s e r).1 := by
  unfold configStep
  split
  · exact { Reception.wellFormed_default with }
  split
  · exact Reest.keeps_initiate _ _ h
  cases e with
  | expiry _ => exact h
  | input x =>
    cases x with
    | reconfiguration m p ok => exact reconfiguration_wellFormed env s m r (he s) h
    | other i =>
      change Reception.WellFormed (onInput env s r (.other i)).1
      unfold onInput
      split
      · rename_i heq
        cases heq
      · exact cellSelected_wellFormed env s h
      · exact answer_wellFormed env s _ r h
      · exact h

end

theorem handle_inv (ctx : TCtx T) (s : State) (e : TEvent In T) (he : Consistent env e)
    (h : Inv s) : Inv (handle cfg env ctx s e).1 := by
  refine ⟨config_wellFormed env s e _ he h.wellFormed, fun hi => ?_⟩
  change (configStep env s e (TS38331.handle cfg ctx s.ue (viewEvent e))).1 = _
  have hr : releases (TS38331.handle cfg ctx s.ue (viewEvent e)) = true := by
    have hi' : (TS38331.handle cfg ctx s.ue (viewEvent e)).1.rrc = .idle := hi
    simp [releases, hi']
  change _ = ({ rlfReport := (configStep env s e
    (TS38331.handle cfg ctx s.ue (viewEvent e))).1.rlfReport } : Reception.Config)
  simp only [configStep, hr, ite_true]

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
