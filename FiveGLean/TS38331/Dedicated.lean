/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38331.Invariants
import FiveGLean.TS38331.ReceptionInvariants

/-!
# The UE state machine with its dedicated configuration

`UE` (clauses 5.3.3 to 5.3.15) decides whether an `RRCReconfiguration` is
accepted, and what the UE does with timers, bearers and state. `Reception`
(clause 5.3.5.3) says what the accepted message does to the dedicated
configuration. This module runs the two together: the content of an accepted
reconfiguration is applied, and the configuration is released when the UE goes
to `RRC_IDLE` (clause 5.3.11) or falls back to a new connection (clause
5.3.3.4).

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

/-- The new configuration and its instructions: an accepted reconfiguration is
executed, a release empties the configuration. -/
def configStep (rc : State → Reception.Ctx) (s : State) (e : TEvent In T) (r : Reaction) :
    Reception.Config × List Reception.Out :=
  if releases r then ({}, [])
  else match e with
    | .input (.reconfiguration m _ _) =>
      if r.2.2.any (· == .ul .rrcReconfigurationComplete) then Reception.receive (rc s) m s.cfg
      else (s.cfg, [])
    | _ => (s.cfg, [])

/-- The handler of the combined machine. -/
def handle (cfg : Config) (rc : State → Reception.Ctx) (ctx : TCtx T) (s : State)
    (e : TEvent In T) : State × List (TimerCmd T) × List Out :=
  let r := TS38331.handle cfg ctx s.ue (viewEvent e)
  let c := configStep rc s e r
  (⟨r.1, c.1⟩, r.2.1, r.2.2.map .ue ++ c.2.map .config)

/-- The combined machine; `rc` gives the context of clause 5.3.5.3 in each
state. -/
def machine (cfg : Config) (rc : State → Reception.Ctx) : TimedMachine State In Out T :=
  { init := {}, handle := handle cfg rc }

/-! ## The UE machine is preserved -/

/-- Forget the dedicated configuration. -/
def erase (s : TState State T) : TState UE T := ⟨s.st.ue, s.timers, s.now⟩

variable (cfg : Config) (rc : State → Reception.Ctx) (ord : ExpiryOrder T)

private theorem erase_handleEvent (s : TState State T) (e : TEvent In T) :
    erase ((machine cfg rc).handleEvent s e).1 =
      ((ueMachine cfg).handleEvent (erase s) (viewEvent e)).1 := rfl

private theorem erase_touched (s : TState State T) (t : T) :
    ((machine cfg rc).react s (.expiry t)).2.1.map TimerCmd.timer =
      ((ueMachine cfg).react (erase s) (.expiry t)).2.1.map TimerCmd.timer := rfl

private theorem erase_expiries (ts cancelled : List T) (s : TState State T) :
    erase ((machine cfg rc).handleExpiriesAux s cancelled ts).1 =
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
    erase (((machine cfg rc).toMachine ord).step s i).1 =
      (((ueMachine cfg).toMachine ord).step (erase s) (viewTimed i)).1 := by
  cases i with
  | input x => rfl
  | tick => exact erase_expiries cfg rc _ _ _

/-- Every run of the combined machine, with the configuration erased, is the run
of the UE machine on the corresponding inputs. So every invariant of the UE
machine holds for the combined one. -/
theorem erase_run (s : TState State T) (is : List (TInput In)) :
    erase (((machine cfg rc).toMachine ord).run s is).1 =
      (((ueMachine cfg).toMachine ord).run (erase s) (is.map viewTimed)).1 := by
  induction is generalizing s with
  | nil => rfl
  | cons i is ih =>
    simp only [List.map_cons, Machine.run]
    rw [ih, erase_step]

/-! ## Invariants of the configuration -/

/-- The configuration is consistent, and empty in `RRC_IDLE`. -/
structure Inv (s : State) : Prop where
  wellFormed : Reception.WellFormed s.cfg
  idle : s.ue.rrc = .idle → s.cfg = {}

/-- A reconfiguration input respects the network requirement on measurement
identities in every context. -/
def Consistent : TEvent In T → Prop
  | .input (.reconfiguration m _ _) => ∀ s, m.MeasConsistent (rc s)
  | _ => True

theorem inv_default : Inv {} := ⟨Reception.wellFormed_default, fun _ => rfl⟩

theorem handle_inv (ctx : TCtx T) (s : State) (e : TEvent In T) (he : Consistent rc e)
    (h : Inv s) : Inv (handle cfg rc ctx s e).1 := by
  unfold handle
  dsimp only
  generalize TS38331.handle cfg ctx s.ue (viewEvent e) = r
  unfold configStep
  split
  · exact ⟨Reception.wellFormed_default, fun _ => rfl⟩
  · rename_i hr
    have hidle : r.1.rrc ≠ .idle := by
      intro hi
      apply hr
      simp [releases, hi]
    refine ⟨?_, fun hi => absurd hi hidle⟩
    cases e with
    | expiry _ => exact h.wellFormed
    | input x =>
      cases x with
      | other _ => exact h.wellFormed
      | reconfiguration m p ok =>
        dsimp only
        split
        · exact Reception.receive_wellFormed (rc s) m (he s) s.cfg h.wellFormed
        · exact h.wellFormed

private theorem event_inv (s : TState State T) (e : TEvent In T) (he : Consistent rc e)
    (h : Inv s.st) : Inv ((machine cfg rc).handleEvent s e).1.st :=
  handle_inv cfg rc ⟨s.timers, s.now⟩ s.st e he h

private theorem expiries_inv (ts : List T) (s : TState State T) (h : Inv s.st) :
    Inv ((machine cfg rc).handleExpiries s ts).1.st :=
  TimedMachine.handleExpiries_preserve (m := machine cfg rc) (P := fun s => Inv s.st)
    (fun s t h => event_inv cfg rc s (.expiry t) trivial h) ts s h

/-- Over every run whose reconfigurations respect the network requirement, the
dedicated configuration stays consistent and `RRC_IDLE` holds none. -/
theorem run_inv (is : List (TInput In))
    (his : ∀ x, TInput.input x ∈ is → Consistent rc (.input x)) (s : TState State T)
    (h : Inv s.st) : Inv (((machine cfg rc).toMachine ord).run s is).1.st := by
  induction is generalizing s with
  | nil => exact h
  | cons i is ih =>
    simp only [Machine.run]
    refine ih (fun x hx => his x (List.mem_cons_of_mem _ hx)) _ ?_
    cases i with
    | input x => exact event_inv cfg rc s (.input x) (his x List.mem_cons_self) h
    | tick => exact expiries_inv cfg rc _ _ h

/-- From power-on: an idle UE holds no dedicated radio configuration, and the
configuration of a connected or inactive UE is consistent. -/
theorem invariant (is : List (TInput In))
    (his : ∀ x, TInput.input x ∈ is → Consistent rc (.input x)) :
    Inv (((machine cfg rc).toMachine ord).run ((machine cfg rc).toMachine ord).init is).1.st :=
  run_inv cfg rc ord is his _ inv_default

end FiveGLean.TS38331.Dedicated
