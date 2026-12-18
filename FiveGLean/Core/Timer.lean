/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.LTS

/-!
# Protocol timers over abstract discrete time

3GPP procedures are driven by timers (T3510, T3511, T300, ...): a timer is
started with a value, may be stopped or restarted, and its expiry triggers an
action. This module models timers over abstract time measured in ticks (`Nat`).
How long a tick lasts in seconds is a choice of the model that uses the timers
(for NAS timers one tick can be one second, for RRC one millisecond).

* `Timers τ`: the running timers of a machine, indexed by a finite type `τ` of
  timer names, each with its remaining number of ticks.
* `TimerCmd τ`: the timer actions of the specifications: start (or restart)
  with a value, stop.
* `TimedMachine`: a machine whose handler reacts to inputs and to timer
  expiries, and issues timer commands. `TimedMachine.toMachine` turns it into a
  plain `Machine` whose inputs are the original inputs and a `tick`; on a tick,
  every timer that reaches zero expires and its expiry is delivered to the
  handler as an event.

Timer values are never hard-coded here: a value is given by each `start`
command, so a model can take default values (`TimerConfig`) as parameters and
replace them by values provided by the network.

When several timers expire on the same tick, the order in which their expiries
are handled is implementation-dependent. It is a parameter (`ExpiryOrder`) of
`TimedMachine.toMachine`, so properties are proved for every order.
-/

namespace FiveGLean.Core

/-- A finite, explicitly enumerated type of timer names. -/
class Enum (τ : Type) where
  /-- All values, each exactly once. -/
  all : List τ
  complete : ∀ t, t ∈ all
  nodup : all.Nodup

/-- The state of a set of timers: `remaining t = some r` when timer `t` is
running and expires after `r` more ticks (`r = 0` or `r = 1`: at the next
tick); `none` when it is stopped. -/
structure Timers (τ : Type) where
  remaining : τ → Option Nat

/-- A timer command, as written in the specifications. -/
inductive TimerCmd (τ : Type) where
  /-- Start the timer with a value in ticks; restarts it if it is running. -/
  | start (t : τ) (ticks : Nat)
  /-- Stop the timer (no effect if it is not running). -/
  | stop (t : τ)
  deriving Repr, DecidableEq

/-- Default timer values in ticks, a parameter of every model that uses timers.
Network-provided values replace them in the state of the model. -/
abbrev TimerConfig (τ : Type) := τ → Nat

/-- Override one value of a timer configuration. -/
def TimerConfig.set {τ : Type} [DecidableEq τ] (c : TimerConfig τ) (t : τ) (v : Nat) :
    TimerConfig τ :=
  fun t' => if t' = t then v else c t'

/-- The order in which the expiries of timers that expire on the same tick are
handled. Any permutation is allowed, and it may differ from one tick to the
next (`reorder now fired`): this choice is left to implementations. -/
structure ExpiryOrder (τ : Type) where
  reorder : Nat → List τ → List τ
  perm : ∀ now l, (reorder now l).Perm l

/-- Handle simultaneous expiries in the order of `Enum.all`. -/
def ExpiryOrder.canonical {τ : Type} : ExpiryOrder τ := ⟨fun _ l => l, fun _ _ => List.Perm.refl _⟩

namespace Timers

variable {τ : Type}

/-- No timer running. -/
def empty : Timers τ := ⟨fun _ => none⟩

/-- Is timer `t` running? -/
def isRunning (ts : Timers τ) (t : τ) : Bool := (ts.remaining t).isSome

@[simp] theorem empty_remaining (t : τ) : (empty : Timers τ).remaining t = none := rfl

section Commands

variable [DecidableEq τ]

/-- Start (or restart) timer `t` with `v` ticks. -/
def start (ts : Timers τ) (t : τ) (v : Nat) : Timers τ :=
  ⟨fun t' => if t' = t then some v else ts.remaining t'⟩

/-- Stop timer `t`. -/
def stop (ts : Timers τ) (t : τ) : Timers τ :=
  ⟨fun t' => if t' = t then none else ts.remaining t'⟩

/-- Apply one timer command. -/
def apply (ts : Timers τ) : TimerCmd τ → Timers τ
  | .start t v => ts.start t v
  | .stop t => ts.stop t

/-- Apply timer commands in order. -/
def applyAll (ts : Timers τ) (cs : List (TimerCmd τ)) : Timers τ :=
  cs.foldl apply ts

@[simp] theorem start_remaining (ts : Timers τ) (t t' : τ) (v : Nat) :
    (ts.start t v).remaining t' = if t' = t then some v else ts.remaining t' := rfl

@[simp] theorem stop_remaining (ts : Timers τ) (t t' : τ) :
    (ts.stop t).remaining t' = if t' = t then none else ts.remaining t' := rfl

theorem start_running (ts : Timers τ) (t : τ) (v : Nat) : (ts.start t v).isRunning t := by
  simp [isRunning]

theorem stop_not_running (ts : Timers τ) (t : τ) : (ts.stop t).isRunning t = false := by
  simp [isRunning]

@[simp] theorem applyAll_nil (ts : Timers τ) : ts.applyAll [] = ts := rfl

@[simp] theorem applyAll_cons (ts : Timers τ) (c : TimerCmd τ) (cs : List (TimerCmd τ)) :
    ts.applyAll (c :: cs) = (ts.apply c).applyAll cs := rfl

@[simp] theorem apply_start (ts : Timers τ) (t : τ) (v : Nat) :
    ts.apply (.start t v) = ts.start t v := rfl

@[simp] theorem apply_stop (ts : Timers τ) (t : τ) : ts.apply (.stop t) = ts.stop t := rfl

variable [Enum τ]

/-- Does a timer with this remaining value expire at the next tick? -/
def firesNext : Option Nat → Bool
  | some r => r ≤ 1
  | none => false

/-- Remaining value after one tick. -/
def decr : Option Nat → Option Nat
  | some r => if r ≤ 1 then none else some (r - 1)
  | none => none

/-- Look up a timer in a table. -/
def lookupTab : List (τ × Option Nat) → τ → Option Nat
  | [], _ => none
  | (t', v) :: rest, t => if t = t' then v else lookupTab rest t

omit [Enum τ] in
theorem lookupTab_map (f : τ → Option Nat) (t : τ) :
    ∀ l : List τ, t ∈ l → lookupTab (l.map fun t' => (t', f t')) t = f t
  | [], h => by simp at h
  | t' :: rest, h => by
    simp only [List.map_cons, lookupTab]
    split
    · next heq => rw [heq]
    · next hne =>
      have : t ∈ rest := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h hne
        · exact h
      exact lookupTab_map f t rest this

/-- Advance time by one tick, the tick that ends at time `now + 1`: running
timers count down; the timers that reach zero stop and are returned, in the
order chosen by `ord` for this tick. The new remaining values are tabulated
eagerly, so that the cost of a lookup does not grow with the length of a run. -/
def tick (ord : ExpiryOrder τ) (now : Nat) (ts : Timers τ) : Timers τ × List τ :=
  let tab := Enum.all.map fun t => (t, decr (ts.remaining t))
  (⟨lookupTab tab⟩, ord.reorder now (Enum.all.filter fun t => firesNext (ts.remaining t)))

@[simp] theorem tick_remaining (ord : ExpiryOrder τ) (now : Nat) (ts : Timers τ) (t : τ) :
    (ts.tick ord now).1.remaining t = decr (ts.remaining t) :=
  lookupTab_map _ t _ (Enum.complete t)

/-- The expired timers are exactly the running timers whose remaining value
is at most one. -/
theorem mem_tick_fired (ord : ExpiryOrder τ) (now : Nat) (ts : Timers τ) (t : τ) :
    t ∈ (ts.tick ord now).2 ↔ firesNext (ts.remaining t) = true := by
  simp only [tick]
  rw [(ord.perm _ _).mem_iff, List.mem_filter]
  simp [Enum.complete t]

/-- Each expired timer is reported exactly once. -/
theorem tick_fired_nodup (ord : ExpiryOrder τ) (now : Nat) (ts : Timers τ) : (ts.tick ord now).2.Nodup := by
  simp only [tick]
  exact (ord.perm _ _).nodup_iff.mpr (Enum.nodup.filter _)

/-- After a tick, an expired timer is stopped. -/
theorem tick_fired_stopped (ord : ExpiryOrder τ) (now : Nat) (ts : Timers τ) (t : τ)
    (h : t ∈ (ts.tick ord now).2) : (ts.tick ord now).1.remaining t = none := by
  rw [mem_tick_fired] at h
  rw [tick_remaining]
  cases hr : ts.remaining t with
  | none => rfl
  | some r =>
    rw [hr] at h
    simp only [firesNext, decide_eq_true_eq] at h
    simp [decr, h]

/-- Advance time by `n` ticks starting at time `now`, ignoring expiries (used
to reason about a single timer). -/
def tickN (ord : ExpiryOrder τ) (now : Nat) : Nat → Timers τ → Timers τ
  | 0, ts => ts
  | n + 1, ts => tickN ord (now + 1) n (ts.tick ord now).1

/-- A timer started with `v ≥ 1` ticks, and not touched since, is still
running after `k < v` ticks, with `v - k` ticks left. -/
theorem tickN_remaining (ord : ExpiryOrder τ) (now : Nat) (ts : Timers τ) (t : τ) (v k : Nat)
    (hv : ts.remaining t = some v) (hk : k < v) :
    (tickN ord now k ts).remaining t = some (v - k) := by
  induction k generalizing ts v now with
  | zero => simpa [tickN] using hv
  | succ k ih =>
    simp only [tickN]
    have h1 : (ts.tick ord now).1.remaining t = some (v - 1) := by
      have hv1 : ¬ v ≤ 1 := by omega
      simp [hv, decr, hv1]
    rw [ih _ _ (v - 1) h1 (by omega)]
    congr 1
    omega

/-- Exactness of timer expiry: a timer started with `v ≥ 1` ticks, and not
touched since, expires on exactly the `v`-th tick (it is reported as expired
by that tick and not before). A value of `0` behaves as `1` (expiry at the next
tick); models in which a zero value means "deactivated" handle it before
issuing `start`. -/
theorem expires_exactly (ord : ExpiryOrder τ) (now : Nat) (ts : Timers τ) (t : τ) (v : Nat)
    (hv : ts.remaining t = some v) (h1 : 1 ≤ v) :
    (∀ k, k + 1 < v → t ∉ ((tickN ord now k ts).tick ord (now + k)).2) ∧
      t ∈ ((tickN ord now (v - 1) ts).tick ord (now + (v - 1))).2 := by
  constructor
  · intro k hk
    rw [mem_tick_fired, tickN_remaining ord now ts t v k hv (by omega)]
    simp [firesNext]
    omega
  · rw [mem_tick_fired, tickN_remaining ord now ts t v (v - 1) hv (by omega)]
    simp [firesNext]
    omega

end Commands

end Timers

/-! ## Timed machines -/

/-- An event handled by a timed machine: an input, or the expiry of a timer. -/
inductive TEvent (ι τ : Type) where
  | input (i : ι)
  | expiry (t : τ)
  deriving Repr, DecidableEq

/-- An input of the executable machine built from a timed machine: an input,
or one tick of the clock. -/
inductive TInput (ι : Type) where
  | input (i : ι)
  | tick
  deriving Repr, DecidableEq

/-- The state of a timed machine: the protocol state, the timers and the
current time (number of ticks since the start). -/
structure TState (σ τ : Type) where
  st : σ
  timers : Timers τ
  now : Nat

/-- What a handler may read besides the protocol state: the timers (the
specifications often say "if timer T is running") and the current time. -/
structure TCtx (τ : Type) where
  timers : Timers τ
  now : Nat

/-- The timer a command acts on. -/
def TimerCmd.timer {τ : Type} : TimerCmd τ → τ
  | .start t _ => t
  | .stop t => t

/-- A machine with timers. The handler returns the new protocol state, the timer
commands to apply, in order, and the outputs. `initCmds` are applied to the
initial (empty) timers, for machines that start with running timers. -/
structure TimedMachine (σ ι ο τ : Type) where
  init : σ
  initCmds : List (TimerCmd τ) := []
  handle : TCtx τ → σ → TEvent ι τ → σ × List (TimerCmd τ) × List ο

namespace TimedMachine

variable {σ ι ο τ : Type} [DecidableEq τ] (m : TimedMachine σ ι ο τ)

/-- The handler's reaction to an event in a state. -/
def react (s : TState σ τ) (e : TEvent ι τ) : σ × List (TimerCmd τ) × List ο :=
  m.handle ⟨s.timers, s.now⟩ s.st e

/-- Handle one event: run the handler, then apply its timer commands. -/
def handleEvent (s : TState σ τ) (e : TEvent ι τ) : TState σ τ × List ο :=
  let r := m.react s e
  ({ s with st := r.1, timers := s.timers.applyAll r.2.1 }, r.2.2)

/-- Handle the expiries of a list of timers, in order, skipping the timers in
`cancelled`. The timers started or stopped by each handler are added to
`cancelled`. -/
def handleExpiriesAux (s : TState σ τ) (cancelled : List τ) : List τ → TState σ τ × List ο
  | [] => (s, [])
  | t :: ts =>
    if t ∈ cancelled then handleExpiriesAux s cancelled ts
    else
      let touched := (m.react s (.expiry t)).2.1.map TimerCmd.timer
      let r₁ := m.handleEvent s (.expiry t)
      let r₂ := handleExpiriesAux r₁.1 (cancelled ++ touched) ts
      (r₂.1, r₁.2 ++ r₂.2)

/-- Handle the expiries of a list of timers, in order. When the handler of an
expiry starts or stops a timer whose expiry is still pending on the same tick,
that pending expiry is cancelled: it is not delivered. -/
def handleExpiries (s : TState σ τ) (ts : List τ) : TState σ τ × List ο :=
  m.handleExpiriesAux s [] ts

/-- The executable machine of a timed machine. On `tick`, time advances by one,
the timers count down, and the expiries of the timers that reach zero are
handled in the order chosen by `ord` for this tick. -/
def toMachine [Enum τ] (ord : ExpiryOrder τ) : Machine (TState σ τ) (TInput ι) ο where
  init := ⟨m.init, Timers.empty.applyAll m.initCmds, 0⟩
  step s
    | .input i => m.handleEvent s (.input i)
    | .tick =>
      let r := s.timers.tick ord s.now
      m.handleExpiries { s with timers := r.1, now := s.now + 1 } r.2

/-- `n` ticks. -/
def ticks (n : Nat) : List (TInput ι) := List.replicate n .tick

variable {m}

theorem handleExpiries_nil (s : TState σ τ) : m.handleExpiries s [] = (s, []) := rfl

/-- A predicate preserved by handling any single event is preserved by handling
a list of expiries. -/
theorem handleExpiries_preserve {P : TState σ τ → Prop}
    (h : ∀ s t, P s → P (m.handleEvent s (.expiry t)).1) (ts : List τ) (s : TState σ τ)
    (hs : P s) : P (m.handleExpiries s ts).1 := by
  suffices ∀ c s, P s → P (m.handleExpiriesAux s c ts).1 from this [] s hs
  induction ts with
  | nil => intro c s hs; exact hs
  | cons t ts ih =>
    intro c s hs
    simp only [handleExpiriesAux]
    split
    · exact ih c s hs
    · exact ih _ _ (h s t hs)

/-- Outputs of a list of expiries: if a predicate `P` is preserved by handling any expiry,
and every output of an expiry handled in a state satisfying `P` satisfies `Q`, then every
output of the whole list satisfies `Q`. -/
theorem handleExpiries_outputs {P : TState σ τ → Prop} {Q : ο → Prop}
    (h : ∀ s t, P s → P (m.handleEvent s (.expiry t)).1)
    (hq : ∀ s t, P s → ∀ o ∈ (m.handleEvent s (.expiry t)).2, Q o) (ts : List τ)
    (s : TState σ τ) (hs : P s) : ∀ o ∈ (m.handleExpiries s ts).2, Q o := by
  suffices ∀ c s, P s → ∀ o ∈ (m.handleExpiriesAux s c ts).2, Q o from this [] s hs
  induction ts with
  | nil => intro c s _ o ho; simp [handleExpiriesAux] at ho
  | cons t ts ih =>
    intro c s hs
    simp only [handleExpiriesAux]
    split
    · exact ih c s hs
    · intro o ho
      rcases List.mem_append.mp ho with ho | ho
      · exact hq s t hs o ho
      · exact ih _ _ (h s t hs) o ho

/-- The clock counts ticks: handlers never change the time. -/
theorem handleEvent_now (s : TState σ τ) (e : TEvent ι τ) :
    (m.handleEvent s e).1.now = s.now := rfl

theorem handleExpiries_now (s : TState σ τ) (ts : List τ) :
    (m.handleExpiries s ts).1.now = s.now :=
  handleExpiries_preserve (P := fun s' => s'.now = s.now) (fun _ _ h => h) ts s rfl

theorem toMachine_now_input [Enum τ] (ord : ExpiryOrder τ) (s : TState σ τ) (i : ι) :
    ((m.toMachine ord).step s (.input i)).1.now = s.now := rfl

theorem toMachine_now_tick [Enum τ] (ord : ExpiryOrder τ) (s : TState σ τ) :
    ((m.toMachine ord).step s .tick).1.now = s.now + 1 :=
  handleExpiries_now _ _

end TimedMachine

end FiveGLean.Core
