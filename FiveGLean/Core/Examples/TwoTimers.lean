/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Timer

/-!
# Executable checks of the timer semantics

A machine with two timers exercises the corner cases of `TimedMachine`:

* a timer value provided at run time (as a network-provided value would be),
  overriding a default from a `TimerConfig`;
* a guard "if timer `guard` is running";
* two timers expiring on the same tick, handled in either order
  (`ExpiryOrder`), where the handler of the first expiry stops the second
  timer: the pending expiry of the stopped timer is cancelled;
* a machine that starts with a running timer (`initCmds`).
-/

namespace FiveGLean.Core.Examples.TwoTimers

open FiveGLean.Core

inductive T where
  | main
  | guard
  deriving Repr, DecidableEq

instance : Enum T where
  all := [.main, .guard]
  complete t := by cases t <;> simp
  nodup := by simp

/-- Inputs: arm both timers, with an optional value for `main` provided at run
time; or ask whether the guard timer is running. -/
inductive In where
  | arm (provided : Option Nat)
  | query
  deriving Repr, DecidableEq

inductive Out where
  | expired (t : T)
  | guardRunning (b : Bool)
  deriving Repr, DecidableEq

/-- Default timer values. -/
def defaults : TimerConfig T
  | .main => 3
  | .guard => 3

/-- The handler. On `arm`, start `main` with the provided value or its default,
and `guard` with its default. On the expiry of `main`, stop `guard` (so a
simultaneous expiry of `guard`, not yet handled, is cancelled). -/
def handle (ctx : TCtx T) (s : Unit) : TEvent In T → Unit × List (TimerCmd T) × List Out
  | .input (.arm v) =>
    (s, [.start .main (v.getD (defaults .main)), .start .guard (defaults .guard)], [])
  | .input .query => (s, [], [.guardRunning (ctx.timers.isRunning .guard)])
  | .expiry .main => (s, [.stop .guard], [.expired .main])
  | .expiry .guard => (s, [], [.expired .guard])

def m : TimedMachine Unit In Out T := { init := (), handle := handle }

/-- Handle simultaneous expiries in reverse canonical order. -/
def reversed : ExpiryOrder T := ⟨fun _ l => l.reverse, fun _ l => List.reverse_perm l⟩

def outs (ord : ExpiryOrder T) (is : List (TInput In)) : List Out :=
  ((m.toMachine ord).run (m.toMachine ord).init is).2

-- Both timers expire on the third tick. `main` first: `guard` is cancelled.
#guard outs .canonical [.input (.arm none), .tick, .tick, .tick] == [.expired .main]
-- `guard` first: both expiries are delivered.
#guard outs reversed [.input (.arm none), .tick, .tick, .tick] == [.expired .guard, .expired .main]
-- A provided value overrides the default: `main` expires at the first tick and stops `guard`.
#guard outs .canonical [.input (.arm (some 1)), .tick, .input .query, .tick, .tick, .tick]
  == [.expired .main, .guardRunning false]
-- Without the override, `guard` is still running after two ticks.
#guard outs .canonical [.input (.arm none), .tick, .tick, .input .query]
  == [.guardRunning true]
-- Restarting before expiry postpones it: after re-arming at time 2, `main`
-- expires at time 4 (and stops `guard`, which would have expired at time 5).
#guard outs .canonical [.input (.arm none), .tick, .tick, .input (.arm (some 2)), .tick]
  == []
#guard outs .canonical [.input (.arm none), .tick, .tick, .input (.arm (some 2)), .tick, .tick,
    .tick, .tick] == [.expired .main]
-- A machine that starts with `guard` running.
def m' : TimedMachine Unit In Out T :=
  { init := (), initCmds := [.start .guard 2], handle := handle }
#guard ((m'.toMachine .canonical).run (m'.toMachine .canonical).init [.tick, .tick]).2
  == [.expired .guard]
-- The clock counts ticks.
#guard ((m.toMachine .canonical).run (m.toMachine .canonical).init (TimedMachine.ticks 5)).1.now
  == 5

end FiveGLean.Core.Examples.TwoTimers
