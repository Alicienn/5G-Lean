/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Timer
import FiveGLean.Core.Spec

/-!
# TS 38.321 UL-SCH procedures: shared helpers

In plain words: small tools shared by the uplink procedures of the MAC layer
(HARQ, scheduling request, buffer status, power headroom, DRX, configured
grants). The only one so far is a proof principle: to show that a property of
the protocol state is kept by a timed machine, it is enough to show that the
handler keeps it for every event, because the clock tick only calls the
handler.
-/

namespace FiveGLean.TS38321

open FiveGLean.Core

/-- A property of the protocol state kept by every event of a timed machine
is kept by every step of the executable machine (inputs and ticks). -/
theorem toMachine_stable_st {σ ι ο τ : Type} [DecidableEq τ] [Enum τ]
    (m : TimedMachine σ ι ο τ) (ord : ExpiryOrder τ) (P : σ → Prop)
    (h : ∀ ctx s e, P s → P (m.handle ctx s e).1) :
    (m.toMachine ord).Stable (fun s => P s.st) := by
  intro s i hs
  cases i with
  | input i => exact h _ _ _ hs
  | tick =>
    exact TimedMachine.handleExpiries_preserve (P := fun s' => P s'.st)
      (fun s' t hs' => h _ _ _ hs') _ _ hs

end FiveGLean.TS38321
