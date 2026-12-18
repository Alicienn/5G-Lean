/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38413.UeContext.Amf

/-!
# The machines of the UE context management procedures (clause 8.3)

* `gnb cfg ord`: the NG-RAN node, a timed machine (`TNGRELOCOverall`) whose
  inputs are the messages of the AMF (`.inl`) and the triggers of its
  environment (`.inr`, with `GnbEnv.tick` for the clock) and whose outputs are
  messages to the AMF (`.inl`) and effects (`.inr`). The order in which timers
  that expire on the same tick are handled is the parameter `ord`.
* `amf cfg`: the AMF, a plain machine of the same shape.

Both machines handle one UE-associated logical NG-connection. They are
connected with `Machine.connect` (see `Tests.lean`).
-/

namespace FiveGLean.TS38413.UeContext

open FiveGLean.ASN1 FiveGLean.Spec FiveGLean.Core

/-- The timed machine of the NG-RAN node. -/
def gnbTimed (cfg : GnbCfg) : TimedMachine GnbState (NgMsg ⊕ GnbEnv) (NgMsg ⊕ GnbOut) Tm where
  init := {}
  handle tc s
    | .input (.inl m) => gnbRecv cfg s m
    | .input (.inr e) => gnbEnvStep cfg tc s e
    | .expiry .ngRelocOverall => relocExpiry cfg s

/-- The mapping of the inputs of the NG-RAN node machine to the inputs of the timed
machine: `GnbEnv.tick` is the clock tick. -/
def gnbInput : NgMsg ⊕ GnbEnv → TInput (NgMsg ⊕ GnbEnv)
  | .inr .tick => .tick
  | x => .input x

/-- The NG-RAN node. -/
def gnb (cfg : GnbCfg) (ord : ExpiryOrder Tm) :
    Machine (TState GnbState Tm) (NgMsg ⊕ GnbEnv) (NgMsg ⊕ GnbOut) :=
  ((gnbTimed cfg).toMachine ord).comap gnbInput

/-- The AMF. -/
def amf (cfg : Params) : Machine AmfState (NgMsg ⊕ AmfEnv) (NgMsg ⊕ AmfOut) where
  init := {}
  step s
    | .inl m => amfRecv cfg s m
    | .inr e => amfEnvStep s e

end FiveGLean.TS38413.UeContext
