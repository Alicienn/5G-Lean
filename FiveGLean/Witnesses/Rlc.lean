/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Witness
import FiveGLean.TS38322.AmLive

/-!
# Witnesses of the RLC AM link theorems

One schedule of the AM link: entity `a` receives an SDU, gets a transmission
opportunity, and the channel delivers its only PDU to `b`. It satisfies every
hypothesis of `am_link_faithful` and `am_link_live` (see
`FiveGLean.Core.Witness`).
-/

namespace FiveGLean.Witnesses.Rlc

open FiveGLean.Core FiveGLean.TS38322

/-- A 12-bit AM configuration without `t-RxDiscard`. -/
def cfg : AmConfig :=
  { snLen := .twelve, tReassembly := 10, tPollRetransmit := 10, tStatusProhibit := 5,
    maxRetxThreshold := 4 }

/-- The only SDU: SN 0. -/
def sdus : Nat → Option Bytes := fun n => if n = 0 then some [1, 2, 3] else none

/-- `a` receives the SDU. -/
def pre : List (BagInput (TInput AmIn) (TInput AmIn)) := [.envA (.input (.sdu 0 [1, 2, 3]))]

/-- `a` sends it, the channel delivers it. -/
def cont : List (BagInput (TInput AmIn) (TInput AmIn)) :=
  [.envA (.input (.txOpp 100)), .deliverAB 0]

/-- The transmitting window of `a` agrees with `sdus` along the whole run. -/
theorem consistent (k : Nat) : TxConsistent sdus
    ((amLink cfg ExpiryOrder.canonical).run (amLink cfg ExpiryOrder.canonical).init
      ((pre ++ cont).take k)).1.a.st.tx := by
  match k with
  | 0 => unfold TxConsistent; decide +kernel
  | 1 => unfold TxConsistent; decide +kernel
  | 2 => unfold TxConsistent; decide +kernel
  | k + 3 =>
    rw [List.take_of_length_le (by simp [pre, cont])]
    unfold TxConsistent; decide +kernel

/-- The PDU delivered by `cont` carries every byte of the SDU. -/
theorem fair : FairFor cfg ExpiryOrder.canonical 0 3
    ((amLink cfg ExpiryOrder.canonical).run (amLink cfg ExpiryOrder.canonical).init pre).1 cont := by
  intro i hi
  refine ⟨1, 0, [192, 0, 1, 2, 3], ⟨true, .full, 0, 0, [1, 2, 3]⟩, rfl, by decide +kernel,
    by rfl, rfl, Nat.zero_le i, ?_⟩
  simpa using hi

witness am_link_faithful :=
  ⟨cfg, ExpiryOrder.canonical, sdus, pre ++ cont, consistent, 0, [1, 2, 3], by decide +kernel⟩

witness am_link_live :=
  ⟨cfg, rfl, ExpiryOrder.canonical, sdus, pre, cont, 0, [1, 2, 3], by decide, rfl, by decide,
    consistent, by unfold Pend; decide +kernel, by intro j h; simp [cont] at h, fair⟩

end FiveGLean.Witnesses.Rlc
