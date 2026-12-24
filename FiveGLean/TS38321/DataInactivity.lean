/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Timer
import FiveGLean.Core.Spec

/-!
# TS 38.321 clause 5.19: data inactivity monitoring

In plain words: RRC may configure a `dataInactivityTimer`. Any user or signalling data received
or sent restarts it; if it expires, the upper layers are told that the connection has been
idle. The kinds of MAC SDU that count are listed in the clause: received on a DTCH, DCCH, CCCH or
a multicast MTCH, transmitted on a DTCH or DCCH (a CCCH SDU that is sent does not count).

Main theorems: `diHandle_rx_restarts`, `diHandle_tx_restarts` (an SDU of a counted kind starts the timer),
`diHandle_expiry_indicates`.
-/

namespace FiveGLean.TS38321

open FiveGLean.Core FiveGLean.Spec

/-- Logical channel types of a MAC SDU relevant to the clause. -/
inductive DiChannel where
  | dtch
  | dcch
  | ccch
  | multicastMtch
  | other
  deriving Repr, DecidableEq

/-- `dataInactivityTimer` (value in ms), `none` when not configured. -/
structure DiConfig where
  dataInactivityTimer : Option Nat := none

inductive DiTimer where
  | dataInactivityTimer
  deriving Repr, DecidableEq, Inhabited

instance : Enum DiTimer where
  all := [.dataInactivityTimer]
  complete t := by cases t; decide
  nodup := by decide

inductive DiInput where
  /-- Any MAC entity receives a MAC SDU of this logical channel type. -/
  | received (ch : DiChannel)
  /-- Any MAC entity transmits a MAC SDU of this logical channel type. -/
  | transmitted (ch : DiChannel)
  deriving Repr, DecidableEq

inductive DiOutput where
  /-- Indicate the expiry of the `dataInactivityTimer` to upper layers. -/
  | indicateExpiryToUpperLayers
  deriving Repr, DecidableEq

/-- A received MAC SDU of this channel counts (DTCH, DCCH, CCCH, multicast MTCH). -/
def DiChannel.countsRx : DiChannel → Bool
  | .dtch | .dcch | .ccch | .multicastMtch => true
  | .other => false

/-- A transmitted MAC SDU of this channel counts (DTCH, DCCH). -/
def DiChannel.countsTx : DiChannel → Bool
  | .dtch | .dcch => true
  | _ => false

/-- The handler. -/
@[req "REQ-38321-5.19-003" "REQ-38321-5.19-004"]
def diHandle (cfg : DiConfig) (_ : TCtx DiTimer) (s : Unit) :
    TEvent DiInput DiTimer → Unit × List (TimerCmd DiTimer) × List DiOutput
  | .input (.received ch) =>
    match cfg.dataInactivityTimer with
    | some v => if ch.countsRx then (s, [.start .dataInactivityTimer v], []) else (s, [], [])
    | none => (s, [], [])
  | .input (.transmitted ch) =>
    match cfg.dataInactivityTimer with
    | some v => if ch.countsTx then (s, [.start .dataInactivityTimer v], []) else (s, [], [])
    | none => (s, [], [])
  | .expiry .dataInactivityTimer => (s, [], [.indicateExpiryToUpperLayers])

def diMachine (cfg : DiConfig) : TimedMachine Unit DiInput DiOutput DiTimer where
  init := ()
  handle := diHandle cfg

/-- A received SDU of a counted kind (re)starts the timer when it is configured. -/
theorem diHandle_rx_restarts (cfg : DiConfig) (ctx : TCtx DiTimer) (ch : DiChannel) (v : Nat)
    (hv : cfg.dataInactivityTimer = some v) (hc : ch.countsRx = true) :
    (diHandle cfg ctx () (.input (.received ch))).2.1 = [.start .dataInactivityTimer v] := by
  simp [diHandle, hv, hc]

/-- A transmitted SDU of a counted kind (re)starts the timer when it is configured. -/
theorem diHandle_tx_restarts (cfg : DiConfig) (ctx : TCtx DiTimer) (ch : DiChannel) (v : Nat)
    (hv : cfg.dataInactivityTimer = some v) (hc : ch.countsTx = true) :
    (diHandle cfg ctx () (.input (.transmitted ch))).2.1 = [.start .dataInactivityTimer v] := by
  simp [diHandle, hv, hc]

/-- A CCCH SDU that is transmitted does not restart the timer. -/
theorem diHandle_ccch_tx (cfg : DiConfig) (ctx : TCtx DiTimer) :
    (diHandle cfg ctx () (.input (.transmitted .ccch))).2.1 = [] := by
  unfold diHandle; cases cfg.dataInactivityTimer <;> simp [DiChannel.countsTx]

/-- Without configuration, nothing starts the timer. -/
theorem diHandle_unconfigured (cfg : DiConfig) (ctx : TCtx DiTimer) (e : DiInput)
    (h : cfg.dataInactivityTimer = none) :
    (diHandle cfg ctx () (.input e)).2.1 = [] := by
  cases e <;> simp [diHandle, h]

theorem diHandle_expiry_indicates (cfg : DiConfig) (ctx : TCtx DiTimer) :
    (diHandle cfg ctx () (.expiry .dataInactivityTimer)).2.2 = [.indicateExpiryToUpperLayers] := rfl

end FiveGLean.TS38321
