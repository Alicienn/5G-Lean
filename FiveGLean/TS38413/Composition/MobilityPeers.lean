/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38413.Composition.MobilityStep
import FiveGLean.TS38413.Composition.Net

/-!
# The connected mobility machines

`mobLink kind cg ca A R P ord` is `Machine.connect kind` of the NG-RAN node (`Mobility.gnb`, with
the routing `gnbInput` of its inputs) and the AMF (`Mobility.amf`) of the mobility group, for the
source connection `(A, R)`. The inputs of the connected machine are the scheduling inputs
`NetInput`: environment inputs and clock ticks of the NG-RAN node, environment inputs of the AMF,
deliveries and losses.
-/

namespace FiveGLean.TS38413.Composition.Mob

open FiveGLean.Core FiveGLean.TS38413 FiveGLean.TS38413.Mobility

/-- The NG-RAN node as the peer `a` of a link: messages of the AMF, environment inputs and ticks. -/
def gPeer (cfg : Cfg) (A R : Nat) (ord : ExpiryOrder GTimer) :
    Machine (TState GnbState GTimer) (NgMsg ⊕ TInput GnbEnv) (NgMsg ⊕ GnbOut) :=
  (gnb cfg A R ord).comap gnbInput

/-- The two mobility machines over a link of kind `kind`. -/
def mobLink (kind : LinkKind) (cg ca : Cfg) (A R P : Nat) (ord : ExpiryOrder GTimer) :=
  Machine.connect kind (gPeer cg A R ord) (amf ca A R P)

/-- The state of the connected machines. -/
abbrev MobNet := Net (TState GnbState GTimer) AmfState NgMsg NgMsg

/-- The scheduling inputs of the connected machines. -/
abbrev MobInput := NetInput (TInput GnbEnv) AmfEnv

/-- The input of the NG-RAN node, if it is the delivery of a message. -/
def inOf : NgMsg ⊕ TInput GnbEnv → Option NgMsg
  | .inl m => some m
  | .inr _ => none

theorem peerMsgs_eq {α : Type} (os : List (NgMsg ⊕ α)) : peerMsgs os = msgsOf os := by
  unfold peerMsgs msgsOf
  congr 1
  funext x
  cases x <;> rfl

theorem gPeer_facts (cfg : Cfg) (A R : Nat) (ord : ExpiryOrder GTimer) (st : TState GnbState GTimer)
    (i : NgMsg ⊕ TInput GnbEnv) :
    GFacts st.st ((gPeer cfg A R ord).step st i).1.st (inOf i)
      (peerMsgs ((gPeer cfg A R ord).step st i).2) := by
  rcases i with m | e
  · have := onMsg_facts cfg st.st m
    simp only [gPeer, Machine.comap, gnb, gnbInput, TimedMachine.toMachine, TimedMachine.handleEvent,
      TimedMachine.react, gnbT, gnbHandle, inOf, peerMsgs_eq]
    exact this
  · rcases e with e | _
    · have := onEnv_facts cfg st.st e
      simp only [gPeer, Machine.comap, gnb, gnbInput, TimedMachine.toMachine, TimedMachine.handleEvent,
        TimedMachine.react, gnbT, gnbHandle, inOf, peerMsgs_eq]
      exact this
    · have h := expiries_tick cfg A R (st.timers.tick ord st.now).2
        { st with timers := (st.timers.tick ord st.now).1, now := st.now + 1 } []
      have := GFacts.tick h none
      simp only [gPeer, Machine.comap, gnb, gnbInput, TimedMachine.toMachine, inOf, peerMsgs_eq,
        TimedMachine.handleExpiries]
      exact this

theorem aPeer_facts (cfg : Cfg) (A R P : Nat) (st : AmfState) (x : NgMsg ⊕ AmfEnv) :
    AFacts st ((amf cfg A R P).step st x).1 x (peerMsgs ((amf cfg A R P).step st x).2) := by
  rcases x with m | e
  · have := aOnMsg_facts cfg st m
    simp only [amf, peerMsgs_eq]
    exact this
  · have := aOnEnv_facts st e
    simp only [amf, peerMsgs_eq]
    exact this

end FiveGLean.TS38413.Composition.Mob
