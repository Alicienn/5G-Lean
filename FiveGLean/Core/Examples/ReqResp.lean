/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Timer
import FiveGLean.Core.Compose

/-!
# Worked example: request/response with a retransmission timer

A toy procedure in the style of many 3GPP procedures (compare a NAS procedure
guarded by a timer such as T3510, with a maximum number of attempts):

* on `start`, the client sends a `request` and starts timer `retx`;
* on `response` while waiting, it stops `retx` and reports `success`;
* on expiry of `retx`, it retransmits and restarts `retx`, unless it has
  already retransmitted `maxRetries` times, in which case it reports `failure`.

The server answers every `request` with a `response`. Client and server are
connected over a reliable or lossy link.

The example shows the whole workflow of the framework:

1. executable runs of the client alone and of the connected system (`#guard`);
2. replay of an observed trace and localisation of a divergence;
3. an inductive invariant of the client (timer hygiene and retry bound);
4. a refinement proof: for every configuration (timer value, retry bound) and
   every order of simultaneous expiries, the timed client refines a three-step
   abstract specification without timers;
5. a system invariant over a lossy link, for every schedule and loss pattern:
   at most `maxRetries + 1` requests are ever sent.
-/

namespace FiveGLean.Core.Examples.ReqResp

open FiveGLean.Core

/-! ## Model -/

/-- Messages between client and server. -/
inductive Msg where
  | request
  | response
  deriving Repr, DecidableEq

/-- Commands from the client's user. -/
inductive Cmd where
  | start
  deriving Repr, DecidableEq

/-- Results reported by the client to its user. -/
inductive Result where
  | success
  | failure
  deriving Repr, DecidableEq

/-- Timers of the client. -/
inductive T where
  | retx
  deriving Repr, DecidableEq

instance : Enum T where
  all := [.retx]
  complete t := by cases t; simp
  nodup := by simp

/-- Client states. `waiting r`: a request is outstanding and `r`
retransmissions have been made. -/
inductive CState where
  | idle
  | waiting (retries : Nat)
  | done
  | failed
  deriving Repr, DecidableEq

/-- Parameters of the client, left free in every theorem. -/
structure Config where
  /-- Maximum number of retransmissions. -/
  maxRetries : Nat
  /-- Value of timer `retx`, in ticks. -/
  retxTicks : Nat

/-- The client's handler. -/
def handle (cfg : Config) (_ : TCtx T) :
    CState → TEvent (Msg ⊕ Cmd) T → CState × List (TimerCmd T) × List (Msg ⊕ Result)
  | .idle, .input (.inr .start) =>
    (.waiting 0, [.start .retx cfg.retxTicks], [.inl .request])
  | .waiting _, .input (.inl .response) =>
    (.done, [.stop .retx], [.inr .success])
  | .waiting r, .expiry .retx =>
    if r < cfg.maxRetries then
      (.waiting (r + 1), [.start .retx cfg.retxTicks], [.inl .request])
    else
      (.failed, [], [.inr .failure])
  | s, _ => (s, [], [])

/-- The client as a timed machine. -/
def client (cfg : Config) : TimedMachine CState (Msg ⊕ Cmd) (Msg ⊕ Result) T :=
  { init := .idle, handle := handle cfg }

/-- The executable client, for a given order of simultaneous expiries. -/
def clientM (cfg : Config) (ord : ExpiryOrder T) :
    Machine (TState CState T) (TInput (Msg ⊕ Cmd)) (Msg ⊕ Result) :=
  (client cfg).toMachine ord

/-- The server counts the requests it has answered. -/
def server : Machine Nat (Msg ⊕ Empty) (Msg ⊕ Empty) where
  init := 0
  step n
    | .inl .request => (n + 1, [.inl .response])
    | _ => (n, [])

/-- Route the inputs of the connected client: messages from the server, and
user commands and clock ticks from its environment. -/
def clientInput : Msg ⊕ TInput Cmd → TInput (Msg ⊕ Cmd)
  | .inl m => .input (.inl m)
  | .inr (.input c) => .input (.inr c)
  | .inr .tick => .tick

/-- Client and server connected by a link. -/
def system (cfg : Config) (ord : ExpiryOrder T) (kind : LinkKind) :=
  Machine.connect kind ((clientM cfg ord).comap clientInput) server

/-! ## Executable runs -/

section Runs

/-- A sample configuration: two retransmissions, three ticks per attempt. -/
def cfg₀ : Config := ⟨2, 3⟩

def sys (kind : LinkKind) := system cfg₀ .canonical kind

def runSys (kind : LinkKind) (is : List (NetInput (TInput Cmd) Empty)) :=
  (sys kind).run (sys kind).init is

def tick : NetInput (TInput Cmd) Empty := .envA .tick
def start : NetInput (TInput Cmd) Empty := .envA (.input .start)

-- Nominal case: request delivered, response delivered.
#guard (runSys .reliable [start, .deliverAB, .deliverBA]).2 == [.inl .success]

-- The first request is lost; the retransmission after three ticks succeeds.
#guard (runSys .lossy [start, .loseAB, tick, tick, tick, .deliverAB, .deliverBA]).2
  == [.inl .success]
#guard (runSys .lossy [start, .loseAB, tick, tick, tick, .deliverAB, .deliverBA]).1.sentAB.length
  == 2

-- No retransmission before the timer expires.
#guard (runSys .lossy [start, .loseAB, tick, tick]).1.sentAB.length == 1

-- Every request is lost: failure after the initial request and two
-- retransmissions.
#guard (runSys .lossy [start, .loseAB, tick, tick, tick, .loseAB, tick, tick, tick,
    .loseAB, tick, tick, tick]).2 == [.inl .failure]
#guard (runSys .lossy [start, .loseAB, tick, tick, tick, .loseAB, tick, tick, tick,
    .loseAB, tick, tick, tick]).1.sentAB.length == 3

-- On a reliable link, a loss has no effect.
#guard (runSys .reliable [start, .loseAB, .deliverAB, .deliverBA]).2 == [.inl .success]

-- A late response to the first request, after a retransmission, completes the
-- procedure; the second response is ignored.
#guard (runSys .reliable [start, .deliverAB, tick, tick, tick, .deliverAB, .deliverBA,
    .deliverBA]).2 == [.inl .success]

/-- An observed trace of the client alone: start, three ticks with a
retransmission at the third, then the response. -/
def observed : List (TInput (Msg ⊕ Cmd) × List (Msg ⊕ Result)) :=
  [(.input (.inr .start), [.inl .request]), (.tick, []), (.tick, []),
   (.tick, [.inl .request]), (.input (.inl .response), [.inr .success])]

#guard ((clientM cfg₀ .canonical).replay (clientM cfg₀ .canonical).init observed).isSome

-- The same trace with a retransmission one tick too early is rejected, at step 2.
#guard (clientM cfg₀ .canonical).firstDivergence (clientM cfg₀ .canonical).init
  [(.input (.inr .start), [.inl .request]), (.tick, []), (.tick, [.inl .request])] == some 2

end Runs

/-! ## Invariant of the client -/

/-- Timer hygiene and retry bound: `retx` runs exactly while a request is
outstanding, and the number of retransmissions never exceeds `maxRetries`. -/
def Inv (cfg : Config) (s : TState CState T) : Prop :=
  match s.st with
  | .waiting r => r ≤ cfg.maxRetries ∧ s.timers.remaining .retx ≠ none
  | _ => s.timers.remaining .retx = none

/-- With a single timer, the expired list does not depend on the expiry
order. -/
theorem tick_fired (ord : ExpiryOrder T) (now : Nat) (ts : Timers T) :
    (ts.tick ord now).2 = if Timers.firesNext (ts.remaining .retx) then [.retx] else [] := by
  have hp := ord.perm now (Enum.all.filter fun t => Timers.firesNext (ts.remaining t))
  have hall : (Enum.all : List T) = [.retx] := rfl
  simp only [Timers.tick]
  rw [hall] at hp ⊢
  split
  · next h => exact List.perm_singleton.mp (by simpa [h] using hp)
  · next h => exact List.perm_nil.mp (by simpa [h] using hp)

/-! ## Abstract specification -/

/-- Abstract states: the procedure is idle, pending, or has ended. -/
inductive AState where
  | idle
  | pending
  | done
  | failed
  deriving Repr, DecidableEq

/-- Abstract events. -/
inductive AEv where
  | start
  | succeed
  | fail
  deriving Repr, DecidableEq

/-- Abstract transitions. -/
def specNext : AState → AEv → Option AState
  | .idle, .start => some .pending
  | .pending, .succeed => some .done
  | .pending, .fail => some .failed
  | _, _ => none

/-- The abstract specification: start once, then end with exactly one of
success or failure. No timers, no retransmissions. -/
def spec : LTS AState AEv where
  Init s := s = .idle
  Step s e s' := specNext s e = some s'

/-- What the specification observes of a client step. Retransmissions, ticks
and ignored inputs are internal (silent). -/
def observe : TInput (Msg ⊕ Cmd) × List (Msg ⊕ Result) → Option AEv
  | (.input (.inr .start), [.inl .request]) => some .start
  | (_, [.inr .success]) => some .succeed
  | (_, [.inr .failure]) => some .fail
  | _ => none

/-- Abstraction function. -/
def abs (s : TState CState T) : AState :=
  match s.st with
  | .idle => .idle
  | .waiting _ => .pending
  | .done => .done
  | .failed => .failed

/-- One step of the client preserves `Inv` and is matched by the specification. -/
theorem step_ok (cfg : Config) (ord : ExpiryOrder T) (s : TState CState T)
    (i : TInput (Msg ⊕ Cmd)) (hI : Inv cfg s) :
    Inv cfg ((clientM cfg ord).step s i).1 ∧
      spec.Exec (abs s) (observe (i, ((clientM cfg ord).step s i).2)).toList
        (abs ((clientM cfg ord).step s i).1) := by
  obtain ⟨st, ts, now⟩ := s
  cases i with
  | input x =>
    cases st <;> rcases x with (_ | _) | _ <;>
      simp_all [clientM, client, TimedMachine.toMachine, TimedMachine.handleEvent, TimedMachine.react, handle,
        Inv, observe, abs, spec, specNext, Timers.applyAll, LTS.exec_nil_iff,
        LTS.exec_singleton_iff]
  | tick =>
    simp only [clientM, TimedMachine.toMachine, tick_fired]
    cases st with
    | waiting r =>
      obtain ⟨hr, hrun⟩ := hI
      obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hrun
      change ts.remaining .retx = some v at hv
      by_cases hv1 : v ≤ 1
      · have hf : Timers.firesNext (ts.remaining .retx) = true := by
          simp [hv, Timers.firesNext, hv1]
        simp only [hf, ↓reduceIte]
        by_cases hlt : r < cfg.maxRetries
        · simp [TimedMachine.handleExpiries, TimedMachine.handleExpiriesAux, TimedMachine.react, TimedMachine.handleEvent, client, handle, hlt,
            Inv, abs, observe, spec, specNext, LTS.exec_nil_iff]
          omega
        · simp [TimedMachine.handleExpiries, TimedMachine.handleExpiriesAux, TimedMachine.react, TimedMachine.handleEvent, client, handle, hlt,
            Inv, abs, observe, spec, specNext, LTS.exec_singleton_iff, hv, Timers.decr, hv1]
      · have hf : Timers.firesNext (ts.remaining .retx) = false := by
          simp [hv, Timers.firesNext]; omega
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
        simp [TimedMachine.handleExpiries, TimedMachine.handleExpiriesAux, Inv, abs, observe, LTS.exec_nil_iff, hv,
          Timers.decr, hv1, hr]
    | idle | done | failed =>
      simp only [Inv] at hI
      have hf : Timers.firesNext (ts.remaining .retx) = false := by simp [hI, Timers.firesNext]
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      simp [TimedMachine.handleExpiries, TimedMachine.handleExpiriesAux, Inv, abs, observe, LTS.exec_nil_iff, hI, Timers.decr]

/-- `Inv` is an invariant of the client, for every configuration and expiry
order. -/
theorem inv_reachable (cfg : Config) (ord : ExpiryOrder T) (is : List (TInput (Msg ⊕ Cmd))) :
    Inv cfg ((clientM cfg ord).run (clientM cfg ord).init is).1 :=
  Machine.invariant (by simp [Inv, clientM, TimedMachine.toMachine, client])
    (fun s i h => (step_ok cfg ord s i h).1) is

/-- The client never makes more than `maxRetries` retransmissions. -/
theorem retries_bounded (cfg : Config) (ord : ExpiryOrder T) (is : List (TInput (Msg ⊕ Cmd)))
    (r : Nat) (h : ((clientM cfg ord).run (clientM cfg ord).init is).1.st = .waiting r) :
    r ≤ cfg.maxRetries := by
  have := inv_reachable cfg ord is
  simp only [Inv, h] at this
  exact this.1

/-- Refinement: for every timer value, retry bound and expiry order, every
trace of the timed client, seen through `observe`, is a trace of the abstract
specification. In particular the client reports at most one result, only after
a start, and never both success and failure. -/
theorem client_refines_spec (cfg : Config) (ord : ExpiryOrder T) :
    (clientM cfg ord).toLTS.Refines spec observe :=
  (Machine.simulationOfAbs (Inv cfg) abs
    ⟨by simp [Inv, clientM, TimedMachine.toMachine, client],
     by simp [spec, abs, clientM, TimedMachine.toMachine, client]⟩
    (step_ok cfg ord)).refines

/-! ## System invariant over a lossy link -/

/-- Number of requests sent so far, as a function of the client state. -/
def SentInv (cfg : Config) (n : Net (TState CState T) Nat Msg Msg) : Prop :=
  Inv cfg n.a ∧
    match n.a.st with
    | .idle => n.sentAB.length = 0
    | .waiting r => n.sentAB.length = r + 1
    | .done | .failed => n.sentAB.length ≤ cfg.maxRetries + 1

theorem client_sends (cfg : Config) (ord : ExpiryOrder T) (s : TState CState T)
    (i : TInput (Msg ⊕ Cmd)) (hI : Inv cfg s) :
    let r := (clientM cfg ord).step s i
    (peerMsgs r.2).length ≤ 1 ∧
      ((peerMsgs r.2).length = 1 →
        (s.st = .idle ∧ r.1.st = .waiting 0) ∨
        ∃ k, s.st = .waiting k ∧ r.1.st = .waiting (k + 1)) ∧
      ((peerMsgs r.2).length = 0 →
        r.1.st = s.st ∨ (∃ k, s.st = .waiting k ∧ (r.1.st = .done ∨ r.1.st = .failed))) := by
  obtain ⟨st, ts, now⟩ := s
  cases i with
  | input x =>
    cases st <;> rcases x with (_ | _) | _ <;>
      simp [clientM, client, TimedMachine.toMachine, TimedMachine.handleEvent, TimedMachine.react, handle, peerMsgs]
  | tick =>
    simp only [clientM, TimedMachine.toMachine, tick_fired]
    split
    · cases st with
      | waiting r =>
        by_cases hlt : r < cfg.maxRetries <;>
          simp [TimedMachine.handleExpiries, TimedMachine.handleExpiriesAux, TimedMachine.react, TimedMachine.handleEvent, client, handle, hlt,
            peerMsgs]
      | idle | done | failed =>
        simp [TimedMachine.handleExpiries, TimedMachine.handleExpiriesAux, TimedMachine.react, TimedMachine.handleEvent, client, handle, peerMsgs]
    · simp [TimedMachine.handleExpiries, TimedMachine.handleExpiriesAux, peerMsgs]

/-- For every schedule and every loss pattern, the client sends at most
`maxRetries + 1` requests. -/
theorem requests_bounded (cfg : Config) (ord : ExpiryOrder T)
    (is : List (NetInput (TInput Cmd) Empty)) :
    ((system cfg ord .lossy).run (system cfg ord .lossy).init is).1.sentAB.length
      ≤ cfg.maxRetries + 1 := by
  have hstable : (system cfg ord .lossy).Stable (SentInv cfg) := by
    intro n i ⟨hI, hS⟩
    -- the client step taken, if any, and the messages it sends
    have key : ∀ (ci : TInput (Msg ⊕ Cmd)),
        SentInv cfg
          { n with
            a := ((clientM cfg ord).step n.a ci).1
            sentAB := n.sentAB ++ peerMsgs ((clientM cfg ord).step n.a ci).2 } := by
      intro ci
      obtain ⟨hle, h1, h0⟩ := client_sends cfg ord n.a ci hI
      refine ⟨(step_ok cfg ord n.a ci hI).1, ?_⟩
      have hr := (step_ok cfg ord n.a ci hI).1
      simp only [List.length_append]
      rcases Nat.lt_or_ge (peerMsgs ((clientM cfg ord).step n.a ci).2).length 1 with hz | hz
      · have hz' : (peerMsgs ((clientM cfg ord).step n.a ci).2).length = 0 := by omega
        rw [hz']
        rcases h0 hz' with heq | ⟨k, hk, hend⟩
        · rw [heq]; simpa using hS
        · rw [hk] at hS
          simp only [Inv, hk] at hI
          rcases hend with hend | hend <;> rw [hend] <;> simp at hS ⊢ <;> omega
      · have ho : (peerMsgs ((clientM cfg ord).step n.a ci).2).length = 1 := by omega
        rw [ho]
        rcases h1 ho with ⟨hk, hw⟩ | ⟨k, hk, hw⟩
        · rw [hw]; rw [hk] at hS; simpa using hS
        · rw [hw]; rw [hk] at hS; simp at hS ⊢; omega
    cases i with
    | envA ci =>
      rcases ci with c | _
      · exact key (.input (.inr c))
      · exact key .tick
    | envB e => exact e.elim
    | deliverAB =>
      simp only [system, Machine.connect]
      split
      · exact ⟨hI, hS⟩
      · exact ⟨hI, hS⟩
    | deliverBA =>
      simp only [system, Machine.connect]
      split
      · exact ⟨hI, hS⟩
      · next x rest _ => exact key (.input (.inl x))
    | loseAB => exact ⟨hI, hS⟩
    | loseBA => exact ⟨hI, hS⟩
  have h := Machine.invariant (P := SentInv cfg)
    (by simp [SentInv, Inv, system, Machine.connect, Machine.comap, clientM,
      TimedMachine.toMachine, client]) hstable is
  obtain ⟨hI, hS⟩ := h
  revert hI hS
  generalize ((system cfg ord .lossy).run (system cfg ord .lossy).init is).1 = n
  intro hI hS
  split at hS
  · omega
  · next r h =>
    simp only [Inv, h] at hI
    omega
  · exact hS
  · exact hS

end FiveGLean.Core.Examples.ReqResp
