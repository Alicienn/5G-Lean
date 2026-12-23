/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.SM.EstSmf

/-!
# TS 24.501 clauses 6.4.1.2 and 6.4.1.3: the UE side of the PDU session establishment

`ue` is the `TimedMachine` of one PDU session of the UE for the UE-requested PDU session
establishment procedure:

* a request (`In.start`): the start conditions of clauses 6.4.1.1 and 6.4.1.2 (`EstCore`) decide;
  if the UE may request, the PDU SESSION ESTABLISHMENT REQUEST of `EstRequest` is sent with a fresh
  PTI, the timer T3580 is started, the procedure transaction is pending and the PDU session is
  PDU SESSION ACTIVE PENDING (clauses 6.1.3.2.2 and 6.1.3.2.8);
* a PDU SESSION ESTABLISHMENT ACCEPT with the PTI of the transaction (`In.accept`): T3580 is
  stopped, the PTI is released, the PDU session is PDU SESSION ACTIVE and `EstAccept.handle`
  processes the IEs;
* the PDU SESSION ESTABLISHMENT REJECT, the expiry of T3580 and the messages with an unknown PTI
  belong to other clauses (6.4.1.4, 6.4.1.6, 6.4.1.7) and are `Hooks`.
-/

namespace FiveGLean.TS24501.SM.Est

open FiveGLean.Core FiveGLean.TS24501.IE.Sm

/-- The procedure transaction of an ongoing request. -/
structure Txn where
  intent : Intent
  req : Request
  /-- The PDU session type of the request (`none`: transfer of an existing session). -/
  requested : PduSessionType
  deriving DecidableEq

/-- The state of one PDU session of the UE. -/
structure UeSt where
  state : UeState := .pduSessionInactive
  pt : PtState := .procedureTransactionInactive
  txn : Option Txn := none
  stored : Stored := {}
  lockout : Lockout := .none
  /-- The EPS bearer identities of the mapped EPS bearer contexts of the other PDU sessions. -/
  otherEbis : List Nat := []
  deriving DecidableEq

inductive In where
  /-- The upper layers or the 5GSM entity request a PDU session with the UE environment and the
  parameters. -/
  | start (e : Env) (i : Intent) (p : Params)
  /-- A PDU SESSION ESTABLISHMENT ACCEPT with the PTI of the message. -/
  | accept (pti : Nat) (m : AcceptMsg)
  /-- The mapped EPS bearer contexts of the other PDU sessions now use these EPS bearer
  identities (`otherSessionEbis`). -/
  | otherSessions (ebis : List Nat)
  /-- A PDU SESSION ESTABLISHMENT REJECT with the PTI and the 5GSM cause (clause 6.4.1.4). -/
  | reject (pti : Nat) (cause : Nat)
  /-- Events that end the lockout of clause 6.4.1.3. -/
  | reset (e : ResetEvent)

inductive Out where
  | send (r : Request)
  | refused (r : Refusal)
  /-- No PDU session ID, PTI or stored PDU session ID is available. -/
  | noIdentity
  | established
  | action (a : Action)
  | ind (i : Ind)
  deriving DecidableEq

/-- What `Hooks.reject` and `Hooks.expiry` return: the new state, the timer commands and outputs. -/
abbrev HookResult := UeSt × List (TimerCmd UeTimer) × List Out

/-- The parts of the procedure given by other clauses (`EstAbn*`): the handling of the PDU SESSION
ESTABLISHMENT REJECT (clause 6.4.1.4) with the ongoing transaction, the expiry of T3580
(clause 6.4.1.7), and an ACCEPT that does not match a transaction. -/
structure Hooks where
  reject : UeSt → Txn → Nat → HookResult
  expiry : UeSt → Txn → HookResult
  unexpectedAccept : UeSt → Nat → AcceptMsg → HookResult := fun s _ _ => (s, [], [])
  unexpectedReject : UeSt → Nat → Nat → HookResult := fun s _ _ => (s, [], [])

/-- A result ends the transaction (T3580 stopped, PTI released, procedure transaction inactive)
or keeps it with T3580 (re)started. -/
def HookResult.Wf (r : HookResult) : Prop :=
  (r.1.txn = none → r.2.1 = [.stop .t3580] ∧ r.1.pt = .procedureTransactionInactive ∧
      r.1.state ≠ .pduSessionActivePending) ∧
  (∀ t, r.1.txn = some t → (∃ n, r.2.1 = [.start .t3580 n]) ∧
      r.1.pt = .procedureTransactionPending ∧ r.1.state = .pduSessionActivePending)

/-- The result leaves the transaction, the procedure transaction state, the PDU session state
and the timers untouched (a message that does not belong to the transaction). -/
def UnchangedTxn (s : UeSt) (r : HookResult) : Prop :=
  r.1.txn = s.txn ∧ r.1.pt = s.pt ∧ r.1.state = s.state ∧ r.2.1 = []

structure Hooks.Wf (h : Hooks) : Prop where
  reject : ∀ s t c, (h.reject s t c).Wf
  expiry : ∀ s t, (h.expiry s t).Wf
  unexpectedAccept : ∀ s p m, UnchangedTxn s (h.unexpectedAccept s p m)
  unexpectedReject : ∀ s p c, UnchangedTxn s (h.unexpectedReject s p c)

structure Config where
  hooks : Hooks
  timers : TimerConfig UeTimer
  acc : AccCfg := {}

/-- Starting a request: the request is sent with the NAS transport procedure and T3580 is
started. -/
@[req "REQ-24501-6.4.1.2-107"]
def onStart (cfg : Config) (s : UeSt) (e : Env) (i : Intent) (p : Params) : HookResult :=
  match s.txn with
  | some _ => (s, [], [])
  | none =>
    match refusal e i with
    | some r => (s, [], [.refused r])
    | none =>
      match buildRequest e i p with
      | none => (s, [], [.noIdentity])
      | some r =>
        ({ s with state := .pduSessionActivePending, pt := .procedureTransactionPending,
                  txn := some ⟨i, r, (sessionType i p).getD p.chosenType⟩ },
         [.start .t3580 (cfg.timers .t3580)], [.send r])

/-- The ACCEPT of the transaction: T3580 is stopped, the PTI is released and the PDU session is
considered established. -/
@[req "REQ-24501-6.4.1.3-063"]
def onAccept (cfg : Config) (s : UeSt) (t : Txn) (m : AcceptMsg) : HookResult :=
  let r := handle cfg.acc t.intent t.req t.requested s.stored m s.otherEbis
  ({ state := .pduSessionActive, pt := .procedureTransactionInactive, txn := none,
     stored := r.stored, lockout := r.lockout, otherEbis := s.otherEbis },
   [.stop .t3580],
   [.established] ++ r.actions.map .action ++ r.inds.map .ind)

def handleEvent (cfg : Config) (s : UeSt) : TEvent In UeTimer → HookResult
  | .input (.start e i p) => onStart cfg s e i p
  | .input (.accept pti m) =>
    match s.txn with
    | some t => if t.req.pti = pti then onAccept cfg s t m else cfg.hooks.unexpectedAccept s pti m
    | none => cfg.hooks.unexpectedAccept s pti m
  | .input (.reject pti c) =>
    match s.txn with
    | some t => if t.req.pti = pti then cfg.hooks.reject s t c else cfg.hooks.unexpectedReject s pti c
    | none => cfg.hooks.unexpectedReject s pti c
  | .input (.reset e) => ({ s with lockout := s.lockout.reset e }, [], [])
  | .input (.otherSessions l) => ({ s with otherEbis := l }, [], [])
  | .expiry .t3580 =>
    match s.txn with
    | some t => cfg.hooks.expiry s t
    | none => (s, [], [])
  | .expiry _ => (s, [], [])

/-- The machine of one PDU session of the UE. -/
def ue (cfg : Config) : TimedMachine UeSt In Out UeTimer where
  init := {}
  handle := fun _ s e => handleEvent cfg s e

/-- Coherence of a timed state: T3580 runs exactly while a transaction is pending, and the
transaction is pending exactly in the PDU SESSION ACTIVE PENDING state. -/
def Coh (s : TState UeSt UeTimer) : Prop :=
  (s.timers.isRunning .t3580 = true ↔ s.st.txn.isSome) ∧
  (s.st.txn.isSome ↔ s.st.pt = .procedureTransactionPending) ∧
  (∀ t, s.st.txn = some t → s.st.state = .pduSessionActivePending) ∧
  (s.st.txn = none → s.st.state ≠ .pduSessionActivePending)

end FiveGLean.TS24501.SM.Est
