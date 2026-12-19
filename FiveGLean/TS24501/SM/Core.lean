/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Timer
import FiveGLean.Core.Spec
import FiveGLean.TS24501.IE.SmA

/-!
# TS 24.501 clause 6.1.3 and clause 10.3: 5GSM states and timers

Shared vocabulary of the 5GSM procedures of clause 6:

* the 5GSM sublayer states of a PDU session in the UE (clause 6.1.3.2) and in
  the network (clause 6.1.3.3), and the procedure transaction states
  (clauses 6.1.3.2.8 and 6.1.3.3.7);
* the 5GSM timers of table 10.3.1 (UE side) and table 10.3.2 (SMF side) with
  their default values, and the builders of `TimerConfig`.

Timer values are in seconds, `none` where the table gives a value provided by the
network. Conversion to ticks follows `FiveGLean.TS24501.MM.Timers`.
-/

namespace FiveGLean.TS24501.SM

open FiveGLean.Core

/-- The 5GSM sublayer states of a PDU session in the UE (clause 6.1.3.2). -/
inductive UeState where
  | pduSessionInactive
  | pduSessionActivePending
  | pduSessionActive
  | pduSessionInactivePending
  | pduSessionModificationPending
  deriving DecidableEq, Repr

/-- The 5GSM sublayer states of a PDU session in the network (clause 6.1.3.3). -/
inductive NetState where
  | pduSessionInactive
  | pduSessionActivePending
  | pduSessionActive
  | pduSessionInactivePending
  | pduSessionModificationPending
  deriving DecidableEq, Repr

/-- The procedure transaction states, for the UE and the network
(clauses 6.1.3.2.8 and 6.1.3.3.7). -/
inductive PtState where
  | procedureTransactionInactive
  | procedureTransactionPending
  deriving DecidableEq, Repr

/-- The 5GSM timers of the UE side (table 10.3.1). -/
inductive UeTimer where
  | t3580 | t3581 | t3582 | t3583 | t3584 | t3585 | t3586 | t3587
  deriving DecidableEq, Repr

/-- The 5GSM timers of the SMF side (table 10.3.2). -/
inductive SmfTimer where
  | t3590 | t3591 | t3592 | t3593 | t3594
  deriving DecidableEq, Repr

instance : Enum UeTimer where
  all := [.t3580, .t3581, .t3582, .t3583, .t3584, .t3585, .t3586, .t3587]
  complete t := by cases t <;> simp
  nodup := by decide

instance : Enum SmfTimer where
  all := [.t3590, .t3591, .t3592, .t3593, .t3594]
  complete t := by cases t <;> simp
  nodup := by decide

namespace UeTimer

/-- Default value in seconds (table 10.3.1). T3583 defaults to 1 minute (NOTE 2,
the network may provide an RQ timer value, at most 30 min). T3584, T3585 and T3587 are
provided by the network (NOTE 3, NOTE 8). T3585 is a back-off timer (NOTE 1 and 2 of
the table). -/
def defaultSeconds : UeTimer → Option Nat
  | .t3580 | .t3581 | .t3582 => some 16
  | .t3583 => some 60
  | .t3584 | .t3585 | .t3587 => none
  | .t3586 => some 8

/-- Value in WB-N1/CE mode, where the table gives one. -/
def wbN1CeSeconds : UeTimer → Option Nat
  | .t3580 | .t3581 | .t3582 => some 24
  | .t3586 => some 16
  | _ => none

/-- Value for access via a satellite NG-RAN cell (NR(MEO) or NR(GEO)), where the table gives one. -/
def satelliteSeconds : UeTimer → Option Nat
  | .t3580 | .t3581 | .t3582 => some 21
  | .t3586 => some 13
  | _ => none

end UeTimer

namespace SmfTimer

/-- Default value in seconds (table 10.3.2). T3593 defaults to 60 s unless the
PDU session address lifetime is sent (NOTE 2). -/
def defaultSeconds : SmfTimer → Option Nat
  | .t3590 | .t3594 => some 15
  | .t3591 | .t3592 => some 16
  | .t3593 => some 60

def wbN1CeSeconds : SmfTimer → Option Nat
  | .t3590 | .t3594 => some 23
  | .t3591 | .t3592 => some 24
  | .t3593 => none

def satelliteSeconds : SmfTimer → Option Nat
  | .t3590 | .t3594 => some 21
  | .t3591 | .t3592 => some 22
  | .t3593 => none

end SmfTimer

/-- Convert seconds to ticks of `tickSeconds` seconds; a missing value is 0 ticks. -/
def secondsToTicks (tickSeconds : Nat) (v : Option Nat) : Nat := v.getD 0 / tickSeconds

def ueDefaults (tickSeconds : Nat) : TimerConfig UeTimer :=
  fun t => secondsToTicks tickSeconds t.defaultSeconds
def ueWbN1Ce (tickSeconds : Nat) : TimerConfig UeTimer :=
  fun t => secondsToTicks tickSeconds (t.wbN1CeSeconds <|> t.defaultSeconds)
def ueSatellite (tickSeconds : Nat) : TimerConfig UeTimer :=
  fun t => secondsToTicks tickSeconds (t.satelliteSeconds <|> t.defaultSeconds)
def smfDefaults (tickSeconds : Nat) : TimerConfig SmfTimer :=
  fun t => secondsToTicks tickSeconds t.defaultSeconds
def smfWbN1Ce (tickSeconds : Nat) : TimerConfig SmfTimer :=
  fun t => secondsToTicks tickSeconds (t.wbN1CeSeconds <|> t.defaultSeconds)
def smfSatellite (tickSeconds : Nat) : TimerConfig SmfTimer :=
  fun t => secondsToTicks tickSeconds (t.satelliteSeconds <|> t.defaultSeconds)

example : ueDefaults 1 .t3580 = 16 := by decide
example : smfDefaults 1 .t3593 = 60 := by decide
example : ueWbN1Ce 1 .t3581 = 24 := by decide

end FiveGLean.TS24501.SM
