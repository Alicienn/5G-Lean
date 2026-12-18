/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Timer
import FiveGLean.Core.Spec

/-!
# TS 24.501 clause 10.2: timers of 5GS mobility management

Tables 10.2.1 (UE side) and 10.2.2 (AMF side) list the 5GMM timers. This module
records, for each timer of the tables, the data that parameterizes the 5GMM
state machines:

* the timer value in seconds (minutes converted to seconds), as an
  `Option Nat`: `none` when the table gives no fixed value (the value is
  provided by the network, is network dependent, implementation specific, or is
  defined by reference to another timer; each such case is explained in the
  docstring of the timer);
* the value in WB-N1/CE mode and the value for access via a satellite NG-RAN
  cell, when the table gives one;
* the 5GMM state(s) in which the timer runs, as written in the table (the 5GMM
  states are defined elsewhere).

Timers that clause 10.2 mentions but defines elsewhere (T3324, T3346, T3245,
T3247 in TS 24.008; T3444, T3445, T3447, T3448 in TS 24.301; TF, TG, TS in
TS 23.122) are not part of the tables and are not modelled here. Clause 10.1
only states that the tables are a brief summary of clauses 4 to 6; the starting
and stopping conditions are therefore formalized with the procedures
themselves, not here.

The `TimerConfig` builders convert seconds to ticks of `tickSeconds` seconds
(integer division); a timer without a value gets 0 ticks. Values provided by
the network replace these defaults in the state of the model
(`TimerConfig.set`).
-/

namespace FiveGLean.TS24501.MM

open FiveGLean.Core

/-- The 5GMM timers of the UE side (table 10.2.1). -/
inductive UeTimer where
  | t3520
  | t3502
  | t3510
  | t3511
  | t3512
  | t3516
  | t3517
  | t3519
  | t3521
  | t3525
  | t3540
  /-- The non-3GPP de-registration timer. -/
  | nonThreeGppDeregistration
  | t3526
  | t3527
  deriving DecidableEq, Repr

/-- The 5GMM timers of the AMF side (table 10.2.2). -/
inductive AmfTimer where
  | t3513
  | t3522
  | t3550
  | t3555
  | t3560
  | t3565
  | t3570
  | t3575
  /-- The active timer (MICO mode). -/
  | activeTimer
  | implicitDeregistration
  | mobileReachable
  | nonThreeGppImplicitDeregistration
  | strictlyPeriodicMonitoring
  /-- The implementation specific timer for onboarding services. -/
  | onboardingServices
  deriving DecidableEq, Repr

instance : Enum UeTimer where
  all := [.t3520, .t3502, .t3510, .t3511, .t3512, .t3516, .t3517, .t3519, .t3521,
    .t3525, .t3540, .nonThreeGppDeregistration, .t3526, .t3527]
  complete t := by cases t <;> simp
  nodup := by decide

instance : Enum AmfTimer where
  all := [.t3513, .t3522, .t3550, .t3555, .t3560, .t3565, .t3570, .t3575, .activeTimer,
    .implicitDeregistration, .mobileReachable, .nonThreeGppImplicitDeregistration,
    .strictlyPeriodicMonitoring, .onboardingServices]
  complete t := by cases t <;> simp
  nodup := by decide

/-! ## UE side (table 10.2.1) -/

namespace UeTimer

/-- Default timer value in seconds (table 10.2.1).

* `t3502`: "Default 12 min." (NOTE 1: provided by the network operator during
  the registration procedure).
* `t3512`: "Default 54 min" (NOTE 1, NOTE 2: the default is used if the network
  does not indicate a value in REGISTRATION ACCEPT and the UE has no stored value).
* `nonThreeGppDeregistration`: "Default 54 min." (NOTE 1, NOTE 2, NOTE 4: if the
  T3346 value received is greater than this value, the UE sets it to T3346 plus
  4 minutes).
* `t3517`: 15 s for the cases other than h) of clause 5.6.1.1 (case (b)); the
  value is 5 s for case h) (case (a)), see `t3517CaseH`. NOTE 10: for a MUSIM UE
  the timer may be set between 250 ms and 15 s.
* `t3525`: "Default 60s" (NOTE 3: used when the UE is not configured with an
  implementation specific value; the minimum is 60 seconds outside NB-N1 and
  WB-N1/CE modes).
* `t3540`: 10 s (NOTE 7: applicable to case f) in clause 5.3.1.3; NOTE 11: a MUSIM
  UE may use a value between 250 ms and 10 s; NOTE 13: the UE may use a lower
  implementation specific value; NOTE 14: for a UE configured for high priority
  access the value is implementation specific, greater than 1 s and less than 5 s).
* `t3526`: `none`. NOTE 9: the value is provided by the network operator; the
  default is implementation specific with a minimum of 12 minutes.

For T3520, T3510, T3516, T3517, T3519, T3521, T3525 and T3540, NOTE 7: in NB-N1
mode the value is calculated as described in clause 4.17; NOTE 8: in WB-N1 mode
for a UE supporting CE mode B and operating in CE mode A or B, the WB-N1/CE
value applies. -/
def defaultSeconds : UeTimer → Option Nat
  | .t3520 => some 15
  | .t3502 => some 720
  | .t3510 => some 15
  | .t3511 => some 10
  | .t3512 => some 3240
  | .t3516 => some 30
  | .t3517 => some 15
  | .t3519 => some 60
  | .t3521 => some 15
  | .t3525 => some 60
  | .t3540 => some 10
  | .nonThreeGppDeregistration => some 3240
  | .t3526 => none
  | .t3527 => some 15

/-- The 5 s value of T3517 for case h) in clause 5.6.1.1 (table 10.2.1,
case (a)). -/
def t3517CaseH : Nat := 5

/-- Value in seconds in WB-N1/CE mode, when the table gives one ("In WB-N1/CE
mode, 33s", ...). T3525 is "default 120s" in this mode and T3540's value is
"applicable to case f) in clause 5.3.1.3" (NOTE 11). -/
def wbN1CeSeconds : UeTimer → Option Nat
  | .t3520 => some 33
  | .t3510 => some 85
  | .t3516 => some 48
  | .t3517 => some 61
  | .t3519 => some 90
  | .t3521 => some 45
  | .t3525 => some 120
  | .t3540 => some 34
  | _ => none

/-- Value in seconds for access via a satellite NG-RAN cell, when the table gives
one ("For access via a satellite NG-RAN cell, 20s", ...). NOTE 12: this value
shall only be selected when the satellite NG-RAN RAT type is NR(MEO) or NR(GEO).
T3525 is "default 72s" and T3540 is "default 22s, applicable to case f) in
clause 5.3.1.3" (NOTE 13, NOTE 14 apply). -/
def satelliteSeconds : UeTimer → Option Nat
  | .t3520 => some 20
  | .t3510 => some 27
  | .t3516 => some 35
  | .t3517 => some 27
  | .t3519 => some 65
  | .t3521 => some 27
  | .t3525 => some 72
  | .t3540 => some 22
  | _ => none

/-- The 5GMM state(s) in which the timer runs, as written in table 10.2.1
(several states are separated by commas). -/
def state : UeTimer → String
  | .t3520 | .t3516 | .t3519 =>
    "5GMM-REGISTERED-INITIATED, 5GMM-REGISTERED, 5GMM-DEREGISTERED-INITIATED, \
5GMM-SERVICE-REQUEST-INITIATED"
  | .t3502 => "5GMM-DEREGISTERED, 5GMM-REGISTERED"
  | .t3510 => "5GMM-REGISTERED-INITIATED"
  | .t3511 =>
    "5GMM-DEREGISTERED.ATTEMPTING-REGISTRATION, 5GMM-REGISTERED.ATTEMPTING-REGISTRATION-UPDATE, \
5GMM-REGISTERED.NORMAL-SERVICE, 5GMM-REGISTERED.NON-ALLOWED-SERVICE"
  | .t3512 => "5GMM-REGISTERED"
  | .t3517 => "5GMM-SERVICE-REQUEST-INITIATED"
  | .t3521 => "5GMM-DEREGISTERED-INITIATED"
  | .t3525 => "5GMM-REGISTERED.NORMAL-SERVICE, 5GMM-REGISTERED.NON-ALLOWED-SERVICE"
  | .t3540 => "5GMM-DEREGISTERED, 5GMM-REGISTERED"
  | .nonThreeGppDeregistration =>
    "All 5GMM states over non-3GPP access except 5GMM-DEREGISTERED over non-3GPP access"
  | .t3526 => "5GMM-DEREGISTERED, 5GMM-REGISTERED"
  | .t3527 => "5GMM-REGISTERED.NORMAL-SERVICE"

end UeTimer

/-! ## AMF side (table 10.2.2) -/

namespace AmfTimer

/-- Timer value in seconds (table 10.2.2). `none` for the timers without a fixed
value:

* `t3513`: NOTE 4, the value is network dependent (NOTE 7: in NB-N1 mode, and
  NOTE 9: in WB-N1 mode for a UE supporting CE mode B, it is calculated from a
  network dependent NAS timer value).
* `activeTimer`: NOTE 10, equal to T3324 when the AMF includes T3324 in
  REGISTRATION ACCEPT and the UE is not registered for emergency services.
* `implicitDeregistration`: NOTE 2, network dependent; if MICO is activated the
  default is 4 minutes greater than T3512.
* `mobileReachable`: NOTE 1, the default is 4 minutes greater than T3512 (equal
  to T3512 if the UE is registered for emergency services).
* `nonThreeGppImplicitDeregistration`: NOTE 3, network dependent; the default is
  4 minutes greater than the non-3GPP de-registration timer.
* `strictlyPeriodicMonitoring`: NOTE 5, the same value as T3512.
* `onboardingServices`: NOTE 11, implementation specific, "large enough to allow a
  UE to complete the configuration" of the list of subscriber data.

For the timers with a value, NOTE 6: in NB-N1 mode the value is calculated as
described in clause 4.17; NOTE 8: in WB-N1 mode for a UE supporting CE mode B and
operating in CE mode A or B, the WB-N1/CE value applies. -/
def defaultSeconds : AmfTimer → Option Nat
  | .t3513 => none
  | .t3522 => some 6
  | .t3550 => some 6
  | .t3555 => some 6
  | .t3560 => some 6
  | .t3565 => some 6
  | .t3570 => some 6
  | .t3575 => some 15
  | .activeTimer => none
  | .implicitDeregistration => none
  | .mobileReachable => none
  | .nonThreeGppImplicitDeregistration => none
  | .strictlyPeriodicMonitoring => none
  | .onboardingServices => none

/-- Value in seconds in WB-N1/CE mode, when the table gives one
("In WB-N1/CE mode, 24s", ...). -/
def wbN1CeSeconds : AmfTimer → Option Nat
  | .t3522 => some 24
  | .t3550 => some 18
  | .t3555 => some 24
  | .t3560 => some 24
  | .t3565 => some 24
  | .t3570 => some 24
  | .t3575 => some 60
  | _ => none

/-- Value in seconds for access via a satellite NG-RAN cell, when the table gives
one. NOTE 12: this value shall only be selected when the satellite NG-RAN RAT
type is NR(MEO) or NR(GEO). -/
def satelliteSeconds : AmfTimer → Option Nat
  | .t3522 => some 11
  | .t3550 => some 11
  | .t3555 => some 11
  | .t3560 => some 11
  | .t3565 => some 11
  | .t3570 => some 11
  | .t3575 => some 27
  | _ => none

/-- The 5GMM state(s) in which the timer runs, as written in table 10.2.2. -/
def state : AmfTimer → String
  | .t3513 | .t3555 | .t3565 | .t3575 | .onboardingServices => "5GMM-REGISTERED"
  | .t3522 => "5GMM-DEREGISTERED-INITIATED"
  | .t3550 | .t3560 | .t3570 => "5GMM-COMMON-PROCEDURE-INITIATED"
  | .activeTimer | .implicitDeregistration | .mobileReachable
  | .nonThreeGppImplicitDeregistration | .strictlyPeriodicMonitoring =>
    "All 5GMM states except 5GMM-DEREGISTERED"

end AmfTimer

/-! ## Timer configurations -/

/-- Convert a number of seconds to ticks of `tickSeconds` seconds (integer
division); a missing value is 0 ticks. -/
def secondsToTicks (tickSeconds : Nat) (v : Option Nat) : Nat := v.getD 0 / tickSeconds

/-- UE timer values in ticks: the default of table 10.2.1 (0 when the table gives
no default). -/
def ueDefaults (tickSeconds : Nat) : TimerConfig UeTimer :=
  fun t => secondsToTicks tickSeconds t.defaultSeconds

/-- UE timer values in ticks in WB-N1/CE mode: the WB-N1/CE value when the table
gives one, else the default. -/
def ueWbN1Ce (tickSeconds : Nat) : TimerConfig UeTimer :=
  fun t => secondsToTicks tickSeconds (t.wbN1CeSeconds <|> t.defaultSeconds)

/-- UE timer values in ticks for access via a satellite NG-RAN cell: the
satellite value when the table gives one, else the default. -/
def ueSatellite (tickSeconds : Nat) : TimerConfig UeTimer :=
  fun t => secondsToTicks tickSeconds (t.satelliteSeconds <|> t.defaultSeconds)

/-- AMF timer values in ticks: the value of table 10.2.2 (0 when the table gives
no fixed value). -/
def amfDefaults (tickSeconds : Nat) : TimerConfig AmfTimer :=
  fun t => secondsToTicks tickSeconds t.defaultSeconds

/-- AMF timer values in ticks in WB-N1/CE mode: the WB-N1/CE value when the table
gives one, else the default. -/
def amfWbN1Ce (tickSeconds : Nat) : TimerConfig AmfTimer :=
  fun t => secondsToTicks tickSeconds (t.wbN1CeSeconds <|> t.defaultSeconds)

/-- AMF timer values in ticks for access via a satellite NG-RAN cell: the
satellite value when the table gives one, else the default. -/
def amfSatellite (tickSeconds : Nat) : TimerConfig AmfTimer :=
  fun t => secondsToTicks tickSeconds (t.satelliteSeconds <|> t.defaultSeconds)

/-! ## Checks against the tables -/

#guard UeTimer.t3510.defaultSeconds == some 15
#guard UeTimer.t3510.wbN1CeSeconds == some 85
#guard UeTimer.t3510.satelliteSeconds == some 27
#guard UeTimer.t3511.defaultSeconds == some 10
#guard UeTimer.t3511.wbN1CeSeconds == none
#guard UeTimer.t3502.defaultSeconds == some (12 * 60)
#guard UeTimer.t3512.defaultSeconds == some (54 * 60)
#guard UeTimer.nonThreeGppDeregistration.defaultSeconds == some (54 * 60)
#guard UeTimer.t3526.defaultSeconds == none
#guard UeTimer.t3525.wbN1CeSeconds == some 120
#guard AmfTimer.t3550.defaultSeconds == some 6
#guard AmfTimer.t3550.wbN1CeSeconds == some 18
#guard AmfTimer.t3550.satelliteSeconds == some 11
#guard AmfTimer.t3560.defaultSeconds == some 6
#guard AmfTimer.t3560.wbN1CeSeconds == some 24
#guard AmfTimer.t3575.satelliteSeconds == some 27
#guard AmfTimer.t3513.defaultSeconds == none
#guard ueDefaults 1 .t3510 == 15
#guard ueDefaults 1 .t3502 == 720
#guard ueDefaults 60 .t3512 == 54
#guard ueDefaults 1 .t3526 == 0
#guard ueWbN1Ce 1 .t3510 == 85
#guard ueWbN1Ce 1 .t3511 == 10
#guard ueSatellite 1 .t3510 == 27
#guard amfDefaults 1 .t3560 == 6
#guard amfWbN1Ce 1 .t3560 == 24
#guard amfSatellite 1 .t3560 == 11
#guard amfDefaults 1 .t3513 == 0

end FiveGLean.TS24501.MM
