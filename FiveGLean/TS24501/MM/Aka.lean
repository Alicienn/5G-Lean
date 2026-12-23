/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.State
import FiveGLean.TS24501.MM.Timers
import FiveGLean.Core.Compose

/-!
# TS 24.501 clause 5.4.1.3: 5G AKA based primary authentication and key agreement

The network sends an AUTHENTICATION REQUEST with the ngKSI, the ABBA and the
5G authentication challenge (RAND, AUTN) and starts T3560. The UE checks the
ngKSI, passes RAND and AUTN to the USIM and answers with an AUTHENTICATION
RESPONSE (RES*) or an AUTHENTICATION FAILURE with a 5GMM cause. On success both
sides hold a new partial native 5G NAS security context, which a security mode
control procedure then takes into use.

The UE side (`ue`) and the network side (`amf`) are timed machines over the
timers of clause 10.2. The USIM and the key derivation of TS 33.501 are
parameters (`Usim`), as are the network's decisions that the clause leaves to
the network ("may", "should"): they arrive as inputs of the AMF machine. The
5GMM layer around the procedure (which procedure triggered it, whether an
emergency PDU session exists, the messages that delete the stored RAND) is
represented by inputs of the UE machine and by the fields of `UeMm`.

Theorems (`MM/AkaProofs.lean`): the stored RAND makes the UE answer a
retransmitted challenge with the same RES* without calling the USIM; the UE
never counts more than three consecutive failed challenges; the AMF sends a
challenge at most five times; the AMF never proposes an ngKSI that the UE
already uses when both hold the same contexts; after a successful run both
sides hold the same new partial native context.
-/

namespace FiveGLean.TS24501.MM.Aka

open FiveGLean.Core FiveGLean.TS24501.Security

/-! ## Messages -/

/-- 5GMM cause values used by the procedure (clause 9.11.3.2). -/
def causeMacFailure : Nat := 20
def causeSynchFailure : Nat := 21
def causeNon5g : Nat := 26
def causeKsiInUse : Nat := 71

/-- The content of an AUTHENTICATION REQUEST for 5G AKA. -/
structure Challenge where
  ksi : Ksi
  abba : Bytes
  rand : Bytes
  autn : Bytes
  deriving DecidableEq, Repr

/-- The ABBA value of this release: 2 octets with value 0000H
(clause 5.4.1.3.2). -/
def abbaThisRelease : Bytes := [0, 0]

/-- Downlink messages of the procedure. -/
inductive Dl where
  | request (c : Challenge)
  /-- AUTHENTICATION REJECT, and whether it was successfully integrity
  checked by the NAS. -/
  | reject (integrityChecked : Bool)
  deriving DecidableEq, Repr

/-- Uplink messages of the procedure. -/
inductive Ul where
  | response (resStar : Bytes)
  /-- AUTHENTICATION FAILURE with its 5GMM cause and, for #21, the AUTS. -/
  | failure (cause : Nat) (auts : Option Bytes)
  deriving DecidableEq, Repr

/-! ## The USIM and the key derivation -/

/-- What the USIM and the ME find for a challenge (TS 33.102, TS 33.501). -/
inductive UsimResult where
  /-- RES* and the new K_AMF derived with the given serving network
  identity. -/
  | ok (resStar kamf : Bytes)
  | macFailure
  /-- SQN out of range, with the re-synchronization token AUTS. -/
  | synchFailure (auts : Bytes)
  /-- The "separation bit" of the AMF field of AUTN is 0. -/
  | non5g
  deriving DecidableEq, Repr

/-- The USIM, as a function of RAND, AUTN and the serving network identity
used for K_AMF. -/
abbrev Usim := Bytes → Bytes → Bytes → UsimResult

/-- Where the UE is with respect to handovers, to choose the PLMN or SNPN
identity used for K_AMF (clause 5.4.1.3.3). -/
inductive Mobility where
  /-- From 5GMM-IDLE mode to 5GMM-CONNECTED mode, until the first handover:
  the selected PLMN or SNPN. -/
  | sinceConnected (selected : Bytes)
  /-- After a handover or an inter-system change to N1 mode in
  5GMM-CONNECTED mode: the target cell's broadcast identity, whether it is a
  shared network cell, and the PLMN or SNPN identity of the valid 5G-GUTI
  and of the valid 4G-GUTI, if any. -/
  | afterHandover (broadcast : Bytes) (shared : Bool) (guti5g guti4g : Option Bytes)
  deriving DecidableEq, Repr

/-- The PLMN or SNPN identity used for the calculation of K_AMF
(clause 5.4.1.3.3 rules a and b). When the target cell is a shared network
cell and the UE has neither a valid 5G-GUTI nor a valid 4G-GUTI, a case the
clause does not cover, the broadcast identity is used. See AMB-0126. -/
@[req "REQ-24501-5.4.1.3.3-003" "REQ-24501-5.4.1.3.3-004" "REQ-24501-5.4.1.3.3-005"
  "REQ-24501-5.4.1.3.3-006" "REQ-24501-5.4.1.3.3-007" "REQ-24501-5.4.1.3.3-008"]
def servingNetworkId : Mobility → Bytes
  | .sinceConnected sel => sel
  | .afterHandover b false _ _ => b
  | .afterHandover _ true (some g5) _ => g5
  | .afterHandover _ true none (some g4) => g4
  | .afterHandover b true none none => b

/-! ## UE side -/

/-- What started the procedure on the UE side (clause 5.4.1.3.7 items h to j;
clause 5.4.1.3.5 for the attempt counters). -/
inductive Trigger where
  | registration
  | serviceRequest
  | other
  deriving DecidableEq, Repr

/-- The UE's procedure state. Timer states are in the timed machine. -/
structure UeAka where
  /-- The stored RAND and RES* (clause 5.4.1.3.3). -/
  stored : Option (Bytes × Bytes)
  /-- Number of consecutive failed challenges (clause 5.4.1.3.7). -/
  failures : Nat
  /-- The retransmission timers stopped at the first failed challenge. -/
  suspended : List UeTimer
  deriving DecidableEq, Repr

/-- The messages whose receipt deletes the stored RAND and RES* (clause
5.4.1.3.3 item a; the AUTHENTICATION REJECT is handled by the machine
itself). -/
inductive Clearing where
  | securityModeCommand
  | serviceReject
  | registrationReject
  | registrationAccept
  | serviceAccept
  deriving DecidableEq, Repr

/-- Inputs of the UE from its 5GMM layer and from the lower layers. -/
inductive UeIn where
  /-- One of the messages of clause 5.4.1.3.3 item a was received. -/
  | received (m : Clearing)
  /-- The UE enters 5GMM-IDLE mode (lower layer failure, release of the N1
  NAS signalling connection, inter-system change to S1 mode). -/
  | enterIdle
  /-- The UE enters 5GMM-DEREGISTERED or 5GMM-NULL. -/
  | enterDeregisteredOrNull
  /-- Transmission failure of the AUTHENTICATION RESPONSE or FAILURE
  indicated by the lower layers, and whether the current TAI is in the TAI
  list (items h, i, j). -/
  | transmissionFailure (taiInList : Bool)
  deriving DecidableEq, Repr

/-- What the UE reports to its 5GMM layer and to the lower layers. -/
inductive UeOut where
  /-- Request RRC to locally release the RRC connection and treat the
  active cell as barred (item g). -/
  | releaseAndBar
  /-- Re-initiate the registration procedure (item h). -/
  | reinitiateRegistration
  /-- Abort the procedure and initiate a registration procedure for mobility
  and periodic registration update (item i). -/
  | mobilityRegistration
  /-- Re-run the procedure that triggered the authentication, as the UE
  implementation chooses (items i and j). -/
  | rerunTrigger
  /-- With an emergency PDU session, T3520 expired: release all non-emergency
  PDU sessions and keep the current context. -/
  | releaseNonEmergencySessions
  /-- Abort any 5GMM signalling procedure (authentication reject). -/
  | abortProcedures
  /-- Handle the reject as 5GMM cause #3 as specified in clause 5.3.20, over
  the given access (clause 5.4.1.3.5 items a and b). -/
  | asCause3 (a : Access)
  /-- Single-registration mode: handle the EMM parameters as specified in
  TS 24.301 for an authentication not accepted by the network. -/
  | emmNotAccepted
  /-- Perform an SNPN selection or an SNPN selection for onboarding services
  (TS 23.122). -/
  | snpnSelection
  /-- Start T3247 with the given value, if it is not running (clause 5.3.20;
  T3247 is a timer of TS 24.008). -/
  | startT3247 (ticks : Nat)
  deriving DecidableEq, Repr

/-- Model parameters of the UE. -/
structure UeConfig where
  usim : Usim
  /-- A USIM is present (clause 5.4.1.3.1). -/
  usimPresent : Bool := true
  timers : TimerConfig UeTimer
  /-- The access the procedure runs over. -/
  access : Access
  /-- The UE has an emergency PDU session established or is establishing one
  (clause 5.4.1.3.7, items c to f). -/
  emergency : Bool
  /-- The procedure that triggered the authentication. -/
  trigger : Trigger
  mobility : Mobility
  /-- The UE is configured to use timer T3245. -/
  t3245Configured : Bool
  /-- The UE operates in single-registration mode. -/
  singleRegistration : Bool
  /-- The value drawn for T3247, in ticks; the UE constrains it to the range
  between 30 and 60 minutes (clause 5.4.1.3.5). -/
  t3247 : Nat
  /-- Number of ticks in a minute. -/
  ticksPerMinute : Nat := 60
  /-- T3247 is already running (a timer of TS 24.008). -/
  t3247Running : Bool := false

/-- The retransmission timers that an authentication failure stops (clause
5.4.1.3.7 items c to f). -/
def retxTimers : List UeTimer := [.t3510, .t3517, .t3521]

/-- The ME's check that the ngKSI of the request is not already in use: a
stored 5G NAS security context has this ngKSI (clause 5.4.1.3.6). -/
@[req "REQ-24501-5.4.1.3.6-002"]
def ksiInUse (st : Store) (k : Ksi) : Bool :=
  st.current.any (·.ksi == k) || st.nonCurrent.any (·.ksi == k)

/-- The checks of the challenge (clause 5.4.1.3.6): the ngKSI, then the USIM
checks of AUTN (MAC, separation bit, SQN). Returns the RES* and the new K_AMF,
or the 5GMM cause and AUTS of the failure. -/
@[req "REQ-24501-5.4.1.3.6-001" "REQ-24501-5.4.1.3.6-003" "REQ-24501-5.4.1.3.6-005"
  "REQ-24501-5.4.1.3.6-006" "REQ-24501-5.4.1.3.6-008" "REQ-24501-5.4.1.3.6-010"
  "REQ-24501-5.4.1.3.6-012"]
def verify (cfg : UeConfig) (st : Store) (c : Challenge) : (Bytes × Bytes) ⊕ (Nat × Option Bytes) :=
  if ksiInUse st c.ksi then .inr (causeKsiInUse, none)
  else
    match cfg.usim c.rand c.autn (servingNetworkId cfg.mobility) with
    | .ok res k => .inl (res, k)
    | .macFailure => .inr (causeMacFailure, none)
    | .synchFailure auts => .inr (causeSynchFailure, some auts)
    | .non5g => .inr (causeNon5g, none)

/-- Timer commands that start again the suspended retransmission timers. -/
def restart (cfg : UeConfig) (l : List UeTimer) : List (TimerCmd UeTimer) :=
  l.map fun t => .start t (cfg.timers t)

/-- The UE deems that the network has failed the authentication check
(item g): local release of the RRC connection, cell barred, the suspended
retransmission timers started again. -/
@[req "REQ-24501-5.4.1.3.7-035" "REQ-24501-5.4.1.3.7-036"]
def networkFailed (cfg : UeConfig) (u : UeMm) (a : UeAka) :
    (UeMm × UeAka) × List (TimerCmd UeTimer) × List (Ul ⊕ UeOut) :=
  ((u, { a with failures := 0, suspended := [] }), .stop .t3520 :: restart cfg a.suspended,
    [.inr .releaseAndBar])

/-- An AUTHENTICATION REQUEST (clauses 5.4.1.3.3, 5.4.1.3.6, 5.4.1.3.7). The UE
stops T3520 and processes the challenge. A RAND equal to the stored one is
answered with the stored RES*, without the USIM. On success the new K_AMF is
stored in a new partial native context, the RAND and RES* are stored and T3516
is started, and the suspended retransmission timers are started again. On a
failure the UE deletes the stored RAND and RES*, stops T3516, sends the
AUTHENTICATION FAILURE, starts T3520 and stops the running retransmission
timers; the third consecutive failure (T3520 running at the second and third)
makes it deem that the network failed the check, unless an emergency PDU
session exists. -/
@[req "REQ-24501-5.4.1.3.3-001" "REQ-24501-5.4.1.3.3-002" "REQ-24501-5.4.1.3.3-009"
  "REQ-24501-5.4.1.3.3-010" "REQ-24501-5.4.1.3.3-011" "REQ-24501-5.4.1.3.3-012"
  "REQ-24501-5.4.1.3.6-007" "REQ-24501-5.4.1.3.6-009" "REQ-24501-5.4.1.3.6-011"
  "REQ-24501-5.4.1.3.6-013" "REQ-24501-5.4.1.3.6-014" "REQ-24501-5.4.1.3.7-004"
  "REQ-24501-5.4.1.3.7-005" "REQ-24501-5.4.1.3.7-010" "REQ-24501-5.4.1.3.7-012"
  "REQ-24501-5.4.1.3.7-013" "REQ-24501-5.4.1.3.7-014" "REQ-24501-5.4.1.3.7-015"
  "REQ-24501-5.4.1.3.7-016" "REQ-24501-5.4.1.3.7-021" "REQ-24501-5.4.1.3.7-023"
  "REQ-24501-5.4.1.3.7-024" "REQ-24501-5.4.1.3.7-025" "REQ-24501-5.4.1.3.7-026"
  "REQ-24501-5.4.1.3.7-027" "REQ-24501-5.4.1.3.7-028" "REQ-24501-5.4.1.3.7-029"
  "REQ-24501-5.4.1.3.7-032" "REQ-24501-5.4.1.3.7-033" "REQ-24501-5.4.1.3.7-047"
  "REQ-24501-5.4.1.3.7-049" "REQ-24501-5.4.1.3.7-050"]
def onRequest (cfg : UeConfig) (tc : TCtx UeTimer) (u : UeMm) (a : UeAka) (c : Challenge) :
    (UeMm × UeAka) × List (TimerCmd UeTimer) × List (Ul ⊕ UeOut) :=
  let st := (u.acc cfg.access).store
  match a.stored with
  | some (r, res) =>
    if r = c.rand then ((u, a), [.stop .t3520], [.inl (.response res)])
    else fresh st
  | none => fresh st
where
  fresh (st : Store) : (UeMm × UeAka) × List (TimerCmd UeTimer) × List (Ul ⊕ UeOut) :=
    match verify cfg st c with
    | .inl (res, k) =>
      let u' := u.modAcc cfg.access fun d => { d with store := d.store.afterAuthentication c.ksi.value k }
      ((u', { stored := some (c.rand, res), failures := 0, suspended := [] }),
        [.stop .t3520, .start .t3516 (cfg.timers .t3516)] ++ restart cfg a.suspended,
        [.inl (.response res)])
    | .inr (cause, auts) =>
      let n := if tc.timers.isRunning .t3520 then a.failures + 1 else 1
      let running := retxTimers.filter tc.timers.isRunning
      let a' : UeAka := { stored := none, failures := n, suspended := a.suspended ++ running }
      let cmds : List (TimerCmd UeTimer) :=
        .stop .t3516 :: .start .t3520 (cfg.timers .t3520) :: running.map .stop
      if 3 ≤ n ∧ !cfg.emergency then
        let ((u'', a''), cmds', outs') := networkFailed cfg u a'
        ((u'', a''), cmds ++ cmds', .inl (.failure cause auts) :: outs')
      else ((u, a'), cmds, [.inl (.failure cause auts)])

/-- The common part of an AUTHENTICATION REJECT that is not discarded (clause
5.4.1.3.5, last paragraphs): abort any 5GMM signalling procedure, stop T3510,
T3516, T3517, T3519, T3520 and T3521, enter 5GMM-DEREGISTERED and delete any
stored SUCI. The substate is PLMN-SEARCH when an SNPN selection follows, and
NO-SUPI when the subscriber data of the access are no longer valid. See AMB-0127. -/
@[req "REQ-24501-5.4.1.3.5-038" "REQ-24501-5.4.1.3.3-018"]
def rejectTail (cfg : UeConfig) (u : UeMm) (search : Bool) :
    UeMm × List (TimerCmd UeTimer) × List (Ul ⊕ UeOut) :=
  let valid := match cfg.access with
    | .threeGpp => u.usimValid3gpp && u.entryValid3gpp
    | .nonThreeGpp => u.usimValidNon3gpp && u.entryValidNon3gpp
  let sub : DeregSub := if search then .plmnSearch else if valid then .limitedService else .noSupi
  let u' := { (u.modAcc cfg.access fun d => { d with state := .deregistered sub }) with suci := none }
  (u', [.t3510, .t3516, .t3517, .t3519, .t3520, .t3521].map .stop, [.inr .abortProcedures])

/-- Delete the 5G-GUTI, the TAI list, the last visited registered TAI and the
ngKSI of an access and set its update status to 5U3 ROAMING NOT ALLOWED. -/
def notAllowed (d : AccessData) : AccessData :=
  { d with updateStatus := .roamingNotAllowed, guti := none, taiList := [], lastVisitedTai := none, store := d.store.deleteKsi }

/-- AUTHENTICATION REJECT successfully integrity checked, or with T3245
configured (clause 5.4.1.3.5 item 1). -/
@[req "REQ-24501-5.4.1.3.5-004" "REQ-24501-5.4.1.3.5-005" "REQ-24501-5.4.1.3.5-006"
  "REQ-24501-5.4.1.3.5-007" "REQ-24501-5.4.1.3.5-008" "REQ-24501-5.4.1.3.5-009"
  "REQ-24501-5.4.1.3.5-010" "REQ-24501-5.4.1.3.5-011" "REQ-24501-5.4.1.3.5-012"
  "REQ-24501-5.4.1.3.5-013" "REQ-24501-5.4.1.3.5-014" "REQ-24501-5.4.1.3.5-015"
  "REQ-24501-5.4.1.3.5-016" "REQ-24501-5.4.1.3.5-017"]
def rejectAccepted (cfg : UeConfig) (u : UeMm) :
    UeMm × List (TimerCmd UeTimer) × List (Ul ⊕ UeOut) :=
  let ra := if cfg.trigger = .registration then 0 else u.registrationAttempts
  let sa := if cfg.trigger = .serviceRequest then 0 else u.serviceRequestAttempts
  let u1 : UeMm := { u with tg := notAllowed u.tg, ntg := notAllowed u.ntg, ePlmns := [], eSnpns := [], registrationAttempts := ra, serviceRequestAttempts := sa }
  let mx := u.counterMax
  let ne := if cfg.singleRegistration then false else u.usimValidNonEps
  let (u2, search, extra) : UeMm × Bool × List (Ul ⊕ UeOut) :=
    match u.net with
    | .plmn =>
      ({ u1 with usimValid3gpp := false, usimValidNon3gpp := false, usimValidNonEps := if cfg.singleRegistration then false else u1.usimValidNonEps, counters := { u1.counters with gprs := mx, nonThreeGpp := mx, nonGprs := mx } },
        false, [])
    | .snpn false false =>
      ({ u1 with entryValid3gpp := false, entryValidNon3gpp := false, usimValid3gpp := false, usimValidNon3gpp := false, usimValidNonEps := ne, counters := { u1.counters with snpnThreeGpp := mx, snpnNonThreeGpp := mx } },
        false, [])
    | .snpn false true =>
      ({ u1 with entryValid3gpp := false, usimValid3gpp := false, usimValidNonEps := ne, counters := { u1.counters with snpnThreeGpp := mx, snpnNonThreeGpp := mx } },
        false, [])
    | .snpn true _ =>
      ({ u1 with forbiddenOnboarding := u.servingNet :: u1.forbiddenOnboarding, usimValidNonEps := ne, counters := { u1.counters with snpnSpecific := mx } },
        true, [.inr .snpnSelection])
  let emm : List (Ul ⊕ UeOut) := if cfg.singleRegistration then [.inr .emmNotAccepted] else []
  let (u3, cmds, outs) := rejectTail cfg u2 search
  (u3, cmds, outs ++ extra ++ emm)

/-- AUTHENTICATION REJECT without integrity protection, with T3516 or T3520
running and T3245 not configured (clause 5.4.1.3.5 item 2): T3247 is started
if not running; then, outside onboarding services, the reject is handled as
cause #3 while the "considered invalid" counter of the access is below its
maximum, and otherwise the access is barred from 5GS services; for onboarding
services, the SNPN-specific attempt counter is incremented while below its
maximum, and otherwise the SNPN is forbidden for onboarding services. -/
@[req "REQ-24501-5.4.1.3.5-019" "REQ-24501-5.4.1.3.5-020" "REQ-24501-5.4.1.3.5-021"
  "REQ-24501-5.4.1.3.5-022" "REQ-24501-5.4.1.3.5-023" "REQ-24501-5.4.1.3.5-024"
  "REQ-24501-5.4.1.3.5-025" "REQ-24501-5.4.1.3.5-026" "REQ-24501-5.4.1.3.5-027"
  "REQ-24501-5.4.1.3.5-028" "REQ-24501-5.4.1.3.5-029" "REQ-24501-5.4.1.3.5-030"
  "REQ-24501-5.4.1.3.5-031" "REQ-24501-5.4.1.3.5-032" "REQ-24501-5.4.1.3.5-033"
  "REQ-24501-5.4.1.3.5-034" "REQ-24501-5.4.1.3.5-035" "REQ-24501-5.4.1.3.5-036"
  "REQ-24501-5.4.1.3.5-037"]
def rejectUnprotected (cfg : UeConfig) (tc : TCtx UeTimer) (u : UeMm) :
    UeMm × List (TimerCmd UeTimer) × List (Ul ⊕ UeOut) :=
  let _ := tc
  let mx := u.counterMax
  let emm : List (Ul ⊕ UeOut) := if cfg.singleRegistration then [.inr .emmNotAccepted] else []
  let (u1, search, extra) : UeMm × Bool × List (Ul ⊕ UeOut) :=
    match u.net, cfg.access with
    | .snpn true _, _ =>
      if u.counters.snpnSpecific < mx then
        ({ u with counters := { u.counters with snpnSpecific := u.counters.snpnSpecific + 1 } },
          false, [])
      else
        let fo := u.servingNet :: u.forbiddenOnboarding
        ({ u with tg := notAllowed u.tg, ntg := notAllowed u.ntg, forbiddenOnboarding := fo },
          true, [.inr .snpnSelection])
    | .plmn, .threeGpp =>
      if u.counters.gprs < mx then (u, false, [.inr (.asCause3 .threeGpp)])
      else ({ u with tg := notAllowed u.tg, usimValid3gpp := false, usimValidNonEps := false, counters := { u.counters with gprs := mx, nonGprs := mx } }, false, emm)
    | .plmn, .nonThreeGpp =>
      if u.counters.nonThreeGpp < mx then (u, false, [.inr (.asCause3 .nonThreeGpp)])
      else ({ u with ntg := notAllowed u.ntg, usimValidNon3gpp := false, counters := { u.counters with nonThreeGpp := mx } }, false, [])
    | .snpn false _, .threeGpp =>
      if u.counters.snpnThreeGpp < mx then (u, false, [.inr (.asCause3 .threeGpp)])
      else ({ u with tg := notAllowed u.tg, entryValid3gpp := false, usimValid3gpp := false, usimValidNonEps := if cfg.singleRegistration then false else u.usimValidNonEps, counters := { u.counters with snpnThreeGpp := mx } }, false, emm)
    | .snpn false _, .nonThreeGpp =>
      if u.counters.snpnNonThreeGpp < mx then (u, false, [.inr (.asCause3 .nonThreeGpp)])
      else ({ u with ntg := notAllowed u.ntg, entryValidNon3gpp := false, usimValidNon3gpp := false, counters := { u.counters with snpnNonThreeGpp := mx } }, false, [])
  let (u2, cmds, outs) := rejectTail cfg u1 search
  (u2, cmds, outs ++ extra)

/-- The UE handler. -/
@[req "REQ-24501-5.4.1.3.3-013" "REQ-24501-5.4.1.3.3-014" "REQ-24501-5.4.1.3.3-015"
  "REQ-24501-5.4.1.3.3-016" "REQ-24501-5.4.1.3.3-017" "REQ-24501-5.4.1.3.3-019"
  "REQ-24501-5.4.1.3.7-034" "REQ-24501-5.4.1.3.7-037" "REQ-24501-5.4.1.3.7-038"
  "REQ-24501-5.4.1.3.7-039" "REQ-24501-5.4.1.3.7-040" "REQ-24501-5.4.1.3.7-044"
  "REQ-24501-5.4.1.3.7-046" "REQ-24501-5.4.1.3.7-048" "REQ-24501-5.4.1.3.7-051"
  "REQ-24501-5.4.1.3.7-060" "REQ-24501-5.4.1.3.7-061" "REQ-24501-5.4.1.3.7-062"
  "REQ-24501-5.4.1.3.7-064" "REQ-24501-5.4.1.3.7-065" "REQ-24501-5.4.1.3.7-066"
  "REQ-24501-5.4.1.3.1-002"
  "REQ-24501-5.4.1.3.3-018"
  "REQ-24501-5.4.1.3.5-018"]
def ueHandle (cfg : UeConfig) (tc : TCtx UeTimer) (s : UeMm × UeAka) :
    TEvent (Dl ⊕ UeIn) UeTimer → (UeMm × UeAka) × List (TimerCmd UeTimer) × List (Ul ⊕ UeOut)
  | .input (.inl (.request c)) => if cfg.usimPresent then onRequest cfg tc s.1 s.2 c else (s, [], [])
  | .input (.inl (.reject ic)) =>
    let a := { s.2 with stored := none }
    if ic || cfg.t3245Configured then
      let (u, cmds, outs) := rejectAccepted cfg s.1
      ((u, a), cmds, outs)
    else if tc.timers.isRunning .t3516 || tc.timers.isRunning .t3520 then
      let (u, cmds, outs) := rejectUnprotected cfg tc s.1
      let t3247 := max (30 * cfg.ticksPerMinute) (min (60 * cfg.ticksPerMinute) cfg.t3247)
      ((u, a), cmds,
        (if cfg.t3247Running then [] else [.inr (.startT3247 t3247)]) ++ outs)
    else (s, [], [])
  | .input (.inr (.received m)) =>
    let a := { s.2 with stored := none }
    if m = .securityModeCommand ∧ cfg.emergency ∧ tc.timers.isRunning .t3520 then
      ((s.1, { a with failures := 0, suspended := [] }),
        [.stop .t3516, .stop .t3520] ++ restart cfg s.2.suspended, [])
    else if m = .securityModeCommand then ((s.1, a), [.stop .t3516], [])
    else ((s.1, { a with suspended := [] }), [.stop .t3516], [])
  | .input (.inr .enterIdle) =>
    ((s.1, { s.2 with stored := none, failures := 0, suspended := [] }), [.stop .t3516, .stop .t3520], [])
  | .input (.inr .enterDeregisteredOrNull) =>
    ((s.1, { s.2 with stored := none, suspended := [] }), [.stop .t3516], [])
  | .input (.inr (.transmissionFailure inList)) =>
    let outs : List (Ul ⊕ UeOut) :=
      match cfg.trigger with
      | .registration => [.inr .reinitiateRegistration]
      | .serviceRequest => if inList then [.inr .rerunTrigger] else [.inr .mobilityRegistration]
      | .other => []
    (s, [.stop .t3520], outs)
  | .expiry .t3516 => ((s.1, { s.2 with stored := none }), [], [])
  | .expiry .t3520 =>
    if cfg.emergency then
      ((s.1, { s.2 with failures := 0, suspended := [] }), restart cfg s.2.suspended,
        [.inr .releaseNonEmergencySessions])
    else networkFailed cfg s.1 s.2
  | .expiry _ => (s, [], [])

/-- The UE, from its 5GMM context. -/
def ue (cfg : UeConfig) (u0 : UeMm) : TimedMachine (UeMm × UeAka) (Dl ⊕ UeIn) (Ul ⊕ UeOut) UeTimer :=
  { init := (u0, ⟨none, 0, []⟩), handle := ueHandle cfg }

/-! ## Network side -/

/-- An authentication vector from the AUSF: the challenge, the expected RES*
and the K_AMF of the new context. -/
structure Vector where
  rand : Bytes
  autn : Bytes
  xresStar : Bytes
  kamf : Bytes
  deriving DecidableEq, Repr

/-- The AMF timer of the procedure. -/
inductive Timer where
  | t3560
  deriving DecidableEq, Repr

instance : Enum Timer where
  all := [.t3560]
  complete t := by cases t; simp
  nodup := by simp

/-- A challenge in progress. -/
structure Pending where
  challenge : Challenge
  vector : Vector
  /-- Number of retransmissions made. -/
  retx : Nat
  deriving DecidableEq, Repr

/-- AMF state. -/
structure AmfAka where
  store : Store
  /-- The ngKSI contained in the initial NAS message of the ongoing 5GMM
  procedure, if any. -/
  initialKsi : Option Ksi
  pending : Option Pending
  deriving DecidableEq, Repr

/-- Inputs of the AMF from its 5GMM layer (the network's decisions) and from
the lower layers. -/
inductive AmfIn where
  /-- Initiate the procedure (or re-initiate it, for instance with a new
  ngKSI after cause #71 or new vectors after a re-synchronization) with an
  ngKSI and a vector. -/
  | start (ksi : Ksi) (v : Vector)
  /-- Terminate with an AUTHENTICATION REJECT. -/
  | sendReject
  | lowerLayerFailure
  /-- The request could not be delivered because of an intra AMF handover,
  which has now completed successfully; whether the target TA is in the TAI
  list (item k). -/
  | notDeliveredHandoverCompleted (targetInTaiList : Bool)
  /-- The lower layers report a failure of the handover procedure; whether the
  N1 NAS signalling connection exists (item k). -/
  | handoverFailure (n1Exists : Bool)
  deriving DecidableEq, Repr

/-- What the AMF reports to its 5GMM layer. -/
inductive AmfOut where
  /-- RES* correct: the new partial native context is stored. -/
  | success (ksi : Ksi)
  /-- Initiate a security mode control procedure to take the new partial
  native 5G NAS security context into use. -/
  | initiateSecurityModeControl
  /-- RES* not valid: identification or AUTHENTICATION REJECT
  (clause 5.4.1.3.5). -/
  | resInvalid
  /-- AUTHENTICATION FAILURE received (clause 5.4.1.3.7). -/
  | failed (cause : Nat) (auts : Option Bytes)
  /-- The ngKSI proposed by the 5GMM layer is the one of the initial NAS
  message or of a stored context; the procedure is not started. -/
  | ksiRefused
  /-- Aborted (lower layer failure, or fifth expiry of T3560 with the release
  of the N1 NAS signalling connection). -/
  | aborted (release : Bool)
  deriving DecidableEq, Repr

/-- The ngKSI of a new challenge differs from the one of the initial NAS
message and from the ngKSI of the stored contexts (clauses 5.4.1.3.2 and
5.4.1.3.4). -/
@[req "REQ-24501-5.4.1.3.2-006" "REQ-24501-5.4.1.3.4-001"]
def ksiAllowed (s : AmfAka) (k : Ksi) : Bool :=
  s.initialKsi != some k && !ksiInUse s.store k

/-- The AMF handler. -/
@[req "REQ-24501-5.4.1.3.1-001" "REQ-24501-5.4.1.3.1-003" "REQ-24501-5.4.1.3.2-002"
  "REQ-24501-5.4.1.3.2-003" "REQ-24501-5.4.1.3.2-004" "REQ-24501-5.4.1.3.5-003"
  "REQ-24501-5.4.1.3.7-001" "REQ-24501-5.4.1.3.7-002" "REQ-24501-5.4.1.3.7-003"
  "REQ-24501-5.4.1.3.7-041" "REQ-24501-5.4.1.3.7-042"
  "REQ-24501-5.4.1.3.2-005"]
def amfHandle (t3560 : Nat) (_ : TCtx Timer) (s : AmfAka) :
    TEvent (Ul ⊕ AmfIn) Timer → AmfAka × List (TimerCmd Timer) × List (Dl ⊕ AmfOut)
  | .input (.inr (.start k v)) =>
    if ksiAllowed s k then
      let c : Challenge := ⟨k, abbaThisRelease, v.rand, v.autn⟩
      ({ s with pending := some ⟨c, v, 0⟩ }, [.start .t3560 t3560], [.inl (.request c)])
    else (s, [], [.inr .ksiRefused])
  | .input (.inr .sendReject) =>
    ({ s with pending := none }, [.stop .t3560], [.inl (.reject false)])
  | .input (.inr .lowerLayerFailure) =>
    match s.pending with
    | some _ => ({ s with pending := none }, [.stop .t3560], [.inr (.aborted false)])
    | none => (s, [], [])
  | .input (.inr (.notDeliveredHandoverCompleted targetInTaiList)) =>
    match s.pending with
    | some p => if targetInTaiList then (s, [], [.inl (.request p.challenge)]) else (s, [], [])
    | none => (s, [], [])
  | .input (.inr (.handoverFailure n1Exists)) =>
    match s.pending with
    | some p => if n1Exists then (s, [], [.inl (.request p.challenge)]) else (s, [], [])
    | none => (s, [], [])
  | .expiry .t3560 =>
    match s.pending with
    | some p =>
      if p.retx < 4 then
        ({ s with pending := some { p with retx := p.retx + 1 } }, [.start .t3560 t3560],
          [.inl (.request p.challenge)])
      else ({ s with pending := none }, [], [.inr (.aborted true)])
    | none => (s, [], [])
  | .input (.inl (.response res)) =>
    match s.pending with
    | some p =>
      if res = p.vector.xresStar then
        ({ s with store := s.store.afterAuthentication p.challenge.ksi.value p.vector.kamf, pending := none }, [.stop .t3560], [.inr (.success p.challenge.ksi), .inr .initiateSecurityModeControl])
      else ({ s with pending := none }, [.stop .t3560], [.inr .resInvalid])
    | none => (s, [], [])
  | .input (.inl (.failure cause auts)) =>
    match s.pending with
    | some _ => ({ s with pending := none }, [.stop .t3560], [.inr (.failed cause auts)])
    | none => (s, [], [])

/-- The AMF, from its stored contexts and the ngKSI of the initial NAS
message. -/
def amf (t3560 : Nat) (st : Store) (initialKsi : Option Ksi) :
    TimedMachine AmfAka (Ul ⊕ AmfIn) (Dl ⊕ AmfOut) Timer :=
  { init := ⟨st, initialKsi, none⟩, handle := amfHandle t3560 }

/-! ## Composition -/

/-- The AMF's input from the UE or from its environment (5GMM layer, lower
layers, clock). -/
def amfInput : Ul ⊕ TInput AmfIn → TInput (Ul ⊕ AmfIn)
  | .inl m => .input (.inl m)
  | .inr (.input i) => .input (.inr i)
  | .inr .tick => .tick

/-- The UE's input from the network or from its environment. -/
def ueInput : Dl ⊕ TInput UeIn → TInput (Dl ⊕ UeIn)
  | .inl m => .input (.inl m)
  | .inr (.input i) => .input (.inr i)
  | .inr .tick => .tick

/-- The AMF and the UE connected by a reliable or lossy link. -/
def system (t3560 : Nat) (cfg : UeConfig) (ordA : ExpiryOrder Timer) (ordU : ExpiryOrder UeTimer)
    (kind : LinkKind) (st : Store) (initialKsi : Option Ksi) (u0 : UeMm) :=
  Machine.connect kind (((amf t3560 st initialKsi).toMachine ordA).comap amfInput)
    (((ue cfg u0).toMachine ordU).comap ueInput)

end FiveGLean.TS24501.MM.Aka
