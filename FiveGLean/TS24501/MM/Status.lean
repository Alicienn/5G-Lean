/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.TransportCore
import FiveGLean.TS24501.MM.State
import FiveGLean.TS24501.MM.Timers
import FiveGLean.Core.Timer

/-!
# TS 24.501 clauses 5.4.6 and 5.4.7: 5GMM status and NSSAA transport

* Clause 5.4.6: the receipt of a 5GMM STATUS message (in the UE and in the AMF) causes no
  state transition and no action as seen from the radio interface (`Status.onStatus`).
* Clause 5.4.7: the network slice-specific authentication and authorization (NSSAA) EAP
  transport. `Nssaa.amf` is the AMF machine for one S-NSSAI (NETWORK SLICE-SPECIFIC
  AUTHENTICATION COMMAND with T3575 and its retransmissions, the COMPLETE from the UE, the
  RESULT message, and the interaction with de-registration, service request and
  registration procedures). `Nssaa.ueOnCommand` is the UE side of clauses 5.4.7.2.1 and
  5.4.7.2.4 and `Nssaa.ueOnResult` that of 5.4.7.3.1.
-/

namespace FiveGLean.TS24501.MM.Status

open FiveGLean.TS24501.IE

/-- What a 5GMM layer does that is visible from the radio interface. -/
inductive RadioAction where
  | send (msg : Nat)
  | stateTransition
  | startTimer
  | stopTimer
  deriving Repr, DecidableEq

/-- A local action (for instance logging); it is allowed on receipt of a 5GMM STATUS. -/
inductive LocalAction where
  | note (cause : Cause5GMM)
  deriving Repr, DecidableEq

/-- Receipt of a 5GMM STATUS message by the UE or by the AMF: the state is unchanged and no
action is taken as seen from the radio interface; only local actions are possible. -/
@[req "REQ-24501-5.4.6.2-001" "REQ-24501-5.4.6.3-001"]
def onStatus {σ : Type} (s : σ) (cause : Cause5GMM) : σ × List RadioAction × List LocalAction :=
  (s, [], [.note cause])

end FiveGLean.TS24501.MM.Status

namespace FiveGLean.TS24501.MM.Nssaa

open FiveGLean.Core FiveGLean.TS24501.IE

/-- The authenticator retransmission timer of IETF RFC 3748 clause 4.3: infinite (`none`). -/
@[req "REQ-24501-5.4.7.1-001"]
def authenticatorRetransmissionTimer : Option Nat := none

/-! ## AMF -/

/-- Parameters of the AMF for the S-NSSAI of the procedure. -/
structure AmfCfg where
  snssai : SNssai
  /-- T3575 value (seconds). -/
  t3575 : Nat
  /-- The EAP response is provided to the AAA-S via the NSSAAF (otherwise to the upper layers
  of the AMF). -/
  viaNssaaf : Bool := true
  /-- The AMF makes use of the "may" of clause 5.4.7.2.3 (re-initiation for an S-NSSAI that
  completed as a failure). -/
  reinitiateAfterFailure : Bool := false
  /-- A REGISTRATION REQUEST that includes both the Unavailability information IE with the
  start of the unavailability period and the request type "NAS signalling connection
  release": the two sentences of clause 5.4.7.2.3 e) overlap; `true` aborts (release rule),
  `false` progresses both procedures. -/
  startAndReleaseAborts : Bool := true

/-- The procedure in progress: the last EAP request and its number of retransmissions; and
the retained authentication result (`some true` for EAP success). -/
structure AmfState where
  pending : Option (Bytes × Nat) := none
  result : Option Bool := none
  deriving DecidableEq, Repr

/-- The procedure that the UE started and that crosses the NSSAA. -/
inductive Other where
  | deregistration
  | serviceRequest
  | registration
  deriving DecidableEq, Repr

/-- What the REGISTRATION REQUEST includes that matters here. -/
inductive RegContent where
  | plain
  /-- The Unavailability information IE without start of the unavailability period. -/
  | unavailabilityWithoutStart
  /-- The Unavailability information IE with the start of the unavailability period. -/
  | unavailabilityWithStart
  /-- The request type IE "NAS signalling connection release". -/
  | releaseRequest
  /-- Both the Unavailability information IE with the start of the unavailability period
  and the request type IE "NAS signalling connection release". -/
  | unavailabilityWithStartAndRelease
  deriving DecidableEq, Repr

/-- Inputs of the AMF. -/
inductive AmfIn where
  /-- Start of the procedure with the EAP request. -/
  | start (eap : Bytes)
  /-- NETWORK SLICE-SPECIFIC AUTHENTICATION COMPLETE with the EAP response. -/
  | complete (eap : Bytes)
  /-- The final EAP-success or EAP-failure message from the AAA-S via the NSSAAF. -/
  | eapResult (eap : Bytes) (success : Bool)
  /-- An intra AMF handover completed; the target TAI is (or is not) in the TAI list. -/
  | intraHandoverDone (taiInList : Bool)
  /-- Failure of the handover procedure reported by the lower layer; the N1 NAS signalling
  connection exists or not. -/
  | handoverFailure (n1Exists : Bool)
  /-- DEREGISTRATION REQUEST for the same access type as the procedure, or for the other one. -/
  | deregistrationRequest (sameAccess : Bool)
  /-- SERVICE REQUEST or CONTROL PLANE SERVICE REQUEST; with the UE request type
  "NAS signalling connection release" or not. -/
  | serviceRequest (release : Bool)
  | registrationRequest (c : RegContent)
  /-- The UE is no longer registered to the PLMN: the retained result is dropped. -/
  | ueDeregistered
  deriving DecidableEq, Repr

/-- Outputs of the AMF. -/
inductive AmfOut where
  /-- NETWORK SLICE-SPECIFIC AUTHENTICATION COMMAND (S-NSSAI, EAP request). -/
  | command (s : SNssai) (eap : Bytes)
  /-- NETWORK SLICE-SPECIFIC AUTHENTICATION RESULT (S-NSSAI, EAP success or failure). -/
  | result (s : SNssai) (eap : Bytes)
  /-- The EAP response, to the upper layers or to the AAA-S via the NSSAAF. -/
  | eapResponse (s : SNssai) (eap : Bytes) (viaNssaaf : Bool)
  /-- The procedure for the S-NSSAI is aborted and completed as a failure. -/
  | abortedAsFailure (s : SNssai)
  /-- The procedure is aborted and the other procedure is progressed. -/
  | abortAndProgress (o : Other)
  /-- Both procedures are progressed. -/
  | progressBoth (o : Other)
  /-- The AMF initiates the procedure again for the S-NSSAI that completed as a failure. -/
  | reinitiate (s : SNssai)
  deriving DecidableEq, Repr

/-- The AMF timers of the procedure. -/
abbrev Timer := FiveGLean.TS24501.MM.AmfTimer

/-- Send (or resend) the COMMAND and start T3575. The retained authentication result is kept
(clause 5.4.7.3.1: retained while the UE is registered to the PLMN). -/
def retransmit (cfg : AmfCfg) (s : AmfState) (eap : Bytes) (n : Nat) :
    AmfState × List (TimerCmd Timer) × List AmfOut :=
  ({ s with pending := some (eap, n) }, [.start .t3575 cfg.t3575], [.command cfg.snssai eap])

/-- The AMF handler (clauses 5.4.7.2 and 5.4.7.3). -/
@[req "REQ-24501-5.4.7.2.1-001" "REQ-24501-5.4.7.2.1-002" "REQ-24501-5.4.7.2.1-003"
  "REQ-24501-5.4.7.2.1-004" "REQ-24501-5.4.7.2.2-005" "REQ-24501-5.4.7.2.2-006"
  "REQ-24501-5.4.7.2.2-007" "REQ-24501-5.4.7.2.3-001" "REQ-24501-5.4.7.2.3-002"
  "REQ-24501-5.4.7.2.3-003" "REQ-24501-5.4.7.2.3-004" "REQ-24501-5.4.7.2.3-005"
  "REQ-24501-5.4.7.2.3-006" "REQ-24501-5.4.7.2.3-007" "REQ-24501-5.4.7.2.3-008"
  "REQ-24501-5.4.7.2.3-009" "REQ-24501-5.4.7.2.3-010" "REQ-24501-5.4.7.2.3-011"
  "REQ-24501-5.4.7.2.3-012" "REQ-24501-5.4.7.2.3-013" "REQ-24501-5.4.7.3.1-001"
  "REQ-24501-5.4.7.3.1-002" "REQ-24501-5.4.7.3.1-003" "REQ-24501-5.4.7.3.1-004"
  "REQ-24501-5.4.7.3.1-005"]
def amfHandle (cfg : AmfCfg) (_ : TCtx Timer) (s : AmfState) :
    TEvent AmfIn Timer → AmfState × List (TimerCmd Timer) × List AmfOut
  | .input (.start eap) => retransmit cfg s eap 0
  | .input (.complete eap) =>
    match s.pending with
    | some _ => ({ s with pending := none }, [.stop .t3575], [.eapResponse cfg.snssai eap cfg.viaNssaaf])
    | none => (s, [], [])
  | .input (.eapResult eap ok) =>
    ({ pending := none, result := some ok }, [.stop .t3575], [.result cfg.snssai eap])
  | .expiry .t3575 =>
    match s.pending with
    | some (eap, n) =>
      if n < 4 then retransmit cfg s eap (n + 1)
      else ({ pending := none, result := some false }, [], [.abortedAsFailure cfg.snssai])
    | none => (s, [], [])
  | .expiry _ => (s, [], [])
  | .input (.intraHandoverDone inList) =>
    match s.pending with
    | some (eap, _) => if inList then (s, [.start .t3575 cfg.t3575], [.command cfg.snssai eap]) else (s, [], [])
    | none => (s, [], [])
  | .input (.handoverFailure n1) =>
    match s.pending with
    | some (eap, _) => if n1 then (s, [.start .t3575 cfg.t3575], [.command cfg.snssai eap]) else (s, [], [])
    | none => (s, [], [])
  | .input (.deregistrationRequest same) =>
    match s.pending with
    | some _ =>
      if same then
        ({ s with pending := none }, [.stop .t3575],
          .abortAndProgress .deregistration :: (if cfg.reinitiateAfterFailure then [.reinitiate cfg.snssai] else []))
      else (s, [], [.progressBoth .deregistration])
    | none => (s, [], [])
  | .input (.serviceRequest release) =>
    match s.pending with
    | some _ =>
      if release then ({ s with pending := none }, [.stop .t3575], [.abortAndProgress .serviceRequest])
      else (s, [], [.progressBoth .serviceRequest])
    | none => (s, [], [])
  | .input (.registrationRequest c) =>
    match s.pending with
    | some _ =>
      match c with
      | .unavailabilityWithoutStart | .releaseRequest =>
        ({ s with pending := none }, [.stop .t3575], [.abortAndProgress .registration])
      | .unavailabilityWithStartAndRelease =>
        if cfg.startAndReleaseAborts then
          ({ s with pending := none }, [.stop .t3575], [.abortAndProgress .registration])
        else (s, [], [.progressBoth .registration])
      | _ => (s, [], [.progressBoth .registration])
    | none => (s, [], [])
  | .input .ueDeregistered => ({ s with result := none }, [], [])

/-- The AMF machine for one S-NSSAI. -/
def amf (cfg : AmfCfg) : TimedMachine AmfState AmfIn AmfOut Timer :=
  { init := {}, handle := amfHandle cfg }

/-! ## UE -/

/-- The procedure of the UE that is ongoing when the COMMAND arrives. -/
inductive UeOngoing where
  | none
  /-- DEREGISTRATION REQUEST sent; whether its access type is the one of the COMMAND. -/
  | deregistration (sameAccess : Bool)
  | serviceRequest (release : Bool)
  | registration (c : RegContent)
  deriving DecidableEq, Repr

/-- What the UE does on receipt of the COMMAND. -/
inductive UeAct where
  | stopT3346
  | passToUpper (s : SNssai) (eap : Bytes)
  /-- The COMMAND is ignored and the ongoing procedure proceeds. -/
  | ignoreAndProceed
  | proceedBoth
  /-- The procedure is aborted; a registration procedure is initiated (for mobility and
  periodic registration update if registered, otherwise for initial registration). -/
  | abortAndRegister (mobility : Bool)
  /-- Send the NETWORK SLICE-SPECIFIC AUTHENTICATION COMPLETE message (S-NSSAI, EAP response). -/
  | sendComplete (s : SNssai) (eap : Bytes)
  /-- Re-run the ongoing procedure that triggered the NSSAA; how is up to the UE implementation
  (clause 5.4.7.2.4 b). -/
  | rerunOngoingByImplementation
  deriving DecidableEq, Repr

/-- Transmission failure of the COMPLETE message (clause 5.4.7.2.4 a and b). With a change in
the current TAI (not in the TAI list) the procedure is aborted and a registration procedure is
initiated: for mobility and periodic registration update if the UE is 5GMM-REGISTERED, otherwise
for initial registration. Without a change in the TAI the re-run is up to the implementation. -/
@[req "REQ-24501-5.4.7.2.4-001" "REQ-24501-5.4.7.2.4-002" "REQ-24501-5.4.7.2.4-003"]
def ueOnCompleteFailure (registered taiInList : Bool) : List UeAct :=
  if !taiInList then [.abortAndRegister registered] else [.rerunOngoingByImplementation]

/-- The UE on receipt of a NETWORK SLICE-SPECIFIC AUTHENTICATION COMMAND (clauses 5.4.7.2.1
and 5.4.7.2.4). T3346 is stopped on every receipt, also when the COMMAND is ignored. -/
@[req "REQ-24501-5.4.7.2.1-005" "REQ-24501-5.4.7.2.1-006" "REQ-24501-5.4.7.2.1-007"
  "REQ-24501-5.4.7.2.1-008" "REQ-24501-5.4.7.2.4-004" "REQ-24501-5.4.7.2.4-005"
  "REQ-24501-5.4.7.2.4-006" "REQ-24501-5.4.7.2.4-007" "REQ-24501-5.4.7.2.4-008"
  "REQ-24501-5.4.7.2.4-009" "REQ-24501-5.4.7.2.4-010"]
def ueOnCommand (ongoing : UeOngoing) (s : SNssai) (eap : Bytes) : List UeAct :=
  match ongoing with
  | .deregistration true => [.stopT3346, .ignoreAndProceed]
  | .serviceRequest true => [.stopT3346, .ignoreAndProceed]
  | .registration .unavailabilityWithoutStart => [.stopT3346, .ignoreAndProceed]
  | .none | .deregistration false | .serviceRequest false | .registration _ =>
    [.stopT3346, .passToUpper s eap] ++ (if ongoing == .none then [] else [.proceedBoth])

/-- The UE sends the COMPLETE message for an EAP response of the upper layers, with the EAP
response and the S-NSSAI of the procedure. -/
@[req "REQ-24501-5.4.7.2.2-001" "REQ-24501-5.4.7.2.2-002" "REQ-24501-5.4.7.2.2-003"
  "REQ-24501-5.4.7.2.2-004"]
def ueComplete (s : SNssai) (eap : Bytes) : UeAct := .sendComplete s eap

/-- The UE passes the EAP-success or EAP-failure message and the S-NSSAI of a NETWORK
SLICE-SPECIFIC AUTHENTICATION RESULT to the upper layers. -/
@[req "REQ-24501-5.4.7.3.1-006" "REQ-24501-5.4.7.3.1-007" "REQ-24501-5.4.7.3.1-008"]
def ueOnResult (s : SNssai) (eap : Bytes) : UeAct := .passToUpper s eap

end FiveGLean.TS24501.MM.Nssaa
