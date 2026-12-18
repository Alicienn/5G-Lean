/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.State
import FiveGLean.TS24501.MM.Timers
import FiveGLean.Core.Compose

/-!
# TS 24.501 clause 5.4.3: identification procedure

The AMF sends an IDENTITY REQUEST with the requested identity type and starts
T3570; the UE answers with an IDENTITY RESPONSE. For the SUCI, the UE generates
a fresh SUCI only when T3519 is not running and otherwise sends the stored one,
so that retransmitted requests get the same SUCI.

The SUCI generation of TS 33.501 is a parameter. Theorems (`MM/IdentProofs.lean`)
show that the UE sends the same SUCI to every request while T3519 runs, and that
the AMF sends a request at most five times.
-/

namespace FiveGLean.TS24501.MM.Ident

open FiveGLean.Core

/-- The identity types of the Identity type IE (clause 9.11.3.3). -/
inductive IdType where
  | suci
  | guti
  | imei
  | tmsi
  | imeisv
  | macAddress
  | eui64
  /-- "No identity", used in a response when the requested identity cannot
  be encoded (clause 5.4.3.5 item b). -/
  | noIdentity
  deriving DecidableEq, Repr

/-- Downlink and uplink messages. -/
inductive Dl where
  | request (t : IdType)
  deriving DecidableEq, Repr

/-- The IDENTITY RESPONSE, with the identity, or "No identity". -/
inductive Ul where
  | response (t : IdType) (id : Option Bytes)
  deriving DecidableEq, Repr

/-! ## UE side -/

/-- Model parameters of the UE: the identities it has (`none` when it cannot
encode one, for instance without a valid USIM), and the SUCI generation, a
function of a fresh value drawn by the UE. -/
structure UeConfig where
  identity : IdType → Option Bytes
  freshSuci : Nat → Option Bytes
  t3519 : Nat

/-- UE state: the stored SUCI and a counter for fresh SUCI generation. -/
structure UeIdent where
  storedSuci : Option Bytes
  draws : Nat
  deriving DecidableEq, Repr

/-- Inputs of the UE from its 5GMM layer and the lower layers. -/
inductive UeIn where
  /-- Transmission failure of the IDENTITY RESPONSE indicated by the lower
  layers. -/
  | transmissionFailure (triggeredByRegistration : Bool)
  deriving DecidableEq, Repr

/-- What the UE reports to its 5GMM layer. -/
inductive UeOut where
  | reinitiateRegistration
  deriving DecidableEq, Repr

/-- The UE handler (clauses 5.4.3.3 and 5.4.3.5). -/
@[req "REQ-24501-5.4.3.3-001" "REQ-24501-5.4.3.3-002" "REQ-24501-5.4.3.3-003"
  "REQ-24501-5.4.3.3-004" "REQ-24501-5.4.3.5-001" "REQ-24501-5.4.3.5-002"]
def ueHandle (cfg : UeConfig) (tc : TCtx UeTimer) (s : UeIdent) :
    TEvent (Dl ⊕ UeIn) UeTimer → UeIdent × List (TimerCmd UeTimer) × List (Ul ⊕ UeOut)
  | .input (.inl (.request .suci)) =>
    match s.storedSuci with
    | some x =>
      if tc.timers.isRunning .t3519 then (s, [], [.inl (.response .suci (some x))])
      else fresh
    | none => fresh
  | .input (.inl (.request t)) =>
    match cfg.identity t with
    | some x => (s, [], [.inl (.response t (some x))])
    | none => (s, [], [.inl (.response .noIdentity none)])
  | .input (.inr (.transmissionFailure reg)) =>
    (s, [], if reg then [.inr .reinitiateRegistration] else [])
  | .expiry .t3519 => ({ s with storedSuci := none }, [], [])
  | .expiry _ => (s, [], [])
where
  fresh : UeIdent × List (TimerCmd UeTimer) × List (Ul ⊕ UeOut) :=
    match cfg.freshSuci s.draws with
    | some x => (⟨some x, s.draws + 1⟩, [.start .t3519 cfg.t3519], [.inl (.response .suci (some x))])
    | none => ({ s with draws := s.draws + 1 }, [], [.inl (.response .noIdentity none)])

/-- The UE. -/
def ue (cfg : UeConfig) : TimedMachine UeIdent (Dl ⊕ UeIn) (Ul ⊕ UeOut) UeTimer :=
  { init := ⟨none, 0⟩, handle := ueHandle cfg }

/-! ## Network side -/

/-- The AMF timer of the procedure. -/
inductive Timer where
  | t3570
  deriving DecidableEq, Repr

instance : Enum Timer where
  all := [.t3570]
  complete t := by cases t; simp
  nodup := by simp

/-- A request in progress and its number of retransmissions. -/
structure AmfIdent where
  pending : Option (IdType × Nat)
  /-- A registration procedure is pending on the network (a REGISTRATION
  ACCEPT or REJECT still has to be sent). -/
  registrationPending : Bool
  deriving DecidableEq, Repr

/-- The registration types of the REGISTRATION REQUEST that matter here. -/
inductive RegType where
  | initialOrEmergency
  | mobilityOrPeriodic
  deriving DecidableEq, Repr

/-- Inputs of the AMF from its 5GMM layer and the lower layers. -/
inductive AmfIn where
  | start (t : IdType)
  | lowerLayerFailure
  /-- A REGISTRATION REQUEST received before the procedure completed, and
  whether its information elements differ from the previous REGISTRATION
  REQUEST. -/
  | registrationRequest (t : RegType) (differs : Bool)
  /-- A DEREGISTRATION REQUEST received before the procedure completed. -/
  | deregistrationRequest (switchOff : Bool)
  deriving DecidableEq, Repr

/-- What the AMF reports to its 5GMM layer. -/
inductive AmfOut where
  | identity (t : IdType) (id : Option Bytes)
  /-- The identification procedure and any ongoing 5GMM procedure are
  aborted. -/
  | aborted
  /-- Proceed with the (new) registration procedure for initial
  registration. -/
  | proceedNewRegistration
  /-- The new REGISTRATION REQUEST is not treated further. -/
  | ignoreRegistration
  /-- Progress both procedures. -/
  | progressBoth
  /-- Abort identification and progress the UE-initiated de-registration. -/
  | progressDeregistration
  /-- Complete identification, then respond to the de-registration (clause
  5.5.2.2). -/
  | completeThenDeregistration
  deriving DecidableEq, Repr

/-- The AMF handler (clauses 5.4.3.2, 5.4.3.4, 5.4.3.6). -/
@[req "REQ-24501-5.4.3.4-001" "REQ-24501-5.4.3.6-001" "REQ-24501-5.4.3.6-002"
  "REQ-24501-5.4.3.6-003" "REQ-24501-5.4.3.6-004" "REQ-24501-5.4.3.6-005"
  "REQ-24501-5.4.3.6-006" "REQ-24501-5.4.3.6-007" "REQ-24501-5.4.3.6-008"
  "REQ-24501-5.4.3.6-009"]
def amfHandle (t3570 : Nat) (_ : TCtx Timer) (s : AmfIdent) :
    TEvent (Ul ⊕ AmfIn) Timer → AmfIdent × List (TimerCmd Timer) × List (Dl ⊕ AmfOut)
  | .input (.inr (.start t)) =>
    ({ s with pending := some (t, 0) }, [.start .t3570 t3570], [.inl (.request t)])
  | .input (.inr .lowerLayerFailure) =>
    match s.pending with
    | some _ => ({ s with pending := none }, [.stop .t3570], [.inr .aborted])
    | none => (s, [], [])
  | .expiry .t3570 =>
    match s.pending with
    | some (t, n) =>
      if n < 4 then ({ s with pending := some (t, n + 1) }, [.start .t3570 t3570], [.inl (.request t)])
      else ({ s with pending := none }, [], [.inr .aborted])
    | none => (s, [], [])
  | .input (.inl (.response t id)) =>
    match s.pending with
    | some _ => ({ s with pending := none }, [.stop .t3570], [.inr (.identity t id)])
    | none => (s, [], [])
  | .input (.inr (.registrationRequest .initialOrEmergency differs)) =>
    match s.pending with
    | some _ =>
      if !s.registrationPending || differs then (s, [], [.inr .proceedNewRegistration])
      else (s, [], [.inr .ignoreRegistration])
    | none => (s, [], [])
  | .input (.inr (.registrationRequest .mobilityOrPeriodic _)) =>
    match s.pending with
    | some _ => (s, [], [.inr .progressBoth])
    | none => (s, [], [])
  | .input (.inr (.deregistrationRequest switchOff)) =>
    match s.pending with
    | some _ =>
      if switchOff then ({ s with pending := none }, [.stop .t3570], [.inr .progressDeregistration])
      else (s, [], [.inr .completeThenDeregistration])
    | none => (s, [], [])

/-- The AMF. -/
def amf (t3570 : Nat) (registrationPending : Bool) :
    TimedMachine AmfIdent (Ul ⊕ AmfIn) (Dl ⊕ AmfOut) Timer :=
  { init := ⟨none, registrationPending⟩, handle := amfHandle t3570 }

end FiveGLean.TS24501.MM.Ident
