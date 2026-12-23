/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 24.301 clause 5.6.5: EMM data transport

Computable model of the transport of user data, SMS and location services messages in the EMM
TRANSPORT message. Every `@[req]` declaration cites at most four requirements, all of which it
encodes.
-/

namespace FiveGLean.TS24301.Transport

open FiveGLean.Spec

/-! ## 5.6.5.1 General -/

/-- The procedure needs an EPS attach and control plane CIoT with overhead reduction on both
sides. -/
@[req "REQ-24301-5.6.5.1-002", req "REQ-24301-5.6.5.1-003"]
def usable (attached ueSupports networkSupports : Bool) : Bool :=
  attached && ueSupports && networkSupports

/-- Side that starts the procedure. -/
inductive Side where
  | ue
  | network
  deriving DecidableEq, Repr

/-- Either side may start it, in EMM-CONNECTED mode too. -/
@[req "REQ-24301-5.6.5.1-001", req "REQ-24301-5.6.5.1-004"]
def mayStart (_ : Side) (_connected canUse : Bool) : Bool := canUse

/-! ## 5.6.5.2 and 5.6.5.3 Contents -/

/-- The Data container IE, by data type. -/
inductive Container where
  | userData (ebi : Nat) (ddx : Nat) (payload : List UInt8)
  | sms (payload : List UInt8)
  | location (ddx : Nat) (additional : List UInt8) (payload : List UInt8)
  deriving DecidableEq, Repr

/-- The additional information length field. -/
def additionalLength : Container → Nat
  | .location _ a _ => a.length
  | _ => 0

/-- UE: user data with its bearer identity and DDX, as "Control plane user data". -/
@[req "REQ-24301-5.6.5.2-001", req "REQ-24301-5.6.5.2-002", req "REQ-24301-5.6.5.2-003",
  req "REQ-24301-5.6.5.2-004"]
def ueUserData (ebi ddx : Nat) (data : List UInt8) : Container := .userData ebi ddx data

/-- UE: an SMS message. -/
@[req "REQ-24301-5.6.5.2-005", req "REQ-24301-5.6.5.2-006", req "REQ-24301-5.6.5.2-007"]
def ueSms (message : List UInt8) : Container := .sms message

/-- UE: a location services message with DDX, additional information and its length. -/
@[req "REQ-24301-5.6.5.2-008", req "REQ-24301-5.6.5.2-009", req "REQ-24301-5.6.5.2-010",
  req "REQ-24301-5.6.5.2-012"]
def ueLocation (ddx : Nat) (additional : Option (List UInt8)) (payload : List UInt8) :
    Container :=
  .location ddx (additional.getD []) payload

/-- The length field is that of the additional information, and the payload is the message. -/
@[req "REQ-24301-5.6.5.2-011", req "REQ-24301-5.6.5.2-013"]
def locationLength (ddx : Nat) (additional : Option (List UInt8)) (payload : List UInt8) : Nat :=
  additionalLength (ueLocation ddx additional payload)

/-- DDX is set for user data and location messages as the Release assistance indication. -/
@[req "REQ-24301-5.6.5.2-014"]
def ddxFor (releaseAssistance : Nat) (isSms : Bool) : Option Nat :=
  if isSms then none else some releaseAssistance

/-- Destination of a received container. -/
inductive Delivery where
  | esm (ebi : Nat) (payload : List UInt8)
  | smsEntity (payload : List UInt8)
  | locationApplication (additional payload : List UInt8)
  deriving DecidableEq, Repr

/-- MME and UE forward the content according to the data type. -/
def deliver : Container → Delivery
  | .userData ebi _ p => .esm ebi p
  | .sms p => .smsEntity p
  | .location _ a p => .locationApplication a p

/-- Delivery at the MME. -/
@[req "REQ-24301-5.6.5.2-015", req "REQ-24301-5.6.5.2-016", req "REQ-24301-5.6.5.2-017"]
def mmeDeliver (c : Container) : Delivery := deliver c

/-- MME: user data from the ESM sublayer. -/
@[req "REQ-24301-5.6.5.3-001", req "REQ-24301-5.6.5.3-002", req "REQ-24301-5.6.5.3-003",
  req "REQ-24301-5.6.5.3-004"]
def mmeUserData (ebi : Nat) (data : List UInt8) : Container := .userData ebi 0 data

/-- MME: an SMS message. -/
@[req "REQ-24301-5.6.5.3-005", req "REQ-24301-5.6.5.3-006", req "REQ-24301-5.6.5.3-007"]
def mmeSms (message : List UInt8) : Container := .sms message

/-- MME: a location services message. -/
@[req "REQ-24301-5.6.5.3-008", req "REQ-24301-5.6.5.3-009", req "REQ-24301-5.6.5.3-011",
  req "REQ-24301-5.6.5.3-012"]
def mmeLocation (additional : Option (List UInt8)) (payload : List UInt8) : Container :=
  .location 0 (additional.getD []) payload

/-- The length of the additional information at the MME. -/
@[req "REQ-24301-5.6.5.3-010"]
def mmeLocationLength (additional : Option (List UInt8)) (payload : List UInt8) : Nat :=
  additionalLength (mmeLocation additional payload)

/-- On reception the UE stops T3346 if running and forwards the content. -/
@[req "REQ-24301-5.6.5.3-013", req "REQ-24301-5.6.5.3-014", req "REQ-24301-5.6.5.3-015",
  req "REQ-24301-5.6.5.3-016"]
def ueReceive (_t3346Running : Bool) (c : Container) : Bool × Delivery := (false, deliver c)

/-! ## 5.6.5.4 and 5.6.5.5 Abnormal cases -/

/-- Conditions under which the UE may send despite T3346 or T3447. -/
structure Exceptions where
  ac11to15 : Bool
  emergencyPdn : Bool
  dualPriorityLowAccess : Bool
  exceptionData : Bool
  networkInitiated : Bool
  deriving DecidableEq, Repr

/-- With T3346 running no EMM TRANSPORT is sent except in the four listed cases. -/
@[req "REQ-24301-5.6.5.4-001", req "REQ-24301-5.6.5.4-002", req "REQ-24301-5.6.5.4-003",
  req "REQ-24301-5.6.5.4-004"]
def maySendUnderT3346 (t3346Running : Bool) (e : Exceptions) : Bool :=
  !t3346Running || e.ac11to15 || e.emergencyPdn || e.dualPriorityLowAccess || e.exceptionData

/-- Exception data in NB-S1 mode is allowed when T3346 was not started for that cause. -/
@[req "REQ-24301-5.6.5.4-005"]
def exceptionDataException (nbS1 requested allowed startedForExceptionData : Bool) : Bool :=
  nbS1 && requested && allowed && !startedForExceptionData

/-- With T3447 running, a connected UE sends only in the listed cases. -/
@[req "REQ-24301-5.6.5.4-006", req "REQ-24301-5.6.5.4-007", req "REQ-24301-5.6.5.4-008",
  req "REQ-24301-5.6.5.4-009"]
def maySendUnderT3447 (connected t3447Running : Bool) (e : Exceptions) : Bool :=
  !(connected && t3447Running) || e.ac11to15 || e.emergencyPdn || e.networkInitiated ||
    e.exceptionData

/-- The exception data case under T3447 needs NB-S1 mode and permission. -/
@[req "REQ-24301-5.6.5.4-010"]
def exceptionDataUnderT3447 (nbS1 requested allowed : Bool) : Bool := nbS1 && requested && allowed

/-- An undelivered message may be discarded by the MME. -/
@[req "REQ-24301-5.6.5.5-001"]
def mayDiscard (delivered : Bool) : Bool := !delivered

/-! ## Properties -/

/-- Delivery returns the payload of the container that was built. -/
theorem sms_delivered (m : List UInt8) : deliver (ueSms m) = .smsEntity m := rfl

end FiveGLean.TS24301.Transport
