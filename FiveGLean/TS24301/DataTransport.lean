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

/-- The length field is that of the additional information. -/
@[req "REQ-24301-5.6.5.2-011"]
def locationLength (ddx : Nat) (additional : Option (List UInt8)) (payload : List UInt8) : Nat :=
  additionalLength (ueLocation ddx additional payload)

/-- The data payload field of a Data container IE. -/
def Container.payload : Container → List UInt8
  | .userData _ _ p => p
  | .sms p => p
  | .location _ _ p => p

/-- The data payload field of a location services container is the message payload. -/
@[req "REQ-24301-5.6.5.2-013"]
def locationPayload (ddx : Nat) (additional : Option (List UInt8)) (payload : List UInt8) :
    List UInt8 :=
  (ueLocation ddx additional payload).payload

/-- What the upper layers expect after the uplink data, when they say. -/
inductive Expectation where
  | noFurtherData
  | singleDownlink
  deriving DecidableEq, Repr

/-- The message types of the Data container IE that the UE builds. -/
inductive Kind where
  | userData
  | sms
  | location
  deriving DecidableEq, Repr

/-- The UE sets DDX for user data and location services messages from the upper layer information,
as for the Release assistance indication: 1 when no further data is expected, 2 when only one
downlink transmission is expected, 0 without information. SMS carries no DDX. -/
@[req "REQ-24301-5.6.5.2-014"]
def ddxFor (kind : Kind) (upper : Option Expectation) : Option Nat :=
  match kind with
  | .sms => none
  | .userData | .location =>
    some (match upper with
      | some .noFurtherData => 1
      | some .singleDownlink => 2
      | none => 0)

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

/-- The state of the UE after it received an EMM TRANSPORT message. -/
structure Reception where
  t3346Running : Bool
  delivery : Delivery
  deriving DecidableEq, Repr

/-- On reception the UE stops T3346 if running and forwards the content. -/
@[req "REQ-24301-5.6.5.3-013", req "REQ-24301-5.6.5.3-014", req "REQ-24301-5.6.5.3-015",
  req "REQ-24301-5.6.5.3-016"]
def ueReceive (c : Container) : Reception := ⟨false, deliver c⟩

/-! ## 5.6.5.4 and 5.6.5.5 Abnormal cases -/

/-- Conditions under which the UE may send despite T3346 or T3447. -/
structure Exceptions where
  ac11to15 : Bool
  emergencyPdn : Bool
  dualPriorityLowAccess : Bool
  exceptionData : Bool
  networkInitiated : Bool
  deriving DecidableEq, Repr

/-- The dual priority case: a PDN connection without low access priority, while T3346 was started
for a request with low access priority. -/
@[req "REQ-24301-5.6.5.4-004"]
def dualPriorityException (dualPriority pdnWithoutLowPriority t3346FromLowPriority : Bool) : Bool :=
  dualPriority && pdnWithoutLowPriority && t3346FromLowPriority

/-- With T3346 running no EMM TRANSPORT is sent except in the listed cases. -/
@[req "REQ-24301-5.6.5.4-001", req "REQ-24301-5.6.5.4-002", req "REQ-24301-5.6.5.4-003"]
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
