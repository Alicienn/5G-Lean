/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.ASN1.PERProofs

/-!
# TS 37.355 clauses 4.1.4 and 6.2: the LPP message and its transfer in unaligned PER

`Msg` is the common part of every LPP message: transaction identifier, end of transaction flag,
sequence number, acknowledgement and body. `toVal` and `ofVal` map it to the abstract values of
the PER codec, following the layout of `LPP-Message` (the body of each message type stays an
opaque value of its own ASN.1 type, generated from the locked specification).

Main results: `ofVal_toVal`, and `transfer`, which says that a message encoded with any schema
of LPP and sent over the air is read back unchanged.
-/

namespace FiveGLean.TS37355

open FiveGLean.Spec FiveGLean.ASN1

/-- Who created a transaction identifier. -/
inductive Initiator where
  | locationServer
  | targetDevice
  deriving DecidableEq, Repr, Inhabited

/-- An LPP transaction identifier: its initiator and a number from 0 to 255. -/
structure TransactionId where
  initiator : Initiator
  number : Fin 256
  deriving DecidableEq, Repr, Inhabited

/-- The message types, in the order of the alternatives of the message body. -/
inductive MsgType where
  | requestCapabilities
  | provideCapabilities
  | requestAssistanceData
  | provideAssistanceData
  | requestLocationInformation
  | provideLocationInformation
  | abort
  | error
  deriving DecidableEq, Repr, Inhabited

/-- The position of a message type in the body choice. -/
def MsgType.index : MsgType → Nat
  | .requestCapabilities => 0
  | .provideCapabilities => 1
  | .requestAssistanceData => 2
  | .provideAssistanceData => 3
  | .requestLocationInformation => 4
  | .provideLocationInformation => 5
  | .abort => 6
  | .error => 7

/-- The message type at a position of the body choice. -/
def MsgType.ofIndex? : Nat → Option MsgType
  | 0 => some .requestCapabilities
  | 1 => some .provideCapabilities
  | 2 => some .requestAssistanceData
  | 3 => some .provideAssistanceData
  | 4 => some .requestLocationInformation
  | 5 => some .provideLocationInformation
  | 6 => some .abort
  | 7 => some .error
  | _ => none

theorem MsgType.ofIndex_index (t : MsgType) : MsgType.ofIndex? t.index = some t := by
  cases t <;> rfl

/-- The acknowledgement field: a request to be acknowledged and the number of the message
being acknowledged. -/
structure Ack where
  requested : Bool
  indicator : Option (Fin 256) := none
  deriving DecidableEq, Repr, Inhabited

/-- The message body: the type and the value of the type specific structure. The structure may
be empty of information while the body is present. -/
structure Body where
  type : MsgType
  content : Val
  deriving Inhabited

/-- An LPP message. The body is optional, so that a message may only acknowledge another. -/
@[req "REQ-37355-4.1.4-001"]
structure Msg where
  transaction : Option TransactionId := none
  endTransaction : Bool := false
  sequenceNumber : Option (Fin 256) := none
  ack : Option Ack := none
  body : Option Body := none
  deriving Inhabited

/-! ## Mapping to PER values -/

def Initiator.toVal : Initiator → Val
  | .locationServer => .enum 0
  | .targetDevice => .enum 1

def TransactionId.toVal (t : TransactionId) : Val :=
  .seq [some t.initiator.toVal, some (.int t.number.val)] []

def Ack.toVal (a : Ack) : Val :=
  .seq [some (.bool a.requested), a.indicator.map (fun n => .int n.val)] []

/-- The body is the first alternative of `LPP-MessageBody`, then the message type. -/
def Body.toVal (b : Body) : Val := .choice 0 (.choice b.type.index b.content)

def Msg.toVal (m : Msg) : Val :=
  .seq [m.transaction.map TransactionId.toVal, some (.bool m.endTransaction),
    m.sequenceNumber.map (fun n => .int n.val), m.ack.map Ack.toVal, m.body.map Body.toVal] []

def seqNumOf (v : Val) : Option (Fin 256) :=
  match v with
  | .int i => if h : i.toNat < 256 ∧ (i.toNat : Int) = i then some ⟨i.toNat, h.1⟩ else none
  | _ => none

def Initiator.ofVal : Val → Option Initiator
  | .enum 0 => some .locationServer
  | .enum 1 => some .targetDevice
  | _ => none

def TransactionId.ofVal : Val → Option TransactionId
  | .seq [some i, some n] _ =>
    match Initiator.ofVal i, seqNumOf n with
    | some i, some n => some ⟨i, n⟩
    | _, _ => none
  | _ => none

def Ack.ofVal : Val → Option Ack
  | .seq [some (.bool r), none] _ => some ⟨r, none⟩
  | .seq [some (.bool r), some n] _ => (seqNumOf n).map fun n => ⟨r, some n⟩
  | _ => none

def Body.ofVal : Val → Option Body
  | .choice 0 (.choice k c) => (MsgType.ofIndex? k).map fun t => ⟨t, c⟩
  | _ => none

/-- An optional component: absent stays absent, present must decode. -/
def optOf {α : Type} (f : Val → Option α) : Option Val → Option (Option α)
  | none => some none
  | some v => (f v).map some

def Msg.ofVal : Val → Option Msg
  | .seq [t, some (.bool e), s, a, b] _ =>
    match optOf TransactionId.ofVal t, optOf seqNumOf s, optOf Ack.ofVal a, optOf Body.ofVal b with
    | some t, some s, some a, some b => some ⟨t, e, s, a, b⟩
    | _, _, _, _ => none
  | _ => none

theorem seqNumOf_int (n : Fin 256) : seqNumOf (.int n.val) = some n := by
  simp [seqNumOf]

theorem TransactionId.ofVal_toVal (t : TransactionId) :
    TransactionId.ofVal t.toVal = some t := by
  obtain ⟨i, n⟩ := t
  cases i <;>
    simp [TransactionId.toVal, TransactionId.ofVal, Initiator.toVal, Initiator.ofVal, seqNumOf_int]

theorem Ack.ofVal_toVal (a : Ack) : Ack.ofVal a.toVal = some a := by
  obtain ⟨r, i⟩ := a
  cases i <;> simp [Ack.toVal, Ack.ofVal, seqNumOf_int]

theorem Body.ofVal_toVal (b : Body) : Body.ofVal b.toVal = some b := by
  simp [Body.toVal, Body.ofVal, MsgType.ofIndex_index]

theorem optOf_map {α : Type} {f : Val → Option α} {g : α → Val} (h : ∀ a, f (g a) = some a)
    (x : Option α) : optOf f (x.map g) = some x := by
  cases x <;> simp [optOf, h]

/-- Reading back the value of a message gives the message. -/
theorem Msg.ofVal_toVal (m : Msg) : Msg.ofVal m.toVal = some m := by
  obtain ⟨t, e, s, a, b⟩ := m
  have hs : optOf seqNumOf (s.map fun n : Fin 256 => Val.int n.val) = some s :=
    optOf_map seqNumOf_int s
  simp [Msg.toVal, Msg.ofVal, optOf_map TransactionId.ofVal_toVal,
    optOf_map Ack.ofVal_toVal, optOf_map Body.ofVal_toVal, hs]

/-- LPP uses unaligned PER: what a receiver decodes from the octets of a sent message is that
message, for every schema, nesting budget and type under which the message encodes. -/
theorem transfer (env : Env) (fuel : Nat) (ty : Ty) (m : Msg) (os : List UInt8)
    (h : PER.encodeBytes env false fuel ty m.toVal = some os) :
    (PER.decodeBytes env false fuel ty os).bind Msg.ofVal = some m := by
  rw [PER.roundTrip_bytes env false fuel ty m.toVal os h]
  exact Msg.ofVal_toVal m

end FiveGLean.TS37355
