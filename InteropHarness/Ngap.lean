/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.ASN1.PER
import FiveGLean.Gen.ASN1
import FiveGLean.TS38413.Message
import FiveGLean.Interop.Check

/-!
# NGAP octets to the messages of the procedure machines

Decodes an NGAP-PDU with the generic PER codec and the schema generated from TS 38.413,
resolving every open type with the information object sets of the schema, and checks at every
level that the codec writes the same octets back. The result is the `TS38413.NgMsg` that the
procedure machines take.
-/

namespace InteropCheck

open FiveGLean.ASN1 FiveGLean.TS38413 FiveGLean.Interop

def ngapEnv : Env := FiveGLean.Gen.ASN1.TS38413.env

/-- The named type `name` of the NGAP schema. -/
def typeIndex (name : String) : Option Nat := ngapEnv.names.toList.findIdx? (· == name)

/-- The type that the open type inside `owner` holds for `key`. -/
def openType (owner : String) (key : Nat) : Option Nat :=
  (FiveGLean.Gen.ASN1.TS38413.openRows.find? fun r => r.1 == owner && r.2.1 == key).map (·.2.2)

def decodeAt (i : Nat) (os : List UInt8) : Option Val := PER.aperDecode ngapEnv (.ref i) os

def reencodes (i : Nat) (v : Val) (os : List UInt8) : Bool :=
  PER.aperEncode ngapEnv (.ref i) v == some os

/-- A decoded NGAP PDU. -/
structure Ngap where
  /-- ASN.1 name of the message type. -/
  name : String
  msg : NgMsg
  deriving Inhabited

def natOf : Val → Option Nat
  | .int i => if 0 ≤ i then some i.toNat else none
  | .enum n => some n
  | _ => none

def octetsOf : Val → Option (List UInt8)
  | .octets os => some os
  | .open os => some os
  | _ => none

/-- The root components of a SEQUENCE value. -/
def fields : Val → List (Option Val)
  | .seq root _ => root
  | _ => []

def field (v : Val) (i : Nat) : Option Val := ((fields v)[i]?).join

def items : Val → List Val
  | .seqOf xs => xs
  | _ => []

/-- The IEs `(id, criticality, contents)` of a protocol IE container. -/
def containerIes (v : Val) : List (Nat × Nat × List UInt8) :=
  (items v).filterMap fun ie => do
    let id ← field ie 0 >>= natOf
    let crit ← field ie 1 >>= natOf
    let os ← field ie 2 >>= octetsOf
    pure (id, crit, os)

def critOf : Nat → Criticality
  | 0 => .reject
  | 1 => .ignore
  | _ => .notify

/-- Decode the IEs of a message or transfer whose first component is its IE container. -/
def decodeIes (packet : Nat) (owner : String) (v : Val) :
    List NgIE × List Check :=
  let ies := containerIes ((field v 0).getD (.seqOf []))
  ies.foldl (fun (acc, checks) (id, crit, os) =>
    match openType owner id with
    | none => (acc, checks ++ [⟨"ngap.ie-known", packet, false, s!"{owner} IE {id}"⟩])
    | some i =>
      match decodeAt i os with
      | none => (acc, checks ++ [⟨"ngap.ie-decode", packet, false, s!"{owner} IE {id}"⟩])
      | some w =>
        (acc ++ [⟨id, critOf crit, w⟩],
         checks ++ [⟨"ngap.ie-reencode", packet, reencodes i w os,
           if reencodes i w os then "" else s!"{owner} IE {id}"⟩])) ([], [])

/-- Decode a transfer: an OCTET STRING that contains a named type. -/
def decodeTransfer (packet : Nat) (name : String) (os : List UInt8) : Option Val × List Check :=
  match typeIndex name with
  | none => (none, [⟨"ngap.transfer", packet, false, name⟩])
  | some i =>
    match decodeAt i os with
    | none => (none, [⟨"ngap.transfer", packet, false, name⟩])
    | some v => (some v, [⟨"ngap.transfer-reencode", packet, reencodes i v os,
        if reencodes i v os then "" else name⟩])

def outerNames : List String := ["InitiatingMessage", "SuccessfulOutcome", "UnsuccessfulOutcome"]

/-- Decode a whole NGAP PDU. -/
def decodeNgap (packet : Nat) (os : List UInt8) : Option Ngap × List Check :=
  let fail (what : String) : Option Ngap × List Check :=
    (none, [⟨"ngap.decode", packet, false, what⟩])
  match typeIndex "NGAP-PDU" with
  | none => fail "no NGAP-PDU type"
  | some pdu =>
    match decodeAt pdu os with
    | some (.choice k body) =>
      let code := (field body 0 >>= natOf).getD 1000
      match outerNames[k]?, field body 2 >>= octetsOf with
      | some outer, some inner =>
        match openType outer code with
        | none => fail s!"procedure code {code}"
        | some m =>
          match decodeAt m inner with
          | none => fail s!"message of procedure code {code}"
          | some v =>
            let name := ngapEnv.names[m]?.getD "?"
            let (ies, checks) := decodeIes packet name v
            let kind : MsgKind := match k with
              | 0 => .initiating
              | 1 => .successful
              | _ => .unsuccessful
            let checks := checks ++
              [⟨"ngap.message-reencode", packet, reencodes m v inner, name⟩,
               ⟨"ngap.pdu-reencode", packet, reencodes pdu (.choice k body) os, name⟩]
            match EP.all.find? (·.code == code) with
            | none => fail s!"unknown elementary procedure {code}"
            | some ep =>
              let ue (id : Nat) := (ies.find? (·.id == id)).bind (natOf ·.val)
              (some ⟨name, { ep, kind, amfUeId := ue 10, ranUeId := ue 85, ies }⟩, checks)
      | _, _ => fail "outer PDU"
    | _ => fail "not an NGAP-PDU"

end InteropCheck
