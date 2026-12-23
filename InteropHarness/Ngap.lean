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

/-- The generated schema of an application protocol, and the name of its checks. -/
structure Ap where
  env : Env
  openRows : Array (String × Nat × Nat)
  ieRows : Array (String × Nat × Nat × Nat)
  tag : String
  pdu : String

def ngapAp : Ap :=
  { env := FiveGLean.Gen.ASN1.TS38413.env, openRows := FiveGLean.Gen.ASN1.TS38413.openRows
    ieRows := FiveGLean.Gen.ASN1.TS38413.ieRows, tag := "ngap", pdu := "NGAP-PDU" }

def ngapEnv : Env := ngapAp.env

/-- The named type `name` of a schema. -/
def Ap.typeIndex (a : Ap) (name : String) : Option Nat := a.env.names.toList.findIdx? (· == name)

def Ap.typeName (a : Ap) (i : Nat) : String := a.env.names[i]?.getD "?"

/-- The type that the open type inside `owner` holds for `key`. -/
def Ap.openType (a : Ap) (owner : String) (key : Nat) : Option Nat :=
  (a.openRows.find? fun r => r.1 == owner && r.2.1 == key).map (·.2.2)

/-- The type of the IE `id` in the message or transfer `owner`. An IE written as
`OCTET STRING (CONTAINING ...)` has no named type, so it is an octet string. -/
def Ap.ieType (a : Ap) (owner : String) (id : Nat) : Option Ty :=
  match a.openType owner id with
  | some i => some (.ref i)
  | none =>
    if a.ieRows.any (fun r => r.1 == owner && r.2.1 == id) then some (.octetString {}) else none

def Ap.decodeAt (a : Ap) (i : Nat) (os : List UInt8) : Option Val :=
  PER.aperDecode a.env (.ref i) os

def Ap.reencodes (a : Ap) (i : Nat) (v : Val) (os : List UInt8) : Bool :=
  PER.aperEncode a.env (.ref i) v == some os

def typeIndex (name : String) : Option Nat := ngapAp.typeIndex name
def openType (owner : String) (key : Nat) : Option Nat := ngapAp.openType owner key
def ieType (owner : String) (id : Nat) : Option Ty := ngapAp.ieType owner id
def decodeAt (i : Nat) (os : List UInt8) : Option Val := ngapAp.decodeAt i os
def reencodes (i : Nat) (v : Val) (os : List UInt8) : Bool := ngapAp.reencodes i v os

def critOf : Nat → Criticality
  | 0 => .reject
  | 1 => .ignore
  | _ => .notify

/-- The alternative of NGAP-PDU that carries a message of kind `k`. -/
def outerOf : MsgKind → String
  | .initiating => "InitiatingMessage"
  | .successful => "SuccessfulOutcome"
  | .unsuccessful => "UnsuccessfulOutcome"

/-- The rows (IE id, criticality, presence) of the object set of the message type `name`. -/
def Ap.ieSet (a : Ap) (name : String) : List (Nat × Nat × Nat) :=
  (a.ieRows.toList.filter (·.1 == name)).map (·.2)

def ieSet (name : String) : List (Nat × Nat × Nat) := ngapAp.ieSet name

/-- What breaks the IE list `ies` (identifier and criticality) of the message `name` against its
object set: an IE that is not in the set, a criticality other than the specified one, IEs out of
the order of the set or repeated, a missing mandatory IE. -/
def Ap.ieErrors (a : Ap) (name : String) (ies : List (Nat × Criticality)) : List String :=
  let rows := a.ieSet name
  let row (id : Nat) := rows.findIdx? (·.1 == id)
  let unknown := ies.filterMap fun (id, _) =>
    if (row id).isNone then some s!"{name}: IE {id} is not in the object set" else none
  let crit := ies.filterMap fun (id, c) =>
    match rows.find? (·.1 == id) with
    | some (_, c', _) =>
      if c = critOf c' then none else some s!"{name}: criticality of IE {id}"
    | none => none
  let positions := ies.filterMap (row ·.1)
  let order := (positions.zip positions.tail).filterMap fun (x, y) =>
    if x < y then none
    else some s!"{name}: IE {(rows[y]?.map (·.1)).getD 0} after IE {(rows[x]?.map (·.1)).getD 0}"
  let missing := rows.filterMap fun (id, _, presence) =>
    if presence == 0 && !ies.any (·.1 == id) then some s!"{name}: mandatory IE {id} is missing"
    else none
  unknown ++ crit ++ order ++ missing

/-- What breaks TS 38.413 in the IE list of `m`, against the object set of its message
(clauses 9.4.1 and 10.3.6). -/
def structureErrors (m : NgMsg) : List String :=
  match openType (outerOf m.kind) m.ep.code with
  | none => [s!"no message for procedure code {m.ep.code}"]
  | some i => ngapAp.ieErrors (ngapAp.typeName i) (m.ies.map fun ie => (ie.id, ie.crit))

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

/-- Decode the IEs of a message or transfer whose first component is its IE container. -/
def Ap.decodeIes (a : Ap) (packet : Nat) (owner : String) (v : Val) : List NgIE × List Check :=
  let ies := containerIes ((field v 0).getD (.seqOf []))
  ies.foldl (fun (acc, checks) (id, crit, os) =>
    match a.ieType owner id with
    | none => (acc, checks ++ [⟨a.tag ++ ".ie-known", packet, false, s!"{owner} IE {id}"⟩])
    | some t =>
      match PER.aperDecode a.env t os with
      | none => (acc, checks ++ [⟨a.tag ++ ".ie-decode", packet, false, s!"{owner} IE {id}"⟩])
      | some w =>
        let same := PER.aperEncode a.env t w == some os
        (acc ++ [⟨id, critOf crit, w⟩],
         checks ++ [⟨a.tag ++ ".ie-reencode", packet, same,
           if same then "" else s!"{owner} IE {id}"⟩])) ([], [])

def decodeIes (packet : Nat) (owner : String) (v : Val) : List NgIE × List Check :=
  ngapAp.decodeIes packet owner v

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

/-- A decoded PDU of an application protocol, before any protocol-specific reading. -/
structure ApPdu where
  kind : MsgKind
  code : Nat
  /-- ASN.1 name of the message type. -/
  name : String
  ies : List NgIE
  checks : List Check

/-- Decode a whole PDU: every level decoded and written back to the same octets. -/
def Ap.decodePdu (a : Ap) (packet : Nat) (os : List UInt8) : Except Check ApPdu :=
  let fail (what : String) : Except Check ApPdu :=
    .error ⟨a.tag ++ ".decode", packet, false, what⟩
  match a.typeIndex a.pdu with
  | none => fail "no PDU type"
  | some pdu =>
    match a.decodeAt pdu os with
    | some (.choice k body) =>
      let code := (field body 0 >>= natOf).getD 1000
      match outerNames[k]?, field body 2 >>= octetsOf with
      | some outer, some inner =>
        match a.openType outer code with
        | none => fail s!"procedure code {code}"
        | some m =>
          match a.decodeAt m inner with
          | none => fail s!"message of procedure code {code}"
          | some v =>
            let name := a.typeName m
            let (ies, checks) := a.decodeIes packet name v
            let kind : MsgKind := match k with
              | 0 => .initiating
              | 1 => .successful
              | _ => .unsuccessful
            .ok { kind, code, name, ies, checks := checks ++
              [⟨a.tag ++ ".message-reencode", packet, a.reencodes m v inner, name⟩,
               ⟨a.tag ++ ".pdu-reencode", packet, a.reencodes pdu (.choice k body) os, name⟩] }
      | _, _ => fail "outer PDU"
    | _ => fail s!"not a {a.pdu}"

/-- Decode a whole NGAP PDU. -/
def decodeNgap (packet : Nat) (os : List UInt8) : Option Ngap × List Check :=
  match ngapAp.decodePdu packet os with
  | .error c => (none, [c])
  | .ok p =>
    match EP.all.find? (·.code == p.code) with
    | none => (none, [⟨"ngap.decode", packet, false, s!"unknown elementary procedure {p.code}"⟩])
    | some ep =>
      let ue (id : Nat) := (p.ies.find? (·.id == id)).bind (natOf ·.val)
      let msg : NgMsg := { ep, kind := p.kind, amfUeId := ue 10, ranUeId := ue 85, ies := p.ies }
      let errors := structureErrors msg
      (some ⟨p.name, msg⟩,
        p.checks ++ [⟨"ngap.ie-structure", packet, errors.isEmpty, "; ".intercalate errors⟩])

end InteropCheck
