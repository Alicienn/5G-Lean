/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23040.Network

/-!
# TS 23.040: services built on the short message (clauses 3.7, 3.8, 6, 7 and annex K)

E-mail interworking text formats, textual concatenation, subaddressing, the responsibility
of the SC and MS for a message, more messages to send, and the choice between SMS over NAS
and SMS over SGs in the 5G system.
-/

namespace FiveGLean.TS23040.Apps

open FiveGLean.Spec FiveGLean.TS23040

/-! ## Subaddressing (clause 6.2.1) -/

/-- Semi-octet of `#` in a TP-DA. -/
def hash : Nat := 11

/-- The digits before the first `#` route the message; the rest, the `#` included, is the
subaddress. An alphanumeric address has none. -/
@[req "REQ-23040-6.2.1-002" "REQ-23040-6.2.1-003" "REQ-23040-6.2.1-004"]
def splitSubaddress (alphanumeric : Bool) (digits : List Nat) : List Nat × List Nat :=
  if alphanumeric then (digits, [])
  else (digits.takeWhile (· != hash), digits.dropWhile (· != hash))

theorem splitSubaddress_append (a : Bool) (d : List Nat) :
    (splitSubaddress a d).1 ++ (splitSubaddress a d).2 = d := by
  cases a <;> simp [splitSubaddress]

/-- The TP-OA of the delivered message: the originator number followed by the same
subaddress digits. -/
@[req "REQ-23040-6.2.1-001" "REQ-23040-6.2.1-005"]
def originatorWithSubaddress (originator destination : List Nat) : List Nat :=
  originator ++ (splitSubaddress false destination).2

/-! ## E-mail interworking (clause 3.8) -/

/-- A subject, between round brackets or between `##` marks. -/
inductive Subject where
  | brackets (text : List Char)
  | marks (text : List Char)
  deriving DecidableEq, Repr

def Subject.text : Subject → List Char
  | .brackets t => t
  | .marks t => t

/-- Both forms of subject are understood. -/
@[req "REQ-23040-3.8.2.1-001" "REQ-23040-3.8.2.1-002"]
def readSubject : List Char → Option (Subject × List Char)
  | '(' :: r =>
    match r.span (· != ')') with
    | (t, ')' :: rest) => some (.brackets t, rest)
    | _ => none
  | '#' :: '#' :: r =>
    match r.span (· != '#') with
    | (t, '#' :: rest) => some (.marks t, rest)
    | _ => none
  | _ => none

/-- A mobile originated message may start with a control flag `#X#` for the gateway. -/
@[req "REQ-23040-3.8.2.3-001" "REQ-23040-3.8.2.3-002"]
def readControlFlag : List Char → Option Char × List Char
  | '#' :: c :: '#' :: r => if c != '#' then (some c, r) else (none, '#' :: c :: '#' :: r)
  | l => (none, l)

/-- Several recipients are separated by commas; a gateway without support for them rejects
the whole message. -/
@[req "REQ-23040-3.8.1-002" "REQ-23040-3.8.1-003"]
def recipients (supportsMultiple : Bool) (field : List Char) : Option (List (List Char)) :=
  let parts := field.splitOn ','
  if parts.length ≤ 1 || supportsMultiple then some parts else none

/-- An address may be given with a real name, the angle brackets being part of what is
sent. -/
@[req "REQ-23040-3.8.1-001" "REQ-23040-3.8.2.2-001"]
def addressField (name : Option (List Char)) (address : List Char) : List Char :=
  match name with
  | some n => n ++ ' ' :: '<' :: address ++ ['>']
  | none => address

/-- Extra spaces around a field are accepted, but never inserted inside the address. -/
@[req "REQ-23040-3.8-004" "REQ-23040-3.8-005" "REQ-23040-3.8.2-001"]
def trimSpaces (l : List Char) : List Char :=
  ((l.dropWhile (· == ' ')).reverse.dropWhile (· == ' ')).reverse

/-- The characters that are hard to type may be replaced: `@` by `*` and `_` by `$`. -/
@[req "REQ-23040-3.8.4-001" "REQ-23040-3.8.4-002" "REQ-23040-3.8.4-003"]
def readAlternative (c : Char) : Char :=
  if c = '*' then '@' else if c = '$' then '_' else c

/-! ## Textual concatenation (clause 3.8.3) -/

/-- The parts of a message without the concatenation header: the first ends with `+`, the
middle ones start and end with `+`, the last starts with `+`. -/
def markLater : List (List Char) → List (List Char)
  | [] => []
  | [p] => ['+' :: p]
  | p :: l => ('+' :: p ++ ['+']) :: markLater l

@[req "REQ-23040-3.8.3-001" "REQ-23040-3.8-002" "REQ-23040-3.8-003"]
def markParts : List (List Char) → List (List Char)
  | [] => []
  | [p] => [p]
  | p :: l => (p ++ ['+']) :: markLater l

def unmarkLater : List (List Char) → List Char
  | [] => []
  | [p] => p.drop 1
  | p :: l => (p.drop 1).dropLast ++ unmarkLater l

/-- Rebuilds the text from the parts received in order; lost or reordered messages cannot
be detected, so the header based mechanism is preferred. -/
@[req "REQ-23040-3.8.3-002"]
def joinParts : List (List Char) → List Char
  | [] => []
  | [p] => p
  | p :: l => p.dropLast ++ unmarkLater l

theorem unmarkLater_markLater (l : List (List Char)) : unmarkLater (markLater l) = l.flatten := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    cases l with
    | nil => simp [markLater, unmarkLater]
    | cons q l =>
      have hne : markLater (q :: l) ≠ [] := by cases l <;> simp [markLater]
      obtain ⟨x, r, hx⟩ := List.exists_cons_of_ne_nil hne
      rw [markLater, hx, unmarkLater, ← hx, ih]
      · simp
      · simp
      · simp

theorem joinParts_markParts (l : List (List Char)) : joinParts (markParts l) = l.flatten := by
  cases l with
  | nil => rfl
  | cons p l =>
    cases l with
    | nil => simp [markParts, joinParts]
    | cons q l =>
      have hne : markLater (q :: l) ≠ [] := by cases l <;> simp [markLater]
      obtain ⟨x, r, hx⟩ := List.exists_cons_of_ne_nil hne
      rw [markParts, hx, joinParts, ← hx, unmarkLater_markLater]
      · simp
      · simp
      · simp

/-! ## Responsibility for a message (clauses 6.1 and 7.1) -/

/-- The SC is responsible for a message until the report arrives or the validity period
expires, the MS until the report arrives or a timer expires. -/
@[req "REQ-23040-6.1-001" "REQ-23040-7.1-001" "REQ-23040-3.2.1-001"]
def stillResponsible (reportReceived expired : Bool) : Bool := !reportReceived && !expired

/-- With more messages to send the serving MSC keeps the connection to the mobile until all
are transferred. -/
@[req "REQ-23040-3.7-001"]
def keepConnection (moreMessages : Bool) (waiting : Nat) : Bool := moreMessages && 0 < waiting

/-! ## The 5G system and the other access domains (annexes I, J and K) -/

/-- The node terminating the short message relay for each system: the MSC and VLR roles are
played by the SMSF in the 5G system and by the MME in EPS. -/
inductive Domain where
  | gsmUmts
  | eps
  | fiveGs
  deriving DecidableEq, Repr

inductive NodeRole where
  | msc
  | mme
  | smsf
  deriving DecidableEq, Repr

@[req "REQ-23040-K.1-001" "REQ-23040-K.1-002" "REQ-23040-I.1-001" "REQ-23040-I.1-002"]
def roleOfMsc : Domain → NodeRole
  | .gsmUmts => .msc
  | .eps => .mme
  | .fiveGs => .smsf

/-- The transports of the service centre interfaces: MAP, or optionally Diameter or HTTP/2
service-based interfaces. -/
inductive Interface where
  | map
  | diameter
  | http2
  deriving DecidableEq, Repr

@[req "REQ-23040-K.1-003" "REQ-23040-K.1-004" "REQ-23040-J.1-001"]
def mayUse (d : Domain) (i : Interface) : Bool :=
  match d, i with
  | _, .map => true
  | .fiveGs, _ => true
  | _, .diameter => true
  | _, .http2 => false

/-- The ways of delivering to a mobile registered in both systems. -/
inductive MtPath where
  | nas5gs
  | sgsEps
  deriving DecidableEq, Repr

def other : MtPath → MtPath
  | .nas5gs => .sgsEps
  | .sgsEps => .nas5gs

/-- Local policy picks the path; after a failed delivery the other one may be tried once. -/
@[req "REQ-23040-K.2-001" "REQ-23040-K.2-002"]
def deliveryOrder (policy : MtPath) (firstFailed : Bool) : List MtPath :=
  if firstFailed then [policy, other policy] else [policy]

theorem deliveryOrder_distinct (p : MtPath) (f : Bool) : (deliveryOrder p f).Nodup := by
  cases p <;> cases f <;> decide

end FiveGLean.TS23040.Apps
