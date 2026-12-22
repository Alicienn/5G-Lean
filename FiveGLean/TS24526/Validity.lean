/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24526.Ursp

/-!
# TS 24.526: well-formedness of a URSP

The sender-side constraints of clauses 4.2.1 and 5.2 (which the PCF has to respect) and the
receiver-side rules that say when a rule or a route selection descriptor is ignored.

Status: formalized. Level target: N3 + N4.
-/

namespace FiveGLean.TS24526

open FiveGLean.Core FiveGLean.Spec
open FiveGLean.TS24501.IE.Common2 (AccessType)

/-- The number of elements satisfying `p` is at most one. -/
def atMostOne {α : Type} (p : α → Bool) (l : List α) : Bool := (l.filter p).length ≤ 1

/-! ## Traffic descriptors -/

def TdComp.isMatchAll : TdComp → Bool
  | .matchAll => true
  | _ => false

/-- A rule is a default rule when its traffic descriptor is the match-all one. -/
def Rule.isDefault (r : Rule) : Bool := r.td.any TdComp.isMatchAll

/-- "match-all" is the only component of its traffic descriptor. -/
@[req "REQ-24526-5.2-008"]
def Rule.matchAllAlone (r : Rule) : Bool := !r.isDefault || r.td.all TdComp.isMatchAll

/-- "match-all" appears at most once among all traffic descriptors of the URSP. -/
@[req "REQ-24526-5.2-007"]
def matchAllOnce (u : List Rule) : Bool := atMostOne TdComp.isMatchAll (u.flatMap (·.td))

/-- The IP 3 tuple carries not both address families and not both port forms, and at least
one field. -/
@[req "REQ-24526-5.2-021" "REQ-24526-5.2-023" "REQ-24526-5.2-025"]
def IpTuple.valid (t : IpTuple) : Bool :=
  !(t.v4.isSome && t.v6.isSome) && !(t.port.isSome && t.range.isSome) &&
  (t.v4.isSome || t.v6.isSome || t.proto.isSome || t.port.isSome || t.range.isSome)

/-- A receiver ignores the whole rule when an IP 3 tuple breaks its constraints. -/
@[req "REQ-24526-5.2-022" "REQ-24526-5.2-024"]
def Rule.badTuple (r : Rule) : Bool :=
  r.td.any fun c => match c with
    | .ipTuple t => !t.valid
    | _ => false

/-- A receiver also ignores a rule with both a single port and a port range, or both a MAC
address and a MAC address range (notes 6 and 7 of table 5.2.1). -/
def Rule.conflicting (r : Rule) : Bool :=
  (r.td.any (·.typ == 0x50) && r.td.any (·.typ == 0x51)) ||
  (r.td.any (·.typ == 0x81) && r.td.any (·.typ == 0xA1))

/-- The components a receiver takes into account: a PIN ID excludes all others (note 8), a
connectivity group ID keeps only the IP and non-IP descriptors besides itself (note 13). -/
def Rule.effectiveTd (r : Rule) : List TdComp :=
  if r.td.any (·.typ == 0xA2) then r.td.filter (·.typ == 0xA2)
  else if r.td.any (·.typ == 0xA3) then
    r.td.filter fun c => (0x10 ≤ c.typ.toNat && c.typ.toNat ≤ 0x87) || c.typ == 0xA3
  else r.td

/-! ## Route selection descriptors -/

/-- True for a component of the given type identifier. -/
def Rsd.has (r : Rsd) (t : UInt8) : Bool := r.comps.any (·.typ == t)

/-- SSC mode, PDU session type, preferred access type and multi-access preference appear
at most once. -/
@[req "REQ-24526-5.2-062" "REQ-24526-5.2-068" "REQ-24526-5.2-071" "REQ-24526-5.2-073"]
def Rsd.singletonsA (r : Rsd) : Bool :=
  [0x01, 0x08, 0x10, 0x11].all fun t => atMostOne (·.typ == t) r.comps

/-- The offload indications and the multi-path preference appear at most once. -/
@[req "REQ-24526-5.2-075" "REQ-24526-5.2-080" "REQ-24526-5.2-088"]
def Rsd.singletonsB (r : Rsd) : Bool :=
  [0x20, 0x81, 0x84].all fun t => atMostOne (·.typ == t) r.comps

/-- A non-seamless offload or a relay offload indication is the only kind of component of
its descriptor, and the multi-path preference excludes the relay offload indication. -/
@[req "REQ-24526-5.2-076" "REQ-24526-5.2-081" "REQ-24526-5.2-089"]
def Rsd.exclusive (r : Rsd) : Bool :=
  (!r.has 0x20 || r.comps.all (·.typ == 0x20)) &&
  (!r.has 0x81 || r.comps.all (·.typ == 0x81)) &&
  !(r.has 0x84 && r.has 0x81)

/-- Traffic may use a 5G ProSe layer-3 relay outside a PDU session only when the descriptor
has the relay offload indication or the multi-path preference. -/
@[req "REQ-24526-5.2-082" "REQ-24526-5.2-090"]
def Rsd.mayUseRelay (r : Rsd) : Bool := r.has 0x81 || r.has 0x84

/-- A receiver ignores a descriptor combining a redundancy parameter with non-3GPP access
or multi-access (note 5); the multi-access preference overrides the preferred access type
(note 2). -/
def Rsd.ignored (r : Rsd) : Bool :=
  (r.has 0x82 || r.has 0x83) &&
  (r.has 0x11 || r.comps.any fun c => match c with
    | .accessType .nonThreeGpp => true
    | _ => false)

/-- The preferred access type that applies. -/
def Rsd.access (r : Rsd) : Option AccessType :=
  if r.has 0x11 then none
  else r.comps.findSome? fun c => match c with
    | .accessType a => some a
    | _ => none

/-! ## The whole URSP -/

/-- At most one default rule, which contains a match-all descriptor. -/
@[req "REQ-24526-4.2.1-001"]
def oneDefault (u : List Rule) : Bool := atMostOne Rule.isDefault u

/-- Every non-default rule has a lower precedence value than the default rule. -/
@[req "REQ-24526-4.2.1-002"]
def defaultLast (u : List Rule) : Bool :=
  u.all fun d => !d.isDefault || u.all fun r => r.isDefault || r.precedence.toNat < d.precedence.toNat

/-- No two rules have the same precedence value. -/
@[req "REQ-24526-5.2-002"]
def precedencesDistinct (u : List Rule) : Bool := decide (u.map (·.precedence)).Nodup

/-- The constraints on a URSP sent by the network. -/
def validUrsp (u : List Rule) : Bool :=
  oneDefault u && defaultLast u && precedencesDistinct u && matchAllOnce u &&
  u.all (fun r => r.matchAllAlone && !r.badTuple && !r.conflicting &&
    r.rsds.all fun d => d.singletonsA && d.singletonsB && d.exclusive)

end FiveGLean.TS24526
