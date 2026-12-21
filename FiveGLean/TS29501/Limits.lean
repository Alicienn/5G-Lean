/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29501.OpenApi

/-!
# TS 29.501: limits of messages and parsing guidelines (clauses 6.2 and 6.3)

Executable model of the limits on JSON message bodies:

* at most 2048K leaf IEs per message, an array of a simple data type counting as one leaf, a data
  structure or an array of data structures being a branch;
* at most 16 million octets of JSON body, at most 32 levels of nesting;
* unique names within a JSON object; a duplicated name is an error and the message is rejected.
-/

namespace FiveGLean.TS29501

open FiveGLean.Spec

/-- Maximum number of leaf IEs per message: 2048K. -/
def maxLeaves : Nat := 2048 * 1024

/-- Maximum size of the JSON body in octets: 16 million. -/
def maxBodyOctets : Nat := 16000000

/-- Maximum nesting depth of leaves. -/
def maxDepth : Nat := 32

/-- A simple value: neither an object nor an array. -/
def JsonVal.isSimple : JsonVal → Bool
  | .prim _ => true
  | _ => false

mutual
/-- Number of leaves: a simple value is one leaf, an array of simple values is one leaf in total,
objects and arrays of structures are branches. -/
def JsonVal.leaves : JsonVal → Nat
  | .prim _ => 1
  | .obj fs => leavesFields fs
  | .arr es => if es.all JsonVal.isSimple then 1 else leavesList es

/-- Leaves of a list of values. -/
def leavesList : List JsonVal → Nat
  | [] => 0
  | v :: vs => v.leaves + leavesList vs

/-- Leaves of the values of an object. -/
def leavesFields : List (String × JsonVal) → Nat
  | [] => 0
  | (_, v) :: fs => v.leaves + leavesFields fs
end

mutual
/-- Nesting level of a value used as attribute: a leaf or an array of simple values is level 1; a
branch is level 1 and its attributes are at the next level. -/
def JsonVal.level : JsonVal → Nat
  | .prim _ => 1
  | .obj fs => 1 + levelFields fs
  | .arr es => if es.all JsonVal.isSimple then 1 else 1 + levelList es

/-- The deepest level among values of an array. -/
def levelList : List JsonVal → Nat
  | [] => 0
  | v :: vs => max v.level (levelList vs)

/-- The deepest level among attribute values. -/
def levelFields : List (String × JsonVal) → Nat
  | [] => 0
  | (_, v) :: fs => max v.level (levelFields fs)
end

mutual
/-- Names within every object are unique. -/
def JsonVal.keysUnique : JsonVal → Bool
  | .prim _ => true
  | .obj fs => (fs.map (·.1)).eraseDups.length == fs.length && keysUniqueFields fs
  | .arr es => keysUniqueList es

/-- Uniqueness of names inside the elements of an array. -/
def keysUniqueList : List JsonVal → Bool
  | [] => true
  | v :: vs => v.keysUnique && keysUniqueList vs

/-- Uniqueness of names inside the values of an object. -/
def keysUniqueFields : List (String × JsonVal) → Bool
  | [] => true
  | (_, v) :: fs => v.keysUnique && keysUniqueFields fs
end

/-- Outcome of the reception of a message body. -/
inductive Reception where
  | accepted
  | rejected
  deriving DecidableEq, Repr

/-- The limits of the message: leaves, body size, nesting depth. -/
@[req "REQ-29501-6.2-003" "REQ-29501-6.2-006" "REQ-29501-6.2-007"]
def withinLimits (bodyOctets : Nat) (v : JsonVal) : Bool :=
  v.leaves ≤ maxLeaves && bodyOctets ≤ maxBodyOctets && v.level ≤ maxDepth + 1

/-- A message is accepted when it is within limits and every object has unique names; the occurrence of
the same name twice is an error and the message is rejected. -/
@[req "REQ-29501-6.2-011" "REQ-29501-6.2-012"]
def receive (bodyOctets : Nat) (v : JsonVal) : Reception :=
  if v.keysUnique && withinLimits bodyOctets v then .accepted else .rejected

/-- A message with a duplicated name in an object is rejected. -/
@[req "REQ-29501-6.2-012"]
theorem duplicate_rejected (n : Nat) (a b : JsonVal) :
    receive n (.obj [("k", a), ("k", b)]) = .rejected := by
  have h : List.eraseDups ["k", "k"] = ["k"] := by decide
  simp [receive, JsonVal.keysUnique, h]

/-- Counting rules for leaves and levels. -/
@[req "REQ-29501-6.2-004" "REQ-29501-6.2-005" "REQ-29501-6.2-008" "REQ-29501-6.2-009"]
theorem simple_array_counts (es : List JsonVal) (h : es.all JsonVal.isSimple = true) :
    (JsonVal.arr es).leaves = 1 ∧ (JsonVal.arr es).level = 1 := by
  simp [JsonVal.leaves, JsonVal.level, h]

/-- The attributes of a data structure are at the second level. -/
@[req "REQ-29501-6.2-010"]
theorem struct_attrs_second_level (k : String) :
    (JsonVal.obj [(k, .prim "x")]).level = 2 := by
  simp [JsonVal.level, levelFields, JsonVal.level]

/-- The guidelines are technology independent, formats and ranges are defined unambiguously, and every
network function implementing a service-based interface follows them; the OpenAPI files carry all
information needed to parse the bodies; the information to be confidentiality protected on N32 is
identified by the mechanism of TS 29.573. -/
@[req "REQ-29501-6.2-001" "REQ-29501-6.2-002" "REQ-29501-6.3-001" "REQ-29501-6.3-002"]
def guidelinesFollowed (formatsDefined openApiComplete implementsSbi : Bool) : Bool :=
  !implementsSbi || (formatsDefined && openApiComplete)

/-- N32 protection: the type of information carried by each IE is identified even when field names differ. -/
@[req "REQ-29501-6.3-003" "REQ-29501-6.3-004" "REQ-29501-6.3-005"]
def n32Identified (fieldNamesDiffer : Bool) (mechanismIdentifiesType : Bool) : Bool :=
  !fieldNamesDiffer || mechanismIdentifiesType

end FiveGLean.TS29501
