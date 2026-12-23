/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29244.Header
import FiveGLean.TS29244.Ie.Part1
import FiveGLean.TS29244.Ie.Part2
import FiveGLean.TS29244.Ie.Part3
import FiveGLean.TS29244.Ie.Part4
import FiveGLean.Interop.Check

/-!
# Replaying the N4 (PFCP) messages of a capture

Every message is decoded with `TS29244`, down to the IEs nested in grouped IEs, and encoded
again to the same octets. The IEs that carry the tunnel endpoints, the UE address and the QoS
flow identifiers are read with their typed layouts.
-/

namespace FiveGLean.Interop.N4

open FiveGLean.TS29244 FiveGLean.TS29244.Ie

/-- The grouped IE types that are expanded (TS 29.244 Table 8.1.2-1). -/
def isGrouped (k : Nat) : Bool :=
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 51, 54, 58, 59, 68, 77, 78, 79,
    80, 83, 85, 86, 87, 99, 102, 105, 118, 127, 128, 129, 130, 132, 143, 147, 165, 166, 167, 168,
    169, 175, 176, 183, 187, 188, 189, 190, 195, 199, 200, 201, 203, 205, 211, 212, 213, 214,
    216, 218, 220, 221, 225, 226, 227, 233, 238, 239, 240, 242, 247, 252, 254, 255, 256, 261,
    263, 264, 267, 270, 271, 272, 276, 277, 279, 290, 295, 300, 301, 302, 303, 304, 310, 311,
    315, 316, 323, 324, 331, 334, 340, 341, 355, 356, 361, 362, 363, 378, 383, 386, 397, 399,
    400, 401].contains k

/-- The typed layouts that are checked. -/
def typedDefs : List IeDef := [fTeid, outerHeaderCreation, ueIpAddress, qfi, pdrId, farId]

/-- A leaf IE, with the types of the grouped IEs that contain it (outermost first). -/
structure Leaf where
  path : List Nat
  ie : IE

/-- The leaves of an IE tree. -/
def leaves (path : List Nat) : NestedIE → List Leaf
  | .leaf kind enterprise content => [⟨path, { kind, content, enterprise }⟩]
  | .group kind _ children => leavesList (path ++ [kind]) children
where
  leavesList (path : List Nat) : List NestedIE → List Leaf
    | [] => []
    | c :: cs => leaves path c ++ leavesList path cs

/-- A decoded PFCP message. -/
structure Message where
  msgType : Nat
  seid : Option Nat
  leaves : List Leaf

/-- The typed value of a leaf IE under a layout of the same type: decoded, and encoded back to
the same octets. -/
def typed (d : IeDef) (ie : IE) : Option Env :=
  match d.decode ie with
  | some vs => if (d.encode vs).content == ie.content then some vs else none
  | none => none

/-- Decode one UDP payload of N4. -/
def decode (packet : Nat) (os : List UInt8) : Option Message × List Check :=
  match decodeRawMessage os with
  | none => (none, [⟨"n4.decode", packet, false, "header"⟩])
  | some (raw, rest) =>
    match decodeNestedIEs isGrouped raw.body with
    | none => (none, [⟨"n4.decode", packet, false, "IEs"⟩])
    | some ies =>
      let ls := ies.flatMap (leaves [])
      let typedChecks := ls.filterMap fun l =>
        (typedDefs.find? (·.type == l.ie.kind)).map fun d =>
          (⟨"n4.ie-typed", packet, (typed d l.ie).isSome, s!"IE type {l.ie.kind}"⟩ : Check)
      (some ⟨raw.header.messageType, raw.header.seid, ls⟩,
        [⟨"n4.decode", packet, true, ""⟩,
         ⟨"n4.reencode", packet, raw.encode ++ rest == os, "header"⟩,
         ⟨"n4.ie-reencode", packet, NestedIE.encodeList ies == raw.body, "IEs"⟩] ++ typedChecks)

/-- The big-endian value of the octets of a typed field. -/
def numOf : Ie.Val → Option Nat
  | .num n => some n
  | .bytes b => some (b.foldl (fun a x => a * 256 + x.toNat) 0)
  | .items _ => none

/-- The leaves of type `kind` whose enclosing grouped IEs include `group`. -/
def Message.under (m : Message) (group kind : Nat) : List IE :=
  (m.leaves.filter fun l => l.path.contains group && l.ie.kind == kind).map (·.ie)

/-- The TEID and IPv4 address of an F-TEID: fields 1 and 2 of the layout. -/
def fTeidOf (ie : IE) : Option (Nat × List UInt8) :=
  match typed fTeid ie with
  | some vs => match vs[1]?.join >>= numOf, (vs[2]?.join : Option Ie.Val) with
    | some teid, some (.bytes a) => some (teid, a)
    | _, _ => none
  | none => none

/-- The TEID and IPv4 address of an Outer Header Creation: fields 2 and 3 of the layout. -/
def outerHeaderOf (ie : IE) : Option (Nat × List UInt8) :=
  match typed outerHeaderCreation ie with
  | some vs => match vs[2]?.join >>= numOf, (vs[3]?.join : Option Ie.Val) with
    | some teid, some (.bytes a) => some (teid, a)
    | _, _ => none
  | none => none

/-- The IPv4 address of a UE IP Address IE: field 1 of the layout. -/
def ueIpOf (ie : IE) : Option (List UInt8) :=
  match typed ueIpAddress ie with
  | some vs => match (vs[1]?.join : Option Ie.Val) with
    | some (.bytes a) => some a
    | _ => none
  | none => none

end FiveGLean.Interop.N4
