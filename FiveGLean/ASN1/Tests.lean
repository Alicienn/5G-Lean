/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.ASN1.PER

/-!
# Test vectors for the generic PER codec

Expected encodings were computed with pycrate 0.7 (an independent ASN.1
toolchain) from an ASN.1 module whose types are mirrored by `ty` below. Each
vector gives the hexadecimal ALIGNED and UNALIGNED encodings (only the first 20
octets for long values) and their lengths in octets. Every vector is also
decoded back.
-/

namespace FiveGLean.ASN1.PER.Tests

open FiveGLean.ASN1

/-- The test schema, mirroring the ASN.1 module used to compute the vectors. -/
def ty : String → Ty
  | "I1" => .intRange 0 7
  | "I2" => .intRange (-5) 1000
  | "I3" => .intRange 0 65535
  | "I4" => .intRange 0 4294967295
  | "I5" => .int
  | "I6" => .integer { lb := some 10 }
  | "I7" => .integer { lb := some 0, ub := some 15, ext := true }
  | "I8" => .intRange 0 256
  | "E1" => .enumerated ["a", "b", "c"] none
  | "E2" => .enumerated ["a", "b"] (some ["c", "d"])
  | "B1" => .bitString { lb := 4, ub := some 4 }
  | "B2" => .bitString { lb := 20, ub := some 20 }
  | "B3" => .bitString { lb := 1, ub := some 160 }
  | "B4" => .bitString {}
  | "O1" => .octetString { lb := 2, ub := some 2 }
  | "O2" => .octetString { lb := 3, ub := some 3 }
  | "O3" => .octetString {}
  | "O4" => .octetString { ub := some 255, ext := true }
  | "P1" => .str .printable { lb := 1, ub := some 150 }
  | "V1" => .str .visible
  | "N1" => .str .numeric { lb := 3, ub := some 3 }
  | "IA" => .str .ia5 { lb := 1, ub := some 4 }
  | "U1" => .utf8String
  | "S1" => .sequence [("a", .boolean, .mandatory), ("b", .intRange 0 3, .optional),
      ("c", .octetString { ub := some 4 }, .optional)] none
  | "S2" => .sequence [("a", .intRange 0 255, .mandatory)]
      (some [.single "b" .boolean .optional,
             .group [("c", .intRange 0 7, .mandatory), ("d", .boolean, .optional)]])
  | "L1" => .sequenceOf (.intRange 0 255) { lb := 1, ub := some 8 }
  | "L2" => .sequenceOf .boolean {}
  | "C1" => .choice [("a", .null), ("b", .intRange 0 10), ("c", .boolean)] none
  | "C2" => .choice [("a", .null), ("b", .boolean)]
      (some [("c", .intRange 0 10), ("d", .octetString {})])
  | _ => .null

/-- Lower-case hexadecimal. -/
def hex (os : List UInt8) : String :=
  String.join (os.map fun o =>
    let d := fun (n : Nat) => if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)
    String.ofList [d (o.toNat / 16), d (o.toNat % 16)])

/-- (type, value, APER hex prefix, APER length, UPER hex prefix, UPER length). -/
def vectors : List (String × Val × String × Nat × String × Nat) := [
  ("I1", Val.int 5, "a0", 1, "a0", 1),
  ("I2", Val.int (-5), "0000", 2, "0000", 2),
  ("I2", Val.int 1000, "03ed", 2, "fb40", 2),
  ("I3", Val.int 300, "012c", 2, "012c", 2),
  ("I4", Val.int 70000, "80011170", 4, "00011170", 4),
  ("I4", Val.int 0, "0000", 2, "00000000", 4),
  ("I5", Val.int 0, "0100", 2, "0100", 2),
  ("I5", Val.int (-129), "02ff7f", 3, "02ff7f", 3),
  ("I5", Val.int 128, "020080", 3, "020080", 3),
  ("I6", Val.int 10, "0100", 2, "0100", 2),
  ("I6", Val.int 300, "020122", 3, "020122", 3),
  ("I7", Val.int 15, "78", 1, "78", 1),
  ("I7", Val.int 16, "800110", 3, "808800", 3),
  ("I7", Val.int (-1), "8001ff", 3, "80ff80", 3),
  ("I8", Val.int 256, "0100", 2, "8000", 2),
  ("E1", Val.enum 2, "80", 1, "80", 1),
  ("E2", Val.enum 1, "40", 1, "40", 1),
  ("E2", Val.enum 3, "81", 1, "81", 1),
  ("B1", Val.bits [true, false, true, false], "a0", 1, "a0", 1),
  ("B2", Val.bits (natBits 20 0xABCDE), "abcde0", 3, "abcde0", 3),
  ("B3", Val.bits [true, false, true], "02a0", 2, "02a0", 2),
  ("B3", Val.bits (List.replicate 160 true), "9fffffffffffffffffffffffffffffffffffffffff", 21, "9fffffffffffffffffffffffffffffffffffffffff", 21),
  ("B4", Val.bits [true, true], "02c0", 2, "02c0", 2),
  ("B4", Val.bits [], "00", 1, "00", 1),
  ("O1", Val.octets [0x12, 0x34], "1234", 2, "1234", 2),
  ("O2", Val.octets [0x12, 0x34, 0x56], "123456", 3, "123456", 3),
  ("O3", Val.octets [0xab], "01ab", 2, "01ab", 2),
  ("O3", Val.octets (List.replicate 200 0), "80c8000000000000000000000000000000000000", 202, "80c8000000000000000000000000000000000000", 202),
  ("O3", Val.octets (List.replicate 20000 0), "c100000000000000000000000000000000000000", 20003, "c100000000000000000000000000000000000000", 20003),
  ("O3", Val.octets (List.replicate 70000 0), "c400000000000000000000000000000000000000", 70003, "c400000000000000000000000000000000000000", 70003),
  ("O3", Val.octets (List.replicate 16384 0), "c100000000000000000000000000000000000000", 16386, "c100000000000000000000000000000000000000", 16386),
  ("O4", Val.octets [1, 2], "00020102", 4, "01008100", 4),
  ("O4", Val.octets (List.replicate 300 0), "80812c0000000000000000000000000000000000", 303, "c096000000000000000000000000000000000000", 303),
  ("P1", Val.chars ("Hello".toList.map Char.toNat), "0448656c6c6f", 6, "04919766cde0", 6),
  ("V1", Val.chars ("abc~".toList.map Char.toNat), "046162637e", 5, "04c38b1fe0", 5),
  ("N1", Val.chars ("1 9".toList.map Char.toNat), "20a0", 2, "20a0", 2),
  ("IA", Val.chars ("ab".toList.map Char.toNat), "406162", 3, "70e2", 2),
  ("U1", Val.octets ("h\u00e9".toUTF8.toList), "0368c3a9", 4, "0368c3a9", 4),
  ("S1", Val.seq [some (.bool true), none, none] [], "20", 1, "20", 1),
  ("S1", Val.seq [some (.bool false), some (.int 3), some (.octets [1])] [], "d901", 2, "d901", 2),
  ("S2", Val.seq [some (.int 7)] [], "0007", 2, "0380", 2),
  ("S2", Val.seq [some (.int 7)] [some (.bool true), none], "800703000180", 6, "8381806000", 5),
  ("S2", Val.seq [some (.int 7)] [none, some (.seq [some (.int 5), some (.bool false)] [])], "8007028001d0", 6, "8381407400", 5),
  ("L1", Val.seqOf [.int 1, .int 2, .int 255], "400102ff", 4, "40205fe0", 4),
  ("L2", Val.seqOf [.bool true, .bool false, .bool true], "03a0", 2, "03a0", 2),
  ("C1", Val.choice 1 (.int 10), "68", 1, "68", 1),
  ("C1", Val.choice 0 .null, "00", 1, "00", 1),
  ("C2", Val.choice 1 (.bool true), "60", 1, "60", 1),
  ("C2", Val.choice 2 (.int 4), "800140", 3, "800140", 3),
  ("C2", Val.choice 3 (.octets [0xff]), "810201ff", 4, "810201ff", 4)
]

/-- Whether one vector passes for one variant: the encoding matches and decodes
back to a value that re-encodes identically. -/
def check (al : Bool) (t : Ty) (v : Val) (h : String) (n : Nat) : Bool :=
  match encodeBytes {} al defaultFuel t v with
  | none => false
  | some os =>
    (hex os).take h.length == h && os.length == n &&
    (match decodeBytes {} al defaultFuel t os with
     | some v' => encodeBytes {} al defaultFuel t v' == some os
     | none => false)

/-- The vectors that fail. -/
def failures : List (String × Bool) :=
  vectors.foldr (fun (name, v, ha, na, hu, nu) acc =>
    (if check true (ty name) v ha na then [] else [(name, true)]) ++
    (if check false (ty name) v hu nu then [] else [(name, false)]) ++ acc) []

#guard failures == []

end FiveGLean.ASN1.PER.Tests
