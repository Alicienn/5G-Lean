/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/

/-!
# ASN.1 schemas as Lean data (deep embedding)

The 3GPP protocols RRC (TS 38.331, unaligned PER) and NGAP, F1AP, E1AP, XnAP
(TS 38.413, 38.473, 38.463, 38.423, aligned PER) are specified in ASN.1
(ITU-T X.680). Instead of generating one codec and one proof per ASN.1 type,
this library represents every ASN.1 type as a value of the inductive type `Ty`
and every abstract value as a value of the inductive type `Val`. A single
generic PER codec (ITU-T X.691), defined in `FiveGLean.ASN1.PER`, works for
every schema and is proved correct once.

A `Ty` is the *PER-visible* view of an ASN.1 type: the schema generator
(`tools/asn1_to_lean.py`) resolves the effective constraints of X.691
clause 10.3 (size, value range, permitted alphabet, extensibility), table
constraints, parameterization and tagging before emitting a `Ty`. Tags do not
appear because PER does not encode them (X.691 clause 8.2).

Recursion between types goes through `Ty.ref i`, an index into an `Env`
(an array of types). The codec consumes fuel at every nesting level, so the
correctness theorem holds for every environment, including recursive ones.

This file is the contract between the hand-written codec and the schema
generator. Constructors may be added later; existing constructors keep their
meaning.
-/

namespace FiveGLean.ASN1

/-- An abstract ASN.1 value, independent of any schema.

Encoding conventions:
* `int` holds INTEGER values; `enum i` holds the index of an ENUMERATED value
  in the order of X.691 clause 14 (root values sorted by their numeric value,
  then extension values in definition order). An index beyond the known
  extension values is an unknown extension value received from a peer.
* `bits` is a BIT STRING, first bit first; `octets` is an OCTET STRING, an
  UTF8String (its UTF-8 bytes) or the content of an open type (`open`).
* `chars` is a known-multiplier character string (IA5String, PrintableString,
  VisibleString, NumericString, BMPString, UniversalString) as a list of
  character code points.
* `seq root ext` is a SEQUENCE (or SET in canonical order): one entry per root
  component (`none` = absent OPTIONAL or DEFAULT component), then one entry per
  extension addition present in the encoding, up to the length of the
  extension bitmap. An extension group is a `seq` of its components with
  `ext = []`. Additions unknown to the schema are kept as `open` bytes so that
  re-encoding is exact.
* `seqOf` is a SEQUENCE OF or SET OF value.
* `choice i v`: alternative number `i` (root alternatives first, in canonical
  order, then extension alternatives); an unknown extension alternative carries
  `open` bytes.
* `open bytes` is the raw content of an open type (X.691 clause 11.2). -/
inductive Val where
  | bool (b : Bool)
  | null
  | int (i : Int)
  | enum (idx : Nat)
  | bits (bs : List Bool)
  | octets (os : List UInt8)
  | chars (cs : List Nat)
  | seq (root : List (Option Val)) (ext : List (Option Val))
  | seqOf (elems : List Val)
  | choice (idx : Nat) (v : Val)
  | «open» (os : List UInt8)
  deriving Repr, Inhabited, BEq

/-- A PER-visible value-range constraint on INTEGER (X.691 clauses 10.5 to
10.9 and 13): `lb`/`ub` absent means no lower/upper bound; `ext` marks an
extensible constraint (X.691 clause 13.1). A single value `(5)` is
`lb = ub = some 5`. -/
structure IntC where
  lb : Option Int := none
  ub : Option Int := none
  ext : Bool := false
  deriving Repr, Inhabited, DecidableEq

/-- A PER-visible size constraint (X.691 clauses 10.9, 16, 17, 20, 27):
sizes are at least `lb`, at most `ub` when present; `ext` marks an extensible
size constraint. -/
structure SizeC where
  lb : Nat := 0
  ub : Option Nat := none
  ext : Bool := false
  deriving Repr, Inhabited, DecidableEq

/-- The known-multiplier character string types (X.680 clause 41, X.691
clause 27). The kind is informational: the codec only uses the effective
permitted alphabet stored next to it in `Ty.charString`. -/
inductive CharKind where
  | numeric | printable | visible | ia5 | bmp | universal
  deriving Repr, Inhabited, DecidableEq

/-- An alphabet as a list of inclusive code point ranges, sorted increasingly
and disjoint. -/
abbrev Alphabet := List (Nat × Nat)

namespace CharKind

/-- The full alphabet of each kind (X.680 clauses 41.2 to 41.4, X.691
clause 27.5.2). -/
def alphabet : CharKind → Alphabet
  | .numeric => [(32, 32), (48, 57)]
  | .printable =>
    [(32, 32), (39, 41), (43, 58), (61, 61), (63, 63), (65, 90), (97, 122)]
  | .visible => [(32, 126)]
  | .ia5 => [(0, 127)]
  | .bmp => [(0, 65535)]
  | .universal => [(0, 4294967295)]

end CharKind

/-- Presence of a SEQUENCE component. A DEFAULT component is encoded like an
OPTIONAL one (X.691 clause 19.2); its default value is kept for value-level
reasoning only. -/
inductive Presence where
  | mandatory
  | optional
  | «default» (v : Val)
  deriving Repr, Inhabited

mutual
/-- An ASN.1 type, PER-visible view. Lists of components and alternatives are
in the order used by PER (textual order for SEQUENCE, canonical tag order for
SET and CHOICE root alternatives, X.691 clauses 21 and 23). -/
inductive Ty where
  | boolean
  | null
  | integer (c : IntC)
  /-- `root` and `ext` are the identifiers of the root and known extension
  enumerations, in X.691 clause 14 order (root sorted by value). `ext = none`
  for a non-extensible ENUMERATED. -/
  | enumerated (root : List String) (ext : Option (List String))
  | bitString (sz : SizeC)
  | octetString (sz : SizeC)
  /-- Known-multiplier character string with its effective permitted
  alphabet (X.691 clause 27.5.2). -/
  | charString (kind : CharKind) (alphabet : Alphabet) (sz : SizeC)
  /-- UTF8String: not known-multiplier, encoded as a length-prefixed octet
  string (X.691 clause 27.6). Size constraints are not PER-visible. -/
  | utf8String
  /-- SEQUENCE / SET. `ext = none`: not extensible; `ext = some adds`: the
  extension additions known to this schema. Root components that follow a
  second ellipsis are part of `root`. -/
  | sequence (root : List (String × Ty × Presence)) (ext : Option (List ExtAdd))
  | sequenceOf (elem : Ty) (sz : SizeC)
  /-- CHOICE with its root alternatives and, if extensible, its known
  extension alternatives. -/
  | choice (root : List (String × Ty)) (ext : Option (List (String × Ty)))
  /-- An open type (X.691 clause 11.2): its value is the raw encoding of the
  contained value. -/
  | openType
  /-- A reference to the type at index `i` of the environment. -/
  | ref (i : Nat)

/-- An extension addition of a SEQUENCE (X.691 clause 19.7): a single
component, or an extension addition group `[[ ... ]]` encoded as one open
type containing a SEQUENCE of its components. -/
inductive ExtAdd where
  | single (name : String) (t : Ty) (p : Presence)
  | group (comps : List (String × Ty × Presence))
end

deriving instance Repr for Ty
deriving instance Inhabited for Ty

/-- An environment: the types of one or more ASN.1 modules, indexed by
`Ty.ref`. `names[i]` is the ASN.1 name of `types[i]`. -/
structure Env where
  types : Array Ty := #[]
  names : Array String := #[]
  deriving Repr, Inhabited

namespace Env

/-- The type at index `i`, if any. -/
def get? (env : Env) (i : Nat) : Option Ty := env.types[i]?

/-- The index of the type named `n`, if any (linear search, for tests and
tools). -/
def indexOf? (env : Env) (n : String) : Option Nat := env.names.findIdx? (· == n)

end Env

namespace Ty

/-- Unconstrained INTEGER. -/
def int : Ty := .integer {}

/-- INTEGER (lb..ub). -/
def intRange (lb ub : Int) : Ty := .integer { lb := some lb, ub := some ub }

/-- A known-multiplier string of the given kind with its full alphabet. -/
def str (k : CharKind) (sz : SizeC := {}) : Ty := .charString k k.alphabet sz

end Ty

end FiveGLean.ASN1
