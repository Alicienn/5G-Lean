/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 29.571 clause 5.2: common data types for generic usage

Computable formalization of TS 29.571 (Release 19) clause 5.2:

* **Clause 5.2.2 (Table 5.2.2-1, Table 5.2.2-2, Table 5.2.2-3):** simple data
  types, nullable (`*Rm`) variants, range/format/pattern validity predicates,
  and `SupportedFeatures` hexadecimal bitmask decoding.
* **Clause 5.2.3 (5.2.3.1–5.2.3.7):** enumerations with `DecidableEq`, `Repr`,
  `toString`, `ofString?`, and round-trip theorems.
* **Clause 5.2.4 (5.2.4.1–5.2.4.32; 5.2.4.16 is Void):** structured data types,
  minimal RFC 8259 JSON values/validator, RFC 6901 JSON Pointer helpers,
  RFC 6902 / `ChangeType` patch semantics, logical normal-form evaluation for
  `ComplexQuery`/`Cnf`/`Dnf`/`CnfUnit`/`DnfUnit`, `HalTemplate` fallback rules,
  `InvalidParam` formatting, `RedirectResponse` cause checks, and
  `StringMatchingRule` evaluation.

External types imported conceptually from other specifications (clause 5.2.1A
and clauses 5.2.4.1, 5.2.4.29–5.2.4.31) are represented by lightweight local
aliases/placeholders documented in `FiveGLean/TS29571/Waivers.md`.

Status: formalized. Level target: N0/N1 (with computable N4-ready checks).
-/

namespace FiveGLean.TS29571

open FiveGLean.Spec

/-! ## Character, string, and numeric helpers -/

/-- ASCII decimal digit (`'0'..'9'`). -/
def isAsciiDigit (c : Char) : Bool :=
  '0' ≤ c && c ≤ '9'

/-- ASCII uppercase letter (`'A'..'Z'`). -/
def isAsciiUpper (c : Char) : Bool :=
  'A' ≤ c && c ≤ 'Z'

/-- ASCII lowercase letter (`'a'..'z'`). -/
def isAsciiLower (c : Char) : Bool :=
  'a' ≤ c && c ≤ 'z'

/-- ASCII letter (`'A'..'Z'` or `'a'..'z'`). -/
def isAsciiAlpha (c : Char) : Bool :=
  isAsciiUpper c || isAsciiLower c

/-- ASCII alphanumeric character (`'0'..'9'`, `'A'..'Z'`, `'a'..'z'`). -/
def isAsciiAlnum (c : Char) : Bool :=
  isAsciiDigit c || isAsciiAlpha c

/-- ASCII lowercase hexadecimal digit (`'0'..'9'` or `'a'..'f'`). -/
def isLowerHexChar (c : Char) : Bool :=
  isAsciiDigit c || ('a' ≤ c && c ≤ 'f')

/-- ASCII hexadecimal digit (`'0'..'9'`, `'a'..'f'`, or `'A'..'F'`). -/
def isHexChar (c : Char) : Bool :=
  isAsciiDigit c || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

/-- Numeric value (`0..15`) of a hexadecimal character. -/
def hexVal? (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- Converts an ASCII uppercase letter to lowercase; other characters are unchanged. -/
def asciiToLowerChar (c : Char) : Char :=
  if isAsciiUpper c then Char.ofNat (c.toNat + 32) else c

/-- Lowercases all ASCII letters in a string. -/
def asciiToLower (s : String) : String :=
  String.ofList (s.toList.map asciiToLowerChar)

/-- Parses a non-empty list of ASCII decimal digits into a natural number. -/
def parseDigits? (cs : List Char) : Option Nat :=
  if cs.isEmpty then none
  else cs.foldl (fun acc c =>
    match acc with
    | none => none
    | some n => if isAsciiDigit c then some (n * 10 + (c.toNat - '0'.toNat)) else none)
    (some 0)

/-- Parses an exact-width decimal field of `w` digits. -/
def parseFixedDigits? (w : Nat) (cs : List Char) : Option Nat :=
  if cs.length == w then parseDigits? cs else none

/-- Parses a canonical unsigned decimal integer (no leading zeros except `"0"`)
within `[lo, hi]`. -/
def parseCanonicalNatInRange? (lo hi : Nat) (cs : List Char) : Option Nat :=
  match cs with
  | [] => none
  | ['0'] => if lo ≤ 0 && 0 ≤ hi then some 0 else none
  | '0' :: _ => none
  | _ =>
    match parseDigits? cs with
    | some n => if lo ≤ n && n ≤ hi then some n else none
    | none => none

/-- Splits a character list on every occurrence of separator `sep`. -/
def splitOnChar (sep : Char) (cs : List Char) : List (List Char) :=
  let rec go (acc : List (List Char)) (cur : List Char) : List Char → List (List Char)
    | [] => (cur.reverse :: acc).reverse
    | c :: rest =>
      if c == sep then go (cur.reverse :: acc) [] rest
      else go acc (c :: cur) rest
  go [] [] cs

/-- Returns `true` if `pfx` is a prefix of `cs`. -/
def listStartsWith (pfx cs : List Char) : Bool :=
  match pfx, cs with
  | [], _ => true
  | _ :: _, [] => false
  | p :: ps, c :: rs => p == c && listStartsWith ps rs

/-- Returns `true` if `sfx` is a suffix of `cs`. -/
def listEndsWith (sfx cs : List Char) : Bool :=
  listStartsWith sfx.reverse cs.reverse

/-- Returns `true` if `sub` occurs as a contiguous sublist of `cs`. -/
def listContains (sub cs : List Char) : Bool :=
  if sub.isEmpty then true
  else
    let rec go : List Char → Bool
      | [] => false
      | rest@(_ :: xs) => listStartsWith sub rest || go xs
    go cs

/-- Strips a single prefix `pfx` from `cs` if present. -/
def stripPrefix? (pfx cs : List Char) : Option (List Char) :=
  if listStartsWith pfx cs then some (cs.drop pfx.length) else none

/-- Strips a single suffix `sfx` from `cs` if present. -/
def stripSuffix? (sfx cs : List Char) : Option (List Char) :=
  if listEndsWith sfx cs then some (cs.take (cs.length - sfx.length)) else none

/-! ## Minimal RFC 8259 JSON value and validator -/

/-- Minimal JSON value AST supporting arbitrary values (`Any Type`) and `null`. -/
inductive JsonValue where
  | null
  | bool (b : Bool)
  | int (n : Int)
  | str (s : String)
  | arr (items : List JsonValue)
  | obj (fields : List (String × JsonValue))
  deriving Repr

mutual
  /-- Computable structural equality decision for `JsonValue`. -/
  def JsonValue.decEq : (a b : JsonValue) → Decidable (a = b)
    | .null, .null => isTrue rfl
    | .bool a, .bool b =>
      match _root_.decEq a b with
      | isTrue h => isTrue (by subst h; rfl)
      | isFalse h => isFalse (by intro he; cases he; exact h rfl)
    | .int a, .int b =>
      match _root_.decEq a b with
      | isTrue h => isTrue (by subst h; rfl)
      | isFalse h => isFalse (by intro he; cases he; exact h rfl)
    | .str a, .str b =>
      match _root_.decEq a b with
      | isTrue h => isTrue (by subst h; rfl)
      | isFalse h => isFalse (by intro he; cases he; exact h rfl)
    | .arr a, .arr b =>
      match JsonValue.decEqList a b with
      | isTrue h => isTrue (by subst h; rfl)
      | isFalse h => isFalse (by intro he; cases he; exact h rfl)
    | .obj a, .obj b =>
      match JsonValue.decEqFields a b with
      | isTrue h => isTrue (by subst h; rfl)
      | isFalse h => isFalse (by intro he; cases he; exact h rfl)
    | .null, .bool _ | .null, .int _ | .null, .str _ | .null, .arr _ | .null, .obj _
    | .bool _, .null | .bool _, .int _ | .bool _, .str _ | .bool _, .arr _ | .bool _, .obj _
    | .int _, .null | .int _, .bool _ | .int _, .str _ | .int _, .arr _ | .int _, .obj _
    | .str _, .null | .str _, .bool _ | .str _, .int _ | .str _, .arr _ | .str _, .obj _
    | .arr _, .null | .arr _, .bool _ | .arr _, .int _ | .arr _, .str _ | .arr _, .obj _
    | .obj _, .null | .obj _, .bool _ | .obj _, .int _ | .obj _, .str _ | .obj _, .arr _ =>
      isFalse (by intro h; cases h)

  /-- Computable structural equality decision for lists of `JsonValue`. -/
  def JsonValue.decEqList : (a b : List JsonValue) → Decidable (a = b)
    | [], [] => isTrue rfl
    | x :: xs, y :: ys =>
      match JsonValue.decEq x y, JsonValue.decEqList xs ys with
      | isTrue hx, isTrue hxs => isTrue (by subst hx hxs; rfl)
      | isFalse hx, _ => isFalse (by intro h; cases h; exact hx rfl)
      | _, isFalse hxs => isFalse (by intro h; cases h; exact hxs rfl)
    | [], _ :: _ | _ :: _, [] => isFalse (by intro h; cases h)

  /-- Computable structural equality decision for JSON object field lists. -/
  def JsonValue.decEqFields : (a b : List (String × JsonValue)) → Decidable (a = b)
    | [], [] => isTrue rfl
    | (k1, v1) :: xs, (k2, v2) :: ys =>
      match _root_.decEq k1 k2, JsonValue.decEq v1 v2, JsonValue.decEqFields xs ys with
      | isTrue hk, isTrue hv, isTrue hxs => isTrue (by subst hk hv hxs; rfl)
      | isFalse hk, _, _ => isFalse (by intro h; cases h; exact hk rfl)
      | _, isFalse hv, _ => isFalse (by intro h; cases h; exact hv rfl)
      | _, _, isFalse hxs => isFalse (by intro h; cases h; exact hxs rfl)
    | [], _ :: _ | _ :: _, [] => isFalse (by intro h; cases h)
end

instance : DecidableEq JsonValue := JsonValue.decEq
instance : BEq JsonValue := ⟨fun a b => decide (a = b)⟩

/-- Coarse JSON type tag used for type-compatibility checks in patch/change items. -/
inductive JsonType where
  | null
  | bool
  | number
  | string
  | array
  | object
  deriving DecidableEq, Repr

/-- Coarse JSON type tag of a `JsonValue`. -/
def JsonValue.kind : JsonValue → JsonType
  | .null => .null
  | .bool _ => .bool
  | .int _ => .number
  | .str _ => .string
  | .arr _ => .array
  | .obj _ => .object

/-- Checks whether a character is RFC 8259 JSON whitespace. -/
def isJsonWs (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r'

/-- Skips leading RFC 8259 JSON whitespace. -/
def skipJsonWs : List Char → List Char
  | [] => []
  | c :: rest => if isJsonWs c then skipJsonWs rest else c :: rest

/-- Parses a JSON string literal (starting after the opening `"`). -/
def parseJsonStringBody : List Char → Option (List Char)
  | [] => none
  | '"' :: rest => some rest
  | '\\' :: esc :: rest =>
    match esc with
    | '"' | '\\' | '/' | 'b' | 'f' | 'n' | 'r' | 't' => parseJsonStringBody rest
    | 'u' =>
      match rest with
      | h1 :: h2 :: h3 :: h4 :: tail =>
        if isHexChar h1 && isHexChar h2 && isHexChar h3 && isHexChar h4 then
          parseJsonStringBody tail
        else none
      | _ => none
    | _ => none
  | c :: rest =>
    if c.toNat < 0x20 then none else parseJsonStringBody rest

/-- Consumes one or more ASCII decimal digits, returning remaining characters. -/
def eatDigits : List Char → Option (List Char)
  | c :: rest =>
    if isAsciiDigit c then
      let rec go : List Char → List Char
        | d :: ds => if isAsciiDigit d then go ds else d :: ds
        | [] => []
      some (go rest)
    else none
  | [] => none

/-- Parses an RFC 8259 JSON number, returning remaining characters. -/
def parseJsonNumber (cs : List Char) : Option (List Char) :=
  let cs := match cs with | '-' :: r => r | r => r
  let afterInt :=
    match cs with
    | '0' :: r => some r
    | c :: _ => if '1' ≤ c && c ≤ '9' then eatDigits cs else none
    | [] => none
  match afterInt with
  | none => none
  | some r1 =>
    let afterFrac :=
      match r1 with
      | '.' :: r => eatDigits r
      | r => some r
    match afterFrac with
    | none => none
    | some r2 =>
      match r2 with
      | 'e' :: '+' :: r | 'e' :: '-' :: r | 'E' :: '+' :: r | 'E' :: '-' :: r => eatDigits r
      | 'e' :: r | 'E' :: r => eatDigits r
      | r => some r

/-- Fuel-bounded RFC 8259 JSON text validator returning remaining unconsumed input. -/
def parseJsonVal (fuel : Nat) (cs : List Char) : Option (List Char) :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match skipJsonWs cs with
    | 'n' :: 'u' :: 'l' :: 'l' :: r => some r
    | 't' :: 'r' :: 'u' :: 'e' :: r => some r
    | 'f' :: 'a' :: 'l' :: 's' :: 'e' :: r => some r
    | '"' :: r => parseJsonStringBody r
    | '[' :: r =>
      match skipJsonWs r with
      | ']' :: r' => some r'
      | _ => parseJsonArrayElems fuel r
    | '{' :: r =>
      match skipJsonWs r with
      | '}' :: r' => some r'
      | _ => parseJsonObjectPairs fuel r
    | r => parseJsonNumber r
where
  parseJsonArrayElems (fuel : Nat) (cs : List Char) : Option (List Char) :=
    match fuel with
    | 0 => none
    | fuel + 1 =>
      match parseJsonVal fuel cs with
      | none => none
      | some r =>
        match skipJsonWs r with
        | ']' :: r' => some r'
        | ',' :: r' => parseJsonArrayElems fuel r'
        | _ => none
  parseJsonObjectPairs (fuel : Nat) (cs : List Char) : Option (List Char) :=
    match fuel with
    | 0 => none
    | fuel + 1 =>
      match skipJsonWs cs with
      | '"' :: r =>
        match parseJsonStringBody r with
        | none => none
        | some r1 =>
          match skipJsonWs r1 with
          | ':' :: r2 =>
            match parseJsonVal fuel r2 with
            | none => none
            | some r3 =>
              match skipJsonWs r3 with
              | '}' :: r4 => some r4
              | ',' :: r4 => parseJsonObjectPairs fuel r4
              | _ => none
          | _ => none
      | _ => none

/-- Returns `true` if `s` is syntactically valid RFC 8259 JSON text. -/
def isValidJsonText (s : String) : Bool :=
  let cs := s.toList
  match parseJsonVal (cs.length * 4 + 4) cs with
  | some rest => (skipJsonWs rest).isEmpty
  | none => false

/-! ## Minimal RFC 6901 JSON Pointer -/

/-- Unescapes an RFC 6901 reference token (`~1` to `/`, `~0` to `~`). -/
def unescapeJsonPointerToken? : List Char → Option (List Char)
  | [] => some []
  | '~' :: '1' :: rest => (unescapeJsonPointerToken? rest).map ('/' :: ·)
  | '~' :: '0' :: rest => (unescapeJsonPointerToken? rest).map ('~' :: ·)
  | '~' :: _ => none
  | c :: rest => (unescapeJsonPointerToken? rest).map (c :: ·)

/-- Parses an RFC 6901 JSON Pointer into its decoded reference tokens.
Empty string `""` denotes the root document (`some []`). -/
def parseJsonPointer? (s : String) : Option (List String) :=
  let cs := s.toList
  match cs with
  | [] => some []
  | '/' :: rest =>
    let rawTokens := splitOnChar '/' rest
    rawTokens.foldr (fun tok acc =>
      match unescapeJsonPointerToken? tok, acc with
      | some u, some ts => some (String.ofList u :: ts)
      | _, _ => none) (some [])
  | _ => none

/-- Returns `true` if `s` is a valid RFC 6901 JSON Pointer. -/
def isValidJsonPointer (s : String) : Bool :=
  (parseJsonPointer? s).isSome

/-- Returns `true` if token list `a` is a proper prefix of token list `b`. -/
def isProperTokenPrefix : List String → List String → Bool
  | [], _ :: _ => true
  | x :: xs, y :: ys => x == y && isProperTokenPrefix xs ys
  | _, _ => false

/-- Returns `true` if JSON Pointer `fromPtr` is a proper prefix of `pathPtr`. -/
def isProperJsonPointerPrefix (fromPtr pathPtr : String) : Bool :=
  match parseJsonPointer? fromPtr, parseJsonPointer? pathPtr with
  | some a, some b => isProperTokenPrefix a b
  | _, _ => false

/-- Parses an RFC 6901 array index token (canonical unsigned integer, no leading zeros except `"0"`). -/
def parseArrayIndex? (tok : String) : Option Nat :=
  parseCanonicalNatInRange? 0 (1000000000) tok.toList

/-- Looks up a JSON value by decoded JSON Pointer token list. -/
def jsonGetTokens : JsonValue → List String → Option JsonValue
  | doc, [] => some doc
  | .obj fields, tok :: rest =>
    match fields.find? (fun p => p.1 == tok) with
    | some (_, v) => jsonGetTokens v rest
    | none => none
  | .arr items, tok :: rest =>
    match parseArrayIndex? tok with
    | some idx =>
      match items[idx]? with
      | some v => jsonGetTokens v rest
      | none => none
    | none => none
  | _, _ :: _ => none

/-- Looks up a JSON value by RFC 6901 JSON Pointer string. -/
def jsonGet (doc : JsonValue) (ptr : String) : Option JsonValue :=
  match parseJsonPointer? ptr with
  | some toks => jsonGetTokens doc toks
  | none => none

/-- Sets or inserts a field in an association list of JSON object members. -/
def setObjField (key : String) (val : JsonValue) : List (String × JsonValue) → List (String × JsonValue)
  | [] => [(key, val)]
  | (k, v) :: rest =>
    if k == key then (key, val) :: rest else (k, v) :: setObjField key val rest

/-- Removes a field from an association list of JSON object members, returning `none` if absent. -/
def removeObjField (key : String) : List (String × JsonValue) → Option (List (String × JsonValue))
  | [] => none
  | (k, v) :: rest =>
    if k == key then some rest
    else (removeObjField key rest).map ((k, v) :: ·)

/-- Inserts `val` at index `idx` in `items` if `idx ≤ items.length`. -/
@[req "REQ-29571-5.2.3.3-003"]
def insertAt? {α : Type} (idx : Nat) (val : α) (items : List α) : Option (List α) :=
  if idx ≤ items.length then
    some (items.take idx ++ [val] ++ items.drop idx)
  else none

/-- Inserting beyond the array length fails (`REQ-29571-5.2.3.3-003`). -/
theorem insertAt?_gt_length {α : Type} (idx : Nat) (val : α) (items : List α)
    (h : items.length < idx) : insertAt? idx val items = none := by
  have hle : ¬ idx ≤ items.length := Nat.not_le_of_gt h
  simp [insertAt?, hle]

/-- Removes the element at index `idx` in `items` if `idx < items.length`. -/
def removeAt? {α : Type} (idx : Nat) (items : List α) : Option (List α) :=
  if idx < items.length then
    some (items.take idx ++ items.drop (idx + 1))
  else none

/-- Replaces the element at index `idx` in `items` if `idx < items.length`. -/
def replaceAt? {α : Type} (idx : Nat) (val : α) (items : List α) : Option (List α) :=
  if idx < items.length then
    some (items.take idx ++ [val] ++ items.drop (idx + 1))
  else none

/-- Applies an `ADD` operation along decoded JSON Pointer tokens. -/
@[req "REQ-29571-5.2.3.3-002"]
def jsonAddTokens : JsonValue → List String → JsonValue → Option JsonValue
  | _, [], val => some val
  | .obj fields, [tok], val => some (.obj (setObjField tok val fields))
  | .obj fields, tok :: rest, val =>
    match fields.find? (fun p => p.1 == tok) with
    | some (_, child) =>
      (jsonAddTokens child rest val).map (fun c' => .obj (setObjField tok c' fields))
    | none => none
  | .arr items, [tok], val =>
    if tok == "-" then some (.arr (items ++ [val]))
    else
      match parseArrayIndex? tok with
      | some idx => (insertAt? idx val items).map .arr
      | none => none
  | .arr items, tok :: rest, val =>
    match parseArrayIndex? tok with
    | some idx =>
      match items[idx]? with
      | some child =>
        match jsonAddTokens child rest val with
        | some c' => (replaceAt? idx c' items).map .arr
        | none => none
      | none => none
    | none => none
  | _, _ :: _, _ => none

/-- Applies a `REMOVE` operation along decoded JSON Pointer tokens. -/
@[req "REQ-29571-5.2.3.3-007"]
def jsonRemoveTokens : JsonValue → List String → Option JsonValue
  | _, [] => none
  | .obj fields, [tok] => (removeObjField tok fields).map .obj
  | .obj fields, tok :: rest =>
    match fields.find? (fun p => p.1 == tok) with
    | some (_, child) =>
      (jsonRemoveTokens child rest).map (fun c' => .obj (setObjField tok c' fields))
    | none => none
  | .arr items, [tok] =>
    match parseArrayIndex? tok with
    | some idx => (removeAt? idx items).map .arr
    | none => none
  | .arr items, tok :: rest =>
    match parseArrayIndex? tok with
    | some idx =>
      match items[idx]? with
      | some child =>
        match jsonRemoveTokens child rest with
        | some c' => (replaceAt? idx c' items).map .arr
        | none => none
      | none => none
    | none => none
  | _, _ :: _ => none

/-- Applies a `REPLACE` operation along decoded JSON Pointer tokens, preserving
object member order when updating an existing member. -/
@[req "REQ-29571-5.2.3.3-009"]
def jsonReplaceTokens : JsonValue → List String → JsonValue → Option JsonValue
  | _, [], val => some val
  | .obj fields, [tok], val =>
    if fields.any (fun p => p.1 == tok) then some (.obj (setObjField tok val fields))
    else none
  | .obj fields, tok :: rest, val =>
    match fields.find? (fun p => p.1 == tok) with
    | some (_, child) =>
      (jsonReplaceTokens child rest val).map (fun c' => .obj (setObjField tok c' fields))
    | none => none
  | .arr items, [tok], val =>
    match parseArrayIndex? tok with
    | some idx => (replaceAt? idx val items).map .arr
    | none => none
  | .arr items, tok :: rest, val =>
    match parseArrayIndex? tok with
    | some idx =>
      match items[idx]? with
      | some child =>
        match jsonReplaceTokens child rest val with
        | some c' => (replaceAt? idx c' items).map .arr
        | none => none
      | none => none
    | none => none
  | _, _ :: _, _ => none

/-- Applies a `MOVE` operation along decoded JSON Pointer tokens. -/
@[req "REQ-29571-5.2.3.3-005" "REQ-29571-5.2.3.3-006"]
def jsonMoveTokens (doc : JsonValue) (fromToks pathToks : List String) : Option JsonValue :=
  if isProperTokenPrefix fromToks pathToks then none
  else
    match jsonGetTokens doc fromToks with
    | none => none
    | some val =>
      match jsonRemoveTokens doc fromToks with
      | none => none
      | some removed => jsonAddTokens removed pathToks val

/-- Moving a location into one of its descendants is rejected. -/
theorem jsonMoveTokens_rejects_proper_prefix (doc : JsonValue) (fromToks pathToks : List String)
    (h : isProperTokenPrefix fromToks pathToks = true) :
    jsonMoveTokens doc fromToks pathToks = none := by
  simp [jsonMoveTokens, h]

/-! ## Clause 5.2.2: Simple Data Types (Table 5.2.2-1 and Table 5.2.2-2) -/

/-- Summary of OpenAPI primitive data types reused directly (Table 5.2.2-2). -/
inductive OpenApiPrimitive where
  | boolean
  | integer
  | number
  | string
  | object
  | array
  deriving DecidableEq, Repr

/-- Table 5.2.2-1: `Binary` — string with OpenAPI format `"binary"`. -/
abbrev Binary := String

/-- Validity predicate for `Binary` (any octet/character string). -/
def isValidBinary (_s : Binary) : Bool := true

/-- Table 5.2.2-1: `BinaryRm` — nullable `Binary`. -/
abbrev BinaryRm := Option Binary

/-- Validity predicate for `BinaryRm`. -/
def isValidBinaryRm : BinaryRm → Bool
  | none => true
  | some s => isValidBinary s

/-- Character predicate for the standard base64 alphabet (`A-Z`, `a-z`, `0-9`, `+`, `/`). -/
def isBase64Char (c : Char) : Bool :=
  isAsciiAlnum c || c == '+' || c == '/'

/-- Table 5.2.2-1: `Bytes` — string with OpenAPI format `"byte"` (base64). -/
abbrev Bytes := String

/-- Validity predicate for `Bytes`: length divisible by 4, base64 characters,
and at most two trailing `'='` padding characters. -/
def isValidBytes (s : Bytes) : Bool :=
  let cs := s.toList
  if cs.isEmpty then true
  else if cs.length % 4 != 0 then false
  else
    let body :=
      if listEndsWith ['=', '='] cs then cs.take (cs.length - 2)
      else if listEndsWith ['='] cs then cs.take (cs.length - 1)
      else cs
    body.all isBase64Char

/-- Table 5.2.2-1: `BytesRm` — nullable `Bytes`. -/
abbrev BytesRm := Option Bytes

/-- Validity predicate for `BytesRm`. -/
def isValidBytesRm : BytesRm → Bool
  | none => true
  | some s => isValidBytes s

/-- Gregorian leap-year test. -/
def isLeapYear (y : Nat) : Bool :=
  (y % 4 == 0 && y % 100 != 0) || (y % 400 == 0)

/-- Number of days in Gregorian month `m` (`1..12`) of year `y`. -/
def daysInMonth (y m : Nat) : Nat :=
  match m with
  | 1 | 3 | 5 | 7 | 8 | 10 | 12 => 31
  | 4 | 6 | 9 | 11 => 30
  | 2 => if isLeapYear y then 29 else 28
  | _ => 0

/-- Validates an RFC 3339 `full-date` character list (`YYYY-MM-DD`). -/
def isValidFullDateChars (cs : List Char) : Bool :=
  match cs with
  | [y1, y2, y3, y4, '-', m1, m2, '-', d1, d2] =>
    match parseDigits? [y1, y2, y3, y4], parseDigits? [m1, m2], parseDigits? [d1, d2] with
    | some y, some m, some d =>
      1 ≤ m && m ≤ 12 && 1 ≤ d && d ≤ daysInMonth y m
    | _, _, _ => false
  | _ => false

/-- Table 5.2.2-1: `Date` — string with OpenAPI format `"date"` (RFC 3339 `full-date`). -/
abbrev Date := String

/-- Validity predicate for `Date`. -/
def isValidDate (s : Date) : Bool :=
  isValidFullDateChars s.toList

/-- Table 5.2.2-1: `DateRm` — nullable `Date`. -/
abbrev DateRm := Option Date

/-- Validity predicate for `DateRm`. -/
def isValidDateRm : DateRm → Bool
  | none => true
  | some s => isValidDate s

/-- Validates an RFC 3339 `time-numoffset` (`(+|-)HH:MM`). -/
def isValidTimeNumOffsetChars (cs : List Char) : Bool :=
  match cs with
  | [sgn, h1, h2, ':', m1, m2] =>
    (sgn == '+' || sgn == '-') &&
    match parseDigits? [h1, h2], parseDigits? [m1, m2] with
    | some h, some m => h ≤ 23 && m ≤ 59
    | _, _ => false
  | _ => false

/-- Validates an RFC 3339 `time-offset` (`Z`, `z`, or `time-numoffset`). -/
def isValidTimeOffsetChars (cs : List Char) : Bool :=
  match cs with
  | ['Z'] | ['z'] => true
  | _ => isValidTimeNumOffsetChars cs

/-- Splits an RFC 3339 `partial-time` prefix from the remaining suffix. -/
def splitPartialTime? (cs : List Char) : Option (List Char) :=
  match cs with
  | h1 :: h2 :: ':' :: m1 :: m2 :: ':' :: s1 :: s2 :: rest =>
    match parseDigits? [h1, h2], parseDigits? [m1, m2], parseDigits? [s1, s2] with
    | some h, some m, some s =>
      if h ≤ 23 && m ≤ 59 && s ≤ 60 then
        match rest with
        | '.' :: fracRest =>
          let digits := fracRest.takeWhile isAsciiDigit
          let tail := fracRest.dropWhile isAsciiDigit
          if digits.isEmpty then none else some tail
        | _ => some rest
      else none
    | _, _, _ => none
  | _ => none

/-- Validates an RFC 3339 `partial-time` string. -/
def isValidPartialTimeChars (cs : List Char) : Bool :=
  match splitPartialTime? cs with
  | some [] => true
  | _ => false

/-- Validates an RFC 3339 `full-time` string (`partial-time time-offset`). -/
def isValidFullTimeChars (cs : List Char) : Bool :=
  match splitPartialTime? cs with
  | some rest => isValidTimeOffsetChars rest
  | none => false

/-- Table 5.2.2-1: `DateTime` — string with OpenAPI format `"date-time"` (RFC 3339). -/
abbrev DateTime := String

/-- Validity predicate for `DateTime`. -/
def isValidDateTime (s : DateTime) : Bool :=
  let cs := s.toList
  match cs.drop 10 with
  | sep :: rest =>
    (sep == 'T' || sep == 't' || sep == ' ') &&
    isValidFullDateChars (cs.take 10) &&
    isValidFullTimeChars rest
  | [] => false

/-- Table 5.2.2-1: `DateTimeRm` — nullable `DateTime`. -/
abbrev DateTimeRm := Option DateTime

/-- Validity predicate for `DateTimeRm`. -/
def isValidDateTimeRm : DateTimeRm → Bool
  | none => true
  | some s => isValidDateTime s

/-- Table 5.2.2-1: `Double` — IEEE 754 binary64 number represented by its 64-bit encoding
(computable, with `DecidableEq` and `Repr`). -/
structure Double where
  bits : UInt64
  deriving DecidableEq, Repr

/-- Validity predicate for `Double`: finite value (biased exponent not `0x7FF`). -/
def isValidDouble (d : Double) : Bool :=
  ((d.bits >>> 52) &&& 0x7FF) != 0x7FF

/-- Table 5.2.2-1: `DoubleRm` — nullable `Double`. -/
abbrev DoubleRm := Option Double

/-- Validity predicate for `DoubleRm`. -/
def isValidDoubleRm : DoubleRm → Bool
  | none => true
  | some d => isValidDouble d

/-- Table 5.2.2-1: `DurationSec` — unsigned integer duration in seconds. -/
abbrev DurationSec := Int

/-- Validity predicate for `DurationSec` (`n ≥ 0`). -/
def isValidDurationSec (n : DurationSec) : Bool :=
  0 ≤ n

/-- Table 5.2.2-1: `DurationSecRm` — nullable `DurationSec`. -/
abbrev DurationSecRm := Option DurationSec

/-- Validity predicate for `DurationSecRm`. -/
def isValidDurationSecRm : DurationSecRm → Bool
  | none => true
  | some n => isValidDurationSec n

/-- Table 5.2.2-1: `Float` — IEEE 754 binary32 number represented by its 32-bit encoding
(computable, with `DecidableEq` and `Repr`). -/
structure Float where
  bits : UInt32
  deriving DecidableEq, Repr

/-- Validity predicate for `Float`: finite value (biased exponent not `0xFF`). -/
def isValidFloat (f : Float) : Bool :=
  ((f.bits >>> 23) &&& 0xFF) != 0xFF

/-- Table 5.2.2-1: `FloatRm` — nullable `Float`. -/
abbrev FloatRm := Option Float

/-- Validity predicate for `FloatRm`. -/
def isValidFloatRm : FloatRm → Bool
  | none => true
  | some f => isValidFloat f

/-- Table 5.2.2-1: `Uint16` — integer in `[0, 65535]`. -/
abbrev Uint16 := Int

/-- Validity predicate for `Uint16`. -/
def isValidUint16 (n : Uint16) : Bool :=
  0 ≤ n && n ≤ 65535

/-- Table 5.2.2-1: `Uint16Rm` — nullable `Uint16`. -/
abbrev Uint16Rm := Option Uint16

/-- Validity predicate for `Uint16Rm`. -/
def isValidUint16Rm : Uint16Rm → Bool
  | none => true
  | some n => isValidUint16 n

/-- Table 5.2.2-1: `Int32` — signed 32-bit integer in `[-2^31, 2^31 - 1]`. -/
abbrev Int32 := Int

/-- Validity predicate for `Int32`. -/
def isValidInt32 (n : Int32) : Bool :=
  -2147483648 ≤ n && n ≤ 2147483647

/-- Table 5.2.2-1: `Int32Rm` — nullable `Int32`. -/
abbrev Int32Rm := Option Int32

/-- Validity predicate for `Int32Rm`. -/
def isValidInt32Rm : Int32Rm → Bool
  | none => true
  | some n => isValidInt32 n

/-- Table 5.2.2-1: `Int64` — signed 64-bit integer in `[-2^63, 2^63 - 1]`. -/
abbrev Int64 := Int

/-- Validity predicate for `Int64`. -/
def isValidInt64 (n : Int64) : Bool :=
  -9223372036854775808 ≤ n && n ≤ 9223372036854775807

/-- Table 5.2.2-1: `Int64Rm` — nullable `Int64`. -/
abbrev Int64Rm := Option Int64

/-- Validity predicate for `Int64Rm`. -/
def isValidInt64Rm : Int64Rm → Bool
  | none => true
  | some n => isValidInt64 n

/-- Table 5.2.2-1: `Uinteger` — unsigned integer (`n ≥ 0`). -/
abbrev Uinteger := Int

/-- Validity predicate for `Uinteger`. -/
def isValidUinteger (n : Uinteger) : Bool :=
  0 ≤ n

/-- Table 5.2.2-1: `UintegerRm` — nullable `Uinteger`. -/
abbrev UintegerRm := Option Uinteger

/-- Validity predicate for `UintegerRm`. -/
def isValidUintegerRm : UintegerRm → Bool
  | none => true
  | some n => isValidUinteger n

/-- Table 5.2.2-1: `Uint32` — integer in `[0, 4294967295]`. -/
abbrev Uint32 := Int

/-- Validity predicate for `Uint32`. -/
def isValidUint32 (n : Uint32) : Bool :=
  0 ≤ n && n ≤ 4294967295

/-- Table 5.2.2-1: `Uint32Rm` — nullable `Uint32`. -/
abbrev Uint32Rm := Option Uint32

/-- Validity predicate for `Uint32Rm`. -/
def isValidUint32Rm : Uint32Rm → Bool
  | none => true
  | some n => isValidUint32 n

/-- Table 5.2.2-1: `Uint64` — integer in `[0, 18446744073709551615]`. -/
abbrev Uint64 := Int

/-- Validity predicate for `Uint64`. -/
def isValidUint64 (n : Uint64) : Bool :=
  0 ≤ n && n ≤ 18446744073709551615

/-- Table 5.2.2-1: `Uint64Rm` — nullable `Uint64`. -/
abbrev Uint64Rm := Option Uint64

/-- Validity predicate for `Uint64Rm`. -/
def isValidUint64Rm : Uint64Rm → Bool
  | none => true
  | some n => isValidUint64 n

/-- Validates a single IPv4 decimal octet (`0..255`, no leading zeros except `"0"`). -/
def isValidIpv4Octet (cs : List Char) : Bool :=
  (parseCanonicalNatInRange? 0 255 cs).isSome

/-- Table 5.2.2-1: `Ipv4Addr` — dotted-decimal IPv4 address. -/
abbrev Ipv4Addr := String

/-- Validity predicate for `Ipv4Addr`. -/
def isValidIpv4Addr (s : Ipv4Addr) : Bool :=
  match splitOnChar '.' s.toList with
  | [a, b, c, d] =>
    isValidIpv4Octet a && isValidIpv4Octet b && isValidIpv4Octet c && isValidIpv4Octet d
  | _ => false

/-- Table 5.2.2-1: `Ipv4AddrRm` — nullable `Ipv4Addr`. -/
abbrev Ipv4AddrRm := Option Ipv4Addr

/-- Validity predicate for `Ipv4AddrRm`. -/
def isValidIpv4AddrRm : Ipv4AddrRm → Bool
  | none => true
  | some s => isValidIpv4Addr s

/-- Table 5.2.2-1: `Ipv4AddrMask` — dotted-decimal IPv4 address with `/0`..`/32` prefix length. -/
abbrev Ipv4AddrMask := String

/-- Validity predicate for `Ipv4AddrMask`. -/
def isValidIpv4AddrMask (s : Ipv4AddrMask) : Bool :=
  match splitOnChar '/' s.toList with
  | [addr, mask] =>
    isValidIpv4Addr (String.ofList addr) && (parseCanonicalNatInRange? 0 32 mask).isSome
  | _ => false

/-- Table 5.2.2-1: `Ipv4AddrMaskRm` — nullable `Ipv4AddrMask`. -/
abbrev Ipv4AddrMaskRm := Option Ipv4AddrMask

/-- Validity predicate for `Ipv4AddrMaskRm`. -/
def isValidIpv4AddrMaskRm : Ipv4AddrMaskRm → Bool
  | none => true
  | some s => isValidIpv4AddrMask s

/-- Validates one non-empty canonical IPv6 hextet (`0` or `[1-9a-f][0-9a-f]{0,3}`). -/
def isValidIpv6Hextet (cs : List Char) : Bool :=
  match cs with
  | ['0'] => true
  | c :: rest =>
    (isAsciiDigit c && c != '0' || ('a' ≤ c && c ≤ 'f')) &&
    rest.length ≤ 3 &&
    rest.all isLowerHexChar
  | [] => false

/-- Splits an IPv6 character list at `"::"`, rejecting more than one `"::"`.
Returns `some (none, groups)` when uncompressed, `some (some left, right)` when
compressed once, or `none` when malformed (multiple `::`, `:::`, etc.). -/
def splitIpv6DoubleColon (cs : List Char) : Option (Option (List (List Char)) × List (List Char)) :=
  let parts := splitOnChar ':' cs
  let rec countEmpty : List (List Char) → Nat
    | [] => 0
    | p :: ps => (if p.isEmpty then 1 else 0) + countEmpty ps
  match cs with
  | [':', ':'] => some (some [], [])
  | _ =>
    if parts.any (fun p => p.contains '.') then none
    else if listContains [':', ':', ':'] cs then none
    else if listContains [':', ':'] cs then
      -- Split on the single occurrence of "::".
      let rec findSplit (acc : List Char) : List Char → Option (List Char × List Char)
        | [] => none
        | ':' :: ':' :: rest =>
          if listContains [':', ':'] rest then none else some (acc.reverse, rest)
        | c :: rest => findSplit (c :: acc) rest
      match findSplit [] cs with
      | none => none
      | some (lhs, rhs) =>
        let lgroups := if lhs.isEmpty then [] else splitOnChar ':' lhs
        let rgroups := if rhs.isEmpty then [] else splitOnChar ':' rhs
        if lgroups.any List.isEmpty || rgroups.any List.isEmpty then none
        else some (some lgroups, rgroups)
    else
      if countEmpty parts == 0 then some (none, parts) else none

/-- Table 5.2.2-1: `Ipv6Addr` — canonical lowercase IPv6 address (RFC 5952 clause 4),
disallowing mixed IPv4/IPv6 notation (RFC 5952 clause 5). -/
abbrev Ipv6Addr := String

/-- Validity predicate for `Ipv6Addr`: rejects dots (mixed IPv4/IPv6 notation),
uppercase hex, leading zeros in hextets, more than one `::`, or invalid group counts. -/
@[req "REQ-29571-5.2.2-001" "REQ-29571-A.2-001" "REQ-29571-A.2-002"]
def isValidIpv6Addr (s : Ipv6Addr) : Bool :=
  let cs := s.toList
  if cs.isEmpty || cs.contains '.' then false
  else
    match splitIpv6DoubleColon cs with
    | none => false
    | some (none, groups) =>
      groups.length == 8 && groups.all isValidIpv6Hextet
    | some (some lgroups, rgroups) =>
      lgroups.length + rgroups.length < 8 &&
      lgroups.all isValidIpv6Hextet &&
      rgroups.all isValidIpv6Hextet

/-- Table 5.2.2-1: `Ipv6AddrRm` — nullable `Ipv6Addr`. -/
abbrev Ipv6AddrRm := Option Ipv6Addr

/-- Validity predicate for `Ipv6AddrRm`. -/
def isValidIpv6AddrRm : Ipv6AddrRm → Bool
  | none => true
  | some s => isValidIpv6Addr s

/-- Table 5.2.2-1: `Ipv6Prefix` — IPv6 prefix formatted per RFC 5952 clause 4
with prefix length `0..128` (including `/128` for individual addresses). -/
abbrev Ipv6Prefix := String

/-- Validity predicate for `Ipv6Prefix`. Accepts prefix lengths `0` through `128`,
including individual `/128` addresses. -/
@[req "REQ-29571-5.2.2-002" "REQ-29571-A.2-003"]
def isValidIpv6Prefix (s : Ipv6Prefix) : Bool :=
  match splitOnChar '/' s.toList with
  | [addr, lenCs] =>
    isValidIpv6Addr (String.ofList addr) && (parseCanonicalNatInRange? 0 128 lenCs).isSome
  | _ => false

/-- Table 5.2.2-1: `Ipv6PrefixRm` — nullable `Ipv6Prefix`. -/
abbrev Ipv6PrefixRm := Option Ipv6Prefix

/-- Validity predicate for `Ipv6PrefixRm`. -/
def isValidIpv6PrefixRm : Ipv6PrefixRm → Bool
  | none => true
  | some s => isValidIpv6Prefix s

/-- Table 5.2.2-1: `MacAddr48` — hyphen-separated hexadecimal 48-bit MAC address. -/
abbrev MacAddr48 := String

/-- Validity predicate for `MacAddr48` (`XX-XX-XX-XX-XX-XX`). -/
def isValidMacAddr48 (s : MacAddr48) : Bool :=
  let groups := splitOnChar '-' s.toList
  groups.length == 6 && groups.all (fun g => g.length == 2 && g.all isHexChar)

/-- Table 5.2.2-1: `MacAddr48Rm` — nullable `MacAddr48`. -/
abbrev MacAddr48Rm := Option MacAddr48

/-- Validity predicate for `MacAddr48Rm`. -/
def isValidMacAddr48Rm : MacAddr48Rm → Bool
  | none => true
  | some s => isValidMacAddr48 s

/-- Table 5.2.2-1: `SupportedFeatures` — hexadecimal bitmask string (MSB first). -/
abbrev SupportedFeatures := String

/-- Validity predicate for `SupportedFeatures`: a string of hexadecimal digits
(`0-9`, `a-f`, `A-F`), each encoding 4 feature flags. The empty string (no
feature) matches the pattern `^[A-Fa-f0-9]*$`. -/
def isValidSupportedFeatures (s : SupportedFeatures) : Bool :=
  s.toList.all isHexChar

/-- Decodes one hexadecimal character into the 4-bit support flags
`(feature n+3, feature n+2, feature n+1, feature n)` per Table 5.2.2-3. -/
@[req "REQ-29571-5.2.2-004"]
def hexCharFeatureFlags? (c : Char) : Option (Bool × Bool × Bool × Bool) :=
  (hexVal? c).map fun v =>
    (v.testBit 3, v.testBit 2, v.testBit 1, v.testBit 0)

/-- Tests whether 1-based feature `feat` is supported in `SupportedFeatures` `s`.
The rightmost character encodes features 1..4, the next encodes 5..8, and so on;
features beyond the string width are treated as unsupported. -/
@[req "REQ-29571-5.2.2-003" "REQ-29571-5.2.2-005"]
def SupportedFeatures.supportsFeature (s : SupportedFeatures) (feat : Nat) : Bool :=
  if feat == 0 then false
  else
    let idx := feat - 1
    let charFromRight := idx / 4
    let bitPos := idx % 4
    let rev := s.toList.reverse
    match rev[charFromRight]? with
    | none => false
    | some c =>
      match hexVal? c with
      | none => false
      | some v => v.testBit bitPos

/-- Checks RFC 3986 unreserved characters. -/
def isUriUnreserved (c : Char) : Bool :=
  isAsciiAlnum c || c == '-' || c == '.' || c == '_' || c == '~'

/-- Checks RFC 3986 sub-delimiters. -/
def isUriSubDelim (c : Char) : Bool :=
  match c with
  | '!' | '$' | '&' | '\'' | '(' | ')' | '*' | '+' | ',' | ';' | '=' => true
  | _ => false

/-- Checks RFC 3986 general delimiters. -/
def isUriGenDelim (c : Char) : Bool :=
  match c with
  | ':' | '/' | '?' | '#' | '[' | ']' | '@' => true
  | _ => false

/-- Checks RFC 3986 scheme characters (`ALPHA / DIGIT / "+" / "-" / "."`). -/
def isUriSchemeChar (c : Char) : Bool :=
  isAsciiAlnum c || c == '+' || c == '-' || c == '.'

/-- Validates percent-encoding sequences (`%HH`) across a character list. -/
def hasValidPercentEncoding : List Char → Bool
  | [] => true
  | '%' :: h1 :: h2 :: rest => isHexChar h1 && isHexChar h2 && hasValidPercentEncoding rest
  | '%' :: _ => false
  | _ :: rest => hasValidPercentEncoding rest

/-- Checks that generic URI data contains no unescaped reserved characters
(only unreserved characters or valid `%HH` escapes). -/
def isValidPercentEncodedData (s : String) : Bool :=
  let rec go : List Char → Bool
    | [] => true
    | '%' :: h1 :: h2 :: rest => isHexChar h1 && isHexChar h2 && go rest
    | '%' :: _ => false
    | c :: rest => isUriUnreserved c && go rest
  go s.toList

/-- Checks that every character in a URI is allowed by RFC 3986 (with `%HH` escapes). -/
def hasOnlyValidUriChars : List Char → Bool
  | [] => true
  | '%' :: h1 :: h2 :: rest => isHexChar h1 && isHexChar h2 && hasOnlyValidUriChars rest
  | '%' :: _ => false
  | c :: rest =>
    (isUriUnreserved c || isUriGenDelim c || isUriSubDelim c) && hasOnlyValidUriChars rest

/-- Table 5.2.2-1: `Uri` — RFC 3986 URI string. -/
abbrev Uri := String

/-- Validity predicate for `Uri`: valid RFC 3986 scheme followed by `:`, allowed
URI characters, and well-formed `%HH` percent-encoding. -/
def isValidUri (s : Uri) : Bool :=
  let cs := s.toList
  match cs with
  | [] => false
  | first :: _ =>
    if !isAsciiAlpha first then false
    else
      let scheme := cs.takeWhile (· != ':')
      let after := cs.dropWhile (· != ':')
      match after with
      | ':' :: rest =>
        !scheme.isEmpty && scheme.all isUriSchemeChar && hasOnlyValidUriChars rest
      | _ => false

/-- Table 5.2.2-1: `UriRm` — nullable `Uri`. -/
abbrev UriRm := Option Uri

/-- Validity predicate for `UriRm`. -/
def isValidUriRm : UriRm → Bool
  | none => true
  | some s => isValidUri s

/-- Checks whether `cs` consists of 5 to 15 ASCII decimal digits. -/
def isDigits5to15 (cs : List Char) : Bool :=
  5 ≤ cs.length && cs.length ≤ 15 && cs.all isAsciiDigit

/-- Table 5.2.2-1: `VarUeId` — string representing a SUPI or GPSI. -/
abbrev VarUeId := String

/-- Structured classification of the known `VarUeId` prefixes from Table 5.2.2-1. -/
inductive VarUeIdKind where
  | imsi
  | nai
  | msisdn
  | extid
  | gci
  | gli
  | other
  deriving DecidableEq, Repr

/-- Classifies a `VarUeId` string according to the branches in Table 5.2.2-1. -/
def classifyVarUeId (s : VarUeId) : VarUeIdKind :=
  let cs := s.toList
  match stripPrefix? "imsi-".toList cs with
  | some r => if isDigits5to15 r then .imsi else .other
  | none =>
    match stripPrefix? "nai-".toList cs with
    | some r => if !r.isEmpty then .nai else .other
    | none =>
      match stripPrefix? "msisdn-".toList cs with
      | some r => if isDigits5to15 r then .msisdn else .other
      | none =>
        match stripPrefix? "extid-".toList cs with
        | some r =>
          match splitOnChar '@' r with
          | [lhs, rhs] => if !lhs.isEmpty && !rhs.isEmpty then .extid else .other
          | _ => .other
        | none =>
          match stripPrefix? "gci-".toList cs with
          | some r => if !r.isEmpty then .gci else .other
          | none =>
            match stripPrefix? "gli-".toList cs with
            | some r => if !r.isEmpty then .gli else .other
            | none => .other

/-- Validity predicate for `VarUeId`: matches one of the explicit identifier
patterns or the generic non-empty fallback branch (`|.+`) in Table 5.2.2-1. -/
def isValidVarUeId (s : VarUeId) : Bool :=
  !s.isEmpty

/-- Table 5.2.2-1: `VarUeIdRm` — nullable `VarUeId`. -/
abbrev VarUeIdRm := Option VarUeId

/-- Validity predicate for `VarUeIdRm`. -/
def isValidVarUeIdRm : VarUeIdRm → Bool
  | none => true
  | some s => isValidVarUeId s

/-- Validates the optional `<daylightSavingTime>` suffix (`"+1"` or `"+2"`). -/
def isValidDstSuffixChars : List Char → Bool
  | [] => true
  | ['+', '1'] => true
  | ['+', '2'] => true
  | _ => false

/-- Table 5.2.2-1: `TimeZone` — `<time-numoffset>` optionally followed by `"+1"` or `"+2"`. -/
abbrev TimeZone := String

/-- Validity predicate for `TimeZone`. -/
def isValidTimeZone (s : TimeZone) : Bool :=
  let cs := s.toList
  if cs.length < 6 then false
  else isValidTimeNumOffsetChars (cs.take 6) && isValidDstSuffixChars (cs.drop 6)

/-- What a `TimeZone` says: the offset from UTC in force, already adjusted for daylight saving
time, and the number of hours of that adjustment (`0` without one). -/
structure TimeZoneValue where
  adjustedOffsetMinutes : Int
  dstAdjustmentHours : Nat
  deriving DecidableEq, Repr

/-- The offset from UTC without the daylight saving adjustment. -/
def TimeZoneValue.standardOffsetMinutes (v : TimeZoneValue) : Int :=
  v.adjustedOffsetMinutes - 60 * v.dstAdjustmentHours

/-- Reads an RFC 3339 `time-numoffset` as signed minutes. -/
def timeNumOffsetMinutes? : List Char → Option Int
  | [sgn, h1, h2, ':', m1, m2] =>
    match parseDigits? [h1, h2], parseDigits? [m1, m2] with
    | some h, some m =>
      if h ≤ 23 && m ≤ 59 then
        if sgn == '+' then some (Int.ofNat (60 * h + m))
        else if sgn == '-' then some (-Int.ofNat (60 * h + m))
        else none
      else none
    | _, _ => none
  | _ => none

/-- Reads a `TimeZone`: `<time-numoffset>` is the time zone adjusted for daylight saving time,
the optional `<daylightSavingTime>` suffix is the adjustment that has been made. -/
@[req "REQ-29571-5.2.2-007" "REQ-29571-5.2.2-008"]
def parseTimeZone? (s : TimeZone) : Option TimeZoneValue :=
  let cs := s.toList
  (timeNumOffsetMinutes? (cs.take 6)).bind fun offset =>
    match cs.drop 6 with
    | [] => some { adjustedOffsetMinutes := offset, dstAdjustmentHours := 0 }
    | ['+', '1'] => some { adjustedOffsetMinutes := offset, dstAdjustmentHours := 1 }
    | ['+', '2'] => some { adjustedOffsetMinutes := offset, dstAdjustmentHours := 2 }
    | _ => none

/-- Table 5.2.2-1: `TimeZoneRm` — nullable `TimeZone`. -/
abbrev TimeZoneRm := Option TimeZone

/-- Validity predicate for `TimeZoneRm`. -/
def isValidTimeZoneRm : TimeZoneRm → Bool
  | none => true
  | some s => isValidTimeZone s

/-- Table 5.2.2-1: `StnSr` — Session Transfer Number for SR (TS 23.003 clause 18.6). -/
abbrev StnSr := String

/-- Validity predicate for `StnSr`: non-empty string of 1 to 15 ASCII decimal digits. -/
def isValidStnSr (s : StnSr) : Bool :=
  let cs := s.toList
  1 ≤ cs.length && cs.length ≤ 15 && cs.all isAsciiDigit

/-- Table 5.2.2-1: `StnSrRm` — nullable `StnSr`. -/
abbrev StnSrRm := Option StnSr

/-- Validity predicate for `StnSrRm`. -/
def isValidStnSrRm : StnSrRm → Bool
  | none => true
  | some s => isValidStnSr s

/-- Table 5.2.2-1: `CMsisdn` — correlation MSISDN matching `^[0-9]{5,15}$`. -/
abbrev CMsisdn := String

/-- Validity predicate for `CMsisdn`. -/
def isValidCMsisdn (s : CMsisdn) : Bool :=
  isDigits5to15 s.toList

/-- Table 5.2.2-1: `CMsisdnRm` — nullable `CMsisdn`. -/
abbrev CMsisdnRm := Option CMsisdn

/-- Validity predicate for `CMsisdnRm`. -/
def isValidCMsisdnRm : CMsisdnRm → Bool
  | none => true
  | some s => isValidCMsisdn s

/-- Table 5.2.2-1: `MonthOfYear` — integer in `[1, 12]` (`1` = January, `12` = December). -/
abbrev MonthOfYear := Int

/-- Validity predicate for `MonthOfYear`. -/
def isValidMonthOfYear (m : MonthOfYear) : Bool :=
  1 ≤ m && m ≤ 12

/-- Maps a `MonthOfYear` value (`1..12`) to its English month name. -/
@[req "REQ-29571-5.2.2-009" "REQ-29571-5.2.2-010"]
def monthOfYearName? : MonthOfYear → Option String
  | 1 => some "January"
  | 2 => some "February"
  | 3 => some "March"
  | 4 => some "April"
  | 5 => some "May"
  | 6 => some "June"
  | 7 => some "July"
  | 8 => some "August"
  | 9 => some "September"
  | 10 => some "October"
  | 11 => some "November"
  | 12 => some "December"
  | _ => none

/-- Table 5.2.2-1: `DayOfWeek` — integer in `[1, 7]` (`1` = Monday, `7` = Sunday). -/
abbrev DayOfWeek := Int

/-- Validity predicate for `DayOfWeek`. -/
def isValidDayOfWeek (d : DayOfWeek) : Bool :=
  1 ≤ d && d ≤ 7

/-- Maps a `DayOfWeek` value (`1..7`) to its English weekday name. -/
@[req "REQ-29571-5.2.2-011" "REQ-29571-5.2.2-012"]
def dayOfWeekName? : DayOfWeek → Option String
  | 1 => some "Monday"
  | 2 => some "Tuesday"
  | 3 => some "Wednesday"
  | 4 => some "Thursday"
  | 5 => some "Friday"
  | 6 => some "Saturday"
  | 7 => some "Sunday"
  | _ => none

/-- Table 5.2.2-1: `TimeOfDay` — RFC 3339 `partial-time` or `full-time`. -/
abbrev TimeOfDay := String

/-- Validity predicate for `TimeOfDay`. -/
def isValidTimeOfDay (s : TimeOfDay) : Bool :=
  let cs := s.toList
  isValidPartialTimeChars cs || isValidFullTimeChars cs

/-- Table 5.2.2-1: `EmptyObject` — empty JSON object `{ }` (`additionalProperties: false`). -/
structure EmptyObject where
  deriving DecidableEq, Repr

/-- Validity predicate for `EmptyObject` represented as a JSON value. -/
def isValidEmptyObject : JsonValue → Bool
  | .obj [] => true
  | _ => false

/-- Validates a non-TLD FQDN label (`[0-9A-Za-z]([-0-9A-Za-z]{0,61}[0-9A-Za-z])?`). -/
def isValidFqdnLabel (cs : List Char) : Bool :=
  match cs with
  | [] => false
  | [c] => isAsciiAlnum c
  | c :: rest =>
    cs.length ≤ 63 &&
    isAsciiAlnum c &&
    isAsciiAlnum (rest.getLastD c) &&
    rest.all (fun x => isAsciiAlnum x || x == '-')

/-- Validates a TLD FQDN label (`[A-Za-z]{2,63}`). -/
def isValidFqdnTld (cs : List Char) : Bool :=
  2 ≤ cs.length && cs.length ≤ 63 && cs.all isAsciiAlpha

/-- Table 5.2.2-1: `Fqdn` — Fully Qualified Domain Name. -/
abbrev Fqdn := String

/-- Validity predicate for `Fqdn`: length in `[4, 253]`, at least two labels
matching `^([0-9A-Za-z]([-0-9A-Za-z]{0,61}[0-9A-Za-z])?\.)+[A-Za-z]{2,63}\.?$`. -/
def isValidFqdn (s : Fqdn) : Bool :=
  let len := s.length
  if !(4 ≤ len && len ≤ 253) then false
  else
    let cs := s.toList
    let trimmed := if listEndsWith ['.'] cs then cs.take (cs.length - 1) else cs
    let labels := splitOnChar '.' trimmed
    match labels.reverse with
    | tld :: prefixRev =>
      !prefixRev.isEmpty &&
      isValidFqdnTld tld &&
      prefixRev.all isValidFqdnLabel
    | [] => false

/-- Case-insensitive equality for FQDNs (TS 23.003 clause 19.4.2.1). -/
@[req "REQ-29571-5.2.2-013"]
def Fqdn.equiv (a b : Fqdn) : Bool :=
  asciiToLower a == asciiToLower b

/-- Case-insensitive equivalence is reflexive. -/
theorem Fqdn.equiv_refl (a : Fqdn) : Fqdn.equiv a a = true := by
  simp [Fqdn.equiv]

/-- Case-insensitive equivalence is symmetric. -/
theorem Fqdn.equiv_symm {a b : Fqdn} (h : Fqdn.equiv a b = true) : Fqdn.equiv b a = true := by
  simp [Fqdn.equiv] at h ⊢
  exact h.symm

/-- Case-insensitive equivalence is transitive. -/
theorem Fqdn.equiv_trans {a b c : Fqdn} (h1 : Fqdn.equiv a b = true) (h2 : Fqdn.equiv b c = true) :
    Fqdn.equiv a c = true := by
  simp [Fqdn.equiv] at h1 h2 ⊢
  exact h1.trans h2

/-- Table 5.2.2-1: `FqdnRm` — nullable `Fqdn`. -/
abbrev FqdnRm := Option Fqdn

/-- Validity predicate for `FqdnRm`. -/
def isValidFqdnRm : FqdnRm → Bool
  | none => true
  | some s => isValidFqdn s

/-- Table 5.2.2-1: `DiameterIdentity` — alias for `Fqdn` (RFC 6733 clause 4.3). -/
abbrev DiameterIdentity := Fqdn

/-- Validity predicate for `DiameterIdentity`. -/
def isValidDiameterIdentity (s : DiameterIdentity) : Bool :=
  isValidFqdn s

/-- Table 5.2.2-1: `DiameterIdentityRm` — nullable `DiameterIdentity`. -/
abbrev DiameterIdentityRm := FqdnRm

/-- Validity predicate for `DiameterIdentityRm`. -/
def isValidDiameterIdentityRm : DiameterIdentityRm → Bool
  | none => true
  | some s => isValidDiameterIdentity s

/-! ## Clause 5.2.3: Enumerations -/

/-- Clause 5.2.3.1 (Table 5.2.3.1-1): `PatchOperation`. -/
inductive PatchOperation where
  | add
  | copy
  | move
  | remove
  | replace
  | test
  deriving DecidableEq, Repr

/-- Wire string representation of `PatchOperation`. -/
def PatchOperation.toString : PatchOperation → String
  | .add => "add"
  | .copy => "copy"
  | .move => "move"
  | .remove => "remove"
  | .replace => "replace"
  | .test => "test"

/-- Parses a wire string into `PatchOperation`. -/
def PatchOperation.ofString? : String → Option PatchOperation
  | "add" => some .add
  | "copy" => some .copy
  | "move" => some .move
  | "remove" => some .remove
  | "replace" => some .replace
  | "test" => some .test
  | _ => none

theorem PatchOperation.ofString?_toString (e : PatchOperation) :
    PatchOperation.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Clause 5.2.3.2 (Table 5.2.3.2-1): `UriScheme`. -/
inductive UriScheme where
  | http
  | https
  deriving DecidableEq, Repr

/-- Wire string representation of `UriScheme`. -/
def UriScheme.toString : UriScheme → String
  | .http => "http"
  | .https => "https"

/-- Parses a wire string into `UriScheme`. -/
def UriScheme.ofString? : String → Option UriScheme
  | "http" => some .http
  | "https" => some .https
  | _ => none

theorem UriScheme.ofString?_toString (e : UriScheme) :
    UriScheme.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Clause 5.2.3.3 (Table 5.2.3.3-1): `ChangeType`. -/
inductive ChangeType where
  | add
  | move
  | remove
  | replace
  deriving DecidableEq, Repr

/-- Wire string representation of `ChangeType`. -/
def ChangeType.toString : ChangeType → String
  | .add => "ADD"
  | .move => "MOVE"
  | .remove => "REMOVE"
  | .replace => "REPLACE"

/-- Parses a wire string into `ChangeType`. -/
def ChangeType.ofString? : String → Option ChangeType
  | "ADD" => some .add
  | "MOVE" => some .move
  | "REMOVE" => some .remove
  | "REPLACE" => some .replace
  | _ => none

theorem ChangeType.ofString?_toString (e : ChangeType) :
    ChangeType.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Clause 5.2.3.4 (Table 5.2.3.4-1): `HttpMethod`. -/
inductive HttpMethod where
  | get
  | post
  | put
  | delete
  | patch
  | options
  | head
  | connect
  | trace
  deriving DecidableEq, Repr

/-- Wire string representation of `HttpMethod`. -/
def HttpMethod.toString : HttpMethod → String
  | .get => "GET"
  | .post => "POST"
  | .put => "PUT"
  | .delete => "DELETE"
  | .patch => "PATCH"
  | .options => "OPTIONS"
  | .head => "HEAD"
  | .connect => "CONNECT"
  | .trace => "TRACE"

/-- Parses a wire string into `HttpMethod`. -/
def HttpMethod.ofString? : String → Option HttpMethod
  | "GET" => some .get
  | "POST" => some .post
  | "PUT" => some .put
  | "DELETE" => some .delete
  | "PATCH" => some .patch
  | "OPTIONS" => some .options
  | "HEAD" => some .head
  | "CONNECT" => some .connect
  | "TRACE" => some .trace
  | _ => none

theorem HttpMethod.ofString?_toString (e : HttpMethod) :
    HttpMethod.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Clause 5.2.3.5 (Table 5.2.3.5-1): `NullValue`. -/
inductive NullValue where
  | null
  deriving DecidableEq, Repr

/-- Wire string representation of `NullValue`. -/
def NullValue.toString : NullValue → String
  | .null => "null"

/-- Parses a wire string into `NullValue`. -/
def NullValue.ofString? : String → Option NullValue
  | "null" => some .null
  | _ => none

theorem NullValue.ofString?_toString (e : NullValue) :
    NullValue.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Clause 5.2.3.6 (Table 5.2.3.6-1): `MatchingOperator`. -/
inductive MatchingOperator where
  | fullMatch
  | matchAll
  | startsWith
  | notStartWith
  | endsWith
  | notEndWith
  | contains
  | notContain
  deriving DecidableEq, Repr

/-- Wire string representation of `MatchingOperator`. -/
def MatchingOperator.toString : MatchingOperator → String
  | .fullMatch => "FULL_MATCH"
  | .matchAll => "MATCH_ALL"
  | .startsWith => "STARTS_WITH"
  | .notStartWith => "NOT_START_WITH"
  | .endsWith => "ENDS_WITH"
  | .notEndWith => "NOT_END_WITH"
  | .contains => "CONTAINS"
  | .notContain => "NOT_CONTAIN"

/-- Parses a wire string into `MatchingOperator`. -/
def MatchingOperator.ofString? : String → Option MatchingOperator
  | "FULL_MATCH" => some .fullMatch
  | "MATCH_ALL" => some .matchAll
  | "STARTS_WITH" => some .startsWith
  | "NOT_START_WITH" => some .notStartWith
  | "ENDS_WITH" => some .endsWith
  | "NOT_END_WITH" => some .notEndWith
  | "CONTAINS" => some .contains
  | "NOT_CONTAIN" => some .notContain
  | _ => none

theorem MatchingOperator.ofString?_toString (e : MatchingOperator) :
    MatchingOperator.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Clause 5.2.3.7 (Table 5.2.3.7-1): `UpfPacketInspectionFunctionality`. -/
inductive UpfPacketInspectionFunctionality where
  | deepPacketInspection
  | macFilterBasedPacketDetection
  | ipFilterBasedPacketDetection
  deriving DecidableEq, Repr

/-- Wire string representation of `UpfPacketInspectionFunctionality`. -/
def UpfPacketInspectionFunctionality.toString : UpfPacketInspectionFunctionality → String
  | .deepPacketInspection => "DEEP_PACKET_INSPECTION"
  | .macFilterBasedPacketDetection => "MAC_FILTER_BASED_PACKET_DETECTION"
  | .ipFilterBasedPacketDetection => "IP_FILTER_BASED_PACKET_DETECTION"

/-- Parses a wire string into `UpfPacketInspectionFunctionality`. -/
def UpfPacketInspectionFunctionality.ofString? : String → Option UpfPacketInspectionFunctionality
  | "DEEP_PACKET_INSPECTION" => some .deepPacketInspection
  | "MAC_FILTER_BASED_PACKET_DETECTION" => some .macFilterBasedPacketDetection
  | "IP_FILTER_BASED_PACKET_DETECTION" => some .ipFilterBasedPacketDetection
  | _ => none

theorem UpfPacketInspectionFunctionality.ofString?_toString (e : UpfPacketInspectionFunctionality) :
    UpfPacketInspectionFunctionality.ofString? e.toString = some e := by
  cases e <;> rfl

/-! ## External type placeholders referenced by clause 5.2.1A and clause 5.2.4 -/

/-- External type placeholder for `AccessTokenErr` (TS 29.510). -/
abbrev AccessTokenErr := JsonValue

/-- External type placeholder for `AccessTokenReq` (TS 29.510). -/
abbrev AccessTokenReq := JsonValue

/-- External type placeholder for `NoProfileMatchInfo` (TS 29.510). -/
abbrev NoProfileMatchInfo := JsonValue

/-- External type placeholder for `NfInstanceId` (TS 29.510 / RFC 4122 UUID string). -/
abbrev NfInstanceId := String

/-- External type placeholder for `ServiceName` (TS 29.510). -/
abbrev ServiceName := String

/-- External type placeholder for `TimeWindow` (TS 29.122). -/
structure TimeWindow where
  startTime : DateTime
  stopTime : DateTime
  deriving DecidableEq, Repr

/-- Validity check for the external `TimeWindow` placeholder. -/
def TimeWindow.valid (tw : TimeWindow) : Bool :=
  isValidDateTime tw.startTime && isValidDateTime tw.stopTime

/-! ## Clause 5.2.4: Structured Data Types -/

/-- Validates an `apiVersionInUri` value (TS 29.510, e.g. `"v1"`). -/
def isValidApiVersionInUri (s : String) : Bool :=
  match s.toList with
  | 'v' :: rest => !rest.isEmpty && rest.all isAsciiDigit
  | _ => false

/-- The `reason` of a failed PATCH operation: the message followed by the array
index of the operation, in the form of the example of the specification. -/
@[req "REQ-29571-5.2.4.6-006" "REQ-29571-5.2.4.18-001"]
def failedOpReason (message : String) (index : Nat) : String :=
  message ++ " [failed operation index: " ++ toString index ++ "]"

/-- Checks whether a human-readable `reason` string includes a PATCH failed
operation index tag (`"[failed operation index: <digits>]"`). -/
def hasFailedOpIndex (reason : String) : Bool :=
  let tag := "[failed operation index: ".toList
  let rec go : List Char → Bool
    | [] => false
    | rest@(_ :: xs) =>
      if listStartsWith tag rest then
        let after := rest.drop tag.length
        let digits := after.takeWhile isAsciiDigit
        let tail := after.dropWhile isAsciiDigit
        !digits.isEmpty && listStartsWith [']'] tail
      else go xs
  go reason.toList

/-- Structured representation of the `param` field formats in Table 5.2.4.6-1. -/
inductive InvalidParamKind where
  | jsonPointer (ptr : String)
  | header (name : String)
  | query (name : String)
  | pathVar (name : String)
  | accessTokenClaim (name : String)
  deriving DecidableEq, Repr

/-- Formats a JSON body parameter name as a JSON Pointer. -/
def formatJsonPointerParam (ptr : String) : String := ptr

/-- Formats an HTTP header parameter name with the `"header: "` prefix. -/
def formatHeaderParam (name : String) : String := "header: " ++ name

/-- Formats a query parameter name with the `"query: "` prefix. -/
def formatQueryParam (name : String) : String := "query: " ++ name

/-- Formats a URI path variable parameter name wrapped in braces. -/
def formatPathVarParam (name : String) : String := "{" ++ name ++ "}"

/-- Formats a missing OAuth2 access token claim name with `"access-token-claim: "`. -/
def formatAccessTokenClaimParam (name : String) : String := "access-token-claim: " ++ name

/-- Checks whether `s` encodes a non-empty JSON Pointer invalid parameter name. -/
def isValidJsonPointerParam (s : String) : Bool :=
  !s.isEmpty && isValidJsonPointer s

/-- Checks whether `s` encodes an HTTP header invalid parameter name. -/
def isValidHeaderParam (s : String) : Bool :=
  match stripPrefix? "header: ".toList s.toList with
  | some r => !r.isEmpty
  | none => false

/-- Checks whether `s` encodes a query invalid parameter name. -/
def isValidQueryParam (s : String) : Bool :=
  match stripPrefix? "query: ".toList s.toList with
  | some r => !r.isEmpty
  | none => false

/-- Checks whether `s` encodes a URI path variable invalid parameter name. -/
def isValidPathVarParam (s : String) : Bool :=
  match s.toList with
  | '{' :: rest =>
    match stripSuffix? ['}'] rest with
    | some inner => !inner.isEmpty && !inner.contains '{' && !inner.contains '}'
    | none => false
  | _ => false

/-- Checks whether `s` encodes a missing OAuth2 access token claim parameter name. -/
def isValidAccessTokenClaimParam (s : String) : Bool :=
  match stripPrefix? "access-token-claim: ".toList s.toList with
  | some r => !r.isEmpty
  | none => false

/-- Formats an `InvalidParamKind` into its wire string encoding: the kind of the invalid
parameter selects the format of Table 5.2.4.6-1. -/
@[req "REQ-29571-5.2.4.6-002" "REQ-29571-5.2.4.6-003" "REQ-29571-5.2.4.6-004"
  "REQ-29571-5.2.4.6-005"]
def InvalidParamKind.format : InvalidParamKind → String
  | .jsonPointer ptr => formatJsonPointerParam ptr
  | .header name => formatHeaderParam name
  | .query name => formatQueryParam name
  | .pathVar name => formatPathVarParam name
  | .accessTokenClaim name => formatAccessTokenClaimParam name

/-- Validates the syntax of an `InvalidParam.param` string against any of the
five formats defined in Table 5.2.4.6-1. -/
def isValidInvalidParamName (s : String) : Bool :=
  let cs := s.toList
  if cs.isEmpty then false
  else
    match stripPrefix? "header: ".toList cs with
    | some r => !r.isEmpty
    | none =>
      match stripPrefix? "query: ".toList cs with
      | some r => !r.isEmpty
      | none =>
        match stripPrefix? "access-token-claim: ".toList cs with
        | some r => !r.isEmpty
        | none =>
          match cs with
          | '{' :: rest =>
            match stripSuffix? ['}'] rest with
            | some inner => !inner.isEmpty && !inner.contains '{' && !inner.contains '}'
            | none => false
          | _ => isValidJsonPointer s

/-- Clause 5.2.4.6 (Table 5.2.4.6-1): `InvalidParam`. -/
structure InvalidParam where
  param : String
  reason : Option String := none
  deriving DecidableEq, Repr

/-- Validity predicate for `InvalidParam`. -/
def InvalidParam.valid (p : InvalidParam) : Bool :=
  isValidInvalidParamName p.param

/-- Checks whether a PATCH-related `InvalidParam` carries a failed operation index. -/
def InvalidParam.hasPatchFailureIndex (p : InvalidParam) : Bool :=
  match p.reason with
  | some r => hasFailedOpIndex r
  | none => false

/-- An `InvalidParam` without `reason` reports no PATCH failed operation index. -/
theorem InvalidParam.hasPatchFailureIndex_none (param : String) :
    InvalidParam.hasPatchFailureIndex { param, reason := none } = false := rfl

/-- `invalidParams` built from parameter names; absent when there is no name, as the array has at
least one element. -/
def InvalidParam.ofNames : List String → Option (List InvalidParam)
  | [] => none
  | ns => some (ns.map fun n => { param := n })

/-- Context flags for conditional/contextual checks of `ProblemDetails` (Table 5.2.4.1-1). -/
structure ProblemDetailsContext where
  appErrorAvailable : Bool := false
  unsupportedQueryParam : Bool := false
  serviceDefinesFeatures : Bool := false
  producerSupportsNoFeatures : Bool := false
  scpTokenRejectedByNrf : Bool := false
  expectedAccessTokenError : Option AccessTokenErr := none
  expectedAccessTokenRequest : Option AccessTokenReq := none
  expectedNrfId : Option Fqdn := none
  scpMajorVersionMismatch : Bool := false
  knownMajorApiVersions : List String := []
  scpDiscoveryNoProfiles : Bool := false
  deriving DecidableEq, Repr

/-- Clause 5.2.4.1 (Table 5.2.4.1-1): `ProblemDetails`. -/
structure ProblemDetails where
  type : Option Uri := none
  title : Option String := none
  status : Option Int := none
  detail : Option String := none
  instanceUri : Option Uri := none
  cause : Option String := none
  invalidParams : Option (List InvalidParam) := none
  supportedFeatures : Option SupportedFeatures := none
  accessTokenError : Option AccessTokenErr := none
  accessTokenRequest : Option AccessTokenReq := none
  nrfId : Option Fqdn := none
  supportedApiVersions : Option (List String) := none
  noProfileMatchInfo : Option NoProfileMatchInfo := none
  deriving DecidableEq, Repr

/-- Names carried in `invalidParams`. -/
def ProblemDetails.invalidParamNames (p : ProblemDetails) : List String :=
  (p.invalidParams.getD []).map (·.param)

theorem ProblemDetails.invalidParamNames_ofNames (p : ProblemDetails) (ns : List String)
    (h : p.invalidParams = InvalidParam.ofNames ns) : p.invalidParamNames = ns := by
  cases ns <;> simp [ProblemDetails.invalidParamNames, h, InvalidParam.ofNames, Function.comp_def]

/-- Checks format of `supportedApiVersions` entries as `apiVersionInUri`. -/
@[req "REQ-29571-5.2.4.1-013"]
def ProblemDetails.supportedApiVersionsFormatValid (p : ProblemDetails) : Bool :=
  match p.supportedApiVersions with
  | none => true
  | some vs => !vs.isEmpty && vs.all isValidApiVersionInUri

/-- Validity predicate for `ProblemDetails` checking field formats and cardinalities. -/
@[req "REQ-29571-5.2.4.1-013"]
def ProblemDetails.valid (p : ProblemDetails) : Bool :=
  (match p.type with | none => true | some u => isValidUri u) &&
  (match p.instanceUri with | none => true | some u => isValidUri u) &&
  (match p.invalidParams with | none => true | some ps => !ps.isEmpty && ps.all InvalidParam.valid) &&
  (match p.supportedFeatures with | none => true | some sf => isValidSupportedFeatures sf) &&
  (match p.nrfId with | none => true | some f => isValidFqdn f) &&
  p.supportedApiVersionsFormatValid

/-- Consistency check that two occurrences with the same `type` keep the same `title`. -/
@[req "REQ-29571-5.2.4.1-001"]
def ProblemDetails.titleConsistent (a b : ProblemDetails) : Bool :=
  if a.type == b.type then a.title == b.title else true

/-- A `ProblemDetails` value is always title-consistent with itself. -/
theorem ProblemDetails.titleConsistent_refl (a : ProblemDetails) :
    ProblemDetails.titleConsistent a a = true := by
  simp [ProblemDetails.titleConsistent]

/-- Whether a producer follows the recommendation to send `cause` when application error
information is available. It only looks at presence. -/
def ProblemDetails.causeValidInContext (ctx : ProblemDetailsContext) (p : ProblemDetails) : Bool :=
  !ctx.appErrorAvailable || p.cause.isSome

/-- The recommendation on `cause`: when application error information is available, `cause` is
present and provides it. A recommendation: it is not part of `validInContext`. -/
@[req "REQ-29571-5.2.4.1-002"]
def ProblemDetails.causeFollowsRecommendation (appError : Option String)
    (p : ProblemDetails) : Bool :=
  appError.all fun e => p.cause == some e

/-- Checks presence of `supportedFeatures` when rejecting an unsupported query
parameter for a service defining at least one feature. -/
@[req "REQ-29571-5.2.4.1-003"]
def ProblemDetails.supportedFeaturesPresentInContext (ctx : ProblemDetailsContext)
    (p : ProblemDetails) : Bool :=
  !(ctx.unsupportedQueryParam && ctx.serviceDefinesFeatures) || p.supportedFeatures.isSome

/-- Checks that `supportedFeatures` is `"0"` when the producer supports no features. -/
def ProblemDetails.supportedFeaturesValueValid (ctx : ProblemDetailsContext)
    (p : ProblemDetails) : Bool :=
  match p.supportedFeatures with
  | some sf => if ctx.producerSupportsNoFeatures then sf == "0" else true
  | none => true

/-- Whether a producer follows the recommendations on `accessTokenError` when the SCP token
request was rejected. Recommendations: they are not part of `validInContext`. -/
@[req "REQ-29571-5.2.4.1-005" "REQ-29571-5.2.4.1-006"]
def ProblemDetails.accessTokenErrorValidInContext (ctx : ProblemDetailsContext)
    (p : ProblemDetails) : Bool :=
  (!ctx.scpTokenRejectedByNrf || p.accessTokenError.isSome) &&
  (match p.accessTokenError, ctx.expectedAccessTokenError with
    | some e, some exp => e == exp
    | _, _ => true)

/-- Content of `accessTokenRequest`: after a rejection by the NRF it is the request that the
SCP sent. -/
@[req "REQ-29571-5.2.4.1-008"]
def ProblemDetails.accessTokenRequestValidInContext (ctx : ProblemDetailsContext)
    (p : ProblemDetails) : Bool :=
  match p.accessTokenRequest, ctx.scpTokenRejectedByNrf, ctx.expectedAccessTokenRequest with
  | some r, true, some exp => r == exp
  | _, _, _ => true

/-- Content of `nrfId`: after a rejection by the NRF it identifies that NRF
(case-insensitive FQDN equivalence). -/
@[req "REQ-29571-5.2.4.1-010"]
def ProblemDetails.nrfIdValidInContext (ctx : ProblemDetailsContext)
    (p : ProblemDetails) : Bool :=
  match p.nrfId, ctx.scpTokenRejectedByNrf, ctx.expectedNrfId with
  | some n, true, some exp => Fqdn.equiv n exp
  | _, _, _ => true

/-- Content of `supportedApiVersions`: MAJOR versions known to be supported. -/
@[req "REQ-29571-5.2.4.1-012"]
def ProblemDetails.supportedApiVersionsValidInContext (ctx : ProblemDetailsContext)
    (p : ProblemDetails) : Bool :=
  match p.supportedApiVersions with
  | none => true
  | some vs => !vs.isEmpty && vs.all (fun v => ctx.knownMajorApiVersions.contains v)

/-- Checks contextual presence and value rules of `ProblemDetails` (Table 5.2.4.1-1). -/
def ProblemDetails.validInContext (ctx : ProblemDetailsContext) (p : ProblemDetails) : Bool :=
  p.valid &&
  p.supportedFeaturesPresentInContext ctx &&
  p.supportedFeaturesValueValid ctx &&
  p.accessTokenRequestValidInContext ctx &&
  p.nrfIdValidInContext ctx &&
  p.supportedApiVersionsValidInContext ctx

/-- `accessTokenRequest` may be present after the NRF rejected the access token request of the
SCP: adding the request that was sent keeps a valid `ProblemDetails` valid. -/
@[req "REQ-29571-5.2.4.1-007"]
theorem ProblemDetails.accessTokenRequest_permitted (ctx : ProblemDetailsContext)
    (p : ProblemDetails) (r : AccessTokenReq) (hRejected : ctx.scpTokenRejectedByNrf = true)
    (hSent : ctx.expectedAccessTokenRequest = some r) (h : p.validInContext ctx = true) :
    ({ p with accessTokenRequest := some r }).validInContext ctx = true := by
  simp only [ProblemDetails.validInContext, Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, _⟩, h5⟩, h6⟩ := h
  refine ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, ?_⟩, h5⟩, h6⟩
  simp [ProblemDetails.accessTokenRequestValidInContext, hRejected, hSent]

/-- `nrfId` may be present after the NRF rejected the access token request of the SCP: adding
the FQDN of that NRF keeps a valid `ProblemDetails` valid. -/
@[req "REQ-29571-5.2.4.1-009"]
theorem ProblemDetails.nrfId_permitted (ctx : ProblemDetailsContext) (p : ProblemDetails)
    (n : Fqdn) (hRejected : ctx.scpTokenRejectedByNrf = true)
    (hNrf : ctx.expectedNrfId = some n) (hSame : Fqdn.equiv n n = true)
    (hFqdn : isValidFqdn n = true) (h : p.validInContext ctx = true) :
    ({ p with nrfId := some n }).validInContext ctx = true := by
  simp only [ProblemDetails.validInContext, ProblemDetails.valid, Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨v1, v2⟩, v3⟩, v4⟩, _⟩, v6⟩, h2⟩, h3⟩, h4⟩, _⟩, h6⟩ := h
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨v1, v2⟩, v3⟩, v4⟩, hFqdn⟩, v6⟩, h2⟩, h3⟩, h4⟩, ?_⟩, h6⟩
  simp [ProblemDetails.nrfIdValidInContext, hRejected, hNrf, hSame]

/-- `supportedApiVersions` may be present when no producer matched the MAJOR version of the
request and supported MAJOR versions are known: adding them keeps a valid `ProblemDetails`
valid. -/
@[req "REQ-29571-5.2.4.1-011"]
theorem ProblemDetails.supportedApiVersions_permitted (ctx : ProblemDetailsContext)
    (p : ProblemDetails) (_hMismatch : ctx.scpMajorVersionMismatch = true)
    (hKnown : ctx.knownMajorApiVersions.isEmpty = false)
    (hFormat : ctx.knownMajorApiVersions.all isValidApiVersionInUri = true)
    (h : p.validInContext ctx = true) :
    ({ p with supportedApiVersions := some ctx.knownMajorApiVersions }).validInContext ctx
      = true := by
  simp only [ProblemDetails.validInContext, ProblemDetails.valid, Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨v1, v2⟩, v3⟩, v4⟩, v5⟩, _⟩, h2⟩, h3⟩, h4⟩, h5⟩, _⟩ := h
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨v1, v2⟩, v3⟩, v4⟩, v5⟩, ?_⟩, h2⟩, h3⟩, h4⟩, h5⟩, ?_⟩
  · simp only [ProblemDetails.supportedApiVersionsFormatValid, hKnown, hFormat, Bool.not_false,
      Bool.and_self]
  · simp [ProblemDetails.supportedApiVersionsValidInContext, hKnown]

/-- `noProfileMatchInfo` may be present when an SCP discovery returned no profiles. -/
@[req "REQ-29571-5.2.4.1-014"]
theorem ProblemDetails.noProfileMatchInfo_permitted (ctx : ProblemDetailsContext)
    (p : ProblemDetails) (i : NoProfileMatchInfo) (_hNone : ctx.scpDiscoveryNoProfiles = true)
    (h : p.validInContext ctx = true) :
    ({ p with noProfileMatchInfo := some i }).validInContext ctx = true := h

/-- Clause 5.2.4.2 (Table 5.2.4.2-1): `Link`. -/
structure Link where
  href : Uri
  deriving DecidableEq, Repr

/-- Validity predicate for `Link`. -/
def Link.valid (l : Link) : Bool :=
  isValidUri l.href

/-- Clause 5.2.4.7: `LinkRm` — nullable `Link`. -/
abbrev LinkRm := Option Link

/-- Validity predicate for `LinkRm`. -/
def LinkRm.valid : LinkRm → Bool
  | none => true
  | some l => l.valid

/-- Clause 5.2.4.4 (Table 5.2.4.4-1): `LinksValueSchema` — mutually exclusive
choice between a non-empty array of `Link` and a single `Link`. -/
inductive LinksValueSchema where
  | many (links : List Link)
  | single (link : Link)
  deriving DecidableEq, Repr

/-- Validity predicate for `LinksValueSchema`. -/
def LinksValueSchema.valid : LinksValueSchema → Bool
  | .many ls => !ls.isEmpty && ls.all Link.valid
  | .single l => l.valid

/-- Clause 5.2.4.5 (Table 5.2.4.5-1): `SelfLink`. -/
structure SelfLink where
  self : Link
  deriving DecidableEq, Repr

/-- Validity predicate for `SelfLink`. -/
def SelfLink.valid (s : SelfLink) : Bool :=
  s.self.valid

/-- Clause 5.2.4.3 (Table 5.2.4.3-1): `PatchItem`. -/
structure PatchItem where
  op : PatchOperation
  path : String
  fromPtr : Option String := none
  value : Option JsonValue := none
  deriving DecidableEq, Repr

/-- Validity predicate for `PatchItem`: validates JSON Pointer syntax and
operation-dependent presence of `from` and `value` (allowing `null`). -/
@[req "REQ-29571-5.2.4.3-002" "REQ-29571-5.2.4.3-003"]
def PatchItem.valid (item : PatchItem) : Bool :=
  isValidJsonPointer item.path &&
  (match item.op with
    | .move | .copy =>
      match item.fromPtr with
      | some f => isValidJsonPointer f
      | none => false
    | _ =>
      match item.fromPtr with
      | some f => isValidJsonPointer f
      | none => true) &&
  (match item.op with
    | .add | .replace | .test => item.value.isSome
    | _ => true)

/-- Applies one `PatchItem` to a document: the operation acts on the location that `path`
references. Returns `none` if the pointer, an operand or the target is missing, or if a `test`
fails. -/
@[req "REQ-29571-5.2.4.3-001"]
def PatchItem.apply (doc : JsonValue) (item : PatchItem) : Option JsonValue :=
  match parseJsonPointer? item.path with
  | none => none
  | some pathToks =>
    match item.op with
    | .add => item.value.bind (jsonAddTokens doc pathToks)
    | .remove => jsonRemoveTokens doc pathToks
    | .replace => item.value.bind (jsonReplaceTokens doc pathToks)
    | .move => (item.fromPtr.bind parseJsonPointer?).bind (jsonMoveTokens doc · pathToks)
    | .copy =>
      ((item.fromPtr.bind parseJsonPointer?).bind (jsonGetTokens doc)).bind
        (jsonAddTokens doc pathToks)
    | .test =>
      item.value.bind fun v => if jsonGetTokens doc pathToks = some v then some doc else none

/-- Type-checked validity predicate for `PatchItem`, verifying that `value` matches
the target resource's JSON type (or is `null`). -/
@[req "REQ-29571-5.2.4.3-005"]
def PatchItem.validWithType (item : PatchItem) (expected : JsonType) : Bool :=
  item.valid &&
  match item.value with
  | none => true
  | some .null => true
  | some v => v.kind == expected

/-- `null` is always accepted as `PatchItem.value` for `add`/`replace`/`test`. -/
theorem PatchItem.null_allowed_validWithType (op : PatchOperation) (path : String)
    (expected : JsonType) (hPath : isValidJsonPointer path = true)
    (hOp : op = .add ∨ op = .replace ∨ op = .test) :
    PatchItem.validWithType { op, path, fromPtr := none, value := some .null } expected = true := by
  rcases hOp with rfl | rfl | rfl <;>
    simp [PatchItem.validWithType, PatchItem.valid, hPath]

/-- Clause 5.2.4.8 (Table 5.2.4.8-1): `ChangeItem`.
Note: in clause 5.2.3.3 the prose refers to `newValue` as the `"value"` member. -/
structure ChangeItem where
  op : ChangeType
  path : String
  fromPtr : Option String := none
  origValue : Option JsonValue := none
  newValue : Option JsonValue := none
  deriving DecidableEq, Repr

/-- Validates `ChangeItem.fromPtr`, requiring it and forbidding proper prefixes
of `path` for `MOVE`. -/
@[req "REQ-29571-5.2.3.3-006" "REQ-29571-5.2.4.8-001"]
def ChangeItem.fromValid (item : ChangeItem) : Bool :=
  match item.op with
  | .move =>
    match item.fromPtr with
    | some f => isValidJsonPointer f && !isProperJsonPointerPrefix f item.path
    | none => false
  | _ =>
    match item.fromPtr with
    | some f => isValidJsonPointer f
    | none => true

/-- Checks that `newValue` is present for `ADD` and `REPLACE` operations. -/
@[req "REQ-29571-5.2.4.8-003"]
def ChangeItem.newValuePresent (item : ChangeItem) : Bool :=
  match item.op with
  | .add | .replace => item.newValue.isSome
  | _ => true

/-- Checks applicability of `origValue` (`ADD` carries no original value). -/
@[req "REQ-29571-5.2.4.8-002"]
def ChangeItem.origValueValid (item : ChangeItem) : Bool :=
  match item.op with
  | .add => item.origValue.isNone
  | _ => true

/-- Validity predicate for `ChangeItem`: checks JSON Pointers, required `from` for
`MOVE`, proper-prefix prohibition for `MOVE`, `origValue` applicability, and
required `newValue` for `ADD`/`REPLACE` (allowing `null`). -/
def ChangeItem.valid (item : ChangeItem) : Bool :=
  isValidJsonPointer item.path &&
  item.fromValid &&
  item.newValuePresent &&
  item.origValueValid

/-- Type-checked validity predicate for `ChangeItem`, verifying that `newValue`
matches the target resource's JSON type (or is `null`). -/
@[req "REQ-29571-5.2.4.8-005"]
def ChangeItem.validWithType (item : ChangeItem) (expected : JsonType) : Bool :=
  item.valid &&
  match item.newValue with
  | none => true
  | some .null => true
  | some v => v.kind == expected

/-- `null` is always accepted as `ChangeItem.newValue` for `ADD`/`REPLACE`. -/
theorem ChangeItem.validWithType_null_allowed (op : ChangeType) (path : String)
    (expected : JsonType) (hPath : isValidJsonPointer path = true)
    (hOp : op = .add ∨ op = .replace) :
    ChangeItem.validWithType
      { op, path, fromPtr := none, origValue := none, newValue := some .null } expected = true := by
  rcases hOp with rfl | rfl <;>
    simp [ChangeItem.validWithType, ChangeItem.valid, ChangeItem.fromValid,
      ChangeItem.newValuePresent, ChangeItem.origValueValid, hPath]

/-- Applies one `ChangeItem` to a `JsonValue` document following clause 5.2.3.3
(Table 5.2.3.3-1). Returns `none` if preconditions fail. -/
@[req "REQ-29571-5.2.3.3-001" "REQ-29571-5.2.3.3-004" "REQ-29571-5.2.3.3-008"]
def ChangeItem.apply (doc : JsonValue) (item : ChangeItem) : Option JsonValue :=
  match parseJsonPointer? item.path with
  | none => none
  | some pathToks =>
    match item.op with
    | .add =>
      match item.newValue with
      | none => none
      | some v => jsonAddTokens doc pathToks v
    | .remove => jsonRemoveTokens doc pathToks
    | .replace =>
      match item.newValue with
      | none => none
      | some v => jsonReplaceTokens doc pathToks v
    | .move =>
      match item.fromPtr.bind parseJsonPointer? with
      | none => none
      | some fromToks => jsonMoveTokens doc fromToks pathToks

/-- Applies a sequence of `ChangeItem` operations left-to-right. A receiver
handles every operation, so it supports every way of expressing a change. -/
@[req "REQ-29571-5.2.4.9-001"]
def applyChanges (doc : JsonValue) : List ChangeItem → Option JsonValue
  | [] => some doc
  | c :: cs =>
    match c.apply doc with
    | some doc' => applyChanges doc' cs
    | none => none

/-- Clause 5.2.4.9 (Table 5.2.4.9-1): `NotifyItem`. -/
structure NotifyItem where
  resourceId : Uri
  changes : List ChangeItem
  deriving DecidableEq, Repr

/-- Validity predicate for `NotifyItem`. -/
def NotifyItem.valid (n : NotifyItem) : Bool :=
  isValidUri n.resourceId && !n.changes.isEmpty && n.changes.all ChangeItem.valid

/-- Two `NotifyItem` values targeting the same resource are semantically equivalent
on `doc` when applying their change lists yields the same resulting document. -/
def NotifyItem.equivalentOn (doc : JsonValue) (a b : NotifyItem) : Bool :=
  a.resourceId == b.resourceId && applyChanges doc a.changes == applyChanges doc b.changes

/-- Semantic equivalence of `NotifyItem` values is reflexive on any document. -/
theorem NotifyItem.equivalentOn_refl (doc : JsonValue) (a : NotifyItem) :
    NotifyItem.equivalentOn doc a a = true := by
  simp [NotifyItem.equivalentOn]

/-- Clause 5.2.4.15 (Table 5.2.4.15-1): `Atom`. -/
structure Atom where
  attr : String
  value : JsonValue
  negative : Option Bool := none
  deriving DecidableEq, Repr

/-- Validity predicate for `Atom`. -/
def Atom.valid (a : Atom) : Bool :=
  !a.attr.isEmpty

/-- Evaluates an `Atom` against a query assignment function `env`. -/
def Atom.eval (env : String → JsonValue → Bool) (a : Atom) : Bool :=
  let base := env a.attr a.value
  if a.negative.getD false then !base else base

/-- Clause 5.2.4.13 (Table 5.2.4.13-1): `CnfUnit` (logical OR of atoms). -/
structure CnfUnit where
  cnfUnit : List Atom
  deriving DecidableEq, Repr

/-- Validity predicate for `CnfUnit` (`1..N` valid atoms). -/
def CnfUnit.valid (u : CnfUnit) : Bool :=
  !u.cnfUnit.isEmpty && u.cnfUnit.all Atom.valid

/-- Evaluates a `CnfUnit` as the logical OR of its atoms. -/
@[req "REQ-29571-5.2.4.13-001"]
def CnfUnit.eval (env : String → JsonValue → Bool) (u : CnfUnit) : Bool :=
  u.cnfUnit.any (Atom.eval env)

/-- An empty `CnfUnit` evaluates to `false` (OR identity). -/
theorem CnfUnit.eval_nil (env : String → JsonValue → Bool) :
    CnfUnit.eval env ⟨[]⟩ = false := rfl

/-- Clause 5.2.4.14 (Table 5.2.4.14-1): `DnfUnit` (logical AND of atoms). -/
structure DnfUnit where
  dnfUnit : List Atom
  deriving DecidableEq, Repr

/-- Validity predicate for `DnfUnit` (`1..N` valid atoms). -/
def DnfUnit.valid (u : DnfUnit) : Bool :=
  !u.dnfUnit.isEmpty && u.dnfUnit.all Atom.valid

/-- Evaluates a `DnfUnit` as the logical AND of its atoms. -/
@[req "REQ-29571-5.2.4.14-001"]
def DnfUnit.eval (env : String → JsonValue → Bool) (u : DnfUnit) : Bool :=
  u.dnfUnit.all (Atom.eval env)

/-- An empty `DnfUnit` evaluates to `true` (AND identity). -/
theorem DnfUnit.eval_nil (env : String → JsonValue → Bool) :
    DnfUnit.eval env ⟨[]⟩ = true := rfl

/-- Clause 5.2.4.11 (Table 5.2.4.11-1): `Cnf` (logical AND of `CnfUnit`s). -/
structure Cnf where
  cnfUnits : List CnfUnit
  deriving DecidableEq, Repr

/-- Validity predicate for `Cnf` (`1..N` valid `CnfUnit`s). -/
def Cnf.valid (c : Cnf) : Bool :=
  !c.cnfUnits.isEmpty && c.cnfUnits.all CnfUnit.valid

/-- Evaluates a `Cnf` as the logical AND of its `CnfUnit`s. -/
@[req "REQ-29571-5.2.4.11-001"]
def Cnf.eval (env : String → JsonValue → Bool) (c : Cnf) : Bool :=
  c.cnfUnits.all (CnfUnit.eval env)

/-- An empty `Cnf` evaluates to `true` (AND identity). -/
theorem Cnf.eval_nil (env : String → JsonValue → Bool) :
    Cnf.eval env ⟨[]⟩ = true := rfl

/-- Clause 5.2.4.12 (Table 5.2.4.12-1): `Dnf` (logical OR of `DnfUnit`s). -/
structure Dnf where
  dnfUnits : List DnfUnit
  deriving DecidableEq, Repr

/-- Validity predicate for `Dnf` (`1..N` valid `DnfUnit`s). -/
def Dnf.valid (d : Dnf) : Bool :=
  !d.dnfUnits.isEmpty && d.dnfUnits.all DnfUnit.valid

/-- Evaluates a `Dnf` as the logical OR of its `DnfUnit`s. -/
@[req "REQ-29571-5.2.4.12-001"]
def Dnf.eval (env : String → JsonValue → Bool) (d : Dnf) : Bool :=
  d.dnfUnits.any (DnfUnit.eval env)

/-- An empty `Dnf` evaluates to `false` (OR identity). -/
theorem Dnf.eval_nil (env : String → JsonValue → Bool) :
    Dnf.eval env ⟨[]⟩ = false := rfl

/-- Clause 5.2.4.10 (Table 5.2.4.10-1): `ComplexQuery` — either `Cnf` or `Dnf`. -/
inductive ComplexQuery where
  | cnf (q : Cnf)
  | dnf (q : Dnf)
  deriving DecidableEq, Repr

/-- Validity predicate for `ComplexQuery`. -/
def ComplexQuery.valid : ComplexQuery → Bool
  | .cnf q => q.valid
  | .dnf q => q.valid

/-- Evaluates a `ComplexQuery` against a query assignment function `env`. -/
def ComplexQuery.eval (env : String → JsonValue → Bool) : ComplexQuery → Bool
  | .cnf q => q.eval env
  | .dnf q => q.eval env

/-- De Morgan negation of an `Atom`. -/
def Atom.negate (a : Atom) : Atom :=
  { a with negative := some (!(a.negative.getD false)) }

/-- Negating an `Atom` flips its boolean evaluation. -/
theorem Atom.eval_negate (env : String → JsonValue → Bool) (a : Atom) :
    (a.negate).eval env = !(a.eval env) := by
  cases h : a.negative with
  | none => simp [Atom.negate, Atom.eval, h]
  | some b => cases b <;> simp [Atom.negate, Atom.eval, h]

/-- De Morgan duality between `CnfUnit` (OR) and `DnfUnit` (AND). -/
theorem CnfUnit.not_eval_eq_dnfUnit (env : String → JsonValue → Bool) (u : CnfUnit) :
    (!u.eval env) = DnfUnit.eval env ⟨u.cnfUnit.map Atom.negate⟩ := by
  cases u with
  | mk atoms =>
    induction atoms with
    | nil => simp [CnfUnit.eval, DnfUnit.eval]
    | cons a rest ih =>
      simp only [CnfUnit.eval, DnfUnit.eval, List.any_cons, List.map_cons, List.all_cons,
        Bool.not_or, Atom.eval_negate]
      congr 1

-- Note: clause 5.2.4.16 is Void in TS 29.571 Release 19.

/-- Clause 5.2.4.18 (Table 5.2.4.18-1): `ReportItem`. -/
structure ReportItem where
  path : String
  reason : Option String := none
  deriving DecidableEq, Repr

/-- Validity predicate for `ReportItem`. -/
def ReportItem.valid (r : ReportItem) : Bool :=
  isValidJsonPointer r.path

/-- Checks whether `ReportItem.reason` identifies a failed PATCH operation index. -/
def ReportItem.hasPatchFailureIndex (r : ReportItem) : Bool :=
  match r.reason with
  | some s => hasFailedOpIndex s
  | none => false

/-- A `ReportItem` without `reason` reports no PATCH failed operation index. -/
theorem ReportItem.hasPatchFailureIndex_none (path : String) :
    ReportItem.hasPatchFailureIndex { path, reason := none } = false := rfl

/-- Clause 5.2.4.17 (Table 5.2.4.17-1): `PatchResult`. -/
structure PatchResult where
  report : List ReportItem
  deriving DecidableEq, Repr

/-- Validity predicate for `PatchResult` (`1..N` valid report items). -/
def PatchResult.valid (p : PatchResult) : Bool :=
  !p.report.isEmpty && p.report.all ReportItem.valid

/-- Clause 5.2.4.20 (Table 5.2.4.20-1): `Property`. -/
structure Property where
  name : String
  required : Option Bool := none
  regex : Option String := none
  value : Option String := none
  deriving DecidableEq, Repr

/-- Validity predicate for `Property`: non-empty name, and if `value` is present
it must be syntactically valid JSON text. -/
@[req "REQ-29571-5.2.4.20-001"]
def Property.valid (p : Property) : Bool :=
  !p.name.isEmpty &&
  match p.value with
  | none => true
  | some v => isValidJsonText v

/-- A `Property` with a non-empty name and omitted `value` is valid. -/
theorem Property.valid_none_value (name : String) (req : Option Bool) (rx : Option String)
    (hName : !name.isEmpty = true) :
    Property.valid { name, required := req, regex := rx, value := none } = true := by
  unfold Property.valid
  simp only [Bool.and_true]
  exact hName

/-- Clause 5.2.4.19 (Table 5.2.4.19-1): `HalTemplate`. -/
structure HalTemplate where
  title : Option String := none
  method : HttpMethod
  contentType : Option String := none
  properties : Option (List Property) := none
  deriving DecidableEq, Repr

/-- Resolves a raw HTTP method string, treating unrecognized values as `HttpMethod.get`. -/
@[req "REQ-29571-5.2.4.19-001" "REQ-29571-5.2.4.19-002"]
def HalTemplate.resolveMethod (raw : String) : HttpMethod :=
  (HttpMethod.ofString? raw).getD .get

/-- Resolves a media type against recognized content types, defaulting missing or
unrecognized values to `"application/json"`. -/
@[req "REQ-29571-5.2.4.19-003" "REQ-29571-5.2.4.19-004"]
def HalTemplate.resolveContentType (recognized : List String) (raw : Option String) : String :=
  match raw with
  | some ct => if recognized.contains ct then ct else "application/json"
  | none => "application/json"

/-- Validity predicate for `HalTemplate` (`properties`, when present, is `1..N` valid items). -/
def HalTemplate.valid (t : HalTemplate) : Bool :=
  match t.properties with
  | none => true
  | some ps => !ps.isEmpty && ps.all Property.valid

/-- Unrecognized method strings always fall back to `GET`. -/
theorem HalTemplate.resolveMethod_unknown (raw : String)
    (h : HttpMethod.ofString? raw = none) :
    HalTemplate.resolveMethod raw = .get := by
  simp [HalTemplate.resolveMethod, h]

/-- Known method strings round-trip through `HalTemplate.resolveMethod`. -/
theorem HalTemplate.resolveMethod_toString (m : HttpMethod) :
    HalTemplate.resolveMethod m.toString = m := by
  simp [HalTemplate.resolveMethod, HttpMethod.ofString?_toString]

/-- Missing content type defaults to `"application/json"`. -/
theorem HalTemplate.resolveContentType_none (recognized : List String) :
    HalTemplate.resolveContentType recognized none = "application/json" := rfl

/-- Initiator kind for `RedirectResponse` cause validation (Table 5.2.4.21-1). -/
inductive RedirectInitiator where
  | scpToScp
  | seppToSeppNonN32
  | other
  deriving DecidableEq, Repr

/-- Clause 5.2.4.21 (Table 5.2.4.21-1): `RedirectResponse`. -/
structure RedirectResponse where
  cause : Option String := none
  targetScp : Option Uri := none
  targetSepp : Option Uri := none
  deriving DecidableEq, Repr

/-- Validity predicate for `RedirectResponse` URI fields. -/
def RedirectResponse.valid (r : RedirectResponse) : Bool :=
  (match r.targetScp with | none => true | some u => isValidUri u) &&
  (match r.targetSepp with | none => true | some u => isValidUri u)

/-- Contextual validity predicate for `RedirectResponse`, enforcing the mandatory
`cause` values for SCP-to-SCP and non-N32 SEPP-to-SEPP redirections. -/
@[req "REQ-29571-5.2.4.21-001" "REQ-29571-5.2.4.21-002"]
def RedirectResponse.validFor (init : RedirectInitiator) (r : RedirectResponse) : Bool :=
  r.valid &&
  match init with
  | .scpToScp => r.cause == some "SCP_REDIRECTION"
  | .seppToSeppNonN32 => r.cause == some "SEPP_REDIRECTION"
  | .other => true

/-- SCP-to-SCP redirection requires `cause = "SCP_REDIRECTION"`. -/
theorem RedirectResponse.validFor_scp (r : RedirectResponse)
    (h : RedirectResponse.validFor .scpToScp r = true) :
    r.cause = some "SCP_REDIRECTION" := by
  simp only [RedirectResponse.validFor, Bool.and_eq_true, beq_iff_eq] at h
  exact h.2

/-- Non-N32 SEPP-to-SEPP redirection requires `cause = "SEPP_REDIRECTION"`. -/
theorem RedirectResponse.validFor_sepp (r : RedirectResponse)
    (h : RedirectResponse.validFor .seppToSeppNonN32 r = true) :
    r.cause = some "SEPP_REDIRECTION" := by
  simp only [RedirectResponse.validFor, Bool.and_eq_true, beq_iff_eq] at h
  exact h.2

/-- Clause 5.2.4.22 (Table 5.2.4.22-1): `TunnelAddress`.
Note: the TS 29.571 table spells the IPv6 attribute `Ipv6Addr`. -/
structure TunnelAddress where
  ipv4Addr : Option Ipv4Addr := none
  ipv6Addr : Option Ipv6Addr := none
  portNumber : Uinteger
  deriving DecidableEq, Repr

/-- Validity predicate for `TunnelAddress`: at least one IP address present,
every present address valid, and `portNumber` a valid `Uinteger`. -/
def TunnelAddress.valid (t : TunnelAddress) : Bool :=
  (t.ipv4Addr.isSome || t.ipv6Addr.isSome) &&
  (match t.ipv4Addr with | none => true | some a => isValidIpv4Addr a) &&
  (match t.ipv6Addr with | none => true | some a => isValidIpv6Addr a) &&
  isValidUinteger t.portNumber

/-- Clause 5.2.4.25 (Table 5.2.4.25-1): `StringMatchingCondition`. -/
structure StringMatchingCondition where
  matchingString : Option String := none
  matchingOperator : MatchingOperator
  deriving DecidableEq, Repr

/-- Validity predicate for `StringMatchingCondition`: `matchingString` must be
present whenever `matchingOperator ≠ MATCH_ALL`. -/
@[req "REQ-29571-5.2.4.25-001"]
def StringMatchingCondition.valid (c : StringMatchingCondition) : Bool :=
  match c.matchingOperator with
  | .matchAll => true
  | _ => c.matchingString.isSome

/-- `MATCH_ALL` conditions are valid regardless of `matchingString`. -/
theorem StringMatchingCondition.valid_matchAll (ms : Option String) :
    StringMatchingCondition.valid { matchingString := ms, matchingOperator := .matchAll } = true := rfl

/-- Evaluates a `StringMatchingCondition` against `candidate`. -/
def StringMatchingCondition.matches (c : StringMatchingCondition) (candidate : String) : Bool :=
  match c.matchingOperator, c.matchingString with
  | .matchAll, _ => true
  | .fullMatch, some s => candidate == s
  | .startsWith, some s => listStartsWith s.toList candidate.toList
  | .notStartWith, some s => !listStartsWith s.toList candidate.toList
  | .endsWith, some s => listEndsWith s.toList candidate.toList
  | .notEndWith, some s => !listEndsWith s.toList candidate.toList
  | .contains, some s => listContains s.toList candidate.toList
  | .notContain, some s => !listContains s.toList candidate.toList
  | _, none => false

/-- Clause 5.2.4.24 (Table 5.2.4.24-1): `StringMatchingRule`. -/
structure StringMatchingRule where
  stringMatchingConditions : List StringMatchingCondition
  deriving DecidableEq, Repr

/-- Validity predicate for `StringMatchingRule` (`1..N` valid conditions). -/
def StringMatchingRule.valid (r : StringMatchingRule) : Bool :=
  !r.stringMatchingConditions.isEmpty &&
  r.stringMatchingConditions.all StringMatchingCondition.valid

/-- Evaluates a `StringMatchingRule` as the logical AND of all conditions. -/
@[req "REQ-29571-5.2.4.24-001"]
def StringMatchingRule.matches (r : StringMatchingRule) (candidate : String) : Bool :=
  r.stringMatchingConditions.all (fun c => c.matches candidate)

/-- Evaluating a `StringMatchingRule` conjoins the head condition with the rest. -/
theorem StringMatchingRule.matches_cons (c : StringMatchingCondition)
    (cs : List StringMatchingCondition) (candidate : String) :
    StringMatchingRule.matches ⟨c :: cs⟩ candidate =
      (c.matches candidate && StringMatchingRule.matches ⟨cs⟩ candidate) := rfl

/-- Clause 5.2.4.23 (Table 5.2.4.23-1): `FqdnPatternMatchingRule`. -/
structure FqdnPatternMatchingRule where
  regex : Option String := none
  stringMatchingRule : Option StringMatchingRule := none
  deriving DecidableEq, Repr

/-- Validity predicate for `FqdnPatternMatchingRule`: either `regex` or
`stringMatchingRule` must be present (exclusively), and any `stringMatchingRule`
present must be valid. -/
def FqdnPatternMatchingRule.valid (r : FqdnPatternMatchingRule) : Bool :=
  match r.regex, r.stringMatchingRule with
  | some _, none => true
  | none, some smr => smr.valid
  | _, _ => false

/-- Clause 5.2.4.26 (Table 5.2.4.26-1): `Ipv4AddressRange`. -/
structure Ipv4AddressRange where
  startAddr : Ipv4Addr
  endAddr : Ipv4Addr
  deriving DecidableEq, Repr

/-- Validity predicate for `Ipv4AddressRange`. -/
def Ipv4AddressRange.valid (r : Ipv4AddressRange) : Bool :=
  isValidIpv4Addr r.startAddr && isValidIpv4Addr r.endAddr

/-- Clause 5.2.4.27 (Table 5.2.4.27-1): `Ipv6AddressRange`. -/
structure Ipv6AddressRange where
  startAddr : Ipv6Addr
  endAddr : Ipv6Addr
  deriving DecidableEq, Repr

/-- Validity predicate for `Ipv6AddressRange`. -/
def Ipv6AddressRange.valid (r : Ipv6AddressRange) : Bool :=
  isValidIpv6Addr r.startAddr && isValidIpv6Addr r.endAddr

/-- Clause 5.2.4.28 (Table 5.2.4.28-1): `Ipv6PrefixRange`. -/
structure Ipv6PrefixRange where
  startPrefix : Ipv6Prefix
  endPrefix : Ipv6Prefix
  deriving DecidableEq, Repr

/-- Validity predicate for `Ipv6PrefixRange`. -/
def Ipv6PrefixRange.valid (r : Ipv6PrefixRange) : Bool :=
  isValidIpv6Prefix r.startPrefix && isValidIpv6Prefix r.endPrefix

/-- Clause 5.2.4.32 (Table 5.2.4.32-1): `NfHeartbeatInfo`. -/
structure NfHeartbeatInfo where
  numOfRetrans : Option Uinteger := none
  hbIntvl : Option Uinteger := none
  deriving DecidableEq, Repr

/-- Validity predicate for `NfHeartbeatInfo`. -/
def NfHeartbeatInfo.valid (h : NfHeartbeatInfo) : Bool :=
  (match h.numOfRetrans with | none => true | some n => isValidUinteger n) &&
  (match h.hbIntvl with | none => true | some n => isValidUinteger n)

/-- Clause 5.2.4.31 (Table 5.2.4.31-1): `NfSignallingInfoPerService`. -/
structure NfSignallingInfoPerService where
  nfServiceInstanceId : String
  serviceName : ServiceName
  avgProcTime : Option Float := none
  numOfReq : Option Uinteger := none
  numOfReqUnresp : Option Uinteger := none
  numOfReqReject : Option Uinteger := none
  numOfRedMessages : Option Uinteger := none
  numOfPosteriorReq : Option Uinteger := none
  deriving DecidableEq, Repr

/-- Validity predicate for `NfSignallingInfoPerService`. -/
def NfSignallingInfoPerService.valid (s : NfSignallingInfoPerService) : Bool :=
  !s.nfServiceInstanceId.isEmpty &&
  !s.serviceName.isEmpty &&
  (match s.avgProcTime with | none => true | some f => isValidFloat f) &&
  (match s.numOfReq with | none => true | some n => isValidUinteger n) &&
  (match s.numOfReqUnresp with | none => true | some n => isValidUinteger n) &&
  (match s.numOfReqReject with | none => true | some n => isValidUinteger n) &&
  (match s.numOfRedMessages with | none => true | some n => isValidUinteger n) &&
  (match s.numOfPosteriorReq with | none => true | some n => isValidUinteger n)

/-- Derived count of failed requests (`numOfReqUnresp + numOfReqReject`) per Table 5.2.4.31-1 note. -/
def NfSignallingInfoPerService.failedRequests? (s : NfSignallingInfoPerService) : Option Int :=
  match s.numOfReqUnresp, s.numOfReqReject with
  | some u, some r => some (u + r)
  | _, _ => none

/-- Derived count of successful requests (`numOfReq - failed`) per Table 5.2.4.31-1 note. -/
def NfSignallingInfoPerService.successfulRequests? (s : NfSignallingInfoPerService) : Option Int :=
  match s.numOfReq, s.failedRequests? with
  | some total, some failed => some (total - failed)
  | _, _ => none

/-- Clause 5.2.4.30 (Table 5.2.4.30-1): `NfSignallingInfoPerTimeWindow`. -/
structure NfSignallingInfoPerTimeWindow where
  tw : TimeWindow
  nfSigInfoPerService : List NfSignallingInfoPerService
  deriving DecidableEq, Repr

/-- Validity predicate for `NfSignallingInfoPerTimeWindow`. -/
def NfSignallingInfoPerTimeWindow.valid (w : NfSignallingInfoPerTimeWindow) : Bool :=
  w.tw.valid &&
  !w.nfSigInfoPerService.isEmpty &&
  w.nfSigInfoPerService.all NfSignallingInfoPerService.valid

/-- Clause 5.2.4.29 (Table 5.2.4.29-1): `NfSignallingInfo`. -/
structure NfSignallingInfo where
  nfInstanceId : NfInstanceId
  nfSigInfoPerWndw : Option (List NfSignallingInfoPerTimeWindow) := none
  nfHeartbeatInfo : Option NfHeartbeatInfo := none
  unexpStatusInd : Option Bool := none
  deriving DecidableEq, Repr

/-- Validity predicate for `NfSignallingInfo`. -/
def NfSignallingInfo.valid (info : NfSignallingInfo) : Bool :=
  !info.nfInstanceId.isEmpty &&
  (match info.nfSigInfoPerWndw with
    | none => true
    | some ws => !ws.isEmpty && ws.all NfSignallingInfoPerTimeWindow.valid) &&
  (match info.nfHeartbeatInfo with
    | none => true
    | some hb => hb.valid)

end FiveGLean.TS29571
