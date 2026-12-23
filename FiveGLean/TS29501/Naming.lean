/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29501.SpecAuthoring

/-!
# TS 29.501: naming conventions (clause 5.1)

Executable checkers for the naming conventions of the 5GC SBI APIs:

* the word conventions `lower-with-hyphen`, `lowerCamel`, `UpperCamel` and `UPPER_WITH_UNDERSCORE`
  (5.1.1);
* API names derived from service names (5.1.2);
* resource URI path segments, constant and variable, and their runtime values (5.1.3.2);
* query parameter names and their variables (5.1.3.3);
* attribute, array, enumeration value and data type names (5.1.4).

Grammatical conditions (noun, verb, plural) need a dictionary; they are parameters of the
checkers (`isNoun`, `isVerb`) with a suffix test for the plural.
-/

namespace FiveGLean.TS29501

open FiveGLean.Spec

/-- Lowercase ASCII letter. -/
def isLowerAscii (c : Char) : Bool := 'a' ≤ c && c ≤ 'z'

/-- Uppercase ASCII letter. -/
def isUpperAscii (c : Char) : Bool := 'A' ≤ c && c ≤ 'Z'

/-- Lowercase letter or digit. -/
def isLowerOrDigit (c : Char) : Bool := isLowerAscii c || c.isDigit

/-- `UpperCamel`: each word starts with an uppercase letter, all other characters are lowercase
letters or digits. -/
@[req "REQ-29501-5.1.1-001"]
def isUpperCamel (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => isUpperAscii c && cs.all (fun d => isLowerOrDigit d || isUpperAscii d) &&
      (s.toList.zip (s.toList.drop 1)).all (fun (a, b) => !(isUpperAscii a && isUpperAscii b))

/-- `lowerCamel`: the first word starts with a lowercase letter, the other words with an uppercase
letter, all other characters are lowercase letters or digits. -/
@[req "REQ-29501-5.1.1-002" "REQ-29501-5.1.1-003"]
def isLowerCamel (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => isLowerAscii c && cs.all (fun d => isLowerOrDigit d || isUpperAscii d) &&
      (s.toList.zip (s.toList.drop 1)).all (fun (a, b) => !(isUpperAscii a && isUpperAscii b))

/-- `lower-with-hyphen`: non-empty words of lowercase letters and digits separated by single hyphens. -/
def isLowerWithHyphen (s : String) : Bool :=
  (splitChar '-' s.toList).all (fun w => !w.isEmpty && w.all isLowerOrDigit)

/-- `UPPER_WITH_UNDERSCORE`: non-empty words of uppercase letters and digits separated by single underscores. -/
def isUpperWithUnderscoreStrict (s : String) : Bool :=
  (splitChar '_' s.toList).all (fun w => !w.isEmpty && w.all (fun c => isUpperAscii c || c.isDigit))

/-! ## API names (clause 5.1.2) -/

/-- A service name `Nxxx_UpperCamel`. -/
def isServiceName (s : String) : Bool :=
  match splitChar '_' s.toList with
  | [nf, svc] => isUpperCamel (String.ofList nf) && isUpperCamel (String.ofList svc)
  | _ => false

/-- Convert a name to `lower-with-hyphen`: `_` becomes `-` and a hyphen is inserted before each
uppercase letter that follows a lowercase letter or a digit. -/
def toLowerWithHyphen (s : String) : String :=
  let rec go : Option Char → List Char → List Char
    | _, [] => []
    | prev, c :: cs =>
      if c == '_' then '-' :: go (some '-') cs
      else if isUpperAscii c then
        (match prev with
         | some p => if isLowerOrDigit p then ['-', c.toLower] else [c.toLower]
         | none => [c.toLower]) ++ go (some c) cs
      else c :: go (some c) cs
  String.ofList (go none s.toList)

/-- The API name in URIs: the service name in lower-with-hyphen form. -/
def apiNameInUri (serviceName : String) : String := toLowerWithHyphen serviceName

/-- The names a URI may use for a service: its lower-with-hyphen form, or an abbreviated form
(such as `nudm-sdm`) that is lower-with-hyphen too. -/
@[req "REQ-29501-5.1.2-002"]
def uriApiNameOk (abbreviations : List String) (serviceName name : String) : Bool :=
  name == apiNameInUri serviceName || (abbreviations.contains name && isLowerWithHyphen name)

/-! ## Resource URIs (clause 5.1.3.2) -/

/-- A path segment of a resource URI template. -/
inductive Segment where
  /-- A string constant. -/
  | constant (s : String)
  /-- A variable, written between curly brackets. -/
  | variable (name : String)
  deriving DecidableEq, Repr

/-- A resource URI, with its last segment optionally a collection. -/
structure ResourcePath where
  /-- The path segments. -/
  segments : List Segment
  /-- The resource represents a collection of entities. -/
  isCollection : Bool := false
  /-- A custom operation is invoked via this URI. -/
  isCustomOperation : Bool := false
  deriving DecidableEq, Repr

/-- The plural of a noun, as a suffix test. -/
def looksPlural (s : String) : Bool := s.endsWith "s"

/-- The segment rules: constants in lower-with-hyphen, variables in lowerCamel (the curly brackets are
the constructor), no trailing slash (no empty segment). -/
@[req "REQ-29501-5.1.3.2-001"]
def segmentsOk : List Segment → Bool
  | [] => true
  | .constant s :: rest => isLowerWithHyphen s && segmentsOk rest
  | .variable n :: rest => isLowerCamel n && segmentsOk rest

/-- The last segment rules: a collection ends with a plural noun, another constant segment with a
noun, and a custom operation with a verb or a name starting with a verb. -/
@[req "REQ-29501-5.1.3.2-002" "REQ-29501-5.1.3.2-003" "REQ-29501-5.1.3.2-004"]
def lastSegmentOk (isNoun isVerbStart : String → Bool) (p : ResourcePath) : Bool :=
  match p.segments.getLast? with
  | some (.constant s) =>
    if p.isCustomOperation then isVerbStart s
    else isNoun s && (!p.isCollection || looksPlural s)
  | _ => true

/-- Render a path template: constants as they are, variables between curly brackets. -/
def renderPath (p : ResourcePath) : String :=
  p.segments.foldl (fun acc s =>
    acc ++ "/" ++ (match s with | .constant c => c | .variable n => "{" ++ n ++ "}")) ""

/-- Characters allowed in a path segment (RFC 3986 `pchar`), percent signs aside. -/
def isPchar (c : Char) : Bool :=
  c.isAlphanum && c.toNat < 128 || ['-', '.', '_', '~', '!', '$', '&', '\'', '(', ')', '*', '+', ',', ';', '=', ':', '@'].contains c

/-- A path segment value: `pchar` characters and well-formed percent-encodings. -/
@[req "REQ-29501-5.1.3.2-006"]
def isPathSegmentValue : List Char → Bool
  | [] => true
  | '%' :: a :: b :: rest => a.isHexDigit && b.isHexDigit && isPathSegmentValue rest
  | '%' :: _ => false
  | c :: rest => isPchar c && isPathSegmentValue rest

/-- Hexadecimal digit of a nibble. -/
def hexDigit (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (55 + n)

/-- Percent-encode a string as a path segment value (UTF-8 bytes of non-`pchar` characters). -/
@[req "REQ-29501-5.1.3.2-007"]
def percentEncode (s : String) : List Char :=
  s.toList.flatMap fun c =>
    if isPchar c then [c]
    else c.toString.toUTF8.toList.flatMap fun b => ['%', hexDigit (b.toNat / 16), hexDigit (b.toNat % 16)]

/-! ## Query parameters (clause 5.1.3.3) -/

/-- Query parameter names are lower-with-hyphen. -/
@[req "REQ-29501-5.1.3.3-001"]
def queryParamNameOk (n : String) : Bool := isLowerWithHyphen n

/-- Variables standing for actual query parameter values are lowerCamel between curly brackets. -/
@[req "REQ-29501-5.1.3.3-002"]
def queryVariableOk (s : String) : Bool :=
  s.startsWith "{" && s.endsWith "}" && isLowerCamel ((s.drop 1).dropEnd 1).toString

/-- A variable path segment as written in the URI template: in lowerCamel and surrounded by curly
brackets. -/
@[req "REQ-29501-5.1.3.2-005"]
def pathVariableOk (s : String) : Bool := queryVariableOk s

/-! ## Attributes, arrays, enumerations and data types (clause 5.1.4) -/

/-- Attribute names are lowerCamel. -/
@[req "REQ-29501-5.1.4-001"]
def attributeNameOk (n : String) : Bool := isLowerCamel n

/-- Array names (cardinality `1..N` or `0..N`) are plural. -/
@[req "REQ-29501-5.1.4-002"]
def arrayNameOk (isArray : Bool) (n : String) : Bool := !isArray || looksPlural n

/-- Enumeration values are `UPPER_WITH_UNDERSCORE`. -/
@[req "REQ-29501-5.1.4-003"]
def enumValueOk (v : String) : Bool := isUpperWithUnderscoreStrict v

/-- Data type names are `UpperCamel`. -/
@[req "REQ-29501-5.1.4-004"]
def dataTypeNameOk (n : String) : Bool := isUpperCamel n

end FiveGLean.TS29501
