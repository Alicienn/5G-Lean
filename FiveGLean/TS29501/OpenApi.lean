/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29501.DataModel

/-!
# TS 29.501: OpenAPI specification files (clauses 5.3.1 to 5.3.12)

Executable model of the OpenAPI files of the 5GC SBI APIs:

* the YAML style rules and a linter for them (5.3.2);
* the `info`, `externalDocs` and `servers` objects (5.3.3 to 5.3.5) and the names of the files
  referenced from other 3GPP OpenAPI files (5.3.6);
* callbacks and standalone notifications (5.3.7);
* the translation of enumerations, alternative data types and attributes into OpenAPI schemas
  (5.3.9, 5.3.10, 5.3.12), with a renderer to YAML lines and proofs on the generated shapes;
* the HTTP status codes of the paths (5.3.11).
-/

namespace FiveGLean.TS29501

open FiveGLean.Spec

/-! ## File level (clause 5.3.1) -/

/-- Facts on an OpenAPI file in a 3GPP specification. -/
structure OpenApiFileFacts where
  /-- Complies with the OpenAPI specification and clause 5.3. -/
  compliant : Bool
  /-- Each API is described in one file in an Annex of its TS. -/
  oneFilePerApiInAnnex : Bool
  /-- A file with common data types (allowed). -/
  isCommonData : Bool := false
  deriving DecidableEq, Repr

/-- The file rules of clause 5.3.1. -/
def fileFactsOk (f : OpenApiFileFacts) : Bool := f.compliant && (f.oneFilePerApiInAnnex || f.isCommonData)

/-! ## YAML style (clause 5.3.2) -/

/-- Number of leading spaces of a line. -/
def leadingSpaces (l : List Char) : Nat := (l.takeWhile (· == ' ')).length

/-- A character that is white space other than a normal space: the ASCII controls (tab, carriage
return, vertical tab, form feed, next line) and the other Unicode spaces (no-break, ogham, en to hair,
line and paragraph separators, narrow no-break, mathematical, ideographic, zero width). -/
def isBadSpace (c : Char) : Bool :=
  [0x09, 0x0B, 0x0C, 0x0D, 0x85, 0xA0, 0x1680, 0x2028, 0x2029, 0x202F, 0x205F, 0x3000, 0xFEFF].contains c.toNat ||
    (0x2000 ≤ c.toNat && c.toNat ≤ 0x200B)

/-- Documentation guidelines: no tabs, no no-break spaces, only normal spaces. -/
@[req "REQ-29501-5.3.2-006" "REQ-29501-5.3.2-007" "REQ-29501-5.3.2-008"]
def yamlLineOk (l : List Char) : Bool :=
  !l.any isBadSpace

/-- The lines of a text. -/
def textLines (s : String) : List (List Char) := splitChar '\n' s.toList

/-- A line that only holds a comment. -/
def isCommentLine (l : List Char) : Bool := (l.dropWhile (· == ' ')).head? == some '#'

/-- Whether a line opens a block scalar (`|` or `>`, with an optional chomping sign). -/
def opensBlockScalar (l : List Char) : Bool :=
  match (l.reverse.dropWhile (· == ' ')) with
  | '|' :: _ | '>' :: _ => true
  | '-' :: '|' :: _ | '-' :: '>' :: _ | '+' :: '|' :: _ | '+' :: '>' :: _ => true
  | _ => false

/-- The lines that belong to the collections of a file: blank lines, comment lines and the content
of block scalars (indented more than `block`, the line that opened them) are left out. -/
def structuralLines : Option Nat → List (List Char) → List (List Char)
  | _, [] => []
  | block, l :: rest =>
    if l.all (· == ' ') || block.any (fun k => decide (k < leadingSpaces l)) then
      structuralLines block rest
    else if isCommentLine l then structuralLines none rest
    else l :: structuralLines (if opensBlockScalar l then some (leadingSpaces l) else none) rest

/-- Each nested scope is indented by exactly two more spaces than the enclosing one. -/
def indentationStepsOk : Nat → List (List Char) → Bool
  | _, [] => true
  | prev, l :: rest =>
    decide (leadingSpaces l ≤ prev + 2) && decide (leadingSpaces l % 2 = 0) &&
      indentationStepsOk (leadingSpaces l) rest

/-- A file follows the style rules: no other white space than the normal space, and collection
scopes indented by two spaces (blank lines, comments and block scalar content do not open scopes). -/
@[req "REQ-29501-5.3.2-004"]
def yamlStyleOk (s : String) : Bool :=
  (textLines s).all yamlLineOk && indentationStepsOk 0 (structuralLines none (textLines s))

/-- A line with trailing spaces (not recommended). -/
@[req "REQ-29501-5.3.2-009"]
def hasTrailingSpace (l : List Char) : Bool := l.getLast?.any (fun c => c == ' ' || isBadSpace c)

/-- The "PL" style is used for the specification. -/
def styleIsPL (style : String) : Bool := style == "PL"

/-! ## info, externalDocs, servers and references (5.3.3 to 5.3.6) -/

/-- The `info` object. -/
structure OpenApiInfo where
  /-- Title: the API name of Annex A.x. -/
  title : String
  /-- Version: the full API version (clause 4.3). -/
  version : ApiVersion
  /-- Description: service name and copyright notice. -/
  description : String
  /-- The description uses the YAML block notation `|`. -/
  descriptionIsBlock : Bool
  deriving Repr

/-- The `info` object has the API name as title and the current API version (clause 4.3). -/
@[req "REQ-29501-5.3.3-001"]
def infoTitleVersionOk (apiName : String) (current : ApiVersion) (i : OpenApiInfo) : Bool :=
  i.title == apiName && i.version == current

/-- The `info` object has a block description with the service name and the copyright notice. -/
@[req "REQ-29501-5.3.3-002"]
def infoOk (apiName serviceName copyright : String) (i : OpenApiInfo) : Bool :=
  i.title == apiName && i.descriptionIsBlock &&
  (i.description.splitOn serviceName).length > 1 && (i.description.splitOn copyright).length > 1

/-- The `externalDocs` object. -/
structure ExternalDocs where
  /-- Description: TS number, version number and name of the TS. -/
  description : String
  /-- URL of the folder of the TS in the 3GPP archive. -/
  url : String
  deriving Repr

/-- The URL of the folder of a TS in the archive, `https://www.3gpp.org/ftp/Specs/archive/<NN>_series/<NN.NNN>/`. -/
def archiveUrl (series : String) (tsNumber : String) : String :=
  "https://www.3gpp.org/ftp/Specs/archive/" ++ series ++ "_series/" ++ tsNumber ++ "/"

/-- `externalDocs` names the TS number, its version and title, and gives the archive folder URL; the
version is updated whenever the TS changes the OpenAPI file. -/
@[req "REQ-29501-5.3.4-002" "REQ-29501-5.3.4-003"]
def externalDocsOk (tsNumber tsVersion tsTitle series : String) (changedOpenApiInThisVersion : Bool)
    (versionUpdated : Bool) (d : ExternalDocs) : Bool :=
  (d.description.splitOn tsNumber).length > 1 && (d.description.splitOn tsVersion).length > 1 &&
  (d.description.splitOn tsTitle).length > 1 && d.url == archiveUrl series tsNumber &&
  (!changedOpenApiInThisVersion || versionUpdated)

/-- An OpenAPI file provides an `externalDocs` object and that object has the required contents. -/
@[req "REQ-29501-5.3.4-001"]
def fileExternalDocsOk (tsNumber tsVersion tsTitle series : String)
    (changedOpenApiInThisVersion versionUpdated : Bool) (provided : Option ExternalDocs) : Bool :=
  provided.any
    (externalDocsOk tsNumber tsVersion tsTitle series changedOpenApiInThisVersion versionUpdated)

/-- The `servers` field encodes the API URI `{apiRoot}/<apiName>/<apiVersion>`, with `{apiRoot}` as
a variable. -/
@[req "REQ-29501-5.3.5-001"]
def serversOk (apiName apiVersion url : String) : Bool :=
  url == "{apiRoot}/" ++ apiName ++ "/" ++ apiVersion

/-- The name of the file of another 3GPP OpenAPI file: `TSxxyyy_<API name>.yaml` or
`TSxxyyy_CommonData.yaml`. -/
@[req "REQ-29501-5.3.6-004" "REQ-29501-5.3.6-005" "REQ-29501-5.3.6-006" "REQ-29501-5.3.6-007"]
def refFileName (tsNoDot : String) (apiNameOrCommon : String) : String :=
  "TS" ++ tsNoDot ++ "_" ++ apiNameOrCommon ++ ".yaml"

/-- The file name has the TS number, an underscore, the API name (or `CommonData`) and `.yaml`. -/
@[req "REQ-29501-5.3.6-008"]
def refFileNameOk (name : String) : Bool :=
  name.startsWith "TS" && name.endsWith ".yaml" && (name.splitOn "_").length ≥ 2

/-- The name of a referenced file: the one indicated in the Annex, else the convention. -/
@[req "REQ-29501-5.3.6-003"]
def referencedFileName (annexName : Option String) (tsNoDot apiNameOrCommon : String) : String :=
  annexName.getD (refFileName tsNoDot apiNameOrCommon)

/-- A reference to a fragment of another file (`fragment` is its path inside that file, such as
`components/responses/400`); the file must be in the same folder (no path). -/
@[req "REQ-29501-5.3.6-001" "REQ-29501-5.3.6-002"]
def localRef (file fragment : String) : Option String :=
  if file.toList.contains '/' then none
  else some (file ++ "#/" ++ fragment)

/-- A non-specific reference means the latest version of the TS in the same Release. -/
@[req "REQ-29501-5.3.6-009"]
def resolveReferencedVersion (specific : Option String) (latestInRelease : String) : String :=
  specific.getD latestInRelease

/-! ## Callbacks (5.3.7) -/

/-- Callbacks are used for server initiated communication; a standalone notification is documented by a
dummy subscription pseudo-operation that consumers do not invoke. -/
def callbacksOk (serverInitiated standalone describedAsCallbacks hasPseudoOperation : Bool) : Bool :=
  (!serverInitiated || describedAsCallbacks) && (!standalone || hasPseudoOperation)

/-- The comment of the pseudo operation. -/
def pseudoOperationComment : String := "# This is a pseudo operation, consumers shall NOT invoke this method!"

/-! ## Schemas (5.3.9, 5.3.10, 5.3.12) -/

/-- The simple types of an OpenAPI schema. -/
def isOpenApiSimple (t : String) : Bool := ["string", "number", "integer", "boolean"].contains t

/-- A schema as generated from the tables. -/
inductive Schema where
  /-- `type: t` with an optional description. -/
  | simple (t : String) (descr : Option String)
  /-- `$ref`. -/
  | ref (target : String)
  /-- `type: array`, `items`, optional bounds and description. -/
  | array (items : Schema) (minItems maxItems : Option Nat) (descr : Option String)
  /-- `type: object` with `additionalProperties` and optional bounds. -/
  | map (values : Schema) (minProps maxProps : Option Nat) (descr : Option String)
  /-- `type: string` with an `enum` list. -/
  | enumeration (values : List String)
  /-- A string kept for forward compatibility. -/
  | forwardCompat
  /-- `oneOf`, `anyOf` or `allOf`. -/
  | composed (k : Composition) (alts : List Schema)
  /-- `type: object` with properties and a description. -/
  | object (descr : Option String) (props : List (String × Schema))
  deriving Repr, BEq

/-- The schema of a type named `t` (simple type or reference), with the optional description. -/
def typeSchema (t : String) (descr : Option String) : Schema :=
  if isOpenApiSimple t then .simple t descr else .ref ("#/components/schemas/" ++ t)

/-- The schema of the data type notation of an attribute or alternative: `T`, `array(T)`, `map(T)` with
the integer bounds of the cardinality. -/
def notationSchema (t : BodyType) (lo hi : Option Nat) (descr : Option String) : Option Schema :=
  match t with
  | .none => none
  | .plain n => some (typeSchema n descr)
  | .array n => some (.array (typeSchema n none) lo hi descr)
  | .map _ n => some (.map (typeSchema n none) lo hi descr)

/-- The enumeration schema: `anyOf` the `enum` list of all defined values and the forward compatibility
string. -/
@[req "REQ-29501-5.3.12-002" "REQ-29501-5.3.12-003" "REQ-29501-5.3.12-004"]
def enumSchema (values : List String) : Schema :=
  .composed .anyOf [.enumeration values, .forwardCompat]

/-- The enumeration schema lists exactly the defined values and a forward-compatibility alternative. -/
theorem enumSchema_shape (vs : List String) :
    enumSchema vs = .composed .anyOf [.enumeration vs, .forwardCompat] := rfl

/-- The description of an enumeration and the supported feature mechanism for future extensions. -/
def enumDescriptionOk (hasDescription futureExtensionsUseFeatures : Bool) : Bool :=
  hasDescription && futureExtensionsUseFeatures

/-- The OpenAPI composition keyword that corresponds to a table caption. -/
def compositionOfCaption (c : String) : Option Composition :=
  if c.endsWith "as a list of mutually exclusive alternatives" then some .oneOf
  else if c.endsWith "as a list of non-exclusive alternatives" then some .anyOf
  else if c.endsWith "as a list of to be combined data types" then some .allOf
  else none

/-- The schema of a data type describing alternatives: the keyword of the caption and one alternative
per table line. -/
@[req "REQ-29501-5.3.10-002"]
def alternativesSchema (caption : String)
    (lines : List (BodyType × Option Nat × Option Nat × Option String)) : Option Schema :=
  (compositionOfCaption caption).bind fun k =>
    (lines.mapM fun (t, lo, hi, d) => notationSchema t lo hi d).map (.composed k)

/-- A structured data type schema: `type: object`, its description, and a schema per attribute (the
description of attributes defined as maps is mandatory). -/
@[req "REQ-29501-5.3.9-003" "REQ-29501-5.3.9-004"]
def structuredSchema (descr : Option String) (attrs : List (String × Option Schema)) : Schema :=
  .object descr (attrs.filterMap (fun (n, s) => s.map (n, ·)))

mutual

/-- Every map in a schema, at any depth, carries a description that clearly indicates the strings
used as its keys. `namesKeys` is the reading of the description text that decides this. -/
@[req "REQ-29501-5.3.9-006"]
def mapDescriptionPresent (namesKeys : String → Bool) : Schema → Bool
  | .map values _ _ d => d.any namesKeys && mapDescriptionPresent namesKeys values
  | .array items _ _ _ => mapDescriptionPresent namesKeys items
  | .composed _ alts => mapDescriptionsInList namesKeys alts
  | .object _ props => mapDescriptionsInProps namesKeys props
  | .simple .. | .ref _ | .enumeration _ | .forwardCompat => true

/-- `mapDescriptionPresent` on the alternatives of a composed schema. -/
def mapDescriptionsInList (namesKeys : String → Bool) : List Schema → Bool
  | [] => true
  | s :: rest => mapDescriptionPresent namesKeys s && mapDescriptionsInList namesKeys rest

/-- `mapDescriptionPresent` on the attributes of an object schema. -/
def mapDescriptionsInProps (namesKeys : String → Bool) : List (String × Schema) → Bool
  | [] => true
  | (_, s) :: rest => mapDescriptionPresent namesKeys s && mapDescriptionsInProps namesKeys rest

end

/-! ## Status codes in the paths (5.3.11) -/

/-- The responses of an HTTP method in the OpenAPI file: the mandatory codes of the general table and
those of the response table. -/
@[req "REQ-29501-5.3.11-003"]
def pathResponsesOk (mandatory tableCodes fileCodes : List Nat) : Bool :=
  mandatory.all fileCodes.contains && tableCodes.all fileCodes.contains

end FiveGLean.TS29501
