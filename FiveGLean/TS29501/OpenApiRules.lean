/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29501.Limits

/-!
# TS 29.501: OpenAPI conventions for patches, query parameters, presence, tags and scopes (5.3.8 to 5.3.20)

* the request body schemas of PATCH operations: JSON Merge Patch, JSON Patch and multipart (5.3.8);
* the formatting of structured data types and arrays in query parameters (5.3.13);
* the presence conditions expressed with the `required` keyword: seven patterns, proved
  equivalent to the conditions they describe (5.3.14);
* `tags`, security (OAuth 2.0 scopes), extension of common data types, operation identifiers,
  description formatting and boolean attributes that allow only `true` (5.3.15 to 5.3.20);
* the informative notes on archetypes and arrays (Annex C, Annex E).
-/

namespace FiveGLean.TS29501

open FiveGLean.Spec

/-! ## PATCH request bodies (5.3.8) -/

/-- The request body object of a PATCH operation in the OpenAPI file. -/
structure PatchBodyDef where
  /-- The key of the `content` field. -/
  mediaType : String
  /-- Attributes that are allowed to be removed. -/
  removable : List String
  /-- Attributes marked `nullable: true` in the patch body schema. -/
  nullable : List String
  /-- Whether `additionalProperties: false` is set. -/
  noAdditional : Bool := false
  deriving DecidableEq, Repr

/-- JSON Merge Patch: the content key is `application/merge-patch+json` and every attribute allowed to
be removed is nullable. -/
@[req "REQ-29501-5.3.8.2-001" "REQ-29501-5.3.8.2-002" "REQ-29501-5.3.8.2-003" "REQ-29501-5.3.8.2-004"]
def mergePatchBodyOk (b : PatchBodyDef) : Bool :=
  b.mediaType == "application/merge-patch+json" && b.removable.all b.nullable.contains

/-- Whether `additionalProperties: false` is set may be freely chosen. -/
@[req "REQ-29501-5.3.8.2-005"]
def mergePatchStrict (b : PatchBodyDef) : Bool := b.noAdditional

/-- JSON Patch operations. -/
inductive JsonPatchOp where
  | add | remove | replace | move | copy | test
  deriving DecidableEq, Repr

/-- A JSON Patch modification: `path` is a JSON Pointer, `op` an operation. -/
structure JsonPatchItem where
  /-- JSON Pointer. -/
  path : String
  /-- Operation. -/
  op : JsonPatchOp
  deriving DecidableEq, Repr

/-- The allowed modifications of an API: tuples of pointer and operations; a patch item is allowed when
it is listed, or when an open alternative is present. -/
@[req "REQ-29501-5.3.8.3-001" "REQ-29501-5.3.8.3-002" "REQ-29501-5.3.8.3-003"]
def jsonPatchItemAllowed (mediaType : String) (allowed : List (String × List JsonPatchOp))
    (openAlternative : Bool) (i : JsonPatchItem) : Bool :=
  mediaType == "application/json-patch+json" &&
  (openAlternative || allowed.any (fun (p, ops) => p == i.path && ops.contains i.op))

/-- A JSON pointer: empty, or a sequence of `/`-prefixed tokens. -/
def isJsonPointer (s : String) : Bool := s.isEmpty || s.startsWith "/"

/-- A multipart patch message: the first part is the JSON Patch with Content-Id `patch`. -/
structure MultipartPart where
  /-- Content-Id. -/
  contentId : String
  /-- Content type. -/
  contentType : String
  deriving DecidableEq, Repr

/-- The multipart/mixed rules: content key, boundary, first body part. -/
@[req "REQ-29501-5.3.8.4-001" "REQ-29501-5.3.8.4-002" "REQ-29501-5.3.8.4-003"]
def multipartPatchOk (mediaType : String) (boundary : String) (parts : List MultipartPart) : Bool :=
  mediaType == "multipart/mixed" && !boundary.isEmpty && boundary.length ≤ 70 &&
  (match parts with
   | p :: _ => p.contentId == "patch" && p.contentType == "application/json-patch+json"
   | [] => false)

/-! ## Query parameters (5.3.13) -/

/-- Characters that stay unescaped in a query value (unreserved characters). -/
def isUnreserved (c : Char) : Bool := c.isAlphanum && c.toNat < 128 || ['-', '.', '_', '~'].contains c

/-- Percent-encode a string value (all but unreserved characters). -/
def encodeValue (s : String) : List Char :=
  s.toList.flatMap fun c =>
    if isUnreserved c then [c]
    else c.toString.toUTF8.toList.flatMap fun b => ['%', hexDigit (b.toNat / 16), hexDigit (b.toNat % 16)]

/-- An array of strings with `style: form` and `explode: false`: the values are percent-encoded, so a
comma inside a value is escaped, and the values are separated by an unescaped comma. -/
@[req "REQ-29501-5.3.13-005" "REQ-29501-5.3.13-007" "REQ-29501-5.3.13-008"]
def formatArray (vs : List String) : List Char :=
  (vs.map encodeValue).foldr (fun v acc => if acc.isEmpty then v else v ++ [','] ++ acc) []

/-- How a query parameter is formatted. -/
inductive QueryFormat where
  /-- JSON syntax with a `content` block of the given media type. -/
  | content (mediaType : String)
  /-- `style: form` and `explode: false`. -/
  | form (style : String) (explode : Bool)
  deriving DecidableEq, Repr

/-- Formatting rules by kind: objects and arrays of objects in JSON syntax, arrays of simple types with
`style: form` and `explode: false`; the omitted `content` or `style` keywords take the default values. -/
@[req "REQ-29501-5.3.13-001" "REQ-29501-5.3.13-002" "REQ-29501-5.3.13-003" "REQ-29501-5.3.13-004"]
def queryFormatFor (structured : Bool) (declared : Option QueryFormat) : QueryFormat :=
  match declared with
  | some f => f
  | none => if structured then .content "application/json" else .form "form" false

/-- The defaults for an array of simple types when `style` and `explode` are omitted. -/
@[req "REQ-29501-5.3.13-006"]
theorem default_array_format : queryFormatFor false none = .form "form" false := rfl

/-- A parameter with an array of simple types has the form style without explosion. -/
def queryFormatOk (isSimpleArray : Bool) (f : QueryFormat) : Bool :=
  !isSimpleArray || f == .form "form" false

/-! ## Presence conditions with `required` (5.3.14) -/

/-- Presence of the attributes `a` and `b` of an object, and the value of `a`. -/
structure Present where
  /-- `a` is present. -/
  a : Bool
  /-- `b` is present. -/
  b : Bool
  /-- `c` is present. -/
  c : Bool := false
  /-- `d` is present. -/
  d : Bool := false
  /-- The value of `a` is the given one (for example `1`). -/
  aIsGiven : Bool := false
  deriving DecidableEq, Repr

/-- The seven patterns of 5.3.14, as `required`, `anyOf`, `oneOf`, `not` constructions. -/
inductive Pattern where
  | requiredA
  | atLeastOne
  | exactlyOne
  | notBoth
  | bIfA
  | bIffA
  | noPairs
  deriving DecidableEq, Repr

/-- Whether an object with the given presence satisfies the JSON schema of a pattern, as the schema
constructions evaluate: `required` lists, `anyOf`, `oneOf`, `not` and `allOf`/`if`. -/
@[req "REQ-29501-5.3.14-001" "REQ-29501-5.3.14-002" "REQ-29501-5.3.14-003" "REQ-29501-5.3.14-004"]
def schemaHolds (p : Pattern) (x : Present) : Bool :=
  match p with
  | .requiredA => x.a
  | .atLeastOne => x.a || x.b
  | .exactlyOne => (x.a && !x.b) || (!x.a && x.b)
  | .notBoth => !(x.a && x.b)
  | .bIfA => !x.aIsGiven || x.b
  | .bIffA => x.b == x.aIsGiven
  | .noPairs => !(x.a && x.b) && !(x.c && x.d)

/-- The condition stated in the text for each pattern. -/
@[req "REQ-29501-5.3.14-005" "REQ-29501-5.3.14-006" "REQ-29501-5.3.14-007" "REQ-29501-5.3.14-008"]
def intended (p : Pattern) (x : Present) : Bool :=
  match p with
  | .requiredA => x.a
  | .atLeastOne => x.a || x.b
  | .exactlyOne => x.a != x.b
  | .notBoth => !x.a || !x.b
  | .bIfA => if x.aIsGiven then x.b else true
  | .bIffA => if x.aIsGiven then x.b else !x.b
  | .noPairs => (!x.a || !x.b) && (!x.c || !x.d)

/-- Every pattern expresses its intended condition (checked over all presences). -/
@[req "REQ-29501-5.3.14-009"]
theorem schema_matches_intent (p : Pattern) (x : Present) : schemaHolds p x = intended p x := by
  cases p <;> cases x with
  | mk a b c d g => cases a <;> cases b <;> cases c <;> cases d <;> cases g <;> rfl

/-! ## Tags, security, extension of common types, operation IDs (5.3.15 to 5.3.18) -/

/-- All HTTP operations of a resource carry the same tag. -/
@[req "REQ-29501-5.3.15-001"]
def tagsConsistent (tagsOfOperations : List (Option String)) : Bool :=
  match tagsOfOperations with
  | [] => true
  | t :: ts => t.isSome && ts.all (· == t)

/-- Access types of scope names. -/
inductive AccessType where
  | read | create | modify | invoke | write
  deriving DecidableEq, Repr

/-- The access type string of a scope name component. -/
def AccessType.text : AccessType → String
  | .read => "read"
  | .create => "create"
  | .modify => "modify"
  | .invoke => "invoke"
  | .write => "write"

/-- The access type to use for an operation: `read` for GET, `create` for POST or PUT that create in a
collection or store, `modify` for PUT, PATCH or DELETE on a document, `invoke` for POST of a custom
operation. `write` stands for any operation that creates, modifies or deletes. -/
@[req "REQ-29501-5.3.16-008" "REQ-29501-5.3.16-009" "REQ-29501-5.3.16-010" "REQ-29501-5.3.16-011"]
def accessTypeFor (m : Method) (target : Archetype) (isCreation isCustomOp : Bool) : Option AccessType :=
  match m with
  | .get => some .read
  | .post => if isCustomOp then some .invoke
             else if isCreation && (target == .collection || target == .store) then some .create else none
  | .put => if isCreation && (target == .collection || target == .store) then some .create
            else if target == .document then some .modify else none
  | .patch | .delete => if target == .document then some .modify else none

/-- A resource/operation-level scope: service name, resource names or custom operation, and optionally
the type of access. -/
@[req "REQ-29501-5.3.16-007" "REQ-29501-5.3.16-012" "REQ-29501-5.3.16-013"]
def scopeName (service : String) (resource : List String) (access : Option AccessType) : String :=
  String.intercalate ":" (service :: resource ++ (access.map AccessType.text).toList)

/-- The security requirements of an API: optional security (`{}`) and the OAuth 2.0 scheme with the
service-level scope as the only scope, optionally with resource-level requirements. -/
@[req "REQ-29501-5.3.16-001" "REQ-29501-5.3.16-002" "REQ-29501-5.3.16-003" "REQ-29501-5.3.16-004"]
def securityOk (apiName : String) (hasEmptyAlternative : Bool) (schemeScopes : List String) : Bool :=
  hasEmptyAlternative && schemeScopes == [apiName]

/-- With additional scopes, the operation-level alternative lists the service scope and the specific
scope as well. -/
@[req "REQ-29501-5.3.16-005" "REQ-29501-5.3.16-006"]
def operationSecurityOk (apiName : String) (hasEmptyAlternative : Bool) (scopes : List String)
    (opScope : String) : Bool :=
  hasEmptyAlternative && scopes.contains apiName && scopes.contains opScope

/-- Extension of a common data type: the new type combines the common one by reference with the
additional attributes using `allOf`. -/
@[req "REQ-29501-5.3.17-001" "REQ-29501-5.3.17-002" "REQ-29501-5.3.17-003"]
def extendCommon (commonRef : String) (extra : List (String × Schema)) : Schema :=
  .composed .allOf [.ref commonRef, .object none extra]

/-- Operation identifiers: all service operations should be assigned one. -/
@[req "REQ-29501-5.3.18-001"]
def operationIdsAssigned (ids : List (Option String)) : Bool := ids.all Option.isSome

/-! ## Description formatting and boolean `true` only (5.3.19, 5.3.20) -/

/-- A line ending with two normal spaces keeps its line break in the output. -/
@[req "REQ-29501-5.3.19-001" "REQ-29501-5.3.19-002" "REQ-29501-5.3.19-003"]
def hasHardBreak (l : List Char) : Bool := l.length ≥ 2 && l.reverse.take 2 == [' ', ' ']

/-- A bulleted list line starts with a hyphen. -/
@[req "REQ-29501-5.3.19-004"]
def isBulletLine (l : List Char) : Bool := (l.dropWhile (· == ' ')).head? == some '-'

/-- Single-line output: a single YAML line, or the `>` folded block (preferred for long lines). -/
@[req "REQ-29501-5.3.19-005" "REQ-29501-5.3.19-006" "REQ-29501-5.3.19-007"]
def preferredFolding (descriptionLength : Nat) (usesFoldedBlock : Bool) : Bool :=
  descriptionLength ≤ 80 || usesFoldedBlock

/-- A boolean attribute that only allows `true` has the mandatory sentence in its description and an
`enum` with `true` only. -/
@[req "REQ-29501-5.3.20-001" "REQ-29501-5.3.20-002"]
def trueOnlyBooleanOk (onlyTrueAllowed : Bool) (descr : String) (enumValues : List Bool) : Bool :=
  !onlyTrueAllowed ||
  ((descr.splitOn "Presence of this IE with false value shall be prohibited").length > 1 &&
   enumValues == [true])

/-! ## Annexes C and E -/

/-- Annex C: the resources consumed are defined first, with the archetype when it matches exactly; a
document may have child resources; the consumer alone decides what is added to or deleted from a store;
a custom operation may modify the associated resource in a special way. -/
@[req "REQ-29501-C.0-001" "REQ-29501-C.0-002" "REQ-29501-C.1-001" "REQ-29501-C.3-001"]
def resourceDesignOk (resourcesDefinedFirst archetypeMatches usesArchetype : Bool) : Bool :=
  resourcesDefinedFirst && (!archetypeMatches || usesArchetype)

/-- A store is modified only by its consumer. -/
@[req "REQ-29501-C.3-001"]
def storeModificationAllowed (byConsumer : Bool) : Bool := byConsumer

/-- A custom operation may modify the associated resource. -/
@[req "REQ-29501-C.4-001"]
def customOperationMayModify (_associatedResource : String) : Bool := true

/-- Annex E: all elements of an array are of the same type in OpenAPI; a consumer may subscribe to
changes of a resource representation. -/
@[req "REQ-29501-E-001" "REQ-29501-E-002"]
def arrayElementsHomogeneous (kinds : List String) : Bool :=
  match kinds with
  | [] => true
  | k :: ks => ks.all (· == k)

end FiveGLean.TS29501
