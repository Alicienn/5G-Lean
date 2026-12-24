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
@[req "REQ-29501-5.3.8.2-001" "REQ-29501-5.3.8.2-004"]
def mergePatchBodyOk (b : PatchBodyDef) : Bool :=
  b.mediaType == "application/merge-patch+json" && b.removable.all b.nullable.contains

/-- `additionalProperties: false` may be set or not: the body stays conformant either way. -/
@[req "REQ-29501-5.3.8.2-005"]
theorem mergePatch_additional_optional (b : PatchBodyDef) (flag : Bool) :
    mergePatchBodyOk { b with noAdditional := flag } = mergePatchBodyOk b := rfl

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
  /-- Schema of the value updated or added. -/
  valueType : String := ""
  deriving DecidableEq, Repr

/-- The allowed modifications of an API: `<path, op, value>` tuples; a patch item is allowed when
it is one of them, or when an open alternative is present. -/
@[req "REQ-29501-5.3.8.3-001" "REQ-29501-5.3.8.3-002" "REQ-29501-5.3.8.3-003"]
def jsonPatchItemAllowed (mediaType : String) (allowed : List (String × List JsonPatchOp × String))
    (openAlternative : Bool) (i : JsonPatchItem) : Bool :=
  mediaType == "application/json-patch+json" &&
  (openAlternative ||
    allowed.any (fun (p, ops, v) => p == i.path && ops.contains i.op && v == i.valueType))

/-- A JSON pointer: empty, or a sequence of `/`-prefixed tokens. -/
def isJsonPointer (s : String) : Bool := s.isEmpty || s.startsWith "/"

/-- An operation object of a JSON Patch document. -/
structure PatchOperation where
  /-- The `op` member. -/
  op : String
  /-- The `path` member. -/
  path : String
  /-- The text of the `value` member, when there is one. -/
  value : Option String := none
  /-- The `from` member, when there is one. -/
  source : Option String := none
  deriving DecidableEq, Repr

/-- An operation object as IETF RFC 6902 defines it: a known `op`, a JSON Pointer `path`, a
`value` for `add`, `replace` and `test`, a JSON Pointer `from` for `move` and `copy`. -/
def PatchOperation.wellFormed (o : PatchOperation) : Bool :=
  isJsonPointer o.path &&
  (if o.op == "add" || o.op == "replace" || o.op == "test" then o.value.isSome
   else if o.op == "move" || o.op == "copy" then o.source.any isJsonPointer
   else o.op == "remove")

/-- One body part of a multipart message. -/
structure MultipartPart where
  /-- Content-Id. -/
  contentId : String
  /-- Content type. -/
  contentType : String
  /-- The body when it is an array of operation objects. -/
  operations : Option (List PatchOperation) := none
  deriving DecidableEq, Repr

/-- A boundary as RFC 2046 defines it: 1 to 70 characters of the allowed set, not ending with a
space. -/
def boundaryOk (b : String) : Bool :=
  !b.isEmpty && b.length ≤ 70 &&
  b.toList.all (fun c => c.isAlphanum && c.toNat < 128 || "'()+_,-./:=? ".toList.contains c) &&
  b.toList.getLast? != some ' '

/-- The multipart/mixed rules: content key, boundary, and a first body part that is an
RFC 6902 patch document with `Content-Id` `patch`. -/
@[req "REQ-29501-5.3.8.4-001" "REQ-29501-5.3.8.4-002" "REQ-29501-5.3.8.4-003"]
def multipartPatchOk (mediaType : String) (boundary : String) (parts : List MultipartPart) : Bool :=
  mediaType == "multipart/mixed" && boundaryOk boundary &&
  (match parts with
   | p :: _ => p.contentId == "patch" && p.contentType == "application/json-patch+json" &&
       p.operations.any (·.all PatchOperation.wellFormed)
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
@[req "REQ-29501-5.3.13-007" "REQ-29501-5.3.13-008"]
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
@[req "REQ-29501-5.3.13-004" "REQ-29501-5.3.13-006"]
def queryFormatFor (structured : Bool) (declared : Option QueryFormat) : QueryFormat :=
  match declared with
  | some f => f
  | none => if structured then .content "application/json" else .form "form" false

/-- The defaults for an array of simple types when `style` and `explode` are omitted. -/
theorem default_array_format : queryFormatFor false none = .form "form" false := rfl

/-- The format a structured query parameter has to have: JSON syntax for objects and arrays of
objects, the form style without explosion for arrays of simple types. -/
@[req "REQ-29501-5.3.13-003" "REQ-29501-5.3.13-005"]
def queryFormatOk (ofObjects : Bool) (f : QueryFormat) : Bool :=
  if ofObjects then f == .content "application/json" else f == .form "form" false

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
@[req "REQ-29501-5.3.14-003" "REQ-29501-5.3.14-004"]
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
operation. -/
@[req "REQ-29501-5.3.16-009" "REQ-29501-5.3.16-010" "REQ-29501-5.3.16-011" "REQ-29501-5.3.16-012"]
def accessTypeFor (m : Method) (target : Archetype) (isCreation isCustomOp : Bool) : Option AccessType :=
  match m with
  | .get => some .read
  | .post => if isCustomOp then some .invoke
             else if isCreation && (target == .collection || target == .store) then some .create else none
  | .put => if isCreation && (target == .collection || target == .store) then some .create
            else if target == .document then some .modify else none
  | .patch | .delete => if target == .document then some .modify else none

/-- Whether `write` covers an operation: every one that creates, modifies or deletes resource
representations, whatever the archetype, and a custom operation when it does so. -/
@[req "REQ-29501-5.3.16-013"]
def writeCovers (m : Method) (isCreation isCustomOp customOpWrites : Bool) : Bool :=
  if isCustomOp then customOpWrites
  else match m with
    | .get => false
    | .post => isCreation
    | .put | .patch | .delete => true

/-- A resource/operation-level scope: service name, resource names or custom operation, and optionally
the type of access. -/
@[req "REQ-29501-5.3.16-007"]
def scopeName (service : String) (resource : List String) (access : Option AccessType) : String :=
  String.intercalate ":" (service :: resource ++ (access.map AccessType.text).toList)

/-- The top-level security requirement of an API: optional security (`{}`) and the OAuth 2.0 scheme
with the service-level scope as the only scope. -/
@[req "REQ-29501-5.3.16-003" "REQ-29501-5.3.16-004"]
def securityOk (apiName : String) (hasEmptyAlternative : Bool) (schemeScopes : List String) : Bool :=
  hasEmptyAlternative && schemeScopes == [apiName]

/-- The alternatives of a resource/operation-level `security` field: `{}` (no scheme), the service
scope alone, and the service scope with each set of further scopes. -/
def operationSecurity (scheme apiName : String) (further : List (List String)) :
    List (Option (String × List String)) :=
  none :: some (scheme, [apiName]) :: further.map (fun s => some (scheme, apiName :: s))

/-- `{}` and the requirement with the API name as only scope are always listed. -/
@[req "REQ-29501-5.3.16-005" "REQ-29501-5.3.16-006"]
theorem operationSecurity_base (scheme api : String) (further : List (List String)) :
    none ∈ operationSecurity scheme api further ∧
    some (scheme, [api]) ∈ operationSecurity scheme api further := by
  simp [operationSecurity]

/-- An operation needing one or two further scopes lists the API name with them. -/
@[req "REQ-29501-5.3.16-014" "REQ-29501-5.3.16-015"]
theorem operationSecurity_further (scheme api s t : String) (further : List (List String)) :
    ([s] ∈ further → some (scheme, [api, s]) ∈ operationSecurity scheme api further) ∧
    ([s, t] ∈ further → some (scheme, [api, s, t]) ∈ operationSecurity scheme api further) := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;>
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, h, rfl⟩))

/-- Extension of a common data type: the new type combines the common one by reference with the
additional attributes using `allOf`. -/
@[req "REQ-29501-5.3.17-002"]
def extendCommon (commonRef : String) (extra : List (String × Schema)) : Schema :=
  .composed .allOf [.ref commonRef, .object none extra]

/-- Operation identifiers: all service operations should be assigned one. -/
@[req "REQ-29501-5.3.18-001"]
def operationIdsAssigned (ids : List (Option String)) : Bool := ids.all Option.isSome

/-! ## Description formatting and boolean `true` only (5.3.19, 5.3.20) -/

/-- A line ending with two normal spaces keeps its line break in the output. -/
@[req "REQ-29501-5.3.19-002" "REQ-29501-5.3.19-003"]
def hasHardBreak (l : List Char) : Bool := l.length ≥ 2 && l.reverse.take 2 == [' ', ' ']

/-- A bulleted list line starts with a hyphen. -/
def isBulletLine (l : List Char) : Bool := (l.dropWhile (· == ' ')).head? == some '-'

/-- Single-line output: a single YAML line, or the `>` folded block (preferred for long lines). -/
@[req "REQ-29501-5.3.19-007"]
def preferredFolding (descriptionLength : Nat) (usesFoldedBlock : Bool) : Bool :=
  descriptionLength ≤ 80 || usesFoldedBlock

/-- A boolean attribute that only allows `true` has the mandatory sentence in its description and an
`enum` with `true` only. -/
@[req "REQ-29501-5.3.20-001" "REQ-29501-5.3.20-002"]
def trueOnlyBooleanOk (onlyTrueAllowed : Bool) (descr : String) (enumValues : List Bool) : Bool :=
  !onlyTrueAllowed ||
  ((descr.splitOn "Presence of this IE with false value shall be prohibited").length > 1 &&
   enumValues == [true])

/-! ## Annex E -/

/-- Annex E: all elements of an array are of the same type in OpenAPI. -/
@[req "REQ-29501-E-001"]
def arrayElementsHomogeneous (kinds : List String) : Bool :=
  match kinds with
  | [] => true
  | k :: ks => ks.all (· == k)

end FiveGLean.TS29501
