/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29501.Uri

/-!
# TS 29.501: HTTP method usage in service operations (clauses 4.2 and 4.6.1.1)

Computable model of the standard service operations:

* the choice of HTTP method for query and delete operations (4.2.2, 4.2.3);
* create by POST and by PUT, read by GET, query of a collection, full replacement by PUT,
  partial modification by PATCH and deletion by DELETE: the method, the request body rule,
  the success status codes and the `Location` header rules (4.6.1.1.1 to 4.6.1.1.4);
* the PATCH encodings and their content types (4.6.1.1.3.2);
* query parameter parsing and the `complex-query` exclusion rule (4.6.1.1.5).
-/

namespace FiveGLean.TS29501

open FiveGLean.Spec

/-- The standard service operations of clause 4.6.1.1. -/
inductive Operation where
  /-- Create by POST on a collection. -/
  | createPost
  /-- Create by PUT with a client chosen identifier. -/
  | createPut
  /-- Read a resource by GET. -/
  | read
  /-- Query a Collection or Store by GET. -/
  | query
  /-- Full replacement by PUT. -/
  | replace
  /-- Partial modification by PATCH. -/
  | modify
  /-- Delete a resource by DELETE. -/
  | delete
  deriving DecidableEq, Repr

/-- HTTP methods used by the standard operations. -/
inductive Method where
  | get | post | put | patch | delete
  deriving DecidableEq, Repr

/-- The HTTP method of each operation. -/
@[req "REQ-29501-4.6.1.1.1.1-001" "REQ-29501-4.6.1.1.2.1-001" "REQ-29501-4.6.1.1.4-001"]
def Operation.method : Operation → Method
  | .createPost => .post
  | .createPut => .put
  | .read | .query => .get
  | .replace => .put
  | .modify => .patch
  | .delete => .delete

/-- Methods that must not be used for non-safe or non-idempotent operations. -/
def Method.safe : Method → Bool
  | .get => true
  | _ => false

/-- Idempotent methods. -/
def Method.idempotent : Method → Bool
  | .post => false
  | _ => true

/-- Method choice for a query operation. Each element of `requiredInputs` says whether that required
input parameter identifies a resource or controls the content of the result. GET is chosen when
there is no required input or all of them are of that kind, and never for an operation that is not
safe or not idempotent. -/
@[req "REQ-29501-4.2.2-002" "REQ-29501-4.2.2-005" "REQ-29501-4.2.2-006"]
def queryMethod (safe idempotent : Bool) (requiredInputs : List Bool) : Option Method :=
  if safe && idempotent && requiredInputs.all id then some .get else none

/-- Method choice for a delete operation: DELETE when there is no required input or all of them
identify the resource or control the result, and never for a non-idempotent operation. -/
@[req "REQ-29501-4.2.3-002" "REQ-29501-4.2.3-005" "REQ-29501-4.2.3-006"]
def deleteMethod (idempotent : Bool) (requiredInputs : List Bool) : Option Method :=
  if idempotent && requiredInputs.all id then some .delete else none

/-- GET is chosen only for safe operations. -/
@[req "REQ-29501-4.2.2-006"]
theorem queryMethod_safe (safe idem : Bool) (inputs : List Bool) (m : Method)
    (h : queryMethod safe idem inputs = some m) : safe = true ∧ idem = true := by
  unfold queryMethod at h
  cases safe <;> cases idem <;> simp_all

/-- DELETE is chosen only for idempotent operations. -/
@[req "REQ-29501-4.2.3-006"]
theorem deleteMethod_idempotent (idem : Bool) (inputs : List Bool) (m : Method)
    (h : deleteMethod idem inputs = some m) : idem = true := by
  unfold deleteMethod at h
  cases idem <;> simp_all

/-- Success status codes of each operation. -/
def Operation.successStatuses : Operation → List Nat
  | .createPost | .createPut => [201]
  | .read | .query => [200]
  | .replace | .modify => [204, 200]
  | .delete => [204]

/-- Whether the request content shall be empty. -/
@[req "REQ-29501-4.6.1.1.2.1-003" "REQ-29501-4.6.1.1.4-002"]
def Operation.requestBodyEmpty : Operation → Bool
  | .read | .query | .delete => true
  | _ => false

/-- Whether a `Location` header with the URI of the created resource shall be present. -/
def Operation.locationRequired : Operation → Bool
  | .createPost | .createPut => true
  | _ => false

/-- An HTTP exchange as seen by the server. -/
structure Exchange where
  /-- The operation. -/
  op : Operation
  /-- Request body is empty. -/
  requestEmpty : Bool
  /-- Response status code. -/
  status : Nat
  /-- A `Location` header is present. -/
  hasLocation : Bool
  /-- The response body is empty. -/
  responseEmpty : Bool
  deriving DecidableEq, Repr

/-- The exchange follows the success rules of its operation. -/
@[req "REQ-29501-4.6.1.1.2.1-003"]
def successConforms (x : Exchange) : Bool :=
  x.op.successStatuses.contains x.status &&
  (!x.op.requestBodyEmpty || x.requestEmpty) &&
  (!x.op.locationRequired || x.hasLocation) &&
  (x.op != .delete || x.responseEmpty) &&
  ((x.op != .read && x.op != .query) || !x.responseEmpty || x.status == 200)

/-- A successful DELETE has an empty response body. -/
theorem delete_success_empty (x : Exchange) (h : x.op = .delete) (hc : successConforms x = true) :
    x.responseEmpty = true := by
  simp [successConforms, h] at hc
  exact hc.2

/-- A creation reply always carries the `Location` header. -/
theorem create_has_location (x : Exchange) (h : x.op = .createPost ∨ x.op = .createPut)
    (hc : successConforms x = true) : x.hasLocation = true := by
  rcases h with h | h <;> simp [successConforms, h, Operation.locationRequired] at hc <;> exact hc.2

/-! ## Replies of the standard operations -/

/-- The parts of a reply that clause 4.6.1.1 constrains. -/
structure Reply where
  /-- Status code. -/
  status : Nat
  /-- `Location` header. -/
  location : Option String := none
  /-- Content. -/
  body : Option String := none
  deriving DecidableEq, Repr

/-- Success reply of a creation by POST or PUT: `201 Created`, `Location` holding the URI of the
created resource, and its representation as content. -/
@[req "REQ-29501-4.6.1.1.1.2-002" "REQ-29501-4.6.1.1.1.3-002"]
def createdReply (uri representation : String) : Reply :=
  { status := 201, location := some uri, body := some representation }

/-- Success reply of a read: `200 OK` with the representation of the resource. -/
@[req "REQ-29501-4.6.1.1.2.1-004"]
def readReply (representation : String) : Reply := { status := 200, body := some representation }

/-- Success reply of a deletion: `204 No Content` with empty content. -/
@[req "REQ-29501-4.6.1.1.4-003"]
def deleteReply : Reply := { status := 204 }

/-- Reply to a PUT (creation or replacement): when it is not supported for the resource,
`403 Forbidden` with additional error information. -/
@[req "REQ-29501-4.6.1.1.1.3-007" "REQ-29501-4.6.1.1.3.1-005"]
def putReply (supported : Bool) (onSupported : Reply) (errorInfo : String) : Reply :=
  if supported then onSupported else { status := 403, body := some errorInfo }

/-- Reply to a query on a resource that does not exist: `404 Not Found`, with the cause if the
server gives one. -/
@[req "REQ-29501-4.6.1.1.2.2-006"]
def missingResourceReply (cause : Option String) : Reply := { status := 404, body := cause }

/-- The content of a POST that creates a resource: a representation that carries no identifier of
the child resource (`childIdAttr`). -/
@[req "REQ-29501-4.6.1.1.1.2-001"]
def postContentOk (childIdAttr : String) (content : List (String × String)) : Bool :=
  !content.isEmpty && content.all (fun kv => kv.1 != childIdAttr)

/-- A host is an IP address literal: dotted digits or an IPv6 literal. -/
def isIpHost (h : String) : Bool :=
  let l := h.toList
  l.contains ':' || l.contains '[' || (!l.isEmpty && l.all (fun c => c.isDigit || c == '.'))

/-- The host name without the final dot of a fully written FQDN. -/
def dropRootDot (l : List Char) : List Char :=
  if l.getLast? == some '.' then l.dropLast else l

/-- With an `https` `Location`, the authority shall be an FQDN, not an IP address. -/
@[req "REQ-29501-4.6.1.1.1.2-005" "REQ-29501-4.6.1.1.1.3-005"]
def locationAuthorityOk (scheme : Scheme) (host : String) : Bool :=
  scheme == .http ||
  (!isIpHost host && (splitChar '.' (dropRootDot host.toList)).length ≥ 2 &&
    (splitChar '.' (dropRootDot host.toList)).all (fun label => !label.isEmpty))

/-- Query of a Collection or Store: the matching sub-resources, `200 OK` with an empty array when
none matches, `404 Not Found` when the resource does not exist. -/
@[req "REQ-29501-4.6.1.1.2.2-004" "REQ-29501-4.6.1.1.2.2-005"]
def queryCollection {α : Type} (exists_ : Bool) (entries : List α) (filter : α → Bool) :
    Nat × List α :=
  if exists_ then (200, entries.filter filter) else (404, [])

/-- The reply of a query contains only entries accepted by the filter. -/
@[req "REQ-29501-4.6.1.1.2.2-004"]
theorem query_only_filtered {α : Type} (entries : List α) (filter : α → Bool) (a : α)
    (h : a ∈ (queryCollection true entries filter).2) : filter a = true := by
  simp [queryCollection] at h
  exact h.2

/-- No match is a success with an empty array. -/
@[req "REQ-29501-4.6.1.1.2.2-005"]
theorem query_empty_is_200 {α : Type} (entries : List α) (filter : α → Bool)
    (h : ∀ a ∈ entries, filter a = false) : queryCollection true entries filter = (200, []) := by
  simp only [queryCollection, ite_true]
  simp only [Prod.mk.injEq, true_and]
  rw [List.filter_eq_nil_iff]
  intro a ha
  simp [h a ha]

/-! ## PATCH encodings (clause 4.6.1.1.3.2) -/

/-- The encodings of the PATCH body. -/
inductive PatchEncoding where
  | jsonMergePatch
  | jsonPatch
  | multipartMixed
  deriving DecidableEq, Repr

/-- The encoding to use: multipart for several datasets, JSON Patch when elements of arrays are
modified, else JSON Merge Patch. -/
@[req "REQ-29501-4.6.1.1.3.2-003" "REQ-29501-4.6.1.1.3.2-004" "REQ-29501-4.6.1.1.3.2-005"]
def chooseEncoding (multipleDatasets arrayElementEdits : Bool) : PatchEncoding :=
  if multipleDatasets then .multipartMixed
  else if arrayElementEdits then .jsonPatch
  else .jsonMergePatch

/-- The `Content-Type` of each encoding. -/
@[req "REQ-29501-4.6.1.1.3.2-008" "REQ-29501-4.6.1.1.3.2-009" "REQ-29501-4.6.1.1.3.2-010"]
def PatchEncoding.contentType : PatchEncoding → String
  | .jsonMergePatch => "application/merge-patch+json"
  | .jsonPatch => "application/json-patch+json"
  | .multipartMixed => "multipart/mixed"

/-- Distinct encodings have distinct content types. -/
theorem contentType_injective (a b : PatchEncoding) (h : a.contentType = b.contentType) : a = b := by
  cases a <;> cases b <;> simp_all [PatchEncoding.contentType]

/-- The PATCH encodings specified for a resource: a single one, or two when backward
compatibility requires supporting both. -/
@[req "REQ-29501-4.6.1.1.3.2-006" "REQ-29501-4.6.1.1.3.2-002"]
def patchEncodingsOk (specified : List PatchEncoding) (backwardCompatibility : Bool) : Bool :=
  specified.length == 1 || (backwardCompatibility && specified.length == 2 && specified.Nodup)

/-! ## Query parameters (clause 4.6.1.1.5) -/

/-- Split the query string at `&` and `=`; the values of an array parameter are comma separated. -/
@[req "REQ-29501-4.6.1.1.5.1-001" "REQ-29501-4.6.1.1.5.1-002"]
def parseQuery (q : String) : List (String × List String) :=
  (splitChar '&' q.toList).filterMap fun kv =>
    match splitChar '=' kv with
    | [k, v] => some (String.ofList k, (splitChar ',' v).map String.ofList)
    | _ => none

/-- A query parameter included in `complex-query` shall not also be given outside it. -/
@[req "REQ-29501-4.6.1.1.5.2-003"]
def complexQueryDisjoint (inside outside : List String) : Bool :=
  inside.all (fun p => !outside.contains p)

end FiveGLean.TS29501
