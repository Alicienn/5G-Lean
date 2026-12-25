/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Optional
import FiveGLean.TS29501.Methods

/-!
# TS 29.501: failure replies, replacement, modification, custom operations (clauses 4.2, 4.4, 4.6.1)

Complements `FiveGLean.TS29501.Methods` with the remaining rules of the standard service
operations: error replies, serving instance of a created resource, `Location` URI forms, PUT
replacement and PATCH modification, queries on collections, custom operations, asynchronous
replies, and the design principles of clause 4.2.
-/

namespace FiveGLean.TS29501

open FiveGLean.Spec
open FiveGLean.Optional (MergePatch mergeDoc mergeDoc_absent)

/-! ## Design principles (clauses 4.2.1 to 4.2.3) -/

/-- Interaction style of a service operation. -/
inductive Style where
  /-- REST-style (Richardson maturity Level 2, standard HTTP methods). -/
  | rest
  /-- Custom API operation (RPC-style). -/
  | rpc
  deriving DecidableEq, Repr

/-- REST style when the operation maps naturally to a standard method (CRUD), RPC style otherwise. -/
@[req "REQ-29501-4.2.1-002" "REQ-29501-4.2.1-003"]
def designStyle (mapsToStandardMethod : Bool) : Style := if mapsToStandardMethod then .rest else .rpc

/-- REST-style and RPC-style operations can be mixed in one API. -/
def mixAllowed (styles : List Style) : Bool := styles.all (fun _ => true)

/-- What a required input parameter of a query or delete operation is used for. -/
inductive InputUse where
  | identifiesResource
  | controlsResult
  | other
  deriving DecidableEq, Repr

/-- All required inputs are used to identify a resource and/or control the content of the result. -/
@[req "REQ-29501-4.2.2-004" "REQ-29501-4.2.3-004"]
def inputsOnlyIdentifyOrFilter (inputs : List InputUse) : Bool :=
  inputs.all (fun i => i != .other)

/-- No inputs at all is also fine for GET and DELETE. -/
theorem no_inputs_ok : inputsOnlyIdentifyOrFilter [] = true := rfl

/-! ## Failure replies -/

/-- An error status code (4xx or 5xx). -/
def isErrorStatus (n : Nat) : Bool := 400 ≤ n && n < 600

/-- Whether a reply is a failure carrying additional error information. -/
def errorReplyConforms (status : Nat) (hasProblemDetails : Bool) : Bool :=
  isErrorStatus status && hasProblemDetails

/-- The failure reply of a creation by POST or PUT, of a read and of a replacement: the HTTP status
code indicating the error (`500` if the given code is not an error code) and the additional error
information in the body. -/
@[req "REQ-29501-4.6.1.1.1.2-007" "REQ-29501-4.6.1.1.1.3-006" "REQ-29501-4.6.1.1.2.1-005"
  "REQ-29501-4.6.1.1.3.1-004"]
def failureReply (errorStatus : Nat) (errorInfo : String) : Reply :=
  { status := if isErrorStatus errorStatus then errorStatus else 500, body := some errorInfo }

/-- The failure reply of a modification, of a deletion and of a custom operation. -/
def otherFailureReply (errorStatus : Nat) (errorInfo : String) : Reply :=
  failureReply errorStatus errorInfo

/-- The failure reply of a modification, a deletion or a custom operation carries the status code
indicating the error (`500` if the given code is not a 4xx or 5xx code) and the additional error
information in its body. -/
@[req "REQ-29501-4.6.1.1.3.2-013" "REQ-29501-4.6.1.1.4-004" "REQ-29501-4.6.1.2-003"
  "REQ-29501-4.6.1.2-006"]
theorem otherFailureReply_form (errorStatus : Nat) (errorInfo : String) :
    (400 ≤ errorStatus ∧ errorStatus < 600 →
      (otherFailureReply errorStatus errorInfo).status = errorStatus) ∧
    (400 ≤ (otherFailureReply errorStatus errorInfo).status ∧
      (otherFailureReply errorStatus errorInfo).status < 600) ∧
    (otherFailureReply errorStatus errorInfo).body = some errorInfo := by
  unfold otherFailureReply failureReply isErrorStatus
  refine ⟨fun h => by simp [h.1, h.2], ?_, rfl⟩
  dsimp only
  split
  · rename_i h
    simpa using h
  · omega

/-- The status code and the body of a failure reply. -/
theorem failureReply_form (errorStatus : Nat) (errorInfo : String) :
    (400 ≤ errorStatus ∧ errorStatus < 600 →
      (failureReply errorStatus errorInfo).status = errorStatus) ∧
    (400 ≤ (failureReply errorStatus errorInfo).status ∧
      (failureReply errorStatus errorInfo).status < 600) ∧
    (failureReply errorStatus errorInfo).body = some errorInfo := by
  unfold failureReply isErrorStatus
  refine ⟨fun h => by simp [h.1, h.2], ?_, rfl⟩
  dsimp only
  split
  · rename_i h
    simpa using h
  · omega

/-- A failure reply always carries an error status code. -/
theorem failureReply_isError (s : Nat) (info : String) :
    isErrorStatus (failureReply s info).status = true := by
  unfold failureReply
  cases h : isErrorStatus s <;> simp [h]
  decide

/-! ## Creation: serving instance and Location (4.6.1.1.1) -/

/-- The created resource is served by the instance that received the request unless a specific use
case allows another instance, whose identifier is then included in the response. -/
@[req "REQ-29501-4.6.1.1.1.2-003" "REQ-29501-4.6.1.1.1.2-004" "REQ-29501-4.6.1.1.1.3-003"
  "REQ-29501-4.6.1.1.1.3-004"]
def servingInstanceOk (receiver server : Nat) (specificUseCaseAllowsOther : Bool)
    (idInResponse : Option Nat) : Bool :=
  (receiver == server || specificUseCaseAllowsOther) && (receiver == server || idInResponse == some server)

/-- A creation served elsewhere without identifier in the response never conforms. -/
@[req "REQ-29501-4.6.1.1.1.2-004" "REQ-29501-4.6.1.1.1.3-004"]
theorem served_elsewhere_needs_id (r s : Nat) (a : Bool) (h : r ≠ s) :
    servingInstanceOk r s a none = false := by
  simp [servingInstanceOk, h]

/-- Resolve a `Location` URI reference against the target URI of the request (RFC 3986): an
absolute URI is kept, a network path (`//authority/...`) takes the scheme of the base, an absolute
path takes its scheme and authority, a query only reference keeps the base path, an empty reference
is the base, and a relative path is appended to the base path directory. Dot segments are not
removed. -/
@[req "REQ-29501-4.6.1.1.1.2-006"]
def resolveLocation (base : String) (loc : String) : String :=
  match splitScheme loc.toList with
  | some _ => loc
  | none =>
    match splitScheme base.toList with
    | none => loc
    | some (sch, rest) =>
      let auth := rest.takeWhile fun c => c != '/' && c != '?' && c != '#'
      let path := (rest.drop auth.length).takeWhile fun c => c != '?' && c != '#'
      let root := sch.text ++ "://" ++ String.ofList auth
      match loc.toList with
      | [] => base
      | '/' :: '/' :: _ => sch.text ++ ":" ++ loc
      | '/' :: _ => root ++ loc
      | '?' :: _ => root ++ String.ofList path ++ loc
      | _ =>
        let dir := (path.reverse.dropWhile (· != '/')).reverse
        root ++ String.ofList (if dir.isEmpty then ['/'] else dir) ++ loc

/-- The apiRoot (authority and prefix) of the URI of a created resource is the one of the request,
unless the API specification states that the producer may return a different one. -/
@[req "REQ-29501-4.6.1.1.1.2-009" "REQ-29501-4.6.1.1.1.2-011"]
def locationRootOk (requestRoot locationRoot : String) (specStatesIt : Bool) : Bool :=
  requestRoot == locationRoot || specStatesIt

/-- The consumer takes an absolute `Location` URI as it is, whatever apiRoot the request had. -/
@[req "REQ-29501-4.6.1.1.1.2-010"]
theorem resolveLocation_absolute (base loc : String) (h : (splitScheme loc.toList).isSome = true) :
    resolveLocation base loc = loc := by
  unfold resolveLocation
  split
  · rfl
  · rename_i hn
    simp [hn] at h

/-! ## Replacement and modification (4.6.1.1.3) -/

/-- The method that updates the information stored at the server: PUT for a complete replacement,
PATCH for a partial one. -/
@[req "REQ-29501-4.6.1.1.3.1-001" "REQ-29501-4.6.1.1.3.2-001"]
def updateMethod (partialReplacement : Bool) : Method := if partialReplacement then .patch else .put

/-- Success rules of a replacement by PUT. -/
def replaceConforms (x : Exchange) : Bool :=
  x.op == .replace && !x.requestEmpty && (Operation.successStatuses .replace).contains x.status

/-- A conforming PUT replacement returns "204 No Content" or "200 OK". -/
@[req "REQ-29501-4.6.1.1.3.1-003"]
theorem replaceConforms_status (x : Exchange) (h : replaceConforms x = true) :
    x.status = 204 ∨ x.status = 200 := by
  simp [replaceConforms, Operation.successStatuses] at h
  exact h.2

/-- Success rules of a modification by PATCH. -/
def modifyConforms (x : Exchange) : Bool :=
  x.op == .modify && !x.requestEmpty && (Operation.successStatuses .modify).contains x.status

/-- A conforming PATCH modification returns "204 No Content" or "200 OK". -/
@[req "REQ-29501-4.6.1.1.3.2-012"]
theorem modifyConforms_status (x : Exchange) (h : modifyConforms x = true) :
    x.status = 204 ∨ x.status = 200 := by
  simp [modifyConforms, Operation.successStatuses] at h
  exact h.2

/-- JSON Merge Patch: modifications of unknown attributes are ignored by the producer, unless the
application specifies otherwise (`appAcceptsUnknown`); `null` removes a known one. -/
@[req "REQ-29501-4.6.1.1.3.2-011"]
def applyMerge (appAcceptsUnknown : Bool) (known : List String) (resource : List (String × String))
    (patch : MergePatch String String) : List (String × String) :=
  mergeDoc resource (patch.filter fun kv => appAcceptsUnknown || known.contains kv.1)

/-- An unknown attribute in the patch never reaches the resource. -/
@[req "REQ-29501-4.6.1.1.3.2-011"]
theorem merge_ignores_unknown (known : List String) (resource : List (String × String))
    (patch : MergePatch String String) (k : String) (hk : k ∉ known) :
    (applyMerge false known resource patch).lookup k = resource.lookup k := by
  refine mergeDoc_absent _ _ _ (List.lookup_eq_none_iff.mpr fun p hp => ?_)
  have hm : p.1 ∈ known := by simpa using (List.mem_filter.mp hp).2
  simp only [bne_iff_ne, ne_eq]
  intro e
  exact hk (e ▸ hm)

/-- The attribute of the resource a JSON Pointer goes into, none for the whole document. -/
def pointerAttribute (path : String) : Option String :=
  match splitChar '/' path.toList with
  | _ :: a :: _ => some (String.ofList a)
  | _ => none

/-- JSON Patch: the instructions the producer keeps, given their paths. Those that go into an
unknown attribute are ignored, unless the application specifies otherwise. -/
@[req "REQ-29501-4.6.1.1.3.2-011"]
def keptPatchPaths (appAcceptsUnknown : Bool) (known : List String) (paths : List String) :
    List String :=
  paths.filter fun p => appAcceptsUnknown || (pointerAttribute p).all known.contains

/-! ## Queries (4.6.1.1.2, 4.6.1.1.5) -/

/-- Resource archetypes relevant for queries. -/
inductive Archetype where
  | document | collection | store | controller
  deriving DecidableEq, Repr

/-- A query of a set of resources is a GET on a Collection or a Store, with an empty body. -/
@[req "REQ-29501-4.6.1.1.2.2-001" "REQ-29501-4.6.1.1.2.2-003"]
def collectionQueryOk (m : Method) (target : Archetype) (bodyEmpty : Bool) : Bool :=
  m == .get && (target == .collection || target == .store) && bodyEmpty

/-- Query parameters may be used on read and on query operations. -/
@[req "REQ-29501-4.6.1.1.2.1-002" "REQ-29501-4.6.1.1.2.2-002"]
def Operation.allowsQueryParams : Operation → Bool
  | .read | .query => true
  | _ => false

/-- Array parameters with a partial match, and several parameters without stated relationship, must be
explicitly described by the API. -/
def queryDocumented (hasArrayParam partialMatchDescribed multipleParams relationStated : Bool) : Bool :=
  (!hasArrayParam || partialMatchDescribed) && (!multipleParams || relationStated)

/-- A request uses the `complex-query` parameter only when it was negotiated by feature
negotiation. -/
@[req "REQ-29501-4.6.1.1.5.2-002"]
def complexQueryRequestOk (negotiated : Bool) (queryParams : List String) : Bool :=
  negotiated || !queryParams.contains "complex-query"

/-! ## Custom operations and asynchronous replies (4.6.1.2, 4.6.1.3) -/

/-- Success of a custom operation (with or without associated resource): `204 No Content`, or
`200 OK` with a body. -/
@[req "REQ-29501-4.6.1.2-001" "REQ-29501-4.6.1.2-002" "REQ-29501-4.6.1.2-004" "REQ-29501-4.6.1.2-005"]
def customOpSuccessOk (status : Nat) (hasBody : Bool) : Bool :=
  status == 204 || (status == 200 && hasBody)

/-- Handling of a request: when it carries a callback reference the producer may defer, answering
`202 Accepted` at once and later sending the final result to that callback. Returns the immediate
reply and the notification still to be sent. -/
@[req "REQ-29501-4.6.1.3-002"]
def asyncHandling (callback : Option String) (defer_ : Bool) (result : Reply) :
    Reply × Option (String × Reply) :=
  match callback, defer_ with
  | some c, true => ({ status := 202 }, some (c, result))
  | _, _ => (result, none)

/-! ## Host of the apiRoot (4.4.1) -/

/-- The host should be an FQDN of the operator: not an IP address, and a name under the operator's
domain. -/
@[req "REQ-29501-4.4.1-004"]
def hostIsOperatorFqdn (operatorDomain host : String) : Bool :=
  !isIpHost host && ("." ++ operatorDomain).toLower.toList.isSuffixOf (dropRootDot host.toLower.toList)

end FiveGLean.TS29501
