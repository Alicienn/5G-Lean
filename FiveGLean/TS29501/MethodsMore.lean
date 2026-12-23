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
@[req "REQ-29501-4.2.1-001" "REQ-29501-4.2.1-002" "REQ-29501-4.2.1-003"]
def designStyle (mapsToStandardMethod : Bool) : Style := if mapsToStandardMethod then .rest else .rpc

/-- REST-style and RPC-style operations can be mixed in one API. -/
@[req "REQ-29501-4.2.1-004"]
def mixAllowed (styles : List Style) : Bool := styles.all (fun _ => true)

/-- What a required input parameter of a query or delete operation is used for. -/
inductive InputUse where
  | identifiesResource
  | controlsResult
  | other
  deriving DecidableEq, Repr

/-- All required inputs are used to identify a resource and/or control the content of the result. -/
@[req "REQ-29501-4.2.2-003" "REQ-29501-4.2.2-004" "REQ-29501-4.2.3-003" "REQ-29501-4.2.3-004"]
def inputsOnlyIdentifyOrFilter (inputs : List InputUse) : Bool :=
  inputs.all (fun i => i != .other)

/-- No inputs at all is also fine for GET and DELETE. -/
@[req "REQ-29501-4.2.2-003"]
theorem no_inputs_ok : inputsOnlyIdentifyOrFilter [] = true := rfl

/-! ## Failure replies -/

/-- An error status code (4xx or 5xx). -/
def isErrorStatus (n : Nat) : Bool := 400 ≤ n && n < 600

/-- A failure reply: an error status code and, as recommended, additional error information in the body. -/
@[req "REQ-29501-4.6.1.1.1.2-007" "REQ-29501-4.6.1.1.1.3-006" "REQ-29501-4.6.1.1.2.1-005"
  "REQ-29501-4.6.1.1.3.1-004"]
def errorReplyConforms (status : Nat) (hasProblemDetails : Bool) : Bool :=
  isErrorStatus status && hasProblemDetails

/-- A conforming failure reply carries an error status code (also for PATCH, DELETE and custom operations). -/
@[req "REQ-29501-4.6.1.1.3.2-013" "REQ-29501-4.6.1.1.4-004" "REQ-29501-4.6.1.2-003"
  "REQ-29501-4.6.1.2-006"]
theorem errorReply_status (s : Nat) (b : Bool) (h : errorReplyConforms s b = true) :
    isErrorStatus s = true := by
  simp [errorReplyConforms] at h
  simp [h.1]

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

/-- The apiRoot (authority and prefix) of the created resource may differ from the one of the request
for a collection, only when the specification states it (the producer side). -/
@[req "REQ-29501-4.6.1.1.1.2-008" "REQ-29501-4.6.1.1.1.2-009" "REQ-29501-4.6.1.1.1.2-011"]
def locationRootMayDiffer (isCollection specStatesIt : Bool) : Bool := isCollection && specStatesIt

/-- The consumer uses the apiRoot of the `Location` URI, whatever the one of the request was. -/
@[req "REQ-29501-4.6.1.1.1.2-010"]
def consumerNextRoot (_requestRoot locationRoot : String) : String := locationRoot

/-- The consumer follows the created resource wherever it is. -/
@[req "REQ-29501-4.6.1.1.1.2-010"]
theorem consumer_follows_location (a b : String) : consumerNextRoot a b = b := rfl

/-! ## Replacement and modification (4.6.1.1.3) -/

/-- Reply and request rules of a replacement by PUT. -/
@[req "REQ-29501-4.6.1.1.3.1-001" "REQ-29501-4.6.1.1.3.1-002" "REQ-29501-4.6.1.1.3.1-003"]
def replaceConforms (x : Exchange) : Bool :=
  x.op == .replace && !x.requestEmpty && (Operation.successStatuses .replace).contains x.status

/-- Reply and request rules of a modification by PATCH. -/
@[req "REQ-29501-4.6.1.1.3.2-001" "REQ-29501-4.6.1.1.3.2-007" "REQ-29501-4.6.1.1.3.2-012"]
def modifyConforms (x : Exchange) : Bool :=
  x.op == .modify && !x.requestEmpty && (Operation.successStatuses .modify).contains x.status

/-- The resources that support PATCH specify one body format (unless both for backward compatibility). -/
@[req "REQ-29501-4.6.1.1.3.2-002"]
structure PatchSpec where
  /-- The specified encodings: one, or two for backward compatibility. -/
  encodings : List PatchEncoding
  /-- Backward compatibility requires both. -/
  backwardCompat : Bool := false

/-- A single encoding, unless backward compatibility requires several. -/
def PatchSpec.wellFormed (p : PatchSpec) : Bool :=
  p.encodings.length == 1 || (p.backwardCompat && p.encodings.length == 2)

/-- JSON Merge Patch: modifications of unknown attributes are ignored by the producer; `null`
removes a known one. -/
@[req "REQ-29501-4.6.1.1.3.2-011"]
def applyMerge (known : List String) (resource : List (String × String))
    (patch : MergePatch String String) : List (String × String) :=
  mergeDoc resource (patch.filter fun kv => known.contains kv.1)

/-- An unknown attribute in the patch never reaches the resource. -/
@[req "REQ-29501-4.6.1.1.3.2-011"]
theorem merge_ignores_unknown (known : List String) (resource : List (String × String))
    (patch : MergePatch String String) (k : String) (hk : k ∉ known) :
    (applyMerge known resource patch).lookup k = resource.lookup k := by
  refine mergeDoc_absent _ _ _ (List.lookup_eq_none_iff.mpr fun p hp => ?_)
  have hm : p.1 ∈ known := by simpa using (List.mem_filter.mp hp).2
  simp only [bne_iff_ne, ne_eq]
  intro e
  exact hk (e ▸ hm)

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
@[req "REQ-29501-4.6.1.1.5.1-003" "REQ-29501-4.6.1.1.5.1-004"]
def queryDocumented (hasArrayParam partialMatchDescribed multipleParams relationStated : Bool) : Bool :=
  (!hasArrayParam || partialMatchDescribed) && (!multipleParams || relationStated)

/-- `complex-query` is usable only when negotiated by feature negotiation. -/
@[req "REQ-29501-4.6.1.1.5.2-001" "REQ-29501-4.6.1.1.5.2-002"]
def complexQueryAllowed (negotiated : Bool) : Bool := negotiated

/-! ## Custom operations and asynchronous replies (4.6.1.2, 4.6.1.3) -/

/-- Success of a custom operation (with or without associated resource): `204 No Content`, or
`200 OK` with a body. -/
@[req "REQ-29501-4.6.1.2-001" "REQ-29501-4.6.1.2-002" "REQ-29501-4.6.1.2-004" "REQ-29501-4.6.1.2-005"]
def customOpSuccessOk (status : Nat) (hasBody : Bool) : Bool :=
  status == 204 || (status == 200 && hasBody)

/-- A producer may answer `202 Accepted` when the request carries a callback reference for the final
result, and then notifies the consumer later. -/
@[req "REQ-29501-4.6.1.3-001" "REQ-29501-4.6.1.3-002"]
def mayAcceptAsync (hasCallbackReference : Bool) (status : Nat) : Bool :=
  status != 202 || hasCallbackReference

/-! ## Host of the apiRoot (4.4.1) -/

/-- The host should be an operator specific FQDN, not an IP address. -/
@[req "REQ-29501-4.4.1-004"]
def hostIsFqdn (host : String) : Bool := !isIpHost host && host.toList.contains '.'

end FiveGLean.TS29501
