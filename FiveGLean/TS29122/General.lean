/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29122.Framework

/-!
# TS 29.122 clause 5.2: information applicable to all T8 APIs

Executable form of the provisions that hold for every API: conventions of the data types,
transport, content types, URI structure, error handling, custom headers, redirection,
load and overload control, query parameters and vendor extensions.
-/

namespace FiveGLean.TS29122

open FiveGLean.Spec FiveGLean.TS29549

/-! ## Data types (clause 5.2.1) -/

/-- Day of a week encoding: Monday is 1, then upwards to Sunday, 7. -/
def dayNumbers : List (Nat × String) :=
  [(1, "Monday"), (2, "Tuesday"), (3, "Wednesday"), (4, "Thursday"), (5, "Friday"), (6, "Saturday"),
    (7, "Sunday")]

/-- Name of a `DayOfWeek` value. -/
@[req "REQ-29122-5.2.1.1-001" "REQ-29122-5.2.1.1-002"]
def dayName (n : Nat) : Option String := dayNumbers.lookup n

/-- Monday is 1, Sunday is 7 and nothing else is a day. -/
theorem dayName_bounds (n : Nat) (h : n < 1 ∨ 7 < n) : dayName n = none := by
  unfold dayName dayNumbers
  rcases h with h | h
  · obtain rfl : n = 0 := by omega
    rfl
  · simp only [List.lookup]
    have : ∀ k, k ≤ 7 → (n == k) = false := fun k hk => by
      simp only [beq_eq_false_iff_ne]; omega
    simp [this]

/-- A usage threshold (clauses 5.2.1.2.2 and 5.2.1.2.16). Volumes are in octets. -/
structure UsageVolumes where
  downlinkVolume : Option Nat := none
  uplinkVolume : Option Nat := none
  totalVolume : Option Nat := none
  deriving DecidableEq, Repr

/-- At most one of the three volumes is provided. -/
@[req "REQ-29122-5.2.1.2.2-002" "REQ-29122-5.2.1.2.16-002"]
def volumesOk (v : UsageVolumes) : Bool :=
  [v.downlinkVolume.isSome, v.uplinkVolume.isSome, v.totalVolume.isSome].count true ≤ 1

/-- With the volume of one direction, neither the other direction nor the total is given. -/
theorem volumesOk_downlink (v : UsageVolumes) (h : volumesOk v = true)
    (d : v.downlinkVolume.isSome = true) :
    v.uplinkVolume = none ∧ v.totalVolume = none := by
  unfold volumesOk at h
  rcases v with ⟨d', u, t⟩
  cases u <;> cases t <;> simp_all

/-- Types that have to be supported exactly when the named feature is supported. -/
def featureTypes : List (String × String) :=
  [("TestNotification", "Notification_test_event"),
    ("WebsockNotifConfig", "Notification_websocket")]

/-- Whether an implementation with these features has to support the type. -/
@[req "REQ-29122-5.2.1.2.9-001" "REQ-29122-5.2.1.2.10-001"]
def typeRequired (features : List String) (type : String) : Bool :=
  featureTypes.any fun p => p.1 == type && features.contains p.2

/-! ### Conventions for documenting structured data types (clause 5.2.1.4) -/

/-- Kinds of data type an attribute may have. -/
inductive DKind where
  | simple
  | struct
  | enum
  | array (elem : DKind)
  | map (value : DKind)
  deriving DecidableEq, Repr

/-- A JSON value, as needed to check the conventions on arrays and maps. -/
inductive Json where
  | str (s : String)
  | num (n : Int)
  | bool (b : Bool)
  | arr (items : List Json)
  | obj (fields : List (String × Json))
  deriving Repr, Inhabited

/-- The JSON kind of a value. -/
def Json.kind : Json → Nat
  | .str _ => 0
  | .num _ => 1
  | .bool _ => 2
  | .arr _ => 3
  | .obj _ => 4

/-- All values have the same kind. -/
@[req "REQ-29122-5.2.1.4-004"]
def homogeneous (vs : List Json) : Bool :=
  match vs with
  | [] => true
  | v :: rest => rest.all fun w => w.kind == v.kind

/-- An array is a list of values: keys play no role, the order does. -/
@[req "REQ-29122-5.2.1.4-003"]
def arrayOk (j : Json) : Bool :=
  match j with
  | .arr vs => homogeneous vs
  | _ => false

/-- A map is an object whose keys are unique and whose values have the same type. -/
@[req "REQ-29122-5.2.1.4-005"]
def mapOk (j : Json) : Bool :=
  match j with
  | .obj fs => (fs.map Prod.fst).Nodup && homogeneous (fs.map Prod.snd)
  | _ => false

/-- A structured data type is a JSON object. -/
@[req "REQ-29122-5.2.1.4-001" "REQ-29122-5.2.1.4-002"]
def structOk (j : Json) : Bool :=
  match j with
  | .obj fs => (fs.map Prod.fst).Nodup
  | _ => false

/-- The Data type column of an attribute table. -/
@[req "REQ-29122-5.2.1.4-007" "REQ-29122-5.2.1.4-008" "REQ-29122-5.2.1.4-009"]
def dtypeKind (dtype : String) : DKind :=
  if dtype.startsWith "array(" then .array .struct
  else if dtype.startsWith "map" then .map .struct
  else if ["integer", "number", "string", "boolean"].contains dtype then .simple
  else .struct

/-- Lower and upper bound of a cardinality such as `0..1`, `1..N` or `2..5`; `none` for an
unbounded upper end. -/
def cardBounds (card : String) : Option (Nat × Option Nat) :=
  match card.splitOn ".." with
  | [a] => a.toNat?.map fun n => (n, some n)
  | [a, b] => a.toNat?.bind fun m =>
      if b == "N" then some (m, none) else b.toNat?.map fun n => (m, some n)
  | _ => none

/-- Arrays and maps may have any `M..N` cardinality with `N` greater than one, every other type
is `1` or `0..1`. -/
@[req "REQ-29122-5.2.1.4-010"]
def cardinalityOk (dtype card : String) : Bool :=
  match dtypeKind dtype with
  | .array _ | .map _ =>
    match cardBounds card with
    | some (_, none) => true
    | some (m, some n) => 1 < n && m ≤ n
    | none => false
  | _ => card == "1" || card == "0..1"

/-- Every attribute of a structured data type has a description; the types are specified in
clauses of their own. -/
structure TypeClause where
  type : DataType
  clause : String
  descriptions : List (String × String)
  deriving Repr

/-- Each structured data type has a clause of its own, naming all of its attributes. -/
@[req "REQ-29122-5.2.1.4-006" "REQ-29122-5.2.1.4-011"]
def TypeClause.ok (t : TypeClause) : Bool :=
  !t.clause.isEmpty && t.type.attrs.all fun a => (t.descriptions.lookup a.name).isSome

/-! ## Transport, content types and patching (clauses 5.2.2 and 5.2.3) -/

/-- How an HTTP connection of T8 is set up. -/
structure Connection where
  tls : Bool
  http2 : Bool
  /-- HTTP/2 was reached through the HTTP upgrade mechanism. -/
  upgraded : Bool
  deriving DecidableEq, Repr

/-- T8 connections use TLS, and a client wanting HTTP/2 negotiates it with the upgrade
mechanism. -/
@[req "REQ-29122-5.2.2.1-001" "REQ-29122-5.2.2.1-002"]
def connectionOk (c : Connection) : Bool := c.tls && (!c.http2 || c.upgraded)

/-- An accepted connection is protected. -/
theorem connectionOk_tls (c : Connection) (h : connectionOk c = true) : c.tls = true := by
  cases c; simp_all [connectionOk]

/-- Encodings of the body of a PATCH request. -/
inductive Patch where
  | mergePatch
  | jsonPatch
  deriving DecidableEq, Repr

/-- JSON Merge Patch unless individual array elements have to be modified. -/
@[req "REQ-29122-5.2.2.2-001" "REQ-29122-5.2.2.2-002" "REQ-29122-5.2.3-003"]
def patchEncoding (modifiesElements : Bool) : Patch :=
  if modifiesElements then .jsonPatch else .mergePatch

/-- The media type of a patch encoding. -/
@[req "REQ-29122-5.2.3-004" "REQ-29122-5.2.3-005"]
def Patch.mediaType : Patch → String
  | .mergePatch => "application/merge-patch+json"
  | .jsonPatch => "application/json-patch+json"

/-- Kinds of HTTP body on T8. -/
inductive Body where
  | data
  | patch (p : Patch)
  | problem
  deriving DecidableEq, Repr

/-- `Content-Type` of a body: JSON, the patch media types, or problem details for errors. -/
@[req "REQ-29122-5.2.3-001" "REQ-29122-5.2.3-002" "REQ-29122-5.2.3-006"]
def contentType : Body → String
  | .data => "application/json"
  | .patch p => p.mediaType
  | .problem => "application/problem+json"

/-- The three body kinds are told apart by their media type. -/
theorem contentType_inj (a b : Body) (h : contentType a = contentType b) : a = b := by
  cases a with
  | data => cases b with
    | data => rfl
    | patch p => cases p <;> simp [contentType, Patch.mediaType] at h
    | problem => simp [contentType] at h
  | patch p => cases b with
    | data => cases p <;> simp [contentType, Patch.mediaType] at h
    | patch q => cases p <;> cases q <;> first | rfl | simp [contentType, Patch.mediaType] at h
    | problem => cases p <;> simp [contentType, Patch.mediaType] at h
  | problem => cases b with
    | data => simp [contentType] at h
    | patch p => cases p <;> simp [contentType, Patch.mediaType] at h
    | problem => rfl

/-! ## URIs (clause 5.2.4) -/

/-- Resource URI `{apiRoot}/<apiName>/<apiVersion>/<apiSpecificSuffixes>`. -/
@[req "REQ-29122-5.2.4.1-001" "REQ-29122-5.2.4.1-002" "REQ-29122-5.2.4.1-003"]
def resourceUri (apiRoot apiName apiVersion : String) (suffix : List String) : String :=
  suffix.foldl (fun acc s => acc ++ "/" ++ s) (apiUri apiRoot apiName apiVersion)

/-- Without suffix the resource URI is the API URI. -/
theorem resourceUri_nil (r n v : String) : resourceUri r n v [] = apiUri r n v := rfl

/-- URI of a custom operation, associated with a resource (`suffix` not empty) or with the
service. -/
@[req "REQ-29122-5.2.4.2-001" "REQ-29122-5.2.4.2-002"]
def customOperationUri (apiRoot apiName apiVersion : String) (suffix : List String)
    (op : String) : String :=
  resourceUri apiRoot apiName apiVersion (suffix ++ [op])

/-- Naming conventions of TS 29.501: a URI path segment is lower case with hyphens, a variable
is in braces. -/
@[req "REQ-29122-5.2.4.1-004"]
def segmentOk (s : String) : Bool :=
  (s.startsWith "{" && s.endsWith "}") || s.all fun c => c.isLower || c.isDigit || c == '-' || c == '_'

/-- Components of a callback URI `scheme "://" [userinfo@] host [":" port] path`. -/
structure CallbackUri where
  scheme : String
  host : String
  port : Option Nat := none
  path : String := ""
  userinfo : Option String := none
  query : Option String := none
  fragment : Option String := none
  deriving DecidableEq, Repr

/-- A callback URI is absolute, has an authority and no query, fragment or userinfo. -/
@[req "REQ-29122-5.2.4.3-001"]
def CallbackUri.ok (u : CallbackUri) : Bool :=
  !u.scheme.isEmpty && !u.host.isEmpty && u.userinfo.isNone && u.query.isNone && u.fragment.isNone

/-- An accepted callback URI carries none of the excluded components. -/
theorem CallbackUri.ok_excludes (u : CallbackUri) (h : u.ok = true) :
    u.userinfo = none ∧ u.query = none ∧ u.fragment = none := by
  simp only [CallbackUri.ok, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  exact ⟨h.1.1.2, h.1.2, h.2⟩

/-! ## Error handling (clause 5.2.6) -/

/-- One row of the table of status codes applicable to every API. -/
structure ErrorStatus where
  status : Nat
  methods : List Method
  deriving Repr

private def allMethods : List Method := [.get, .post, .put, .patch, .delete]
private def bodyMethods : List Method := [.post, .put, .patch]

/-- The status codes of table 5.2.6-1 with the methods they apply to. -/
def errorStatuses : List ErrorStatus :=
  [⟨400, allMethods⟩, ⟨401, allMethods⟩, ⟨403, allMethods⟩, ⟨404, allMethods⟩, ⟨406, [.get]⟩,
    ⟨411, bodyMethods⟩, ⟨413, bodyMethods⟩, ⟨415, bodyMethods⟩, ⟨429, allMethods⟩,
    ⟨500, allMethods⟩, ⟨503, allMethods⟩]

/-- Whether a client has to process the status code in the response to the method. -/
@[req "REQ-29122-5.2.6-001"]
def mustProcess (m : Method) (status : Nat) : Bool :=
  errorStatuses.any fun e => e.status == status && e.methods.contains m

/-- How a client reads an error response body: problem details, unless the API defines another
body for the status code. -/
@[req "REQ-29122-5.2.6-002"]
def errorBody (apiSpecific : List (Nat × String)) (status : Nat) : String :=
  (apiSpecific.lookup status).getD "ProblemDetails"

/-- The server rejects a request whose content is too large with 413, and answers excessive
traffic with 429, possibly with `Retry-After`. -/
@[req "REQ-29122-5.2.6-004" "REQ-29122-5.2.6-005" "REQ-29122-5.2.6-006"]
def admit (length limit : Nat) (load loadLimit : Nat) (retryAfter : Option Nat) :
    Option (Nat × Option Nat) :=
  if limit < length then some (413, none)
  else if loadLimit < load then some (429, retryAfter)
  else none

/-- A request within both limits is not rejected. -/
theorem admit_ok (n l k k' : Nat) (r : Option Nat) (h : n ≤ l) (h' : k ≤ k') :
    admit n l k k' r = none := by
  simp only [admit, Nat.not_lt.mpr h, Nat.not_lt.mpr h', ite_false]

/-- A `403` about parameters out of range names them in `invalidParams`. -/
@[req "REQ-29122-5.2.6-003"]
def forbiddenDetails (outOfRange : List String) : List (String × String) :=
  outOfRange.map fun p => (p, "out of range")

/-! ## Feature negotiation (clause 5.2.7) -/

/-- Negotiation of clause 6.6.2 of TS 29.500, except that the SCEF registers no northbound
feature in the NRF. -/
@[req "REQ-29122-5.2.7-001"]
def nrfRegisteredFeatures (_offered : Features) : Features := []

/-! ## HTTP custom headers (clause 5.2.8) -/

/-- The custom headers of the northbound APIs. Table 5.2.8.3.1-1 names them `Nb-Api-...`, while
clause 5.2.11 writes `Nbi-Api-Lci` and `Nbi-Api-Oci` for the same two headers; the table is
followed here. -/
inductive NbHeader where
  | senderTimestamp
  | maxRspTime
  | loadControl
  | overloadControl
  deriving DecidableEq, Repr

/-- The header field names. -/
@[req "REQ-29122-5.2.8.3.1-001"]
def NbHeader.name : NbHeader → String
  | .senderTimestamp => "Nb-Api-Sender-Timestamp"
  | .maxRspTime => "Nb-Api-Max-Rsp-Time"
  | .loadControl => "Nb-Api-Lci"
  | .overloadControl => "Nb-Api-Oci"

/-- Kinds of HTTP message on T8. -/
inductive Msg where
  | request
  | response
  | notification
  | notificationResponse
  deriving DecidableEq, Repr

/-- Which messages a header may be put in: `fromScef` tells the direction. -/
@[req "REQ-29122-5.2.8.3.1-002" "REQ-29122-5.2.8.3.1-003" "REQ-29122-5.2.8.3.1-004"
  "REQ-29122-5.2.8.3.1-005"]
def headerAllowed (h : NbHeader) (m : Msg) (fromScef : Bool) : Bool :=
  match h with
  | .senderTimestamp => m == .request || m == .response || m == .notification
      || m == .notificationResponse
  | .maxRspTime => m == .request || m == .notification
  | .loadControl => fromScef
  | .overloadControl => true

/-- Overload control information travels in both directions: from the SCEF in a response or a
notification, to it in a request or a notification response. -/
@[req "REQ-29122-5.2.8.3.1-006" "REQ-29122-5.2.8.3.1-007"]
def ociCarrier (fromScef : Bool) : List Msg :=
  if fromScef then [.response, .notification] else [.notificationResponse, .request]

/-- Value of a load or overload reduction metric: up to three decimal digits, at most 100. -/
@[req "REQ-29122-5.2.8.3.4-001" "REQ-29122-5.2.8.3.5-001"]
def parseMetric (s : String) : Option Nat :=
  if s.length = 0 ∨ 3 < s.length then none
  else s.toNat?.bind fun n => if n ≤ 100 then some n else none

/-- An accepted metric is at most 100. -/
theorem parseMetric_le (s : String) (n : Nat) (h : parseMetric s = some n) : n ≤ 100 := by
  unfold parseMetric at h
  split at h
  · cases h
  · rcases hn : s.toNat? with _ | k
    · simp [hn] at h
    · rw [hn] at h
      simp only [Option.bind_some] at h
      split at h
      · cases h; assumption
      · cases h

/-! ## Redirection (clause 5.2.10) -/

/-- Status codes of a redirection. -/
def isRedirect (status : Nat) : Bool := status == 307 || status == 308

/-- What the sender of a request or notification does with the answer: follow a redirection to
the URI of its `Location` header. -/
@[req "REQ-29122-5.2.10-001" "REQ-29122-5.2.10-002" "REQ-29122-5.2.10-003"]
def nextTarget (current : String) (status : Nat) (location : Option String) : String :=
  if isRedirect status then location.getD current else current

/-- The callback side behaves in the same way, the location being that of the new SCS/AS. -/
@[req "REQ-29122-5.2.10-004" "REQ-29122-5.2.10-005"]
def nextNotificationTarget := nextTarget

/-- A redirection moves to the location it gives. -/
theorem nextTarget_redirect (c u : String) : nextTarget c 307 (some u) = u := rfl

/-- Any other status leaves the target unchanged. -/
theorem nextTarget_other (c : String) (s : Nat) (l : Option String) (h : isRedirect s = false) :
    nextTarget c s l = c := by
  simp [nextTarget, h]

/-! ## Load and overload control (clause 5.2.11) -/

/-- Mechanisms of TS 29.500. -/
inductive Mechanism where
  | loadViaNrf
  | loadViaLci
  | overloadViaStatus
  | overloadViaOci
  | overloadViaNrf
  deriving DecidableEq, Repr

/-- The mechanisms available on T8: those using the NRF are not. -/
@[req "REQ-29122-5.2.11-001" "REQ-29122-5.2.11-002" "REQ-29122-5.2.11-009"
  "REQ-29122-5.2.11-008"]
def mechanismOnT8 : Mechanism → Bool
  | .loadViaNrf | .overloadViaNrf => false
  | .loadViaLci | .overloadViaStatus | .overloadViaOci => true

/-- No mechanism using the NRF is used. -/
@[req "REQ-29122-5.2.11-017"]
theorem mechanismOnT8_nrf : mechanismOnT8 .loadViaNrf = false ∧ mechanismOnT8 .overloadViaNrf = false :=
  ⟨rfl, rfl⟩

/-- What differs from TS 29.500 for one mechanism. -/
structure Difference where
  mechanism : Mechanism
  /-- The scope and its provisions do not apply. -/
  scopeApplies : Bool
  /-- SCP and SEPP provisions do not apply. -/
  scpApplies : Bool
  /-- Header of TS 29.500 and its T8 replacement. -/
  header : Option (String × String)
  deriving Repr

/-- The adaptations of the LCI header, OCI header and status code mechanisms. -/
@[req "REQ-29122-5.2.11-003" "REQ-29122-5.2.11-004" "REQ-29122-5.2.11-006"
  "REQ-29122-5.2.11-007"]
def lciDifference : Difference :=
  ⟨.loadViaLci, false, false, some ("3gpp-Sbi-Lci", NbHeader.loadControl.name)⟩

/-- Adaptations of the OCI header mechanism. -/
@[req "REQ-29122-5.2.11-012" "REQ-29122-5.2.11-013" "REQ-29122-5.2.11-015"
  "REQ-29122-5.2.11-016"]
def ociDifference : Difference :=
  ⟨.overloadViaOci, false, false, some ("3gpp-Sbi-Oci", NbHeader.overloadControl.name)⟩

/-- Adaptations of the status code mechanism. -/
@[req "REQ-29122-5.2.11-010"]
def statusDifference : Difference := ⟨.overloadViaStatus, false, false, none⟩

/-- The NF Service Consumer of TS 29.500 is the sender of the message and the producer is the
receiver, whichever of SCEF, SCS/AS or AF it is. -/
@[req "REQ-29122-5.2.11-005" "REQ-29122-5.2.11-011" "REQ-29122-5.2.11-014"]
def sbiRoles (sender receiver : String) : List (String × String) :=
  [("NF Service Consumer", sender), ("NF Service Producer", receiver)]

/-! ## Query parameters (clause 5.2.12) -/

/-- Values of an array query parameter are separated by commas. -/
@[req "REQ-29122-5.2.12-002"]
def encodeArray (values : List String) : String := ",".intercalate values

/-- Query string split into name and value pairs. -/
@[req "REQ-29122-5.2.12-001"]
def parseQuery (q : String) : List (String × String) :=
  (q.splitOn "&").filterMap fun kv =>
    match kv.splitOn "=" with
    | [k, v] => some (k, v)
    | _ => none

/-- How a method relates several query parameters; each API states it. -/
inductive QueryLogic where
  | all
  | any
  deriving DecidableEq, Repr

/-- What an API has to declare about the query parameters of a method. -/
structure QueryContract where
  logic : QueryLogic
  /-- Whether a query is answered when only some values of an array parameter match. -/
  partialArrays : Bool
  deriving DecidableEq, Repr

/-- Filtering of an item by several parameters according to the declared logic. -/
@[req "REQ-29122-5.2.12-003" "REQ-29122-5.2.12-004" "REQ-29122-5.2.12-005"]
def queryMatches (c : QueryContract) (tests : List Bool) : Bool :=
  match c.logic with
  | .all => tests.all id
  | .any => tests.any id

/-! ## Vendor specific extensions (clause 5.2.13) -/

/-- A vendor is identified by a number, a domain name or a URN. -/
@[req "REQ-29122-5.2.13.2-001" "REQ-29122-5.2.13.2-002"]
def vendorMemberName (vendor name : String) : String := "vendorSpecific-" ++ vendor ++ "-" ++ name

/-- Name of a vendor specific query parameter. -/
@[req "REQ-29122-5.2.13.3-003" "REQ-29122-5.2.13.3-004"]
def vendorQueryName (name : String) : String := "vend-spec-" ++ name

/-- Value of a vendor specific query parameter: a JSON object with the pointer to the targeted
attribute and the value to filter with. -/
@[req "REQ-29122-5.2.13.3-005" "REQ-29122-5.2.13.3-006" "REQ-29122-5.2.13.3-007"]
def vendorQueryValue (target : String) (value : Json) : Json :=
  .obj [("target", .str target), ("value", value)]

/-- Vendor specific query parameters are supported only where an operation says so. -/
@[req "REQ-29122-5.2.13.3-001" "REQ-29122-5.2.13.3-002"]
def vendorQueryAccepted (declared : Bool) (name : String) : Bool :=
  declared && name.startsWith "vend-spec-"

end FiveGLean.TS29122
