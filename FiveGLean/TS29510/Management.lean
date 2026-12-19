/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 29.510: NRF NF management (NFRegister, NFUpdate, heart-beat, NFDeregister)

Executable model of the Nnrf_NFManagement operations of clauses 5.2.2.2 to 5.2.2.4:

* `NfProfile`: the NF profile attributes the clauses talk about (instance id, NF type,
  status, heart-beat timer, services, custom information, load, shared data identifiers,
  and an opaque map for every other (possibly vendor-specific) attribute);
* `NrfState`: the NRF database (NF instances with their entity tags, Shared Data) and
  the NRF configuration (heart-beat interval, redirection, local shared data);
* `Request`/`Response`: PUT (register or complete replacement), PATCH (partial update with
  a restricted JSON Patch, heart-beat), DELETE for NF instances and for Shared Data;
* `step : NrfState → Request → NrfState × Response`, computable.

Proofs (N3): register then deregister removes the instance, deregistering an unknown
instance changes nothing, a heart-beat only touches the status, the load and a pending
heart-beat interval, updates keep the instance identifier, a failed patch is atomic.
-/

namespace FiveGLean.TS29510

open FiveGLean.Spec

/-! ## Finite maps as association lists -/

/-- Lookup in an association list keyed by strings. -/
def kvFind {α : Type} (m : List (String × α)) (k : String) : Option α :=
  (m.find? (fun x => x.1 == k)).map (·.2)

/-- Remove a key. -/
def kvErase {α : Type} (m : List (String × α)) (k : String) : List (String × α) :=
  m.filter (fun x => x.1 != k)

/-- Insert or replace a key. -/
def kvSet {α : Type} (m : List (String × α)) (k : String) (v : α) : List (String × α) :=
  (k, v) :: kvErase m k

theorem kvFind_erase {α : Type} (m : List (String × α)) (k : String) :
    kvFind (kvErase m k) k = none := by
  induction m with
  | nil => simp [kvFind, kvErase]
  | cons a t ih =>
    by_cases h : a.1 = k
    · simpa [kvFind, kvErase, List.filter_cons, h] using ih
    · simpa [kvFind, kvErase, List.filter_cons, h] using ih

theorem kvFind_set {α : Type} (m : List (String × α)) (k : String) (v : α) :
    kvFind (kvSet m k v) k = some v := by
  simp [kvFind, kvSet]

theorem kvErase_of_find_none {α : Type} (m : List (String × α)) (k : String)
    (h : kvFind m k = none) : kvErase m k = m := by
  induction m with
  | nil => rfl
  | cons a t ih =>
    by_cases hk : a.1 = k
    · simp [kvFind, hk] at h
    · have h' : kvFind t k = none := by simpa [kvFind, hk] using h
      simp [kvErase, List.filter_cons, hk] at ih ⊢
      exact ih h'

/-! ## Data -/

/-- Status of an NF instance (attribute `nfStatus`). -/
inductive NfStatus where
  | registered
  | suspended
  | undiscoverable
  | other (name : String)
  deriving DecidableEq, Repr

/-- The NF profile. NF types are strings so that custom types are accepted; `other`
holds every other attribute, including vendor-specific ones, as an opaque map. -/
structure NfProfile where
  /-- The NF instance identifier. -/
  nfInstanceId : String
  /-- The NF type (any string, e.g. `"AMF"`, `"NRF"` or a custom type). -/
  nfType : String
  /-- The NF status. -/
  nfStatus : NfStatus := .registered
  /-- The heart-beat timer, in seconds, as known by the NF. -/
  heartBeatTimer : Option Nat := none
  /-- Names of the offered NF services. -/
  nfServices : List String := []
  /-- NF-specific data of a custom NF type (attribute `customInfo`). -/
  customInfo : Option String := none
  /-- Load of the NF (attribute `load`). -/
  load : Option Nat := none
  /-- Identifiers of the Shared Data referenced by the profile. -/
  sharedDataIds : List String := []
  /-- Information of an NRF profile (attribute `nrfInfo`), opaque. -/
  nrfInfo : Option String := none
  /-- All other attributes, unknown ones included. -/
  other : List (String × String) := []
  deriving DecidableEq, Repr

/-- The profile with the attributes a heart-beat may change reset. -/
def NfProfile.mask (p : NfProfile) : NfProfile :=
  { p with nfStatus := .registered, load := none, heartBeatTimer := none }

/-- A stored NF instance: profile, entity tag, and a heart-beat interval changed by
OA&M that has not yet been returned to the NF. -/
structure Entry where
  profile : NfProfile
  etag : Nat
  pendingHb : Option Nat := none
  deriving DecidableEq, Repr

/-- A stored Shared Data resource (content as an opaque attribute map) with its entity tag. -/
structure SdEntry where
  content : List (String × String)
  etag : Nat
  deriving DecidableEq, Repr

/-- NRF configuration. -/
structure Config where
  /-- Deployment-specific heart-beat interval returned at registration. -/
  hbInterval : Nat := 10
  /-- Whether the feature "Shared-Data-Registration" is supported. -/
  sharedDataFeature : Bool := true
  /-- Whether shared data is configured locally by OA&M. -/
  oamSharedConfigured : Bool := false
  /-- Shared data identifiers configured by OA&M. -/
  oamSharedIds : List String := []
  /-- When set, every request is redirected to this URI. -/
  redirectTo : Option String := none
  /-- When set, every request fails with an internal error. -/
  internalError : Bool := false
  deriving DecidableEq, Repr

/-- The NRF state. -/
structure NrfState where
  cfg : Config := {}
  nfs : List (String × Entry) := []
  shared : List (String × SdEntry) := []
  deriving DecidableEq, Repr

/-- An operation of the restricted JSON Patch used on NF profiles. -/
inductive PatchOp where
  | replaceStatus (s : NfStatus)
  | replaceLoad (n : Nat)
  | addService (name : String)
  | removeService (name : String)
  | setCustomInfo (v : String)
  | removeCustomInfo
  | addOther (k v : String)
  | replaceOther (k v : String)
  | removeOther (k : String)
  deriving DecidableEq, Repr

/-- An operation on Shared Data. -/
inductive SdOp where
  | set (k v : String)
  | remove (k : String)
  deriving DecidableEq, Repr

/-- Requests of the NF management service. A `none` body models a body that cannot be
decoded. `authorized` tells whether the requester has write access to the Shared Data. -/
inductive Request where
  /-- PUT on an NF instance: registration or complete replacement. -/
  | putNf (id : String) (body : Option NfProfile)
  /-- PATCH on an NF instance, with an optional `If-Match` entity tag. -/
  | patchNf (id : String) (ops : List PatchOp) (ifMatch : Option Nat)
  /-- DELETE on an NF instance. -/
  | deleteNf (id : String)
  /-- OA&M change of the heart-beat interval of an instance. -/
  | oamSetHeartBeat (id : String) (n : Nat)
  /-- PUT on a Shared Data resource. -/
  | putShared (id : String) (body : Option (List (String × String))) (authorized : Bool)
  /-- PATCH on a Shared Data resource. -/
  | patchShared (id : String) (ops : List SdOp) (ifMatch : Option Nat) (authorized : Bool)
  /-- DELETE on a Shared Data resource. -/
  | deleteShared (id : String) (authorized : Bool)
  deriving DecidableEq, Repr

/-- Response bodies. -/
inductive Body where
  | empty
  | profile (p : NfProfile)
  | shared (c : List (String × String))
  /-- ProblemDetails: the application error and the offending identifiers. -/
  | problem (cause : String) (ids : List String)
  deriving DecidableEq, Repr

/-- A response: status code, body and `Location` header. -/
structure Response where
  code : Nat
  body : Body := .empty
  location : Option String := none
  deriving DecidableEq, Repr

/-! ## Helpers -/

/-- Lower-case form of an identifier (upper-case UUIDs are handled as lower-case). -/
def normId (s : String) : String := s.toLower

private def hexDigit (c : Char) : Bool :=
  (48 ≤ c.toNat && c.toNat ≤ 57) || (97 ≤ c.toNat && c.toNat ≤ 102) ||
    (65 ≤ c.toNat && c.toNat ≤ 70)

private def uuid4Aux : Nat → List Char → Bool
  | _, [] => true
  | i, c :: cs =>
    (if i == 8 || i == 13 || i == 18 || i == 23 then c == '-'
     else if i == 14 then c == '4'
     else if i == 19 then (c == '8' || c == '9' || c == 'a' || c == 'b')
     else hexDigit c) && uuid4Aux (i + 1) cs

/-- A (lower-case) UUID version 4. -/
def isUuid4 (s : String) : Bool := s.length == 36 && uuid4Aux 0 s.toList

/-- Problem response. -/
def problem (code : Nat) (cause : String) (ids : List String := []) : Response :=
  { code, body := .problem cause ids }

/-- Lookup of an NF instance. -/
def NrfState.findNf (s : NrfState) (id : String) : Option Entry := kvFind s.nfs id

/-- Lookup of a Shared Data resource. -/
def NrfState.findShared (s : NrfState) (id : String) : Option SdEntry := kvFind s.shared id

/-- The `Location` URI of an NF instance. -/
def nfLocation (id : String) : String := "/nnrf-nfm/v1/nf-instances/" ++ id

/-- The `Location` URI of a Shared Data resource. -/
def sdLocation (id : String) : String := "/nnrf-nfm/v1/shared-data/" ++ id

/-- Shared data identifiers of a profile that the NRF does not know. -/
def unknownShared (s : NrfState) (ids : List String) : List String :=
  ids.filter fun i => (s.findShared i).isNone && !s.cfg.oamSharedIds.contains i

/-- An NRF profile must offer `nnrf-disc` and `nnrf-nfm` (clause 5.2.2.2.3). -/
def nrfServicesOk (p : NfProfile) : Bool :=
  p.nfServices.contains "nnrf-disc" && p.nfServices.contains "nnrf-nfm"

/-- The registered NRFs, targeted when forwarding or redirecting discovery requests. -/
def NrfState.nrfTargets (s : NrfState) : List String :=
  (s.nfs.filter fun x => x.2.profile.nfType == "NRF").map (·.1)

/-! ## Patch operations -/

/-- Apply one operation to a profile; `none` is a conflict. -/
def applyOp (p : NfProfile) : PatchOp → Option NfProfile
  | .replaceStatus st => some { p with nfStatus := st }
  | .replaceLoad n => some { p with load := some n }
  | .addService x =>
    if p.nfServices.contains x then none else some { p with nfServices := p.nfServices ++ [x] }
  | .removeService x =>
    if p.nfServices.contains x then some { p with nfServices := p.nfServices.erase x } else none
  | .setCustomInfo v => some { p with customInfo := some v }
  | .removeCustomInfo =>
    if p.customInfo.isSome then some { p with customInfo := none } else none
  | .addOther k v => some { p with other := kvSet p.other k v }
  | .replaceOther k v =>
    if (kvFind p.other k).isSome then some { p with other := kvSet p.other k v } else none
  | .removeOther k =>
    if (kvFind p.other k).isSome then some { p with other := kvErase p.other k } else none

/-- Apply the operations in order; all of them or none (atomic). -/
def applyOps (p : NfProfile) : List PatchOp → Option NfProfile
  | [] => some p
  | o :: os => (applyOp p o).bind fun q => applyOps q os

/-- Operations a heart-beat may contain: status and load. -/
def PatchOp.isHbOp : PatchOp → Bool
  | .replaceStatus _ => true
  | .replaceLoad _ => true
  | _ => false

/-- A heart-beat: only status and load operations, with a `replace` of `nfStatus` to
`REGISTERED` or `UNDISCOVERABLE`. -/
@[req "REQ-29510-5.2.2.3.2-001" "REQ-29510-5.2.2.3.2-004" "REQ-29510-5.2.2.3.2-005"
  "REQ-29510-5.2.2.3.2-006"]
def isHeartBeat (ops : List PatchOp) : Bool :=
  ops.all PatchOp.isHbOp &&
    ops.any fun o => match o with
      | .replaceStatus st => st == .registered || st == .undiscoverable
      | _ => false

/-- Apply operations to a Shared Data content; `none` is a conflict. -/
def applySdOps (c : List (String × String)) : List SdOp → Option (List (String × String))
  | [] => some c
  | .set k v :: os => applySdOps (kvSet c k v) os
  | .remove k :: os => if (kvFind c k).isSome then applySdOps (kvErase c k) os else none

/-! ## Operations -/

/-- PUT on an NF instance: registration (201) or complete replacement (200). -/
@[req "REQ-29510-5.2.2.2.2-001" "REQ-29510-5.2.2.2.2-002" "REQ-29510-5.2.2.2.2-003"
  "REQ-29510-5.2.2.2.2-004" "REQ-29510-5.2.2.2.2-005" "REQ-29510-5.2.2.2.2-006"
  "REQ-29510-5.2.2.2.2-007" "REQ-29510-5.2.2.2.2-008" "REQ-29510-5.2.2.2.2-009"
  "REQ-29510-5.2.2.2.2-010" "REQ-29510-5.2.2.2.2-011" "REQ-29510-5.2.2.2.2-013"
  "REQ-29510-5.2.2.2.2-017" "REQ-29510-5.2.2.2.2-018" "REQ-29510-5.2.2.2.2-019"
  "REQ-29510-5.2.2.2.3-001" "REQ-29510-5.2.2.2.3-002" "REQ-29510-5.2.2.2.3-003"
  "REQ-29510-5.2.2.3.2-002"
  "REQ-29510-5.2.2.3.1A-001" "REQ-29510-5.2.2.3.1A-002" "REQ-29510-5.2.2.3.1A-003"
  "REQ-29510-5.2.2.3.1A-004" "REQ-29510-5.2.2.3.1A-005" "REQ-29510-5.2.2.3.1A-006"
  "REQ-29510-5.2.2.3.1-001"]
def doPutNf (s : NrfState) (rawId : String) (body : Option NfProfile) : NrfState × Response :=
  let id := normId rawId
  if !isUuid4 id then (s, problem 400 "INVALID_UUID")
  else match body with
  | none => (s, problem 400 "MANDATORY_IE_INCORRECT")
  | some p =>
    if normId p.nfInstanceId != id then (s, problem 400 "MANDATORY_IE_INCORRECT")
    else if p.nfType == "NRF" && !nrfServicesOk p then
      (s, problem 400 "MANDATORY_IE_INCORRECT")
    else match unknownShared s p.sharedDataIds with
    | u :: us =>
      (s, problem 400 (if s.cfg.oamSharedConfigured then "SHARED_DATA_NOT_CONFIGURED"
                       else "SHARED_DATA_ID_UNKNOWN") (u :: us))
    | [] =>
      match s.findNf id with
      | none =>
        let stored := { p with nfInstanceId := id, heartBeatTimer := some s.cfg.hbInterval }
        ({ s with nfs := kvSet s.nfs id { profile := stored, etag := 0 } },
         { code := 201, body := .profile stored, location := some (nfLocation id) })
      | some e =>
        let stored := { p with nfInstanceId := id, heartBeatTimer := e.profile.heartBeatTimer }
        ({ s with nfs := kvSet s.nfs id { e with profile := stored, etag := e.etag + 1 } },
         { code := 200, body := .profile stored })

/-- PATCH on an NF instance: partial update or heart-beat. Operations are atomic; a
heart-beat returns a pending heart-beat interval change; the entity tag changes only when
the profile does. -/
@[req "REQ-29510-5.2.2.3.1B-001" "REQ-29510-5.2.2.3.1B-002" "REQ-29510-5.2.2.3.1B-003"
  "REQ-29510-5.2.2.3.1B-004" "REQ-29510-5.2.2.3.1B-005" "REQ-29510-5.2.2.3.1B-006"
  "REQ-29510-5.2.2.3.1B-007" "REQ-29510-5.2.2.3.1B-008" "REQ-29510-5.2.2.3.1B-009"
  "REQ-29510-5.2.2.3.1B-011" "REQ-29510-5.2.2.3.1B-012" "REQ-29510-5.2.2.3.1B-013"
  "REQ-29510-5.2.2.3.2-003" "REQ-29510-5.2.2.3.2-009" "REQ-29510-5.2.2.3.2-011"]
def doPatchNf (s : NrfState) (rawId : String) (ops : List PatchOp) (ifMatch : Option Nat) :
    NrfState × Response :=
  let id := normId rawId
  match s.findNf id with
  | none => (s, problem 404 "NF_INSTANCE_NOT_FOUND")
  | some e =>
    if ifMatch.any (· != e.etag) then (s, problem 412 "PRECONDITION_FAILED")
    else match applyOps e.profile ops with
    | none => (s, problem 409 "CONFLICT")
    | some p1 =>
      match (if isHeartBeat ops then e.pendingHb else none) with
      | some n =>
        let p2 := { p1 with heartBeatTimer := some n }
        ({ s with nfs := kvSet s.nfs id { profile := p2, etag := e.etag + 1, pendingHb := none } },
         { code := 200, body := .profile p2 })
      | none =>
        let e' : Entry := { e with profile := p1, etag := if p1 == e.profile then e.etag else e.etag + 1 }
        ({ s with nfs := kvSet s.nfs id e' }, { code := 204 })

/-- DELETE on an NF instance: 204, or 404 when unknown. -/
@[req "REQ-29510-5.2.2.4.2-001" "REQ-29510-5.2.2.4.2-002" "REQ-29510-5.2.2.4.2-003"
  "REQ-29510-5.2.2.4.2-004" "REQ-29510-5.2.2.4.2-005"]
def doDeleteNf (s : NrfState) (rawId : String) : NrfState × Response :=
  let id := normId rawId
  match s.findNf id with
  | none => (s, problem 404 "NF_INSTANCE_NOT_FOUND")
  | some _ => ({ s with nfs := kvErase s.nfs id }, { code := 204 })

/-- OA&M change of the heart-beat interval: stored as pending; the interval applied by the
NRF (`profile.heartBeatTimer`) is unchanged until the next heart-beat. -/
def doOamSetHeartBeat (s : NrfState) (rawId : String) (n : Nat) : NrfState × Response :=
  let id := normId rawId
  match s.findNf id with
  | none => (s, problem 404 "NF_INSTANCE_NOT_FOUND")
  | some e => ({ s with nfs := kvSet s.nfs id { e with pendingHb := some n } }, { code := 204 })

/-- PUT on a Shared Data resource: creation (201) or complete replacement (200). -/
@[req "REQ-29510-5.2.2.2.4-001" "REQ-29510-5.2.2.2.4-002" "REQ-29510-5.2.2.2.4-003"
  "REQ-29510-5.2.2.2.4-004" "REQ-29510-5.2.2.2.4-005" "REQ-29510-5.2.2.2.4-006"
  "REQ-29510-5.2.2.2.4-007" "REQ-29510-5.2.2.2.4-008"
  "REQ-29510-5.2.2.3.1-002" "REQ-29510-5.2.2.3.1-003"
  "REQ-29510-5.2.2.3.1C-003" "REQ-29510-5.2.2.3.1C-004" "REQ-29510-5.2.2.3.1C-005"
  "REQ-29510-5.2.2.3.1C-006" "REQ-29510-5.2.2.3.1C-007" "REQ-29510-5.2.2.3.1C-008"]
def doPutShared (s : NrfState) (rawId : String) (body : Option (List (String × String)))
    (authorized : Bool) : NrfState × Response :=
  let id := normId rawId
  if !s.cfg.sharedDataFeature then (s, problem 501 "UNSUPPORTED_FEATURE")
  else if !isUuid4 id then (s, problem 400 "INVALID_UUID")
  else match body with
  | none => (s, problem 400 "MANDATORY_IE_INCORRECT")
  | some c =>
    if !authorized then (s, problem 403 "UNAUTHORIZED_WRITE")
    else match s.findShared id with
    | none =>
      ({ s with shared := kvSet s.shared id { content := c, etag := 0 } },
       { code := 201, body := .shared c, location := some (sdLocation id) })
    | some e =>
      ({ s with shared := kvSet s.shared id { content := c, etag := e.etag + 1 } },
       { code := 200, body := .shared c })

/-- PATCH on a Shared Data resource (atomic operations, entity-tag precondition). -/
@[req "REQ-29510-5.2.2.3.1D-003" "REQ-29510-5.2.2.3.1D-004" "REQ-29510-5.2.2.3.1D-005"
  "REQ-29510-5.2.2.3.1D-006" "REQ-29510-5.2.2.3.1D-007" "REQ-29510-5.2.2.3.1D-008"
  "REQ-29510-5.2.2.3.1D-009" "REQ-29510-5.2.2.3.1D-010" "REQ-29510-5.2.2.3.1D-011"
  "REQ-29510-5.2.2.3.1D-013" "REQ-29510-5.2.2.3.1D-014"]
def doPatchShared (s : NrfState) (rawId : String) (ops : List SdOp) (ifMatch : Option Nat)
    (authorized : Bool) : NrfState × Response :=
  let id := normId rawId
  if !s.cfg.sharedDataFeature then (s, problem 501 "UNSUPPORTED_FEATURE")
  else match s.findShared id with
  | none => (s, problem 404 "SHARED_DATA_NOT_FOUND")
  | some e =>
    if !authorized then (s, problem 403 "UNAUTHORIZED_WRITE")
    else if ifMatch.any (· != e.etag) then (s, problem 412 "PRECONDITION_FAILED")
    else match applySdOps e.content ops with
    | none => (s, problem 409 "CONFLICT")
    | some c =>
      let e' : SdEntry := { content := c, etag := if c == e.content then e.etag else e.etag + 1 }
      ({ s with shared := kvSet s.shared id e' },
       { code := 204 })

/-- DELETE on a Shared Data resource. -/
@[req "REQ-29510-5.2.2.4.3-001" "REQ-29510-5.2.2.4.3-002" "REQ-29510-5.2.2.4.3-003"
  "REQ-29510-5.2.2.4.3-004" "REQ-29510-5.2.2.4.3-005" "REQ-29510-5.2.2.4.3-006"]
def doDeleteShared (s : NrfState) (rawId : String) (authorized : Bool) : NrfState × Response :=
  let id := normId rawId
  if !s.cfg.sharedDataFeature then (s, problem 501 "UNSUPPORTED_FEATURE")
  else match s.findShared id with
  | none => (s, problem 404 "SHARED_DATA_NOT_FOUND")
  | some _ =>
    if !authorized then (s, problem 403 "UNAUTHORIZED_WRITE")
    else ({ s with shared := kvErase s.shared id }, { code := 204 })

/-- The NRF step: redirection and internal errors apply to every request; otherwise the
request is dispatched to its operation. -/
@[req "REQ-29510-5.2.2.2.2-015" "REQ-29510-5.2.2.2.2-016" "REQ-29510-5.2.2.2.3-004"
  "REQ-29510-5.2.2.2.4-009" "REQ-29510-5.2.2.2.4-010"
  "REQ-29510-5.2.2.3.1A-007" "REQ-29510-5.2.2.3.1A-008" "REQ-29510-5.2.2.3.1B-010"
  "REQ-29510-5.2.2.3.1C-009" "REQ-29510-5.2.2.3.1C-010" "REQ-29510-5.2.2.3.1D-012"
  "REQ-29510-5.2.2.3.2-012" "REQ-29510-5.2.2.4.2-006" "REQ-29510-5.2.2.4.3-007"]
def step (s : NrfState) (r : Request) : NrfState × Response :=
  match s.cfg.redirectTo with
  | some uri => (s, { code := 307, location := some uri })
  | none =>
    if s.cfg.internalError then (s, problem 500 "SYSTEM_FAILURE")
    else match r with
    | .putNf id b => doPutNf s id b
    | .patchNf id ops im => doPatchNf s id ops im
    | .deleteNf id => doDeleteNf s id
    | .oamSetHeartBeat id n => doOamSetHeartBeat s id n
    | .putShared id b a => doPutShared s id b a
    | .patchShared id ops im a => doPatchShared s id ops im a
    | .deleteShared id a => doDeleteShared s id a

/-! ## Properties -/

/-- Redirection leaves the state unchanged and answers with a 3xx and a `Location`. -/
@[req "REQ-29510-5.2.2.2.2-016" "REQ-29510-5.2.2.4.2-006" "REQ-29510-5.2.2.3.2-012"]
theorem step_redirect (s : NrfState) (r : Request) (uri : String)
    (h : s.cfg.redirectTo = some uri) :
    step s r = (s, { code := 307, location := some uri }) := by
  simp [step, h]

/-- An internal error leaves the state unchanged and answers 500 with ProblemDetails. -/
@[req "REQ-29510-5.2.2.2.2-015" "REQ-29510-5.2.2.3.1A-007" "REQ-29510-5.2.2.2.4-009"]
theorem step_internal_error (s : NrfState) (r : Request) (h : s.cfg.redirectTo = none)
    (h2 : s.cfg.internalError = true) :
    step s r = (s, problem 500 "SYSTEM_FAILURE") := by
  simp [step, h, h2]

/-- Deregistering always leaves no instance with that identifier. -/
@[req "REQ-29510-5.2.2.4.2-003" "REQ-29510-5.2.2.4.2-004"]
theorem deregister_removes (s : NrfState) (id : String) :
    ((doDeleteNf s id).1).findNf (normId id) = none := by
  cases hf : s.findNf (normId id) with
  | none => simpa only [doDeleteNf, hf] using hf
  | some e => simp only [doDeleteNf, hf]; exact kvFind_erase _ _

/-- Deregistering an unknown instance does not change the state and answers 404. -/
@[req "REQ-29510-5.2.2.4.2-005"]
theorem deregister_unknown (s : NrfState) (id : String) (h : s.findNf (normId id) = none) :
    doDeleteNf s id = (s, problem 404 "NF_INSTANCE_NOT_FOUND") := by
  simp only [doDeleteNf, h]

/-- Successful deregistration answers 204 with an empty body. -/
@[req "REQ-29510-5.2.2.4.2-003" "REQ-29510-5.2.2.4.2-004"]
theorem deregister_known (s : NrfState) (id : String) (e : Entry)
    (h : s.findNf (normId id) = some e) :
    (doDeleteNf s id).2 = { code := 204 } := by
  simp only [doDeleteNf, h]

/-- One patch operation never changes the instance identifier or the NF type. -/
theorem applyOp_keeps (p q : NfProfile) (o : PatchOp) (h : applyOp p o = some q) :
    q.nfInstanceId = p.nfInstanceId ∧ q.nfType = p.nfType := by
  cases o <;> simp only [applyOp] at h <;> (try split at h) <;>
    first | (cases h; simp) | simp at h

/-- A list of patch operations never changes the instance identifier or the NF type. -/
theorem applyOps_keeps (ops : List PatchOp) : ∀ (p q : NfProfile), applyOps p ops = some q →
    q.nfInstanceId = p.nfInstanceId ∧ q.nfType = p.nfType := by
  induction ops with
  | nil => intro p q h; simp [applyOps] at h; subst h; simp
  | cons o os ih =>
    intro p q h
    simp only [applyOps] at h
    cases ho : applyOp p o with
    | none => simp [ho] at h
    | some r =>
      simp [ho] at h
      have h1 := applyOp_keeps p r o ho
      have h2 := ih r q h
      exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

/-- Heart-beat operations only change the status and the load. -/
theorem applyOps_hb (ops : List PatchOp) (hops : ops.all PatchOp.isHbOp = true) :
    ∀ (p q : NfProfile), applyOps p ops = some q → q.mask = p.mask := by
  induction ops with
  | nil => intro p q h; simp [applyOps] at h; subst h; rfl
  | cons o os ih =>
    intro p q h
    simp only [List.all_cons, Bool.and_eq_true] at hops
    simp only [applyOps] at h
    cases ho : applyOp p o with
    | none => simp [ho] at h
    | some r =>
      simp [ho] at h
      have h2 := ih hops.2 r q h
      have h1 : r.mask = p.mask := by
        cases o <;> simp [PatchOp.isHbOp] at hops <;> simp [applyOp] at ho <;>
          subst ho <;> rfl
      exact h2.trans h1

/-- A conflicting patch is rejected as a whole: the state is unchanged (atomicity). -/
@[req "REQ-29510-5.2.2.3.1B-005" "REQ-29510-5.2.2.3.1B-012"]
theorem patch_conflict_atomic (s : NrfState) (id : String) (ops : List PatchOp)
    (ifMatch : Option Nat) (e : Entry) (h : s.findNf (normId id) = some e)
    (hm : ifMatch.any (· != e.etag) = false) (hc : applyOps e.profile ops = none) :
    doPatchNf s id ops ifMatch = (s, problem 409 "CONFLICT") := by
  simp only [doPatchNf, h, hm, hc]
  simp

/-- An unknown instance gives 404 and leaves the state unchanged. -/
@[req "REQ-29510-5.2.2.3.1B-009" "REQ-29510-5.2.2.3.2-011"]
theorem patch_unknown (s : NrfState) (id : String) (ops : List PatchOp) (ifMatch : Option Nat)
    (h : s.findNf (normId id) = none) :
    doPatchNf s id ops ifMatch = (s, problem 404 "NF_INSTANCE_NOT_FOUND") := by
  simp only [doPatchNf, h]

/-- An entity-tag mismatch gives 412 and leaves the state unchanged. -/
@[req "REQ-29510-5.2.2.3.1B-011"]
theorem patch_precondition (s : NrfState) (id : String) (ops : List PatchOp) (t : Nat)
    (e : Entry) (h : s.findNf (normId id) = some e) (ht : t ≠ e.etag) :
    doPatchNf s id ops (some t) = (s, problem 412 "PRECONDITION_FAILED") := by
  simp [doPatchNf, h, ht]

/-- Every outcome of a patch on a known instance: the state is unchanged, or the entry is
replaced by one whose profile comes from the (atomic) operations, possibly with the
pending heart-beat interval. -/
theorem patch_outcome (s : NrfState) (id : String) (ops : List PatchOp) (ifMatch : Option Nat)
    (e : Entry) (h : s.findNf (normId id) = some e) :
    (doPatchNf s id ops ifMatch).1 = s ∨
    ∃ p1, applyOps e.profile ops = some p1 ∧
      (((doPatchNf s id ops ifMatch).1).findNf (normId id) =
          some { profile := p1, etag := if p1 == e.profile then e.etag else e.etag + 1,
                 pendingHb := e.pendingHb } ∨
       (∃ n, isHeartBeat ops = true ∧ e.pendingHb = some n ∧
        ((doPatchNf s id ops ifMatch).1).findNf (normId id) =
          some { profile := { p1 with heartBeatTimer := some n }, etag := e.etag + 1,
                 pendingHb := none })) := by
  unfold doPatchNf
  simp only [h]
  by_cases hm : ifMatch.any (· != e.etag) = true
  · left; simp [hm]
  · simp only [hm, ↓reduceIte]
    cases hc : applyOps e.profile ops with
    | none => left; simp
    | some p1 =>
      simp only [hc]
      refine Or.inr ⟨p1, rfl, ?_⟩
      by_cases hb : isHeartBeat ops = true
      · cases hp : e.pendingHb with
        | none => left; simp [hb, hp, NrfState.findNf, kvFind_set]
        | some n => right; exact ⟨n, hb, rfl, by simp [hb, hp, NrfState.findNf, kvFind_set]⟩
      · left; simp [hb, NrfState.findNf, kvFind_set]

/-- After a patch (heart-beat included) the instance is still there, with the same
identifier and NF type. -/
@[req "REQ-29510-5.2.2.3.1B-004" "REQ-29510-5.2.2.3.1B-002"]
theorem patch_keeps_id (s : NrfState) (id : String) (ops : List PatchOp) (ifMatch : Option Nat)
    (e : Entry) (h : s.findNf (normId id) = some e) :
    ∃ e', ((doPatchNf s id ops ifMatch).1).findNf (normId id) = some e' ∧
      e'.profile.nfInstanceId = e.profile.nfInstanceId ∧ e'.profile.nfType = e.profile.nfType := by
  rcases patch_outcome s id ops ifMatch e h with h1 | ⟨p1, hc, h2 | ⟨n, _, _, h2⟩⟩
  · exact ⟨e, by rw [h1]; exact h, rfl, rfl⟩
  · have hk := applyOps_keeps ops e.profile p1 hc
    exact ⟨_, h2, hk.1, hk.2⟩
  · have hk := applyOps_keeps ops e.profile p1 hc
    exact ⟨_, h2, hk.1, hk.2⟩

/-- A heart-beat only changes the status, the load and, when OA&M changed it, the
heart-beat interval of the profile. -/
@[req "REQ-29510-5.2.2.3.2-005" "REQ-29510-5.2.2.3.2-006" "REQ-29510-5.2.2.3.2-003"]
theorem heartbeat_masked (s : NrfState) (id : String) (ops : List PatchOp)
    (ifMatch : Option Nat) (e e' : Entry) (hb : isHeartBeat ops = true)
    (h : s.findNf (normId id) = some e)
    (h' : ((doPatchNf s id ops ifMatch).1).findNf (normId id) = some e') :
    e'.profile.mask = e.profile.mask := by
  have hall : ops.all PatchOp.isHbOp = true := by
    simp only [isHeartBeat, Bool.and_eq_true] at hb; exact hb.1
  rcases patch_outcome s id ops ifMatch e h with h1 | ⟨p1, hc, h2 | ⟨n, _, _, h2⟩⟩
  · rw [h1, h] at h'; cases h'; rfl
  · rw [h2] at h'; cases h'; exact applyOps_hb ops hall _ _ hc
  · rw [h2] at h'; cases h'; rw [← applyOps_hb ops hall _ _ hc]; rfl

/-- A heart-beat that modifies nothing and has no pending interval change leaves the
entry, hence the entity tag, untouched. -/
@[req "REQ-29510-5.2.2.3.2-010"]
theorem heartbeat_no_new_etag (s : NrfState) (id : String) (ops : List PatchOp) (e : Entry)
    (h : s.findNf (normId id) = some e) (hp : e.pendingHb = none)
    (hc : applyOps e.profile ops = some e.profile) :
    ((doPatchNf s id ops none).1).findNf (normId id) = some e := by
  rcases patch_outcome s id ops none e h with h1 | ⟨p1, hc', h2 | ⟨n, _, hn, _⟩⟩
  · rw [h1]; exact h
  · rw [hc] at hc'; cases hc'
    rw [h2]; cases e with | mk a b c => simp only at hp; subst hp; simp
  · rw [hp] at hn; cases hn

/-- The heart-beat interval applied by the NRF does not change with an OA&M update: it is
returned at the next heart-beat. -/
@[req "REQ-29510-5.2.2.3.2-003"]
theorem oam_keeps_applied (s : NrfState) (id : String) (n : Nat) (e : Entry)
    (h : s.findNf (normId id) = some e) :
    ∃ e', ((doOamSetHeartBeat s id n).1).findNf (normId id) = some e' ∧
      e'.profile.heartBeatTimer = e.profile.heartBeatTimer ∧ e'.pendingHb = some n := by
  simp only [doOamSetHeartBeat, h]
  exact ⟨_, kvFind_set _ _ _, rfl, rfl⟩

/-- A heart-beat after an OA&M change returns the new interval (200 with the profile). -/
@[req "REQ-29510-5.2.2.3.2-003" "REQ-29510-5.2.2.3.2-009"]
theorem heartbeat_returns_pending (s : NrfState) (id : String) (ops : List PatchOp) (e : Entry)
    (n : Nat) (p1 : NfProfile) (h : s.findNf (normId id) = some e) (hp : e.pendingHb = some n)
    (hb : isHeartBeat ops = true) (hc : applyOps e.profile ops = some p1) :
    (doPatchNf s id ops none).2 =
      { code := 200, body := .profile { p1 with heartBeatTimer := some n } } := by
  simp [doPatchNf, h, hc, hb, hp]

/-- Registration of an NF instance not yet known answers 201 with the stored profile,
the heart-beat interval of the NRF and a `Location` header. -/
@[req "REQ-29510-5.2.2.2.2-006" "REQ-29510-5.2.2.3.2-002"]
theorem register_created (s : NrfState) (p : NfProfile) (h1 : isUuid4 p.nfInstanceId = true)
    (hl : normId p.nfInstanceId = p.nfInstanceId)
    (hn : (p.nfType == "NRF" && !nrfServicesOk p) = false)
    (hs : unknownShared s p.sharedDataIds = [])
    (hf : s.findNf p.nfInstanceId = none) :
    (doPutNf s p.nfInstanceId (some p)).2 =
      { code := 201, body := .profile { p with heartBeatTimer := some s.cfg.hbInterval },
        location := some (nfLocation p.nfInstanceId) } := by
  simp [doPutNf, hl, h1, hn, hs, hf]

theorem kvFind_mem {α : Type} (m : List (String × α)) (k : String) (v : α)
    (h : kvFind m k = some v) : (k, v) ∈ m := by
  unfold kvFind at h
  cases hf : m.find? (fun x => x.1 == k) with
  | none => simp [hf] at h
  | some x =>
    simp [hf] at h
    have hm := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp at hp
    obtain ⟨a, b⟩ := x
    simp at hp h
    subst hp; subst h; exact hm

/-- A registered NRF is a target for forwarding and redirecting discovery requests. -/
@[req "REQ-29510-5.2.2.2.3-004"]
theorem nrf_is_target (s : NrfState) (id : String) (e : Entry)
    (h : s.findNf id = some e) (ht : e.profile.nfType = "NRF") : id ∈ s.nrfTargets := by
  have hm := kvFind_mem _ _ _ h
  simp only [NrfState.nrfTargets, List.mem_map, List.mem_filter]
  exact ⟨(id, e), ⟨hm, by simp [ht]⟩, rfl⟩

/-- An NRF registering without both `nnrf-disc` and `nnrf-nfm` is rejected with 400. -/
@[req "REQ-29510-5.2.2.2.3-001" "REQ-29510-5.2.2.2.3-002" "REQ-29510-5.2.2.2.2-008"]
theorem register_nrf_needs_services (s : NrfState) (p : NfProfile)
    (h1 : isUuid4 p.nfInstanceId = true) (hl : normId p.nfInstanceId = p.nfInstanceId)
    (ht : p.nfType = "NRF") (hs : nrfServicesOk p = false) :
    doPutNf s p.nfInstanceId (some p) = (s, problem 400 "MANDATORY_IE_INCORRECT") := by
  simp [doPutNf, hl, h1, ht, hs]

/-- Any NF type, a custom type included, with custom information and unknown or
vendor-specific attributes is accepted, and those attributes are stored unchanged. -/
@[req "REQ-29510-5.2.2.2.2-017" "REQ-29510-5.2.2.2.2-018" "REQ-29510-5.2.2.2.2-019"]
theorem register_keeps_attributes (s : NrfState) (p : NfProfile)
    (h1 : isUuid4 p.nfInstanceId = true) (hl : normId p.nfInstanceId = p.nfInstanceId)
    (hn : p.nfType ≠ "NRF") (hs : unknownShared s p.sharedDataIds = [])
    (hf : s.findNf p.nfInstanceId = none) :
    ∃ q, (doPutNf s p.nfInstanceId (some p)).2.code = 201 ∧
      (doPutNf s p.nfInstanceId (some p)).2.body = .profile q ∧
      q.nfType = p.nfType ∧ q.customInfo = p.customInfo ∧ q.other = p.other := by
  have hn' : (p.nfType == "NRF" && !nrfServicesOk p) = false := by simp [hn]
  rw [register_created s p h1 hl hn' hs hf]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩

/-- Unknown shared data identifiers are rejected with 400 and conveyed back, with the
application error that depends on whether shared data is configured locally. -/
@[req "REQ-29510-5.2.2.2.2-009" "REQ-29510-5.2.2.2.2-010" "REQ-29510-5.2.2.2.2-011"
  "REQ-29510-5.2.2.2.2-013"]
theorem register_unknown_shared (s : NrfState) (p : NfProfile) (u : String) (us : List String)
    (h1 : isUuid4 p.nfInstanceId = true) (hl : normId p.nfInstanceId = p.nfInstanceId)
    (hn : (p.nfType == "NRF" && !nrfServicesOk p) = false)
    (hs : unknownShared s p.sharedDataIds = u :: us) :
    doPutNf s p.nfInstanceId (some p) =
      (s, problem 400 (if s.cfg.oamSharedConfigured then "SHARED_DATA_NOT_CONFIGURED"
                       else "SHARED_DATA_ID_UNKNOWN") (u :: us)) := by
  simp [doPutNf, hl, h1, hn, hs]

/-- Identifiers that differ only in letter case are handled as the same identifier. -/
@[req "REQ-29510-5.2.2.2.2-004" "REQ-29510-5.2.2.2.4-004"]
theorem requests_case_insensitive (s : NrfState) (a b : String) (h : normId a = normId b)
    (body : Option NfProfile) (ops : List PatchOp) (im : Option Nat) (c : Option (List (String × String))) (au : Bool) :
    doPutNf s a body = doPutNf s b body ∧ doPatchNf s a ops im = doPatchNf s b ops im ∧
    doDeleteNf s a = doDeleteNf s b ∧ doPutShared s a c au = doPutShared s b c au := by
  simp only [doPutNf, doPatchNf, doDeleteNf, doPutShared, h]
  simp

end FiveGLean.TS29510
