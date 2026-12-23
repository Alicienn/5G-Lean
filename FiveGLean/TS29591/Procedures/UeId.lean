/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29591.Procedures.Core

/-!
# TS 29.591 clause 4.7: Nnef_UEId

A NEF of a roaming partner (V-NEF) asks for the internal identifier of a roaming UE, and a
consumer asks for the mapping between a GPSI and an application layer identifier.
-/

namespace FiveGLean.TS29591.Procs.UeId

open FiveGLean.Spec
open FiveGLean.TS29558
open FiveGLean.TS29591.Procs

/-- The request: the custom operation `fetch` with a `UeIdReq`. -/
@[req "REQ-29591-4.7.2.2.2-001"]
def fetchRequest : HttpReq := apiRequest .post "nnef-ueid" "fetch" (some "UeIdReq")

/-- A `UeIdInfo`: the internal identifier of the UE, or its private IP address with,
optionally, the DNN and slice of the home network. -/
inductive UeIdInfo where
  | supi (supi : String)
  | privateIp (address : String) (dnnSnssai : Option (String × String))
  deriving Repr, DecidableEq

/-- The attributes of a `UeIdInfo` response. -/
@[req "REQ-29591-4.7.2.2.2-004" "REQ-29591-4.7.2.2.2-005"]
def UeIdInfo.attributes : UeIdInfo → List String
  | .supi _ => ["supi"]
  | .privateIp _ d => ["uePvtIpAddr"] ++ if d.isSome then ["hPlmnDnnSnssai"] else []

/-- Exactly one of `supi` and `uePvtIpAddr` is present. -/
theorem UeIdInfo.one_of (i : UeIdInfo) :
    (i.attributes.contains "supi") ≠ (i.attributes.contains "uePvtIpAddr") := by
  cases i with
  | supi s => simp [UeIdInfo.attributes]
  | privateIp a d => cases d <;> simp [UeIdInfo.attributes]

/-- The NEF verifies that the consumer belongs to a roaming partner. -/
@[req "REQ-29591-4.7.2.2.2-002"]
def fromPartner (partners : List String) (consumerPlmn : String) : Bool :=
  partners.contains consumerPlmn

/-- `200 OK` with the identifier, `204 No Content` when there is none; a consumer that is not a
roaming partner is rejected. -/
@[req "REQ-29591-4.7.2.2.2-003" "REQ-29591-4.7.2.2.2-006"]
def fetch (partners : List String) (consumerPlmn : String)
    (found : Option UeIdInfo) : Answer UeIdInfo :=
  if fromPartner partners consumerPlmn then
    match found with
    | some i => { reply := ok200, body := some i }
    | none => { reply := noContent }
  else { reply := { status := 403 } }

/-- A consumer that is no roaming partner learns nothing. -/
theorem fetch_stranger (ps : List String) (p : String) (f : Option UeIdInfo)
    (h : p ∉ ps) : (fetch ps p f).body = none := by
  simp [fetch, fromPartner, h]

/-- Redirection and errors end the request before the retrieval. -/
@[req "REQ-29591-4.7.2.2.2-007" "REQ-29591-4.7.2.2.2-008"]
def receiveFetch (i : Incoming) (partners : List String) (consumerPlmn : String)
    (found : Option UeIdInfo) : Answer UeIdInfo :=
  match i.screen with
  | some r => { reply := r }
  | none => fetch partners consumerPlmn found

/-! ## UE ID mapping information -/

/-- The request: the custom operation `UEIDMappingInfoRetrieval`, at `/get-ueid-mapping`
(AMB-2959103), with a `MapUeIdInfo`. -/
@[req "REQ-29591-4.7.2.2.3-001"]
def mappingRequest : HttpReq :=
  apiRequest .post "nnef-ueid" "get-ueid-mapping" (some "MapUeIdInfo")

/-- A `MapUeIdInfo`: the request gives one identifier and the response the other. -/
inductive MapUeIdInfo where
  | byGpsi (gpsi : String)
  | byAppLayerId (appLayerId : String)
  deriving Repr, DecidableEq

/-- `200 OK` with the other identifier, or `204 No Content` when there is no mapping. -/
@[req "REQ-29591-4.7.2.2.3-002" "REQ-29591-4.7.2.2.3-003" "REQ-29591-4.7.2.2.3-004"]
def mapping (table : List (String × String)) (q : MapUeIdInfo) : Answer MapUeIdInfo :=
  let found := match q with
    | .byGpsi g => (table.find? (·.1 == g)).map fun p => .byAppLayerId p.2
    | .byAppLayerId a => (table.find? (·.2 == a)).map fun p => .byGpsi p.1
  match found with
  | some r => { reply := ok200, body := some r }
  | none => { reply := noContent }

/-- The response never repeats the kind of identifier of the request. -/
theorem mapping_other (t : List (String × String)) (g a : String)
    (h : (mapping t (.byGpsi g)).body = some (.byAppLayerId a)) : (g, a) ∈ t := by
  unfold mapping at h
  cases hf : t.find? (·.1 == g) with
  | none => simp [hf] at h
  | some p =>
    simp [hf] at h
    have hm := List.mem_of_find?_eq_some hf
    have hg := List.find?_some hf
    simp only [beq_iff_eq] at hg
    have : p = (g, a) := by
      cases p; simp_all
    exact this ▸ hm

/-- On failure an error status and its details are returned. -/
@[req "REQ-29591-4.7.2.2.3-005"]
def mappingError (status : { n : Nat // 400 ≤ n }) (cause : Option String) : Reply :=
  relay status.val cause

theorem mappingError_not_ok (s : { n : Nat // 400 ≤ n }) (c : Option String) :
    (mappingError s c).ok = false := relay_refused_not_ok s c

/-- The API has no resources: its suffixes are those of the two custom operations. -/
@[req "REQ-29591-5.6.1-007"]
def customOperationRequests : List HttpReq := [fetchRequest, mappingRequest]

end FiveGLean.TS29591.Procs.UeId
