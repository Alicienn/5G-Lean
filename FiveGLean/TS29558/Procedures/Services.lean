/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29558.Procedures.Operations

/-!
# TS 29.558 clauses 5.7 and 5.14 to 5.16: discovery, common EAS, traffic influence, EAS
information

The T-EAS discovery of the EES, the declaration of common EAS information, the application
traffic influence instances (a resource that drives the traffic influence procedures of the 3GPP
core network) and the provisioning of EAS information.
-/

namespace FiveGLean.TS29558.Procs.Services

open FiveGLean.TS29558
open FiveGLean.TS29122.Procs (Store)
open FiveGLean.TS29558.Procs (record)
open FiveGLean.Spec

/-! ## T-EAS discovery (clause 5.7) -/

/-- The discovery request is the `Eees_EASDiscovery` one of TS 24.558, which also defines its
URI beyond the API name. -/
@[req "REQ-29558-5.7.2.2.2-001" "REQ-29558-5.7.2.2.2-002"]
def discoveryRequest : HttpReq :=
  { method := .post, uri := "eees-easdiscovery", body := some "EasDiscoveryReq" }

/-- An EAS known to the EES, with the identifier and the consumers allowed to discover it. -/
structure Eas where
  easId : String
  endpoint : String
  allowed : String → Bool

/-- The EASs that the EES returns: those requested that the consumer may discover. -/
@[req "REQ-29558-5.7.2.2.2-004" "REQ-29558-5.7.2.2.2-005"]
def discoverable (consumer : String) (requested : String → Bool) (known : List Eas) : List Eas :=
  known.filter fun e => requested e.easId && e.allowed consumer

/-- Discovery only returns EASs that the consumer may discover. -/
theorem discoverable_allowed (c : String) (p : String → Bool) (k : List Eas) (e : Eas)
    (h : e ∈ discoverable c p k) : e.allowed c = true := by
  have := (List.mem_filter.mp h).2
  simp only [Bool.and_eq_true] at this
  exact this.2

/-- The reception of the discovery request: an error or a redirection stops it. -/
@[req "REQ-29558-5.7.2.2.2-003" "REQ-29558-5.7.2.2.2-007"]
def discover (i : Incoming) (consumer : String) (requested : String → Bool) (known : List Eas) :
    List Eas × Reply :=
  match i.screen with
  | some r => ([], r)
  | none => (discoverable consumer requested known, ok200)

@[req "REQ-29558-5.7.2.2.2-006"]
theorem discover_redirect (rd : Redirect) (c : String) (p : String → Bool) (k : List Eas) :
    discover { redirect := some rd } c p k = ([], rd.reply) := rfl

/-! ## Common EAS announcement (clause 5.14) -/

/-- The `Declare` custom operation of `Eees_CommonEASAnnouncement`. -/
@[req "REQ-29558-5.14.2.2.2-001"]
def commonEasRequest : HttpReq :=
  { method := .post, uri := "eees-cea/v1/declare", body := some "CommonEASInfo" }

/-- The success answer: `204`, or `200 OK` with a `CommonEASInfoDecResp`. -/
@[req "REQ-29558-5.14.2.2.2-003" "REQ-29558-5.14.2.2.2-004" "REQ-29558-5.14.2.2.2-005"]
def commonEasReply (withResult : Bool) : Reply := okOrNoContent withResult

/-- The EES checks the authorization and records the common EAS of the group. -/
@[req "REQ-29558-5.14.2.2.2-002" "REQ-29558-5.14.2.2.2-006"]
def declareCommonEas (i : Incoming) (s : Store String) (group eas : String)
    (withResult : Bool) : Store String × Reply :=
  record i s group eas (commonEasReply withResult)

@[req "REQ-29558-5.14.2.2.2-007"]
theorem declareCommonEas_redirect (rd : Redirect) (s : Store String) (g e : String) (b : Bool) :
    declareCommonEas { redirect := some rd } s g e b = (s, rd.reply) := rfl

/-! ## Application traffic influence (clause 5.15) -/

/-- An "Individual Application Traffic Influence Instance": the traffic the 3GPP core network is
asked to steer. -/
structure Influence where
  easId : String
  trafficRoute : List String
  deriving Repr, DecidableEq

/-- The instances of the EES, and what was asked of the core network. -/
structure InfluenceState where
  instances : Store Influence := []
  core : Store Influence := []
  deriving Repr, DecidableEq

/-- The collection of traffic influence instances. -/
def instancesUri : String := "eees-tie/v1/instances"

@[req "REQ-29558-5.15.2.2.2-001"]
def influenceCreateRequest : HttpReq :=
  { method := .post, uri := instancesUri, body := some "AppTrafficInfluence" }

/-- The EES triggers the traffic influence procedures of the 3GPP core network, then answers
`201 Created` with the representation and the `Location` of the instance. -/
@[req "REQ-29558-5.15.2.2.2-003" "REQ-29558-5.15.2.2.2-004"]
def createInstance (s : InfluenceState) (id : String) (x : Influence) :
    InfluenceState × Reply :=
  ({ instances := s.instances.put id x, core := s.core.put id x },
    created (instancesUri ++ "/" ++ id))

@[req "REQ-29558-5.15.2.2.2-002" "REQ-29558-5.15.2.2.2-005"]
def influenceCreate (i : Incoming) (s : InfluenceState) (id : String) (x : Influence) :
    InfluenceState × Reply :=
  serve i s (createInstance · id x)

/-- A `PUT` with the new representation, or a `PATCH` with the changes. -/
@[req "REQ-29558-5.15.2.2.3-001" "REQ-29558-5.15.2.2.3-002" "REQ-29558-5.15.2.2.3-003"]
def influenceUpdateRequest (id : String) (isPatch : Bool) : HttpReq :=
  { method := if isPatch then .patch else .put
    uri := instancesUri ++ "/" ++ id
    body := some (if isPatch then "AppTrafficInfluencePatch" else "AppTrafficInfluence") }

/-- The update reaches the core network and the instance together, and is answered `200 OK`
with it or `204 No Content`. -/
@[req "REQ-29558-5.15.2.2.3-005" "REQ-29558-5.15.2.2.3-006" "REQ-29558-5.15.2.2.3-007"
  "REQ-29558-5.15.2.2.3-008"]
def updateInstance (s : InfluenceState) (id : String) (x : Influence) (returnBody : Bool) :
    InfluenceState × Reply :=
  match s.instances.get id with
  | none => (s, notFound)
  | some _ => ({ instances := s.instances.put id x, core := s.core.put id x },
      okOrNoContent returnBody)

@[req "REQ-29558-5.15.2.2.3-004" "REQ-29558-5.15.2.2.3-009"]
def influenceUpdate (i : Incoming) (s : InfluenceState) (id : String) (x : Influence)
    (returnBody : Bool) : InfluenceState × Reply :=
  serve i s (updateInstance · id x returnBody)

@[req "REQ-29558-5.15.2.2.4-001"]
def influenceDeleteRequest (id : String) : HttpReq :=
  { method := .delete, uri := instancesUri ++ "/" ++ id }

/-- The core network procedures are triggered and the instance removed, `204 No Content`. -/
@[req "REQ-29558-5.15.2.2.4-003" "REQ-29558-5.15.2.2.4-004"]
def removeInstance (s : InfluenceState) (id : String) : InfluenceState × Reply :=
  match s.instances.get id with
  | none => (s, notFound)
  | some _ => ({ instances := s.instances.del id, core := s.core.del id }, noContent)

@[req "REQ-29558-5.15.2.2.4-002" "REQ-29558-5.15.2.2.4-005"]
def influenceDelete (i : Incoming) (s : InfluenceState) (id : String) : InfluenceState × Reply :=
  serve i s (removeInstance · id)

@[req "REQ-29558-5.15.2.2.5-001"]
def influenceGetRequest (id : String) : HttpReq :=
  { method := .get, uri := instancesUri ++ "/" ++ id }

/-- The representation of the instance, `200 OK`. -/
@[req "REQ-29558-5.15.2.2.5-002" "REQ-29558-5.15.2.2.5-003" "REQ-29558-5.15.2.2.5-004"]
def influenceGet (i : Incoming) (s : InfluenceState) (id : String) : Option Influence × Reply :=
  match i.screen with
  | some r => (none, r)
  | none => match s.instances.get id with
    | some x => (some x, ok200)
    | none => (none, notFound)

/-- What is asked of the core network is exactly the set of instances. -/
def InfluenceState.Consistent (s : InfluenceState) : Prop := s.instances = s.core

theorem influenceCreate_consistent (i : Incoming) (s : InfluenceState) (id : String)
    (x : Influence) (h : s.Consistent) : (influenceCreate i s id x).1.Consistent := by
  unfold influenceCreate serve
  split
  · exact h
  · simp only [createInstance, InfluenceState.Consistent] at h ⊢
    rw [h]

theorem influenceUpdate_consistent (i : Incoming) (s : InfluenceState) (id : String)
    (x : Influence) (b : Bool) (h : s.Consistent) : (influenceUpdate i s id x b).1.Consistent := by
  unfold influenceUpdate serve
  split
  · exact h
  · dsimp only [updateInstance]
    split
    · exact h
    · simp only [InfluenceState.Consistent] at h ⊢
      rw [h]

theorem influenceDelete_consistent (i : Incoming) (s : InfluenceState) (id : String)
    (h : s.Consistent) : (influenceDelete i s id).1.Consistent := by
  unfold influenceDelete serve
  split
  · exact h
  · dsimp only [removeInstance]
    split
    · exact h
    · simp only [InfluenceState.Consistent] at h ⊢
      rw [h]

/-! ## EAS information provisioning (clause 5.16) -/

/-- The `Declare` custom operation with an `EASInfoProvReq`; TS 24.558 defines its API. -/
@[req "REQ-29558-5.16.2.2.2-001"]
def easInfoRequest : HttpReq :=
  { method := .post, uri := "declare", body := some "EASInfoProvReq" }

/-- The success answer: `200 OK` with an `EASInfoProvResp`, or `204 No Content`. -/
@[req "REQ-29558-5.16.2.2.2-005" "REQ-29558-5.16.2.2.2-006"]
def easInfoReply (withResult : Bool) : Reply := okOrNoContent withResult

/-- The EES checks identity and authorization, then processes the declaration. -/
@[req "REQ-29558-5.16.2.2.2-002" "REQ-29558-5.16.2.2.2-003" "REQ-29558-5.16.2.2.2-004"
  "REQ-29558-5.16.2.2.2-008"]
def declareEasInfo (i : Incoming) (s : Store String) (easId info : String) (withResult : Bool) :
    Store String × Reply :=
  record i s easId info (easInfoReply withResult)

@[req "REQ-29558-5.16.2.2.2-007"]
theorem declareEasInfo_redirect (rd : Redirect) (s : Store String) (e v : String) (b : Bool) :
    declareEasInfo { redirect := some rd } s e v b = (s, rd.reply) := rfl

end FiveGLean.TS29558.Procs.Services
