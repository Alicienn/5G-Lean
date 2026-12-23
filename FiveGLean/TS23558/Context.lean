/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23558.AcrProcedures

/-!
# TS 23.558 clause 8.9: the EEC context

The EES keeps one context per registered EEC. It is created at registration, updated while the
EEC uses services, and moved to the target EES at relocation, after which the source holds a
stale copy only.
-/

namespace FiveGLean.TS23558

open FiveGLean.TS29122.Procs (Store)
open FiveGLean.Spec

/-- One service session: an AC of the EEC served by a registered EAS. -/
structure ServiceSession where
  acId : String
  eas : EasKey
  scenarios : List AcrScenario := []
  deriving Repr, DecidableEq

/-- An EEC context: it may hold information about the UE that hosts the EEC, the ACs that the
EEC serves and the list of its EDGE-1 subscriptions. -/
@[req "REQ-23558-8.9.1-001" "REQ-23558-8.9.1-003"]
structure EecContext where
  contextId : String
  eecId : String
  ueId : String
  sourceEes : String
  /-- Information about the UE that hosts the EEC and the ACs that it serves. -/
  ueInfo : Option String := none
  acs : List String := []
  sessions : List ServiceSession := []
  edge1Subscriptions : List String := []
  mobilitySupport : Bool := false
  deriving Repr, DecidableEq

/-- The contexts of an EES, with the identifiers of those that are stale. -/
structure ContextStore where
  endpoint : String
  contexts : Store EecContext := []
  stale : List String := []

/-- The context of an identifier, when it is not stale. -/
def ContextStore.live (s : ContextStore) (id : String) : Option EecContext :=
  if s.stale.contains id then none else s.contexts.get id

/-- After a successful registration the receiving EES creates the context: it assigns the
identifier, takes the EEC ID and the UE ID from the request, and sets the source EES end point
to its own. It records the information on the UE and the ACs. -/
@[req "REQ-23558-8.9.1.1-001" "REQ-23558-8.9.1.1-002" "REQ-23558-8.9.1.1-003"
  "REQ-23558-8.9.1.1-007"]
def createContext (s : ContextStore) (id eecId ueId : String) (ueInfo : Option String)
    (acs : List String) (mobility : Bool) : ContextStore :=
  { s with
    contexts := s.contexts.put id
      { contextId := id, eecId, ueId, sourceEes := s.endpoint, ueInfo, acs,
        mobilitySupport := mobility },
    stale := s.stale.filter (· != id) }

theorem createContext_live (s : ContextStore) (id e u : String) (i : Option String)
    (a : List String) (m : Bool) :
    (createContext s id e u i a m).live id =
      some { contextId := id, eecId := e, ueId := u, sourceEes := s.endpoint, ueInfo := i,
             acs := a, mobilitySupport := m } := by
  simp [createContext, ContextStore.live, Store.get_put]

/-- The live context of a UE, if there is one, with its identifier. -/
def existingContext (s : ContextStore) (ueId : String) : Option (String × EecContext) :=
  s.contexts.find? fun e => e.2.ueId == ueId && !s.stale.contains e.1

/-- At a registration or a relocation the EES checks whether the UE identifier has a context:
that context is then updated, and otherwise a new one is created. -/
@[req "REQ-23558-8.9.1.5-003" "REQ-23558-8.9.1.5-004"]
def registerContext (s : ContextStore) (id eecId ueId : String) (ueInfo : Option String)
    (acs : List String) (mobility : Bool) : ContextStore × String :=
  match existingContext s ueId with
  | some (old, c) =>
    let c' : EecContext :=
      { c with eecId := eecId, ueInfo := ueInfo, acs := acs, mobilitySupport := mobility }
    ({ s with contexts := s.contexts.put old c' }, old)
  | none => (createContext s id eecId ueId ueInfo acs mobility, id)

/-- A UE that has a context keeps its identifier: no second context is created. -/
theorem registerContext_existing (s : ContextStore) (id e u : String) (i : Option String)
    (a : List String) (m : Bool) (x : String × EecContext) (h : existingContext s u = some x) :
    (registerContext s id e u i a m).2 = x.1 := by
  simp [registerContext, h]

/-- A registration update for the EEC updates its context. -/
@[req "REQ-23558-8.9.1.2-001"]
def updateContext (s : ContextStore) (id : String) (change : EecContext → EecContext) :
    ContextStore :=
  match s.contexts.get id with
  | some c => { s with contexts := s.contexts.put id (change c) }
  | none => s

/-- A successful de-registration makes the context, with its service sessions, stale. -/
@[req "REQ-23558-8.9.1.3-001"]
def deregisterContext (s : ContextStore) (id : String) : ContextStore :=
  { s with stale := id :: s.stale }

theorem deregisterContext_stale (s : ContextStore) (id : String) :
    (deregisterContext s id).live id = none := by
  simp [deregisterContext, ContextStore.live]

/-- When the EES determines that a registered EAS is providing services to an AC of the EEC, it
creates the element of the service session list. -/
@[req "REQ-23558-8.9.1.5-001" "REQ-23558-8.9.1-002"]
def startSession (c : EecContext) (x : ServiceSession) : EecContext :=
  { c with sessions := x :: c.sessions }

/-- When it determines that the EAS no longer provides them, the element is stale. -/
@[req "REQ-23558-8.9.1.5-002"]
def endSession (c : EecContext) (acId : String) (eas : EasKey) : EecContext :=
  { c with sessions := c.sessions.filter fun x => !(x.acId == acId && x.eas == eas) }

theorem endSession_gone (c : EecContext) (a : String) (e : EasKey) (x : ServiceSession)
    (h : x ∈ (endSession c a e).sessions) : ¬(x.acId = a ∧ x.eas = e) := by
  have := (List.mem_filter.mp h).2
  intro ⟨h1, h2⟩
  simp [h1, h2] at this

/-- The subscriptions of the EEC over EDGE-1 are listed in the context. -/
@[req "REQ-23558-8.9.1.5-005"]
def recordSubscription (c : EecContext) (id : String) : EecContext :=
  { c with edge1Subscriptions := id :: c.edge1Subscriptions }

/-! ## Relocation of the context -/

/-- The result of an EEC context relocation: source and target. -/
structure ContextPair where
  source : ContextStore
  target : ContextStore

/-- A pull or push relocation. The target stores the context that it receives, keeps the
identifier or assigns a new one by local policy, and sets the source EES end point to its own.
The source then determines the relocated context to be stale. -/
@[req "REQ-23558-8.9.1.4-001" "REQ-23558-8.9.1.1-005" "REQ-23558-8.9.1.1-004"
  "REQ-23558-8.9.1.1-008"]
def relocateContext (p : ContextPair) (id : String) (keepId : Bool) (fresh : String) :
    Option (ContextPair × String) :=
  (p.source.live id).map fun c =>
    let newId := if keepId then c.contextId else fresh
    ({ source := { p.source with stale := id :: p.source.stale },
       target := { p.target with
          contexts := p.target.contexts.put newId
            { c with contextId := newId, sourceEes := p.target.endpoint },
          stale := p.target.stale.filter (· != newId) } }, newId)

/-- After a relocation the source holds no live context under the old identifier, and the
target holds one with its own end point and the same EEC and UE. -/
theorem relocateContext_moved (p q : ContextPair) (id fresh n : String) (keep : Bool)
    (h : relocateContext p id keep fresh = some (q, n)) :
    q.source.live id = none ∧ ∃ c d, p.source.live id = some c ∧ q.target.live n = some d ∧
      d.sourceEes = p.target.endpoint ∧ d.eecId = c.eecId ∧ d.ueId = c.ueId := by
  unfold relocateContext at h
  obtain ⟨c, hc, he⟩ := Option.map_eq_some_iff.mp h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, hn⟩ := he
  subst hn
  refine ⟨?_, c, ?_⟩
  · simp [ContextStore.live]
  · refine ⟨{ c with contextId := if keep then c.contextId else fresh,
                     sourceEes := p.target.endpoint }, hc, ?_, rfl, rfl, rfl⟩
    simp [ContextStore.live, Store.get_put]

/-- The variant in which the target always assigns a new identifier. -/
@[req "REQ-23558-8.9.1.1-006"]
def relocateAssigning (p : ContextPair) (id fresh : String) : Option (ContextPair × String) :=
  relocateContext p id false fresh

/-- After a successful relocation at an ACR, the source determines the service sessions that
were relocated to be stale. -/
@[req "REQ-23558-8.9.1.4-002"]
def dropRelocatedSessions (c : EecContext) (moved : List ServiceSession) : EecContext :=
  { c with sessions := c.sessions.filter (!moved.contains ·) }

/-- From the mobility support indication, the ECSP policy and the EAS requirements, the EES
decides whether to subscribe to the NEF or the NWDAF for the UE location. -/
@[req "REQ-23558-8.2.8-001"]
def subscribesLocation (policy easNeedsLocation : Bool) (c : EecContext) : Bool :=
  policy && easNeedsLocation && c.mobilitySupport

end FiveGLean.TS23558
