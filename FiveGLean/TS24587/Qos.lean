/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24587.Config

/-!
# TS 24.587 clauses 6.1.2.12 and 6.1.2.13: PC5 QoS flows over a unicast link

Deriving the PC5 QoS parameters, creating a flow with its context and QoS rule, matching a
request from the upper layers against the rules, and the two packet filter sets. The same
functions serve the broadcast and groupcast procedures (clause 6.1.3.2.1.2).
-/

namespace FiveGLean.TS24587

/-- A set of PC5 QoS parameters: the PQI and the priority level (the other parameters of
clause 5.4.2 of TS 23.287 behave alike). -/
structure QosParams where
  pqi : Nat
  priority : Nat := 1
  deriving Repr, DecidableEq

/-- The PC5 QoS mapping rules of the configuration (clause 5.2.3). -/
structure QosMapping where
  service : ServiceId
  params : QosParams
  deriving Repr, DecidableEq

/-- The parameters derived for a service: the V2X application requirements if the upper layers
provide them, else those of the mapping rule of the V2X service identifier. -/
@[req "REQ-24587-6.1.2.12-001"]
def deriveQos (rules : List QosMapping) (service : ServiceId) (requirements : Option QosParams) :
    Option QosParams :=
  requirements <|> (rules.find? (·.service == service)).map (·.params)

/-- A user data unit as the upper layers hand it down. -/
structure Sdu where
  service : ServiceId
  srcL2 : L2Id := 0
  dstL2 : L2Id := 0
  /-- Application layer ID, e.g. a station ID. -/
  appId : Nat := 0
  requirements : Option QosParams := none
  deriving Repr, DecidableEq

/-- A V2X packet filter: any combination of service identifier, layer-2 IDs and application
layer ID. A `none` field is not tested. -/
structure V2xFilter where
  service : Option ServiceId := none
  srcL2 : Option L2Id := none
  dstL2 : Option L2Id := none
  appId : Option Nat := none
  deriving Repr, DecidableEq

@[req "REQ-24587-6.1.2.12-017" "REQ-24587-6.1.2.12-018" "REQ-24587-6.1.2.12-019"
  "REQ-24587-6.1.2.12-020"]
def V2xFilter.matches (f : V2xFilter) (d : Sdu) : Bool :=
  f.service.all (· == d.service) && f.srcL2.all (· == d.srcL2) && f.dstL2.all (· == d.dstL2) &&
  f.appId.all (· == d.appId)

/-- A PC5 QoS rule holds either the IP packet filter set or the V2X packet filter set, not
both. The IP filters are those of TS 24.501, kept abstract. -/
inductive FilterSet where
  | ip (filters : List Nat)
  | v2x (filters : List V2xFilter)
  deriving Repr, DecidableEq

def FilterSet.matches (s : FilterSet) (d : Sdu) : Bool :=
  match s with
  | .v2x fs => fs.any (·.matches d)
  | .ip _ => false

structure QosRule where
  id : Nat
  pqfi : Nat
  filters : FilterSet
  precedence : Nat
  deriving Repr, DecidableEq

/-- A PC5 QoS flow context: V2X service identifiers, PQFI and PC5 QoS parameters. -/
structure QosFlow where
  pqfi : Nat
  services : List ServiceId
  params : QosParams
  deriving Repr, DecidableEq

structure QosState where
  flows : List QosFlow := []
  rules : List QosRule := []
  nextRule : Nat := 1
  deriving Repr, DecidableEq

/-- What the UE hands to the lower layers when it creates a flow. -/
structure FlowToLowerLayers where
  pqfi : Nat
  params : QosParams
  linkId : Nat
  srcL2 : Option L2Id
  dstL2 : Option L2Id
  txProfile : Option Nat
  deriving Repr, DecidableEq

/-- A PQFI that no flow uses, from 1 to 63: the UE assigns it itself. -/
def freshPqfi (s : QosState) : Option Nat :=
  ((List.range 63).map (· + 1)).find? fun p => !s.flows.any (·.pqfi == p)

theorem freshPqfi_fresh (s : QosState) (p : Nat) (h : freshPqfi s = some p) :
    (∀ f ∈ s.flows, f.pqfi ≠ p) ∧ 1 ≤ p ∧ p ≤ 63 := by
  unfold freshPqfi at h
  have h₁ := List.find?_some h
  have h₂ := List.mem_of_find?_eq_some h
  simp only [List.mem_map, List.mem_range] at h₂
  obtain ⟨a, ha, rfl⟩ := h₂
  simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at h₁
  exact ⟨h₁, by omega, by omega⟩

/-- Creating a flow: a self-assigned PQFI, the flow context (PQFI, service identifiers,
parameters), a QoS rule (rule identifier, PQFI, filters, precedence) and the parameters for
the lower layers. -/
@[req "REQ-24587-6.1.2.12-002" "REQ-24587-6.1.2.12-003" "REQ-24587-6.1.2.12-004"]
def createFlow (s : QosState) (services : List ServiceId) (params : QosParams)
    (filters : FilterSet) (linkId : Nat) (srcL2 dstL2 : Option L2Id) (txProfile : Option Nat) :
    Option (QosState × FlowToLowerLayers) :=
  (freshPqfi s).map fun p =>
    ({ flows := ⟨p, services, params⟩ :: s.flows,
       rules := ⟨s.nextRule, p, filters, s.nextRule⟩ :: s.rules,
       nextRule := s.nextRule + 1 },
     ⟨p, params, linkId, srcL2, dstL2, txProfile⟩)

/-- The new flow context holds the PQFI, the service identifiers and the parameters. -/
@[req "REQ-24587-6.1.2.12-005" "REQ-24587-6.1.2.12-006" "REQ-24587-6.1.2.12-007"]
theorem createFlow_context (s s' : QosState) (sv : List ServiceId) (q : QosParams)
    (fs : FilterSet) (l : Nat) (a b : Option L2Id) (tx : Option Nat) (out : FlowToLowerLayers)
    (h : createFlow s sv q fs l a b tx = some (s', out)) :
    ⟨out.pqfi, sv, q⟩ ∈ s'.flows := by
  simp only [createFlow, Option.map_eq_some_iff] at h
  obtain ⟨p, _, he⟩ := h
  injection he with h₁ h₂
  subst h₁ h₂
  simp

/-- The new QoS rule holds its identifier, the PQFI, the filters and a precedence value. -/
@[req "REQ-24587-6.1.2.12-008" "REQ-24587-6.1.2.12-009" "REQ-24587-6.1.2.12-010"
  "REQ-24587-6.1.2.12-011"]
theorem createFlow_rule (s s' : QosState) (sv : List ServiceId) (q : QosParams)
    (fs : FilterSet) (l : Nat) (a b : Option L2Id) (tx : Option Nat) (out : FlowToLowerLayers)
    (h : createFlow s sv q fs l a b tx = some (s', out)) :
    ⟨s.nextRule, out.pqfi, fs, s.nextRule⟩ ∈ s'.rules := by
  simp only [createFlow, Option.map_eq_some_iff] at h
  obtain ⟨p, _, he⟩ := h
  injection he with h₁ h₂
  subst h₁ h₂
  simp

/-- The lower layers get the PQFI, the parameters, the link identifier, the layer-2 IDs and the
NR Tx profile of the initial signalling. -/
@[req "REQ-24587-6.1.2.12-012" "REQ-24587-6.1.2.12-013" "REQ-24587-6.1.2.12-014"
  "REQ-24587-6.1.2.12-015"]
theorem createFlow_lowerLayers (s s' : QosState) (sv : List ServiceId) (q : QosParams)
    (fs : FilterSet) (l : Nat) (a b : Option L2Id) (tx : Option Nat) (out : FlowToLowerLayers)
    (h : createFlow s sv q fs l a b tx = some (s', out)) :
    out.params = q ∧ out.linkId = l ∧ out.srcL2 = a ∧ out.dstL2 = b := by
  simp only [createFlow, Option.map_eq_some_iff] at h
  obtain ⟨p, _, he⟩ := h
  injection he with _ h₂
  subst h₂
  simp

@[req "REQ-24587-6.1.2.12-016"]
theorem createFlow_txProfile (s s' : QosState) (sv : List ServiceId) (q : QosParams)
    (fs : FilterSet) (l : Nat) (a b : Option L2Id) (tx : Option Nat) (out : FlowToLowerLayers)
    (h : createFlow s sv q fs l a b tx = some (s', out)) : out.txProfile = tx := by
  simp only [createFlow, Option.map_eq_some_iff] at h
  obtain ⟨p, _, he⟩ := h
  injection he with _ h₂
  subst h₂
  rfl

/-- PQFIs stay distinct. -/
theorem createFlow_distinct (s s' : QosState) (sv : List ServiceId) (q : QosParams)
    (fs : FilterSet) (l : Nat) (a b : Option L2Id) (tx : Option Nat) (out : FlowToLowerLayers)
    (hd : (s.flows.map (·.pqfi)).Nodup)
    (h : createFlow s sv q fs l a b tx = some (s', out)) : (s'.flows.map (·.pqfi)).Nodup := by
  simp only [createFlow, Option.map_eq_some_iff] at h
  obtain ⟨p, hp, he⟩ := h
  injection he with h₁ _
  subst h₁
  simp only [List.map_cons, List.nodup_cons]
  refine ⟨?_, hd⟩
  simp only [List.mem_map, not_exists, not_and]
  exact fun f hf e => (freshPqfi_fresh s p hp).1 f hf e

/-- The V2X frequencies of a service and the communication mode go to the lower layers when
mapping rules are configured and a frequency applies in the current area. -/
@[req "REQ-24587-6.1.2.12-021" "REQ-24587-6.1.2.12-022" "REQ-24587-6.1.2.12-023"]
def frequenciesToPass (mappingRules : List (ServiceId × Area × Nat)) (service : ServiceId)
    (here : Area) : List Nat :=
  (mappingRules.filter fun r => r.1 == service && r.2.1 == here).map (·.2.2)

/-- Before the establishment, the initiating UE derives the parameters of each service and
assigns a PQFI to each flow. -/
@[req "REQ-24587-6.1.2.2.2-006"]
def establishmentFlows (rules : List QosMapping) (services : List ServiceId) (linkId : Nat) :
    QosState × List Nat :=
  services.foldl (fun acc service =>
    match deriveQos rules service none with
    | some q =>
      match createFlow acc.1 [service] q (.v2x [{ service := some service }]) linkId none none
          none with
      | some (s, out) => (s, acc.2 ++ [out.pqfi])
      | none => acc
    | none => acc) ({}, [])

/-! ## Matching (clause 6.1.2.13 and 6.1.3.2.1.2) -/

/-- The first rule whose filters match the request. -/
def matchingRule (s : QosState) (d : Sdu) : Option QosRule :=
  s.rules.find? (·.filters.matches d)

/-- A packet filter that selects the request: its service and application layer ID. -/
def filterFor (d : Sdu) : V2xFilter :=
  { service := some d.service, appId := some d.appId }

theorem filterFor_matches (d : Sdu) : (filterFor d).matches d = true := by
  simp [filterFor, V2xFilter.matches]

/-- Adds a filter to the V2X rule of a flow. -/
def addFilter (s : QosState) (pqfi : Nat) (f : V2xFilter) : QosState :=
  { s with rules := s.rules.map fun r =>
      match r.filters with
      | .v2x fs => if r.pqfi == pqfi then { r with filters := .v2x (f :: fs) } else r
      | .ip _ => r }

/-- What serves a request from the upper layers: the flow of a matching rule, else a flow that
already fulfils the derived parameters and gets the filter added, else a new flow. -/
inductive Served where
  | existing (pqfi : Nat)
  /-- A flow that fulfils the parameters, with the filter added to its rule. -/
  | updated (pqfi : Nat)
  | created (pqfi : Nat)
  deriving Repr, DecidableEq

def Served.pqfi : Served → Nat
  | .existing p | .updated p | .created p => p

@[req "REQ-24587-6.1.2.13-001" "REQ-24587-6.1.2.13-002" "REQ-24587-6.1.2.13-003"
  "REQ-24587-6.1.2.13-005"]
def serve (rules : List QosMapping) (s : QosState) (d : Sdu) (linkId : Nat) :
    Option (QosState × Served) :=
  match matchingRule s d with
  | some r => some (s, .existing r.pqfi)
  | none =>
    match deriveQos rules d.service d.requirements with
    | none => none
    | some q =>
      match s.flows.find? (·.params == q) with
      | some f => some (addFilter s f.pqfi (filterFor d), .updated f.pqfi)
      | none =>
        (createFlow s [d.service] q (.v2x [filterFor d]) linkId (some d.srcL2) (some d.dstL2)
          none).map fun r => (r.1, .created r.2.pqfi)

/-- The flow that serves the request is the one used for the transmission, and it exists. -/
@[req "REQ-24587-6.1.2.13-004"]
theorem serve_uses_a_flow (rules : List QosMapping) (s s' : QosState) (d : Sdu) (l : Nat)
    (v : Served) (hw : ∀ r ∈ s.rules, ∃ f ∈ s.flows, f.pqfi = r.pqfi)
    (h : serve rules s d l = some (s', v)) : ∃ f ∈ s'.flows, f.pqfi = v.pqfi := by
  unfold serve at h
  cases hm : matchingRule s d with
  | some r =>
    simp only [hm, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hw r (List.mem_of_find?_eq_some hm)
  | none =>
    simp only [hm] at h
    cases hq : deriveQos rules d.service d.requirements with
    | none => simp [hq] at h
    | some q =>
      simp only [hq] at h
      cases hf : s.flows.find? (·.params == q) with
      | some f =>
        simp only [hf, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨f, List.mem_of_find?_eq_some hf, rfl⟩
      | none =>
        simp only [hf, Option.map_eq_some_iff] at h
        obtain ⟨⟨s₁, out⟩, hc, he⟩ := h
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨_, createFlow_context _ _ _ _ _ _ _ _ _ _ hc, rfl⟩

end FiveGLean.TS24587
