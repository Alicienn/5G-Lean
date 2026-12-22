/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29573.Api
import FiveGLean.TS23003.Fqdn

/-!
# TS 29.573 clauses 5.4 and 6.3: the telescopic FQDN mapping service

A network function that uses TLS towards the SEPP reaches a foreign network function through
a telescopic FQDN `<label>.<SEPP FQDN>`. The SEPP maps the foreign FQDN to the label and back.
The FQDN construction itself is the one of TS 23.003 clause 28.5.2.
-/

namespace FiveGLean.TS29573

open FiveGLean.TS29571
open FiveGLean.TS23003 (isDnsLabel)
open FiveGLean.TS23003.Fqdn5Gc (telescopic parseTelescopic? parseTelescopic?_telescopic
  telescopic_splitOn noDot_of_isDnsLabel)

/-- `TelescopicMapping` (clause 6.3.4.2.2). -/
@[req "REQ-29573-6.3.2.1-003"]
structure TelescopicMapping where
  telescopicLabel : Option (List Char) := none
  seppDomain : Option (List Char) := none
  foreignFqdn : Option (List Char) := none
  deriving DecidableEq, Repr

/-- Query parameters of `GET .../mapping`. -/
@[req "REQ-29573-6.3.3.2.3.1-001" "REQ-29573-6.3.3.2.3.1-002" "REQ-29573-6.3.3.2.3.1-003"]
structure MappingQuery where
  foreignFqdn : Option (List Char) := none
  telescopicLabel : Option (List Char) := none
  deriving DecidableEq, Repr

/-- The two parameters shall not be present together. -/
def MappingQuery.wellFormed (q : MappingQuery) : Bool :=
  q.foreignFqdn.isSome != q.telescopicLabel.isSome

/-- The mappings of a SEPP, as pairs of label and foreign FQDN. -/
structure MappingService where
  seppDomain : List Char
  plmn : PlmnId
  table : List (List Char × List Char) := []
  deriving Repr

/-- No label stands for two foreign FQDNs. -/
def LabelsUnique (table : List (List Char × List Char)) : Prop := (table.map (·.1)).Nodup

/-- The foreign FQDN behind a label, in a table. -/
def byLabel (table : List (List Char × List Char)) (l : List Char) : Option (List Char) :=
  (table.find? (·.1 == l)).map (·.2)

theorem byLabel_of_mem (t : List (List Char × List Char)) (h : LabelsUnique t)
    (l f : List Char) (hm : (l, f) ∈ t) : byLabel t l = some f := by
  induction t with
  | nil => simp at hm
  | cons e t ih =>
    unfold LabelsUnique at h
    simp only [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 hm with rfl | hm
    · simp [byLabel]
    · have hne : e.1 ≠ l := by
        intro he
        exact h.1 (he ▸ List.mem_map.2 ⟨(l, f), hm, rfl⟩)
      have := ih h.2 hm
      simpa [byLabel, hne] using this

/-- Flattening a foreign FQDN: the label it already has, or a fresh one. -/
def flattenFqdn (replace : List Char → List Char) (s : MappingService) (f : List Char) :
    Option (MappingService × List Char) :=
  match s.table.find? (·.2 == f) with
  | some e => some (s, e.1)
  | none =>
    if (s.table.map (·.1)).contains (replace f) then none
    else some ({ s with table := (replace f, f) :: s.table }, replace f)

theorem flattenFqdn_spec (r : List Char → List Char) (s s' : MappingService) (f l : List Char)
    (hu : LabelsUnique s.table) (h : flattenFqdn r s f = some (s', l)) :
    LabelsUnique s'.table ∧ (l, f) ∈ s'.table ∧ s'.seppDomain = s.seppDomain ∧
      s'.plmn = s.plmn := by
  unfold flattenFqdn at h
  split at h
  · rename_i e he
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have h1 := List.mem_of_find?_eq_some he
    have h2 := List.find?_some he
    simp only [beq_iff_eq] at h2
    exact ⟨hu, by rw [← h2]; exact h1, rfl, rfl⟩
  · split at h
    · simp at h
    · rename_i hfresh
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨?_, by simp, rfl, rfl⟩
      unfold LabelsUnique at hu ⊢
      simp only [List.map_cons, List.nodup_cons]
      exact ⟨by simpa using hfresh, hu⟩

/-- The `GET` of the mapping resource. Only network functions of the same PLMN may use it. A
label this SEPP does not know is looked up at the other SEPPs of the PLMN. -/
@[req "REQ-29573-6.3.7.1-001" "REQ-29573-5.4.3-001" "REQ-29573-5.4.3-002" "REQ-29573-6.3.3.2.3.1-005"]
def getMapping (replace : List Char → List Char) (peerSepps : List MappingService)
    (requester : PlmnId) (s : MappingService) (q : MappingQuery) :
    Except Nat (MappingService × TelescopicMapping) :=
  if requester != s.plmn then .error 403
  else
    match q.foreignFqdn, q.telescopicLabel with
    | some f, none =>
      match flattenFqdn replace s f with
      | some (s', l) =>
        .ok (s', { telescopicLabel := some l, seppDomain := some s'.seppDomain })
      | none => .error 500
    | none, some l =>
      match (byLabel s.table l).or
          ((peerSepps.filter (fun p => p.plmn == s.plmn)).findSome? (fun p => byLabel p.table l))
          with
      | some f => .ok (s, { foreignFqdn := some f })
      | none => .error 404
    | _, _ => .error 400

/-- The attributes present in a successful answer follow the query parameter. -/
@[req "REQ-29573-6.3.4.2.2-001" "REQ-29573-6.3.4.2.2-002" "REQ-29573-6.3.4.2.2-003" "REQ-29573-6.3.4.2.2-004"]
theorem getMapping_foreign (r : List Char → List Char) (ps : List MappingService)
    (req : PlmnId) (s s' : MappingService) (f : List Char) (m : TelescopicMapping)
    (h : getMapping r ps req s { foreignFqdn := some f } = .ok (s', m)) :
    m.telescopicLabel.isSome = true ∧ m.seppDomain = some s'.seppDomain ∧ m.foreignFqdn = none := by
  unfold getMapping at h
  split at h
  · simp at h
  · simp only at h
    split at h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, rfl, rfl⟩
    · simp at h

@[req "REQ-29573-6.3.4.2.2-005" "REQ-29573-6.3.4.2.2-006"]
theorem getMapping_label (r : List Char → List Char) (ps : List MappingService)
    (req : PlmnId) (s s' : MappingService) (l : List Char) (m : TelescopicMapping)
    (h : getMapping r ps req s { telescopicLabel := some l } = .ok (s', m)) :
    m.foreignFqdn.isSome = true ∧ m.telescopicLabel = none ∧ s' = s := by
  unfold getMapping at h
  split at h
  · simp at h
  · simp only at h
    split at h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, rfl, rfl⟩
    · simp at h

/-- Both parameters at once, or none, are rejected. -/
theorem getMapping_malformed (r : List Char → List Char) (ps : List MappingService)
    (s : MappingService) (q : MappingQuery) (h : q.wellFormed = false) :
    getMapping r ps s.plmn s q = .error 400 := by
  obtain ⟨f, l⟩ := q
  cases f <;> cases l <;> simp_all [MappingQuery.wellFormed, getMapping]

/-- A requester of another PLMN is refused, whatever it asks. -/
theorem getMapping_foreign_plmn (r : List Char → List Char) (ps : List MappingService)
    (req : PlmnId) (s : MappingService) (q : MappingQuery) (h : req ≠ s.plmn) :
    getMapping r ps req s q = .error 403 := by
  simp [getMapping, h]

/-- Mapping a label back gives the foreign FQDN that was flattened. -/
theorem mapping_round_trip (r : List Char → List Char) (ps : List MappingService)
    (s s' : MappingService) (f l : List Char) (hu : LabelsUnique s.table)
    (h : flattenFqdn r s f = some (s', l)) :
    getMapping r ps s'.plmn s' { telescopicLabel := some l } = .ok (s', { foreignFqdn := some f }) := by
  obtain ⟨hu', hm, _, _⟩ := flattenFqdn_spec r s s' f l hu h
  have := byLabel_of_mem s'.table hu' l f hm
  simp [getMapping, this]

/-! ## The TLS session with the telescopic FQDN (clause 5.4.2) -/

/-- A wildcard certificate `*.<domain>` covers exactly one label below the domain. -/
def wildcardMatches (domain host : List Char) : Bool :=
  match host.splitOn '.' with
  | label :: rest => isDnsLabel label && rest == domain.splitOn '.'
  | [] => false

/-- The FQDN the consumer builds from the answer is covered by the wildcard certificate of the
SEPP. -/
@[req "REQ-29573-5.4.2-001" "REQ-29573-5.4.2-002"]
theorem telescopic_covered (label domain : List Char) (h : isDnsLabel label = true) :
    wildcardMatches domain (telescopic label domain) = true := by
  unfold wildcardMatches
  rw [telescopic_splitOn label domain (noDot_of_isDnsLabel h)]
  simp [h]

/-- The SEPP finds the foreign network function from the host of a request. -/
def resolveHost (s : MappingService) (host : List Char) : Option (List Char) :=
  match parseTelescopic? host with
  | some (l, d) => if d == s.seppDomain then byLabel s.table l else none
  | none => none

/-- A request to the telescopic FQDN reaches the network function that was flattened. -/
theorem resolveHost_round_trip (r : List Char → List Char) (s s' : MappingService)
    (f l : List Char) (hu : LabelsUnique s.table) (h : flattenFqdn r s f = some (s', l))
    (hl : ∀ c ∈ l, c ≠ '.') : resolveHost s' (telescopic l s'.seppDomain) = some f := by
  obtain ⟨hu', hm, _, _⟩ := flattenFqdn_spec r s s' f l hu h
  unfold resolveHost
  rw [parseTelescopic?_telescopic l s'.seppDomain hl]
  simp [byLabel_of_mem s'.table hu' l f hm]

/-! ## API (clauses 6.3.1 to 6.3.4) -/

@[req "REQ-29573-6.3.1-004" "REQ-29573-6.3.2.1-002"]
theorem telescopic_uri (root : FiveGLean.TS29500.ReqHeaders.ApiRoot) :
    N32Operation.uri .getMapping root = root.print ++ "/nsepp-telescopic/v1/mapping" := by
  have h : "/".intercalate (N32Operation.path .getMapping) = "nsepp-telescopic/v1/mapping" := by
    decide
  simp [N32Operation.uri, h, String.append_assoc]

/-- The simple data types of the API: the table of clause 6.3.4.3.2 is empty. -/
@[req "REQ-29573-6.3.4.3.2-001"]
def telescopicSimpleTypes : List String := []

end FiveGLean.TS29573
