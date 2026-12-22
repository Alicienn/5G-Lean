/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 29.519: query parameters and data filters as executable selections

A GET on a collection, and a subscription to data changes, select the stored data that satisfy a
list of criteria. Each query parameter (clauses 5.2 and 6.2) or `DataFilter` attribute (clause
6.4.2.12) builds one criterion. Criteria are combined by conjunction, the values of one array
parameter by disjunction, so the result holds the data matching each combination of values
(`matchesAll_iff_combination`).
-/

namespace FiveGLean.TS29519

/-- A stored datum: attribute names with values, an array attribute appearing once per element. -/
structure Datum where
  id : String
  attrs : List (String × String)
  deriving DecidableEq, Repr

/-- The values of attribute `a`. -/
def Datum.values (d : Datum) (a : String) : List String :=
  (d.attrs.filter fun p => p.1 == a).map (·.2)

/-- One condition on a datum. -/
inductive Criterion where
  /-- Some value of `attr` is one of `vs`. -/
  | oneOf (attr : String) (vs : List String)
  /-- Every value of `vs` is a value of `attr`. -/
  | allOf (attr : String) (vs : List String)
  /-- The values of `attr` are exactly the elements of `vs`, in any order. -/
  | exactly (attr : String) (vs : List String)
  /-- `oneOf attr vs` or `oneOf attr' vs'`. -/
  | either (attr : String) (vs : List String) (attr' : String) (vs' : List String)
  deriving DecidableEq, Repr

/-- Some value of attribute `a` of `d` is in `vs`. -/
def Datum.hasOneOf (d : Datum) (a : String) (vs : List String) : Bool :=
  (d.values a).any vs.contains

/-- Two lists have the same elements. -/
def sameElements (x y : List String) : Bool := x.all y.contains && y.all x.contains

/-- Whether `d` satisfies the criterion. -/
def Criterion.holds (d : Datum) : Criterion → Bool
  | .oneOf a vs => d.hasOneOf a vs
  | .allOf a vs => vs.all (d.values a).contains
  | .exactly a vs => sameElements (d.values a) vs
  | .either a vs a' vs' => d.hasOneOf a vs || d.hasOneOf a' vs'

/-- Whether `d` satisfies every criterion. -/
def matchesAll (cs : List Criterion) (d : Datum) : Bool := cs.all (·.holds d)

/-- The data returned: those satisfying every criterion. No match gives the empty array. -/
@[req "REQ-29519-6.2.21.3.1-008" "REQ-29519-6.2.21.3.1-009" "REQ-29519-6.2.26.3.1-003"
  "REQ-29519-6.2.28.3.1-008"]
def select (cs : List Criterion) (store : List Datum) : List Datum := store.filter (matchesAll cs)

theorem mem_select (cs : List Criterion) (store : List Datum) (d : Datum) :
    d ∈ select cs store ↔ d ∈ store ∧ ∀ c ∈ cs, c.holds d = true := by
  simp [select, matchesAll, List.mem_filter]

/-- Without any query parameter every datum is returned: an omitted parameter stands for all its
values. -/
@[req "REQ-29519-5.2.5.3.1-003" "REQ-29519-5.2.5.3.1-004"]
def smPolicyCriteria (dnn snssai : Option String) : List Criterion :=
  (dnn.map fun v => Criterion.oneOf "dnn" [v]).toList ++
    (snssai.map fun v => Criterion.oneOf "snssai" [v]).toList

theorem select_omitted (store : List Datum) : select (smPolicyCriteria none none) store = store := by
  simp [select, matchesAll, smPolicyCriteria]

/-! ## Combinations of array parameters -/

/-- The single-valued criteria that `c` is the disjunction of. -/
def Criterion.alternatives : Criterion → List Criterion
  | .oneOf a vs => vs.map fun v => .oneOf a [v]
  | .either a vs a' vs' => (vs.map fun v => .oneOf a [v]) ++ (vs'.map fun v => .oneOf a' [v])
  | c => [c]

/-- Every way of choosing one alternative per criterion. -/
def combinations : List Criterion → List (List Criterion)
  | [] => [[]]
  | c :: cs => c.alternatives.flatMap fun a => (combinations cs).map (a :: ·)

theorem hasOneOf_iff_exists (d : Datum) (a : String) (vs : List String) :
    d.hasOneOf a vs = true ↔ ∃ v ∈ vs, d.hasOneOf a [v] = true := by
  simp only [Datum.hasOneOf, List.any_eq_true, List.contains_iff_mem, List.mem_singleton]
  exact ⟨fun ⟨x, hx, hv⟩ => ⟨x, hv, x, hx, rfl⟩, fun ⟨_, hv, x, hx, e⟩ => ⟨x, hx, e ▸ hv⟩⟩

theorem holds_iff_alternative (d : Datum) (c : Criterion) :
    c.holds d = true ↔ ∃ a ∈ c.alternatives, a.holds d = true := by
  cases c with
  | oneOf a vs =>
    simp only [Criterion.holds, Criterion.alternatives, List.mem_map]
    rw [hasOneOf_iff_exists]
    exact ⟨fun ⟨v, hv, h⟩ => ⟨_, ⟨v, hv, rfl⟩, h⟩, fun ⟨_, ⟨v, hv, e⟩, h⟩ => ⟨v, hv, by subst e; exact h⟩⟩
  | either a vs a' vs' =>
    simp only [Criterion.holds, Criterion.alternatives, Bool.or_eq_true, List.mem_append, List.mem_map]
    rw [hasOneOf_iff_exists d a, hasOneOf_iff_exists d a']
    constructor
    · rintro (⟨v, hv, h⟩ | ⟨v, hv, h⟩)
      · exact ⟨_, Or.inl ⟨v, hv, rfl⟩, h⟩
      · exact ⟨_, Or.inr ⟨v, hv, rfl⟩, h⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩, h⟩
      · exact Or.inl ⟨v, hv, h⟩
      · exact Or.inr ⟨v, hv, h⟩
  | allOf a vs => simp [Criterion.alternatives]
  | exactly a vs => simp [Criterion.alternatives]

/-- A datum is selected exactly when it matches some combination of one value per array parameter,
as in the examples with two S-NSSAIs and two DNNs. -/
@[req "REQ-29519-6.2.5.3.1-008" "REQ-29519-6.2.5.3.1-009" "REQ-29519-6.2.11.3.1-008"
  "REQ-29519-6.2.11.3.1-009"]
theorem matchesAll_iff_combination (cs : List Criterion) (d : Datum) :
    matchesAll cs d = true ↔ ∃ k ∈ combinations cs, matchesAll k d = true := by
  induction cs with
  | nil => simp [combinations, matchesAll]
  | cons c cs ih =>
    simp only [matchesAll, List.all_cons, Bool.and_eq_true] at ih ⊢
    rw [ih, holds_iff_alternative]
    simp only [combinations, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨⟨a, ha, h⟩, k, hk, h'⟩
      exact ⟨a :: k, ⟨a, ha, k, hk, rfl⟩, by simp [h, h']⟩
    · rintro ⟨_, ⟨a, ha, k, hk, rfl⟩, h⟩
      rw [List.all_cons, Bool.and_eq_true] at h
      exact ⟨⟨a, ha, h.1⟩, k, hk, h.2⟩

/-- The same combination rule for service parameter, AM influence, subscription data filters and
non-3GPP device identifier queries. -/
@[req "REQ-29519-6.2.15.3.1-014" "REQ-29519-6.2.15.3.1-015" "REQ-29519-6.2.28.3.1-005"
  "REQ-29519-6.2.28.3.1-006"]
theorem select_iff_combination (cs : List Criterion) (store : List Datum) (d : Datum) :
    d ∈ select cs store ↔ d ∈ store ∧ ∃ k ∈ combinations cs, matchesAll k d = true := by
  rw [select, List.mem_filter, matchesAll_iff_combination]

/-- The combination rule for AM influence data and data filters. -/
@[req "REQ-29519-6.2.17.3.1-010" "REQ-29519-6.2.17.3.1-011" "REQ-29519-6.2.17.3.1-012"
  "REQ-29519-6.4.2.10-010"]
theorem matches_dnnSnssai_supi (d : Datum) (combs supis : List String) :
    matchesAll [.oneOf "dnnSnssai" combs, .oneOf "supi" supis] d = true ↔
      ∃ c ∈ combs, ∃ s ∈ supis, d.hasOneOf "dnnSnssai" [c] = true ∧ d.hasOneOf "supi" [s] = true := by
  simp only [matchesAll, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    Criterion.holds]
  rw [hasOneOf_iff_exists d "dnnSnssai", hasOneOf_iff_exists d "supi"]
  exact ⟨fun ⟨⟨c, hc, h⟩, s, hs, h'⟩ => ⟨c, hc, s, hs, h, h'⟩,
    fun ⟨c, hc, s, hs, h, h'⟩ => ⟨⟨c, hc, h⟩, s, hs, h'⟩⟩

/-- A subscription with two S-NSSAIs and two DNNs covers the four combinations. -/
@[req "REQ-29519-6.4.2.10-011"]
theorem combinations_two_by_two (s1 s2 d1 d2 : String) :
    combinations [.oneOf "snssai" [s1, s2], .oneOf "dnn" [d1, d2]] =
      [[.oneOf "snssai" [s1], .oneOf "dnn" [d1]], [.oneOf "snssai" [s1], .oneOf "dnn" [d2]],
        [.oneOf "snssai" [s2], .oneOf "dnn" [d1]], [.oneOf "snssai" [s2], .oneOf "dnn" [d2]]] := rfl

/-! ## Influence Data (6.2.5) -/

/-- `dnns` and `snssais` of an Influence Data query. -/
@[req "REQ-29519-6.2.5.3.1-002" "REQ-29519-6.2.5.3.1-003"]
def influenceSlice (dnns snssais : List String) : List Criterion :=
  [.oneOf "dnn" dnns, .oneOf "snssai" snssais]

/-- `internal-Group-Ids` (one of), `internal-group-ids-add` (all of), `supis`, and the any-UE value
of the group list. -/
@[req "REQ-29519-6.2.5.3.1-004" "REQ-29519-6.2.5.3.1-005" "REQ-29519-6.2.5.3.1-007"
  "REQ-29519-6.2.5.3.1-010"]
def influenceTarget (groups groupList supis : List String) : List Criterion :=
  [.oneOf "interGroupId" groups, .allOf "interGroupIdList" groupList, .oneOf "supi" supis]

/-- The entry of `internal-Group-Ids` that asks for the data applying to any UE. -/
def anyUeGroup : String := "AnyUE"

/-- `subscriber-categories`: all of them. -/
@[req "REQ-29519-6.2.5.3.1-006"]
def influenceCategories (cats : List String) : Criterion := .allOf "subscriberCat" cats

/-! ## Influence Data subscriptions (6.2.7) -/

/-- The subscription contains the group identifier; the array forms require exactly the same
elements, in any order, as one of the two group arrays. -/
@[req "REQ-29519-6.2.7.3.2-002" "REQ-29519-6.2.7.3.2-003"]
def influSubsByGroups : Option String → Option (List String) → Datum → Bool
  | some g, _, d => d.hasOneOf "internalGroupIds" [g]
  | none, some gs, d =>
    sameElements (d.values "internalGroupIds") gs || sameElements (d.values "internalGroupIdsAdd") gs
  | none, none, _ => true

/-- `subscriber-categories` of an Influence Data Subscription query: an exact match. -/
@[req "REQ-29519-6.2.7.3.2-004"]
def influSubsByCategories (cats : List String) : Criterion := .exactly "subscriberCatList" cats

/-- The order of the queried array does not matter. -/
theorem sameElements_perm (x y y' : List String) (h : y.Perm y') :
    sameElements x y = sameElements x y' := by
  have h1 : y.contains = y'.contains := by
    funext a
    rw [Bool.eq_iff_iff]
    simp [h.mem_iff]
  have h2 : y.all x.contains = y'.all x.contains := by
    rw [Bool.eq_iff_iff]
    simp [h.mem_iff]
  simp [sameElements, h1, h2]

/-! ## Applied BDT policy data (6.2.9) and IPTV configurations (6.2.11) -/

/-- One resource per matched `bdtPolicyId`; with group or SUPI parameters only those matching. -/
@[req "REQ-29519-6.2.9.3.1-002" "REQ-29519-6.2.9.3.1-003" "REQ-29519-6.2.9.3.1-004"]
def bdtPolicyIdCriterion (ids : List String) : Criterion := .oneOf "bdtPolicyId" ids

/-- Identifiers together with groups or SUPIs: any combination of the two sets of values. -/
@[req "REQ-29519-6.2.9.3.1-005" "REQ-29519-6.2.9.3.1-006"]
def appliedBdtCriteria (ids groups supis : List String) : List Criterion :=
  [bdtPolicyIdCriterion ids, .either "interGroupId" groups "supi" supis]

/-- IPTV configurations by `config-ids` and `dnns`. -/
@[req "REQ-29519-6.2.11.3.1-002" "REQ-29519-6.2.11.3.1-003"]
def iptvByConfigAndDnn (configIds dnns : List String) : List Criterion :=
  [.oneOf "configurationId" configIds, .oneOf "dnn" dnns]

/-- IPTV configurations by S-NSSAI, SUPI and internal group. -/
@[req "REQ-29519-6.2.11.3.1-004" "REQ-29519-6.2.11.3.1-005" "REQ-29519-6.2.11.3.1-006"]
def iptvByTarget (snssais supis groups : List String) : List Criterion :=
  [.oneOf "snssai" snssais, .oneOf "supi" supis, .oneOf "interGroupId" groups]

/-! ## Application data subscriptions (6.2.13) -/

/-- The subscriptions returned for the `data-filter` query parameter: one of their `dataFilters`
entries (kept as attribute values) matches. -/
@[req "REQ-29519-6.2.13.3.2-002"]
def subsByDataFilter (wanted : List String) : Criterion := .oneOf "dataFilters" wanted

/-! ## Service Parameter Data (6.2.15) -/

/-- Service parameter data by identifier, DNN, S-NSSAI and group. -/
@[req "REQ-29519-6.2.15.3.1-002" "REQ-29519-6.2.15.3.1-003" "REQ-29519-6.2.15.3.1-004"
  "REQ-29519-6.2.15.3.1-005"]
def serviceParamBySlice (ids dnns snssais groups : List String) : List Criterion :=
  [.oneOf "serviceParamId" ids, .oneOf "dnn" dnns, .oneOf "snssai" snssais,
    .oneOf "interGroupId" groups]

/-- Service parameter data by SUPI, IP address or MAC address. -/
@[req "REQ-29519-6.2.15.3.1-006" "REQ-29519-6.2.15.3.1-007" "REQ-29519-6.2.15.3.1-008"
  "REQ-29519-6.2.15.3.1-009"]
def serviceParamByUe (supis ipv4s ipv6s macs : List String) : List Criterion :=
  [.oneOf "supi" supis, .oneOf "ueIpv4" ipv4s, .oneOf "ueIpv6" ipv6s, .oneOf "ueMac" macs]

/-- The `any-ue` parameter filters on its value, true or false, when provided. -/
@[req "REQ-29519-6.2.15.3.1-010" "REQ-29519-6.2.15.3.1-011" "REQ-29519-6.2.15.3.1-012"]
def anyUeCriteria (anyUe : Option Bool) : List Criterion :=
  (anyUe.map fun b => Criterion.oneOf "anyUe" [toString b]).toList

theorem select_anyUe_omitted (store : List Datum) : select (anyUeCriteria none) store = store := by
  simp [select, matchesAll, anyUeCriteria]

/-- At least one of the provided PLMNs. -/
@[req "REQ-29519-6.2.15.3.1-013"]
def serviceParamByPlmn (plmns : List String) : Criterion := .oneOf "plmn" plmns

/-! ## AM Influence Data (6.2.17) -/

/-- AM influence data by identifier, DNN, S-NSSAI and DNN/S-NSSAI combination. -/
@[req "REQ-29519-6.2.17.3.1-002" "REQ-29519-6.2.17.3.1-003" "REQ-29519-6.2.17.3.1-004"
  "REQ-29519-6.2.17.3.1-005"]
def amInfluenceBySlice (ids dnns snssais combs : List String) : List Criterion :=
  [.oneOf "amInfluenceId" ids, .oneOf "dnn" dnns, .oneOf "snssai" snssais,
    .oneOf "dnnSnssai" combs]

/-- AM influence data by group, SUPI, any-UE indication and PLMN. -/
@[req "REQ-29519-6.2.17.3.1-006" "REQ-29519-6.2.17.3.1-007" "REQ-29519-6.2.17.3.1-008"
  "REQ-29519-6.2.17.3.1-009"]
def amInfluenceByTarget (groups supis : List String) (plmns : List String) : List Criterion :=
  [.oneOf "interGroupId" groups, .oneOf "supi" supis, .oneOf "anyUe" ["true"], .oneOf "plmn" plmns]

/-! ## AF requested QoS (6.2.21) and non-3GPP device identifiers (6.2.28) -/

/-- AF requested QoS data sets by DNN, slice, group and SUPI. -/
@[req "REQ-29519-6.2.21.3.1-002" "REQ-29519-6.2.21.3.1-003" "REQ-29519-6.2.21.3.1-004"
  "REQ-29519-6.2.21.3.1-005"]
def afQosCriteria (dnns snssais groups supis : Option (List String)) : List Criterion :=
  (dnns.map (Criterion.oneOf "dnn")).toList ++ (snssais.map (Criterion.oneOf "snssai")).toList ++
    (groups.map (Criterion.oneOf "interGroupId")).toList ++
    (supis.map (Criterion.oneOf "supi")).toList

/-- Non-3GPP device identifier information by DNN, S-NSSAI and SUPI. -/
@[req "REQ-29519-6.2.28.3.1-002" "REQ-29519-6.2.28.3.1-003" "REQ-29519-6.2.28.3.1-004"]
def non3gppCriteria (dnns snssais supis : Option (List String)) : List Criterion :=
  (dnns.map (Criterion.oneOf "dnn")).toList ++ (snssais.map (Criterion.oneOf "snssai")).toList ++
    (supis.map (Criterion.oneOf "supi")).toList

/-! ## Data filters of application data subscriptions (6.4.2.12) -/

/-- A `DataFilter`: the data type indication and the criteria of its other attributes. -/
structure DataFilter where
  dataInd : String
  criteria : List Criterion
  deriving DecidableEq, Repr

/-- A change of application data is reported by a filter when the data type is the indicated one and
the datum matches the other attributes too. -/
@[req "REQ-29519-6.4.2.12-001"]
def DataFilter.covers (f : DataFilter) (dataInd : String) (d : Datum) : Bool :=
  f.dataInd == dataInd && matchesAll f.criteria d

/-- Notify when one of the subscribed filters covers the change. -/
def notifiedBy (filters : List DataFilter) (dataInd : String) (d : Datum) : Bool :=
  filters.any (·.covers dataInd d)

/-- Nothing of another data type is notified. -/
theorem notifiedBy_dataInd (fs : List DataFilter) (ind : String) (d : Datum)
    (h : notifiedBy fs ind d = true) : ∃ f ∈ fs, f.dataInd = ind ∧ matchesAll f.criteria d = true := by
  simp only [notifiedBy, List.any_eq_true, DataFilter.covers, Bool.and_eq_true, beq_iff_eq] at h
  exact h

/-- `dnns`, `snssais`, `internalGroupIds`, `supis`. -/
@[req "REQ-29519-6.4.2.12-002" "REQ-29519-6.4.2.12-003" "REQ-29519-6.4.2.12-004"
  "REQ-29519-6.4.2.12-005"]
def filterBySlice (dnns snssais groups supis : List String) : List Criterion :=
  [.oneOf "dnn" dnns, .oneOf "snssai" snssais, .oneOf "interGroupId" groups, .oneOf "supi" supis]

/-- `appIds`, `ueIpv4s`, `ueIpv6s`, `ueMacs`. -/
@[req "REQ-29519-6.4.2.12-006" "REQ-29519-6.4.2.12-007" "REQ-29519-6.4.2.12-008"
  "REQ-29519-6.4.2.12-009"]
def filterByUe (appIds ipv4s ipv6s macs : List String) : List Criterion :=
  [.oneOf "appId" appIds, .oneOf "ueIpv4" ipv4s, .oneOf "ueIpv6" ipv6s, .oneOf "ueMac" macs]

/-- `anyUeInd`, `dnnSnssaiInfos` (AM), `dnais`. -/
@[req "REQ-29519-6.4.2.12-010" "REQ-29519-6.4.2.12-011" "REQ-29519-6.4.2.12-012"]
def filterByOther (anyUe : Bool) (combs dnais : List String) : List Criterion :=
  [.oneOf "anyUe" [toString anyUe], .oneOf "dnnSnssai" combs, .oneOf "dnai" dnais]

/-- `plmnIds`, only provided for service parameter data. -/
@[req "REQ-29519-6.4.2.12-013" "REQ-29519-6.4.2.12-014" "REQ-29519-6.4.2.12-015"]
def filterByPlmn (dataInd : String) (plmns : List String) : Option Criterion :=
  if dataInd == "SVC_PARAM" then some (.oneOf "plmn" plmns) else none

/-! ## Policy data (5.2) -/

/-- `mon-resources` (a subscription monitoring one of them) and `ue-id` of the query on policy data
subscriptions; one of the two is present. -/
@[req "REQ-29519-5.2.10.3.2-002" "REQ-29519-5.2.10.3.2-003"]
def policySubsCriteria (monResources : Option (List String)) (ueId : Option String) :
    Option (List Criterion) :=
  if monResources.isNone && ueId.isNone then none
  else some ((monResources.map (Criterion.oneOf "monitoredResourceUri")).toList ++
    (ueId.map fun u => Criterion.oneOf "ueId" [u]).toList)

/-- Without `data-subset-names` all the policy data subsets are returned. -/
@[req "REQ-29519-5.2.14.3.1-002"]
def requestedSubsets (query : Option (List String)) (available : List String) : List String :=
  match query with
  | none => available
  | some q => available.filter q.contains

/-- The `bdt-ref-ids` list of reference identifiers. -/
@[req "REQ-29519-5.2.8.3.1-002"]
def bdtRefIdCriterion (ids : List String) : Criterion := .oneOf "bdtRefId" ids

/-- The `pdtq-ref-ids` list of reference identifiers. -/
@[req "REQ-29519-5.2.17.3.1-002"]
def pdtqRefIdCriterion (ids : List String) : Criterion := .oneOf "pdtqRefId" ids

/-- The group specific policy control data of the targeted 5G VN group. -/
@[req "REQ-29519-5.2.19.3.1-004"]
def groupPolicyCriterion (internalGroupId : String) : Criterion :=
  .oneOf "intGroupId" [internalGroupId]

/-- The `fields` parameter a consumer sends: it is included exactly when only a subset of the
resource is wanted. -/
@[req "REQ-29519-5.2.5.3.1-002" "REQ-29519-5.2.12.3.1-002" "REQ-29519-7.2.4.3.2-002"]
def fieldsParam (all wanted : List String) : Option (List String) :=
  if all.all wanted.contains then none else some wanted

theorem fieldsParam_subset (all wanted : List String) (a : String) (ha : a ∈ all)
    (hw : a ∉ wanted) : fieldsParam all wanted = some wanted := by
  have : all.all wanted.contains = false := by
    rw [List.all_eq_false]
    exact ⟨a, ha, by simpa using hw⟩
  unfold fieldsParam
  rw [this]
  rfl

end FiveGLean.TS29519
