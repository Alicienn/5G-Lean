/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29510.ApiBoot
import FiveGLean.TS29510.DataDisc
import FiveGLean.TS29500.Binding

/-!
# TS 29.510: general statements (clauses 4 and 5.2), Annex A descriptions, Annex B (profile
changes), Annex C (rule sets) and Annex D (Canary Release)
-/

namespace FiveGLean.TS29510.General

open FiveGLean.Spec FiveGLean.TS29510.Data

/-- In indirect network sharing the participating operator is the HPLMN and the hosting one the
VPLMN. -/
@[req "REQ-29510-4-001"]
def sharingRoles (participating hosting : String) : String × String := (participating, hosting)

/-! ## Service description and NRF sets -/

@[req "REQ-29510-5.2.1-001"]
def profileSharedIds (featureSupported : Bool) (ids : List String) : List String :=
  if featureSupported then ids else []

/-- An NRF with several PLMN IDs serves the profiles of each of them. -/
@[req "REQ-29510-5.2.1-002" "REQ-29510-5.2.1-003"]
def servesPlmn {P : Type} [BEq P] (nrfPlmns : List P) (nfPlmn : P) : Bool := nrfPlmns.contains nfPlmn

@[req "REQ-29510-5.2.2.1-001"]
def sharedDataOperations (featureSupported : Bool) : List String :=
  if featureSupported then ["register profile with shared data ids", "register shared data"] else []

/-- Source and target NF in the same PLMN are both in the Serving PLMN; otherwise the target and
its NRF are in the Home PLMN. -/
@[req "REQ-29510-5.2.2.1-002" "REQ-29510-5.2.2.1-003"]
def plmnRoles {P : Type} [BEq P] (source target : P) : String × String :=
  if source == target then ("Serving PLMN", "Serving PLMN") else ("Serving PLMN", "Home PLMN")

/-- The instances of an NRF set share the context (profiles and subscriptions), so a consumer may
register with any of them. -/
@[req "REQ-29510-5.2.2.1-004" "REQ-29510-5.2.2.1-006"]
def setContext {C : Type} (shared : C) (_instance : String) : C := shared

theorem setContext_any {C : Type} (c : C) (i j : String) : setContext c i = setContext c j := rfl

/-- The NRF Set ID comes from configuration or from the bootstrapping response. -/
@[req "REQ-29510-5.2.2.1-005"]
def nrfSetId (configured bootstrapped : Option String) : Option String :=
  configured.orElse fun _ => bootstrapped

/-- The NRF may indicate a preferred instance of the set with a binding indication. -/
@[req "REQ-29510-5.2.2.1-007"]
def binding (preferred nrfSet : Option String) : Option TS29500.ReqHeaders.BindingIndication :=
  preferred.map fun i => TS29500.makeBinding .nfInstance
    ([(.nfinst, i)] ++ (nrfSet.map (fun s => (.nfset, s))).toList) none none

/-- The indication names the preferred NRF instance, at NF instance level. -/
theorem binding_prefers (i : String) (nrfSet : Option String) :
    ∀ b ∈ binding (some i) nrfSet, b.bl = .nfInstance ∧ (.nfinst, i) ∈ b.params := by
  intro b hb
  cases hb
  simp [TS29500.makeBinding]

/-- Only one consumer conveys the replacement of shared data. -/
@[req "REQ-29510-5.2.2.3.1C-002"]
def singleSharedDataWriter (writers : List String) : Bool := writers.eraseDups.length ≤ 1

/-- A shared data update is applied at every consumer that shares it, by one writer. -/
@[req "REQ-29510-5.2.2.3.1D-001"]
def applyEverywhere {D : Type} (update : D → D) (copies : List D) : List D := copies.map update

theorem applyEverywhere_consistent {D : Type} (u : D → D) (copies : List D) (v : D)
    (h : ∀ c ∈ copies, c = v) : ∀ c ∈ applyEverywhere u copies, c = u v := by
  intro c hc
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
  rw [h d hd]

@[req "REQ-29510-5.2.2.3.1D-002"]
def singleSharedDataUpdater := singleSharedDataWriter

/-! ## Annex A: descriptions of the OpenAPI files that carry normative words -/

@[req "REQ-29510-A.2-001"]
def pageNumberStart (page size : Nat) : Nat := (page - 1) * size
@[req "REQ-29510-A.2-002" "REQ-29510-A.2-003"]
def dnaiNwInstanceValue := Data.Info.dnaiNwInstance
@[req "REQ-29510-A.2-004" "REQ-29510-A.2-005" "REQ-29510-A.2-006" "REQ-29510-A.2-007"]
def portsByScheme := Data.Info.portsOk
@[req "REQ-29510-A.2-008"]
def customLocalityType (standard : List String) (t : String) : Bool := !standard.contains t
@[req "REQ-29510-A.2-009" "REQ-29510-A.2-010" "REQ-29510-A.2-011" "REQ-29510-A.2-012"]
def selectionConditionsHold := Data.Enums.Selection.eval

@[req "REQ-29510-A.3-001"]
def preferredCollocated := @DiscQuery.preferredCollocatedNfTypes
@[req "REQ-29510-A.3-002"]
def homePubKey : Data.R := DiscQuery.homePubKeyId
@[req "REQ-29510-A.3-003" "REQ-29510-A.3-004"]
def scpConnectivity {D : Type} := @DataDisc.routingEntry D

@[req "REQ-29510-A.5-001"]
def serviceKeyed := ApiBoot.oauth2For

/-! ## Annex B: returning profile changes -/

/-- A consumer asks for changes with these indications; the NRF may then return only them. -/
@[req "REQ-29510-B.1-001" "REQ-29510-B.1-002"]
def returnChanges (changesSupport partialSupport completeReplacement : Bool) : Bool :=
  if completeReplacement then changesSupport else partialSupport

/-- The returned profile: mandatory attributes, those the NRF changed, and
`nfProfileChangesInd = true`. -/
@[req "REQ-29510-B.1-003" "REQ-29510-B.1-004" "REQ-29510-B.1-005" "REQ-29510-B.1-006"]
def changesResponse (mandatory changed : List String) (profile : List (String × String)) :
    List (String × String) :=
  profile.filter (fun a => mandatory.contains a.1 || changed.contains a.1) ++
    [("nfProfileChangesInd", "true")]

theorem changesResponse_mandatory (m c : List String) (p : List (String × String))
    (a : String × String) (ha : a ∈ p) (h : m.contains a.1 = true) :
    a ∈ changesResponse m c p := by
  unfold changesResponse
  exact List.mem_append_left _ (List.mem_filter.mpr ⟨ha, by rw [h]; rfl⟩)

/-! ## Annex C: rule sets -/

/-- A rule set in the service profile, without the `allowedXXX` parameters. -/
@[req "REQ-29510-C.2-001" "REQ-29510-C.2-002" "REQ-29510-C.2-003"]
def usesRuleSetsOnly (hasRuleSets hasAllowedParams : Bool) : Bool := hasRuleSets && !hasAllowedParams

/-- Which legacy parameter a highest priority rule translates into in a discovery answer. -/
@[req "REQ-29510-C.4-001" "REQ-29510-C.4-002" "REQ-29510-C.4-003" "REQ-29510-C.4-004"]
def legacyParameter (priority : Nat) : List String :=
  match priority with
  | 2 => ["allowedOperationsPerNfInstance"]
  | 5 => ["allowedOperationsPerNfType"]
  | 10 => []
  | _ => ["allowedOperationsPerNfInstance", "allowedOperationsPerNfType"]

/-- Deploy rule sets only after the NRFs, the SCPs and every other entity that reads complete
profiles. -/
@[req "REQ-29510-C.4-005" "REQ-29510-C.4-006"]
def ruleSetsDeployable (nrfsUpgraded completeProfileUsersUpgraded : Bool) : Bool :=
  nrfsUpgraded && completeProfileUsersUpgraded

/-! ## Annex D: Canary Release -/

/-- The example conditions: consumer NF type, required feature, UEs, TAIs and DNNs. -/
structure Condition where
  /-- NF types of the consumer. -/
  consumerTypes : Option (List String) := none
  /-- A feature the consumer requires. -/
  feature : Option Nat := none
  /-- UE identities. -/
  supis : Option (List String) := none
  /-- TAIs. -/
  tais : Option (List Nat) := none
  /-- DNNs. -/
  dnns : Option (List String) := none

/-- A request presented to the producer. -/
structure Request where
  /-- Consumer NF type. -/
  consumerType : String
  /-- Required features. -/
  features : List Nat := []
  /-- SUPI. -/
  supi : String := ""
  /-- TAI. -/
  tai : Nat := 0
  /-- DNN. -/
  dnn : String := ""

@[req "REQ-29510-D-001" "REQ-29510-D-002" "REQ-29510-D-003" "REQ-29510-D-004"]
def Condition.holds (c : Condition) (r : Request) : Bool :=
  c.consumerTypes.all (·.contains r.consumerType) && c.feature.all r.features.contains &&
  c.supis.all (·.contains r.supi) && c.tais.all (·.contains r.tai) && c.dnns.all (·.contains r.dnn)

@[req "REQ-29510-D-005" "REQ-29510-D-006"]
theorem Condition.unrestricted (r : Request) : Condition.holds {} r = true := rfl

/-- The SMF example: selected by an AMF (needing ATSSS, feature 2, for given UEs and TAIs), by a
NEF for a DNN, or by an NWDAF in given TAIs. -/
@[req "REQ-29510-D-007" "REQ-29510-D-008" "REQ-29510-D-009" "REQ-29510-D-010"]
def smfExample (supis : List String) (tais : List Nat) (dnn : String) : List Condition :=
  [{ consumerTypes := some ["AMF"], feature := some 2, supis := some supis, tais := some tais },
   { consumerTypes := some ["NEF"], dnns := some [dnn] },
   { consumerTypes := some ["NWDAF"], tais := some tais }]

@[req "REQ-29510-D-011" "REQ-29510-D-012" "REQ-29510-D-013"]
def smfSelectable (supis : List String) (tais : List Nat) (dnn : String) (r : Request) : Bool :=
  (smfExample supis tais dnn).any fun c => c.holds r

#guard smfSelectable ["s1"] [1] "ims" { consumerType := "NEF", dnn := "ims" }
#guard !smfSelectable ["s1"] [1] "ims" { consumerType := "UDM" }

/-- After draining, the instance may be suspended so that consumers are told. -/
@[req "REQ-29510-D-014"]
def drainThenSuspend (residualTraffic : Bool) (status : String) : String :=
  if residualTraffic then status else "SUSPENDED"

/-- The consumer selects among the discovered producers: a canary one only if its conditions
match, preferably before the others, or exclusively. -/
@[req "REQ-29510-D-015" "REQ-29510-D-016" "REQ-29510-D-017"]
def canarySelect {N : Type} (inCanary matchesConditions : N → Bool) (exclusive : Bool)
    (candidates : List N) : List N :=
  let canary := candidates.filter fun n => inCanary n && matchesConditions n
  if exclusive then canary else canary ++ candidates.filter fun n => !inCanary n

theorem canarySelect_conditions {N : Type} (c m : N → Bool) (e : Bool) (l : List N) (n : N)
    (h : n ∈ canarySelect c m e l) (hc : c n = true) : m n = true := by
  unfold canarySelect at h
  cases e <;> simp [List.mem_filter, hc] at h <;> exact h.2

/-- A GMLC under Canary Release is selected only when its conditions match, and then before any
locality or priority preference. -/
@[req "REQ-29510-D-018" "REQ-29510-D-019"]
def gmlcSelect {N : Type} := @canarySelect N

/-- In indirect communication the SCP may select; the consumer gives it the UE identities in the
`3gpp-Sbi-Correlation-Info` or discovery headers. -/
@[req "REQ-29510-D-020" "REQ-29510-D-021"]
def scpSelectionHeaders (identities : List String) : List (String × String) :=
  identities.map fun i => ("3gpp-Sbi-Correlation-Info", i)

/-- To keep the NF operative, deploy the new software as further service instances in Canary
Release and keep the old ones registered. -/
@[req "REQ-29510-D-022"]
def canaryDeployment (oldInstances newInstances : List String) : List (String × String) :=
  oldInstances.map (·, "REGISTERED") ++ newInstances.map (·, "CANARY_RELEASE")

/-- Or keep both statuses `REGISTERED` and set `canaryRelease`: consumers without the feature
keep selecting the instance, the others evaluate the conditions. -/
@[req "REQ-29510-D-023" "REQ-29510-D-024"]
def selectableWithFlag (consumerSupportsCanary canaryRelease conditions : Bool) : Bool :=
  !(consumerSupportsCanary && canaryRelease) || conditions

theorem legacy_consumer_unaffected (f c : Bool) : selectableWithFlag false f c = true := rfl

/-- SCPs and SEPPs may set conditions at profile level; a SEPP may also mark only its
`nsepp-telescopic` service. -/
@[req "REQ-29510-D-025" "REQ-29510-D-026" "REQ-29510-D-027"]
def entitySelectable (profileCanary serviceCanary conditions : Bool) : Bool :=
  !(profileCanary || serviceCanary) || conditions

end FiveGLean.TS29510.General
