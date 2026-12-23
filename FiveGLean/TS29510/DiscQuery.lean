/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Optional
import FiveGLean.TS29510.DataEnums

/-!
# TS 29.510 clause 6.2.3.2.3.1: URI query parameters of NF discovery

For each parameter: which target NF types it may be used with, what it contains, when the requester
shall send it and how the NRF filters or ranks the candidate profiles with it.

A filter of an optional parameter takes an `Option`: an absent parameter filters nothing, which an
empty list would not express (`supportsAny _ []` is `false`).
-/

namespace FiveGLean.TS29510.DiscQuery

open FiveGLean.Spec FiveGLean.Optional FiveGLean.TS29502.Data FiveGLean.TS29510.Data


/-! ## Generic filtering and ranking -/

/-- The candidate supports every requested item. -/
def supportsAll {α : Type} [BEq α] (offered requested : List α) : Bool :=
  requested.all offered.contains

/-- The candidate supports at least one requested item. -/
def supportsAny {α : Type} [BEq α] (offered requested : List α) : Bool :=
  requested.any offered.contains

theorem supportsAll_nil {α : Type} [BEq α] (o : List α) : supportsAll o [] = true := rfl

/-- The NRF returns the preferred candidates first and, if none matches, the others: a preference
never empties the result. -/
def preferFirst {α : Type} (matching : α → Bool) (candidates : List α) : List α :=
  candidates.filter matching ++ candidates.filter (fun c => !matching c)

theorem preferFirst_mem {α : Type} (p : α → Bool) (l : List α) (x : α) :
    x ∈ preferFirst p l ↔ x ∈ l := by
  simp only [preferFirst, List.mem_append, List.mem_filter]
  constructor
  · rintro (h | h) <;> exact h.1
  · intro h
    cases hp : p x <;> simp [h]

theorem preferFirst_length {α : Type} (p : α → Bool) (l : List α) :
    (preferFirst p l).length = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [preferFirst, List.length_append] at ih ⊢
    cases h : p a <;> simp [List.filter, h] <;> omega

/-- Restrict to the matching candidates, or keep all if none matches. -/
def preferOrAll {α : Type} (matching : α → Bool) (candidates : List α) : List α :=
  if candidates.any matching then candidates.filter matching else candidates

/-- A parameter that may be used only for the listed target NF types. -/
def appliesTo (targets : List String) (targetNfType : String) : Bool := targets.contains targetNfType

/-! ## Who is asking and what is targeted -/

@[req "REQ-29510-6.2.3.2.3.1-001" "REQ-29510-6.2.3.2.3.1-002"]
def mandatoryParams : List R :=
  [shall "target-nf-type" .always ["NF type of the target"],
   shall "requester-nf-type" .always ["NF type of the requester"]]

#guard !valid mandatoryParams (ctx []) (msg [("target-nf-type", "NF type of the target")])

@[req "REQ-29510-6.2.3.2.3.1-003"]
def preferredCollocatedNfTypes {α : Type} (collocated : α → Bool) := preferFirst collocated

@[req "REQ-29510-6.2.3.2.3.1-004"]
def requesterNfInstanceId : R :=
  permitted "requester-nf-instance-id" .always ["NF instance id of the requester"]

/-! ## `service-names` -/

/-- A profile with its offered services. -/
structure Offer (α : Type) where
  /-- The profile. -/
  profile : α
  /-- Its services, by name. -/
  services : List String

/-- Profiles with a requested service are returned, with only the requested services; without the
parameter nothing is filtered. -/
@[req "REQ-29510-6.2.3.2.3.1-005" "REQ-29510-6.2.3.2.3.1-006"
  "REQ-29510-6.2.3.2.3.1-007" "REQ-29510-6.2.3.2.3.1-008"]
def filterByServices {α : Type} (names : Option (List String)) (offers : List (Offer α)) :
    List (Offer α) :=
  match names with
  | none => offers
  | some ns => (offers.filter fun o => supportsAny o.services ns).map fun o =>
      { o with services := o.services.filter ns.contains }

theorem filterByServices_none {α : Type} (o : List (Offer α)) : filterByServices none o = o := rfl

/-- `service-names` only restricts the profiles. -/
theorem filterByServices_profiles {α : Type} (names : Option (List String)) (o : List (Offer α)) :
    ((filterByServices names o).map (·.profile)).Sublist (o.map (·.profile)) := by
  cases names with
  | none => exact List.Sublist.refl _
  | some ns =>
    simp only [filterByServices, List.map_map]
    exact List.filter_sublist.map _

theorem filterByServices_requested {α : Type} (ns : List String) (o : List (Offer α))
    (r : Offer α) (h : r ∈ filterByServices (some ns) o) : ∀ s ∈ r.services, s ∈ ns := by
  simp only [filterByServices, List.mem_map] at h
  obtain ⟨a, _, rfl⟩ := h
  intro s hs
  simpa using (List.mem_filter.mp hs).2

@[req "REQ-29510-6.2.3.2.3.1-009"]
def uniqueItems (l : List String) : Bool := l.eraseDups == l

@[req "REQ-29510-6.2.3.2.3.1-010" "REQ-29510-6.2.3.2.3.1-011"
  "REQ-29510-6.2.3.2.3.1-012" "REQ-29510-6.2.3.2.3.1-013"]
def requesterFqdnFilter (samePlmn : Bool) (fqdn : Option String)
    (allowedDomains : Option (List String)) : Bool :=
  match samePlmn, fqdn with
  | true, some f => (allowedDomains.map fun l => l.any fun d => f.endsWith d).getD true
  | _, _ => true

theorem requesterFqdnFilter_foreign (f : Option String) (a : Option (List String)) :
    requesterFqdnFilter false f a = true := rfl

/-! ## PLMNs and SNPNs -/

@[req "REQ-29510-6.2.3.2.3.1-014" "REQ-29510-6.2.3.2.3.1-015" "REQ-29510-6.2.3.2.3.1-016"]
def targetPlmnListRules : List R :=
  [shall "target-plmn-list" (.is "services of another PLMN or of specific PLMN IDs needed")
     ["PLMN ID of the target"],
   shall "target-plmn-list" (.is "Credentials Holder is a PLMN") ["PLMN ID of the target"]]

/-- For inter-PLMN discovery only the first PLMN ID of the list counts. -/
@[req "REQ-29510-6.2.3.2.3.1-017" "REQ-29510-6.2.3.2.3.1-018"]
def effectiveTargetPlmns {P : Type} (interPlmn : Bool) (list : List P) : List P :=
  if interPlmn then list.take 1 else list

theorem effectiveTargetPlmns_le_one {P : Type} (l : List P) :
    (effectiveTargetPlmns true l).length ≤ 1 := by
  simp [effectiveTargetPlmns, List.length_take, Nat.min_le_left]

@[req "REQ-29510-6.2.3.2.3.1-019" "REQ-29510-6.2.3.2.3.1-020" "REQ-29510-6.2.3.2.3.1-021"]
def requesterPlmnList : R :=
  shall "requester-plmn-list" (.is "services of another PLMN needed") ["PLMN IDs of the requester"]

@[req "REQ-29510-6.2.3.2.3.1-022" "REQ-29510-6.2.3.2.3.1-023" "REQ-29510-6.2.3.2.3.1-024"]
def requesterSnpnList : R :=
  shall "requester-snpn-list" (.is "requester in SNPNs needs services of a specific SNPN or PLMN")
    ["SNPN IDs of the requester"]

/-- Only instances that allow discovery from the requester's SNPNs. -/
@[req "REQ-29510-6.2.3.2.3.1-025"]
def allowedForSnpns {N : Type} [BEq N] (allowed : Option (List N)) (requester : List N) : Bool :=
  (allowed.map fun l => supportsAny l requester).getD true

@[req "REQ-29510-6.2.3.2.3.1-026"]
def byInstanceIdList {α : Type} (id : α → String) (wanted : Option (List String))
    (available : List α) : List α :=
  available.filter fun p => wanted.all (·.contains (id p))

theorem byInstanceIdList_isFilter {α : Type} (id : α → String) (l : List α) :
    IsFilter l (byInstanceIdList id · l) :=
  IsFilter.of_all (fun (w : List String) p => w.contains (id p)) l

@[req "REQ-29510-6.2.3.2.3.1-027" "REQ-29510-6.2.3.2.3.1-028"]
def hnrfUri : R :=
  shall "hnrf-uri" (.is "URI of the home NRF received") ["NFDiscovery API URI of the home NRF"]

/-! ## Slices -/

@[req "REQ-29510-6.2.3.2.3.1-029"]
def snssaisParam : R := permitted "snssais" .always ["S-NSSAIs of the NF instances sought"]

@[req "REQ-29510-6.2.3.2.3.1-030"]
def servesSlice {S : Type} [BEq S] (supported : List S) (requested : Option (List S)) : Bool :=
  requested.all (supportsAny supported ·)

/-- `snssais` restricts the candidates; without it every candidate stays. -/
theorem snssais_isFilter {α S : Type} [BEq S] (slices : α → List S) (l : List α) :
    IsFilter l (fun r => l.filter fun c => servesSlice (slices c) r) :=
  IsFilter.of_all (fun (r : List S) c => supportsAny (slices c) r) l

/-- The slices reported in a profile are those requested that the instance supports, plus the
requested additional ones it supports. Without `snssais` the profile keeps all of them. -/
@[req "REQ-29510-6.2.3.2.3.1-031" "REQ-29510-6.2.3.2.3.1-034" "REQ-29510-6.2.3.2.3.1-035"]
def reportedSlices {S : Type} [BEq S] (supported : List S) (requested : Option (List S))
    (additional : List S) : List S :=
  supported.filter fun s => requested.all fun r => r.contains s || additional.contains s

theorem reportedSlices_supported {S : Type} [BEq S] (sup : List S) (req : Option (List S))
    (add : List S) (s : S) (h : s ∈ reportedSlices sup req add) : s ∈ sup :=
  (List.mem_filter.mp h).1

theorem reportedSlices_isFilter {S : Type} [BEq S] (sup add : List S) :
    IsFilter sup (reportedSlices sup · add) :=
  IsFilter.of_all (fun (r : List S) s => r.contains s || add.contains s) sup

/-- With per-PLMN slices the match is over the target PLMNs, or any supported PLMN without the
parameter. -/
@[req "REQ-29510-6.2.3.2.3.1-032" "REQ-29510-6.2.3.2.3.1-036"]
def slicesInPlmns {P S : Type} [BEq P] (perPlmn : List (P × List S)) (targets : Option (List P)) :
    List S :=
  (perPlmn.filter fun e => (targets.map (·.contains e.1)).getD true).flatMap (·.2)

/-- `target-plmn-list` only restricts the PLMNs whose slices count. -/
theorem slicesInPlmns_none {P S : Type} [BEq P] (l : List (P × List S)) :
    slicesInPlmns l none = l.flatMap (·.2) := by
  have hf : (l.filter fun _ => true) = l := List.filter_eq_self.2 (by simp)
  simp only [slicesInPlmns, Option.map_none, Option.getD_none, hf]

theorem slicesInPlmns_narrows {P S : Type} [BEq P] (l : List (P × List S)) (t : Option (List P)) :
    (slicesInPlmns l t).Sublist (slicesInPlmns l none) := by
  rw [slicesInPlmns_none]
  exact sublist_flatMap _ List.filter_sublist

/-- The NF type specific information keeps the full list of slices. -/
@[req "REQ-29510-6.2.3.2.3.1-033"]
def typeSpecificSlices {S : Type} (full : List S) : List S := full

@[req "REQ-29510-6.2.3.2.3.1-037"]
def requesterSnssais : R := permitted "requester-snssais" .always ["S-NSSAIs of the requester"]

/-- In another PLMN the requester gives the corresponding values of the target PLMN; only instances
whose `allowedNssais` admit one of them are returned. -/
@[req "REQ-29510-6.2.3.2.3.1-038" "REQ-29510-6.2.3.2.3.1-039"]
def allowedBySlices {S : Type} [BEq S] (allowed : Option (List S)) (requester : List S) : Bool :=
  (allowed.map fun l => supportsAny l requester).getD true

@[req "REQ-29510-6.2.3.2.3.1-040" "REQ-29510-6.2.3.2.3.1-041"
  "REQ-29510-6.2.3.2.3.1-042" "REQ-29510-6.2.3.2.3.1-043"]
def plmnSliceMatch {P S : Type} [BEq P] [BEq S] (registered requested : List (P × List S)) :
    List (P × List S) :=
  requested.filterMap fun r =>
    let inter := r.2.filter fun s => registered.any fun g => g.1 == r.1 && g.2.contains s
    if inter.isEmpty then none else some (r.1, inter)

@[req "REQ-29510-6.2.3.2.3.1-044" "REQ-29510-6.2.3.2.3.1-045"]
def requesterPlmnSliceFilter {P S : Type} [BEq P] [BEq S]
    (allowed : Option (List (P × List S))) (requester : List (P × List S)) : Bool :=
  (allowed.map fun a => !(plmnSliceMatch a requester).isEmpty).getD true

@[req "REQ-29510-6.2.3.2.3.1-046"]
def nsiListFilter (served : List String) (requested : Option (List String)) : Bool :=
  requested.all (supportsAny served ·)

theorem nsiList_isFilter {α : Type} (served : α → List String) (l : List α) :
    IsFilter l (fun r => l.filter fun c => nsiListFilter (served c) r) :=
  IsFilter.of_all (fun r c => supportsAny (served c) r) l

/-! ## DNN and IP address index -/

/-- Target types for which a DNN may be given. -/
@[req "REQ-29510-6.2.3.2.3.1-047" "REQ-29510-6.2.3.2.3.1-048"]
def dnnTargets : List String :=
  ["BSF", "SMF", "PCF", "PCSCF", "UPF", "EASDF", "TSCTSF", "MB-UPF", "MB-SMF"]

@[req "REQ-29510-6.2.3.2.3.1-049"]
def dnnParamOk := Info.dnnOk

/-- With slices, the DNN is served in the requested slices. -/
@[req "REQ-29510-6.2.3.2.3.1-050"]
def dnnServedInSlices {S : Type} [BEq S] (perSlice : List (S × List String)) (slices : List S)
    (dnn : String) : Bool :=
  perSlice.any fun e => (slices.isEmpty || slices.contains e.1) && e.2.contains dnn

@[req "REQ-29510-6.2.3.2.3.1-051" "REQ-29510-6.2.3.2.3.1-052"
  "REQ-29510-6.2.3.2.3.1-053" "REQ-29510-6.2.3.2.3.1-054"]
def ipIndexRules : List R :=
  [permitted "ipv4-index" (.and (.is "target UPF or SMF") (.has "dnn")) ["IPv4 index"],
   permitted "ipv6-index" (.and (.is "target UPF or SMF") (.has "dnn")) ["IPv6 index"]]

@[req "REQ-29510-6.2.3.2.3.1-055" "REQ-29510-6.2.3.2.3.1-056"
  "REQ-29510-6.2.3.2.3.1-057" "REQ-29510-6.2.3.2.3.1-058"]
def servingAreaRules : List R :=
  [permitted "smf-serving-area" (.is "target UPF") ["serving area of the SMF"],
   permitted "mbsmf-serving-area" (.is "target MB-UPF") ["serving area of the MB-SMF"]]

/-! ## Subscriber identities -/

@[req "REQ-29510-6.2.3.2.3.1-059"]
def supiParam : R := permitted "supi" .always ["SUPI of the UE"]
@[req "REQ-29510-6.2.3.2.3.1-060"]
def supiTargets : List String :=
  ["PCF", "CHF", "AUSF", "BSF", "UDM", "TSCTSF", "NSSAAF", "UDR", "P-CSCF"]

/-- With "subscription based routing to a target core network" in the HPLMN, and when roaming, the
consumer sends `supi` and/or `routing-indicator` if it has them. -/
@[req "REQ-29510-6.2.3.2.3.1-061" "REQ-29510-6.2.3.2.3.1-062"
  "REQ-29510-6.2.3.2.3.1-072" "REQ-29510-6.2.3.2.3.1-073"]
def routingIdentityRequired (roaming routingFeature supiKnown indicatorKnown sendSupi
    sendIndicator : Bool) : Bool :=
  !((roaming || routingFeature) && (supiKnown || indicatorKnown)) || sendSupi || sendIndicator

@[req "REQ-29510-6.2.3.2.3.1-063" "REQ-29510-6.2.3.2.3.1-064"]
def pgwParams : List R :=
  [permitted "pgw" .always ["FQDN of the PGW of the combined SMF/PGW-C"],
   permitted "pgw-ip" .always ["IP address of the PGW of the combined SMF/PGW-C"]]

@[req "REQ-29510-6.2.3.2.3.1-065" "REQ-29510-6.2.3.2.3.1-066"]
def gpsiTargets : List String := ["CHF", "PCF", "BSF", "UDM", "TSCTSF", "UDR", "P-CSCF"]

@[req "REQ-29510-6.2.3.2.3.1-067" "REQ-29510-6.2.3.2.3.1-068"]
def externalGroupTargets : List String := ["UDM", "UDR", "HSS", "TSCTSF"]

@[req "REQ-29510-6.2.3.2.3.1-069" "REQ-29510-6.2.3.2.3.1-070"]
def pfdDataTargets : List String := ["NEF"]

/-- A NEF qualifies if it serves at least one of the applications or application functions of
`pfd-data`. -/
@[req "REQ-29510-6.2.3.2.3.1-071"]
def providesPfd (apps afs : List String) (requested : Option (List String × List String)) : Bool :=
  requested.all fun r => supportsAny apps r.1 || supportsAny afs r.2

theorem providesPfd_isFilter {α : Type} (apps afs : α → List String) (l : List α) :
    IsFilter l (fun r => l.filter fun c => providesPfd (apps c) (afs c) r) :=
  IsFilter.of_all (fun (r : List String × List String) c =>
    supportsAny (apps c) r.1 || supportsAny (afs c) r.2) l

@[req "REQ-29510-6.2.3.2.3.1-074" "REQ-29510-6.2.3.2.3.1-075"]
def dnaiTargets : List String := ["UPF", "SMF", "EASDF", "NEF"]

@[req "REQ-29510-6.2.3.2.3.1-076" "REQ-29510-6.2.3.2.3.1-077" "REQ-29510-6.2.3.2.3.1-078"]
def chfSupportedPlmn : R :=
  permitted "chf-supported-plmn" (.is "target CHF") ["PLMN ID supported per TS 32.255 5.1.9.2"]

/-! ## Locality -/

/-- Matching profiles come first; the NRF may add others, with a lower priority (a larger value). -/
@[req "REQ-29510-6.2.3.2.3.1-079" "REQ-29510-6.2.3.2.3.1-080"
  "REQ-29510-6.2.3.2.3.1-081" "REQ-29510-6.2.3.2.3.1-082"]
def localityRank (preferred locality : String) (operatorOffset : Nat) : Nat :=
  if locality == preferred then operatorOffset else operatorOffset + 1

theorem localityRank_prefers (p l : String) (o : Nat) (h : (l == p) = false) :
    localityRank p p o < localityRank p l o := by
  simp [localityRank, h]

/-- `ext-preferred-locality`: descriptions ranked `1` (highest) to `n`; a profile takes the best rank
it matches, unmatched ones `n + 1`. -/
@[req "REQ-29510-6.2.3.2.3.1-083" "REQ-29510-6.2.3.2.3.1-084" "REQ-29510-6.2.3.2.3.1-086"]
def extLocalityRank {L : Type} (ranked : List L) (matchesDesc : L → Bool) : Nat :=
  (ranked.findIdx matchesDesc) + 1

@[req "REQ-29510-6.2.3.2.3.1-085" "REQ-29510-6.2.3.2.3.1-087" "REQ-29510-6.2.3.2.3.1-088"]
theorem extLocalityRank_unmatched {L : Type} (ranked : List L) (m : L → Bool)
    (h : ∀ x ∈ ranked, m x = false) : extLocalityRank ranked m = ranked.length + 1 := by
  simp [extLocalityRank, List.findIdx_eq_length_of_false h]

@[req "REQ-29510-6.2.3.2.3.1-089"]
def accessTypeParam (supported : Option (List String)) (required : String) : Bool :=
  (supported.map (·.contains required)).getD true

/-! ## Features -/

@[req "REQ-29510-6.2.3.2.3.1-090" "REQ-29510-6.2.3.2.3.1-091"]
def supportedFeaturesParam (serviceNames : Option (List String)) : Bool :=
  (serviceNames.map (·.length == 1)).getD false

/-- One entry of `required-features` per service name, `"0"` when none is required. -/
@[req "REQ-29510-6.2.3.2.3.1-092" "REQ-29510-6.2.3.2.3.1-093"
  "REQ-29510-6.2.3.2.3.1-094" "REQ-29510-6.2.3.2.3.1-095"]
def requiredFeatures (names : List String) (needed : String → Option String) : List String :=
  names.map fun n => (needed n).getD "0"

theorem requiredFeatures_length (n : List String) (f : String → Option String) :
    (requiredFeatures n f).length = n.length := by simp [requiredFeatures]

/-- The longest prefix of the profiles that fits the maximum content size. -/
def takeWithin {α : Type} (size : α → Nat) : Nat → List α → List α
  | _, [] => []
  | budget, a :: t => if size a ≤ budget then a :: takeWithin size (budget - size a) t else []

@[req "REQ-29510-6.2.3.2.3.1-096" "REQ-29510-6.2.3.2.3.1-097"]
def limitPayload {α : Type} := @takeWithin α

theorem limitPayload_fits {α : Type} (size : α → Nat) (b : Nat) (l : List α) :
    ((limitPayload size b l).map size).sum ≤ b := by
  induction l generalizing b with
  | nil => simp [limitPayload, takeWithin]
  | cons a t ih =>
    simp only [limitPayload, takeWithin]
    split
    · have := ih (b - size a)
      simp only [limitPayload] at this
      simp only [List.map_cons, List.sum_cons]
      omega
    · simp

@[req "REQ-29510-6.2.3.2.3.1-098" "REQ-29510-6.2.3.2.3.1-099"
  "REQ-29510-6.2.3.2.3.1-100" "REQ-29510-6.2.3.2.3.1-101"]
def supportsAllEvents (supported requested : List String) : Bool := supportsAll supported requested

/-! ## Location management -/

@[req "REQ-29510-6.2.3.2.3.1-102"]
def clientTypeTargets : List String := ["LMF", "GMLC"]

/-- Instances dedicated to the client type are preferred; others may be returned if there is
none. -/
@[req "REQ-29510-6.2.3.2.3.1-103"]
def clientTypeSelect {α : Type} (dedicated : α → Bool) := preferOrAll dedicated

@[req "REQ-29510-6.2.3.2.3.1-104" "REQ-29510-6.2.3.2.3.1-105" "REQ-29510-6.2.3.2.3.1-106"]
def lmfParams : List R :=
  [permitted "lmf-id" (.is "target LMF") ["LMF identification"],
   permitted "an-node-type" (.is "target LMF") ["AN node type to support"],
   permitted "rat-type" (.is "target LMF") ["RAT type to support"]]

@[req "REQ-29510-6.2.3.2.3.1-107" "REQ-29510-6.2.3.2.3.1-108" "REQ-29510-6.2.3.2.3.1-109"]
def targetSnpn : R :=
  shall "target-snpn" (.is "services of a specific SNPN or SNPN Credentials Holder")
    ["PLMN ID and NID of the target"]

@[req "REQ-29510-6.2.3.2.3.1-110" "REQ-29510-6.2.3.2.3.1-111"]
def afEeData : R :=
  permitted "af-ee-data" (.is "target NEF") ["application events, AF and application identifiers"]

/-! ## Collocated UPFs -/

/-- UPFs collocated with the access gateway if any, else (with `Query-UPF-Selection-N3GPP`) the
ones that prefer it. -/
def upfForGateway {α : Type} (collocated preferred : α → Bool) (feature : Bool) (upfs : List α) :
    List α :=
  if upfs.any collocated then upfs.filter collocated
  else if feature then upfs.filter preferred else upfs

@[req "REQ-29510-6.2.3.2.3.1-112" "REQ-29510-6.2.3.2.3.1-113" "REQ-29510-6.2.3.2.3.1-114"]
def upfForWagf {α : Type} := @upfForGateway α
@[req "REQ-29510-6.2.3.2.3.1-115" "REQ-29510-6.2.3.2.3.1-116" "REQ-29510-6.2.3.2.3.1-117"]
def upfForTngf {α : Type} := @upfForGateway α
@[req "REQ-29510-6.2.3.2.3.1-118" "REQ-29510-6.2.3.2.3.1-119" "REQ-29510-6.2.3.2.3.1-120"]
def upfForTwif {α : Type} := @upfForGateway α

@[req "REQ-29510-6.2.3.2.3.1-121"]
def epdgInfoParam : R := permitted "upf-select-epdg-info" .always ["ePDG identifiers of S2b-u"]

/-! ## Sets, TAI, notification types, serving scope -/

@[req "REQ-29510-6.2.3.2.3.1-122" "REQ-29510-6.2.3.2.3.1-123"]
def setParams : List R :=
  [permitted "target-nf-set-id" .always ["NF Set ID (TS 23.003 28.12)"],
   permitted "target-nf-service-set-id" .always ["NF Service Set ID (TS 23.003 28.13)"]]

/-- With both set identifiers: the instances of the requested service set, then equivalent ones. -/
@[req "REQ-29510-6.2.3.2.3.1-124"]
def serviceSetFirst {α : Type} (inSet : α → Bool) := preferFirst inSet

@[req "REQ-29510-6.2.3.2.3.1-125"]
def preferTai {α : Type} (servesTai : α → Bool) := preferOrAll servesTai

@[req "REQ-29510-6.2.3.2.3.1-126" "REQ-29510-6.2.3.2.3.1-127" "REQ-29510-6.2.3.2.3.1-128"]
def nefAndPreferredParams : List R :=
  [permitted "nef-id" (.is "target NEF") ["NEF ID"],
   permitted "preferred-nf-instances" .always ["preferred candidate NF instance IDs"]]

/-- The profiles keep all their default notification subscriptions, among them the requested
one. -/
@[req "REQ-29510-6.2.3.2.3.1-129" "REQ-29510-6.2.3.2.3.1-130"]
def registersNotification {S : Type} (kind : S → String) (subscriptions : List S)
    (requested : String) : Bool :=
  subscriptions.any fun s => kind s == requested

@[req "REQ-29510-6.2.3.2.3.1-131" "REQ-29510-6.2.3.2.3.1-132" "REQ-29510-6.2.3.2.3.1-133"]
def n1MsgClass : R :=
  permitted "n1-msg-class" (.is "notification-type N1_MESSAGES") ["N1 message class"]

@[req "REQ-29510-6.2.3.2.3.1-134" "REQ-29510-6.2.3.2.3.1-135" "REQ-29510-6.2.3.2.3.1-136"]
def n2InfoClass : R :=
  permitted "n2-info-class" (.is "notification-type N2_INFORMATION") ["N2 information class"]

@[req "REQ-29510-6.2.3.2.3.1-137" "REQ-29510-6.2.3.2.3.1-138"]
def servesAllAreas (areas requested : List String) : Bool := supportsAll areas requested

@[req "REQ-29510-6.2.3.2.3.1-139"]
def preferServingScope {α : Type} (servesScope : α → Bool) := preferOrAll servesScope

/-! ## IMS identities and groups -/

@[req "REQ-29510-6.2.3.2.3.1-140" "REQ-29510-6.2.3.2.3.1-141"]
def imsDomainTargets : List String := ["DCSF"]
@[req "REQ-29510-6.2.3.2.3.1-142" "REQ-29510-6.2.3.2.3.1-143"
  "REQ-29510-6.2.3.2.3.1-144" "REQ-29510-6.2.3.2.3.1-145"]
def imsiAndImpiTargets : List String := ["HSS", "DCSF"]
@[req "REQ-29510-6.2.3.2.3.1-146" "REQ-29510-6.2.3.2.3.1-147"
  "REQ-29510-6.2.3.2.3.1-148" "REQ-29510-6.2.3.2.3.1-149"]
def impuAndMsisdnTargets : List String := ["HSS", "DCSF"]
@[req "REQ-29510-6.2.3.2.3.1-150" "REQ-29510-6.2.3.2.3.1-151"]
def internalGroupTargets : List String := ["UDM", "NSSAAF", "TSCTSF"]

/-! ## API versions, transport, SCP reachability -/

@[req "REQ-29510-6.2.3.2.3.1-152"]
def preferApiVersions {α : Type} (matching : α → Bool) := preferOrAll matching

/-- The comparison operators of `preferred-api-versions`. -/
inductive VersionOp where
  | eq | gt | ge | lt | le | caret
  deriving DecidableEq, Repr

/-- Versions as (major, minor, patch), compared lexicographically; `^` accepts the same major and
a version not older. -/
@[req "REQ-29510-6.2.3.2.3.1-153"]
def versionMatches (op : VersionOp) (version wanted : Nat × Nat × Nat) : Bool :=
  let key (v : Nat × Nat × Nat) := [v.1, v.2.1, v.2.2]
  match op with
  | .eq => version == wanted
  | .gt => decide (key wanted < key version)
  | .ge => !decide (key version < key wanted)
  | .lt => decide (key version < key wanted)
  | .le => !decide (key wanted < key version)
  | .caret => version.1 == wanted.1 && !decide (key version < key wanted)

#guard versionMatches .caret (1, 2, 0) (1, 1, 0) && !versionMatches .caret (2, 0, 0) (1, 1, 0)

@[req "REQ-29510-6.2.3.2.3.1-154"]
def redundantTransportInSlices {S : Type} [BEq S] (redundantSlices requested : List S) : Bool :=
  requested.isEmpty || supportsAny redundantSlices requested

@[req "REQ-29510-6.2.3.2.3.1-155" "REQ-29510-6.2.3.2.3.1-156"]
def inAllScpDomains (domains requested : List String) : Bool := supportsAll domains requested

/-- Addresses and identifiers that the SCP (or SEPP) has to reach. -/
@[req "REQ-29510-6.2.3.2.3.1-157" "REQ-29510-6.2.3.2.3.1-158"
  "REQ-29510-6.2.3.2.3.1-159" "REQ-29510-6.2.3.2.3.1-160"]
def scpAddressParams : List R :=
  [permitted "address-domain" (.is "target SCP") ["address domain reachable through the SCP"],
   permitted "ipv4-addr" (.is "target SCP") ["IPv4 address reachable through the SCP"]]

@[req "REQ-29510-6.2.3.2.3.1-161" "REQ-29510-6.2.3.2.3.1-162"
  "REQ-29510-6.2.3.2.3.1-163" "REQ-29510-6.2.3.2.3.1-164"]
def scpPrefixAndSetParams : List R :=
  [permitted "ipv6-prefix" (.is "target SCP") ["IPv6 prefix reachable through the SCP"],
   permitted "served-nf-set-id" (.is "target SCP") ["NF Set ID reachable through the SCP"]]

@[req "REQ-29510-6.2.3.2.3.1-165" "REQ-29510-6.2.3.2.3.1-166"
  "REQ-29510-6.2.3.2.3.1-167" "REQ-29510-6.2.3.2.3.1-168"]
def remoteNetworkParams : List R :=
  [permitted "remote-plmn-id" (.is "target SCP or SEPP") ["remote PLMN ID"],
   permitted "remote-snpn-id" (.is "target SCP or SEPP") ["remote SNPN ID"]]

@[req "REQ-29510-6.2.3.2.3.1-169"]
def dataForwardingTargets : List String := ["UPF"]

@[req "REQ-29510-6.2.3.2.3.1-170"]
def preferFullPlmn {α : Type} (fullPlmn : α → Bool) := preferOrAll fullPlmn

@[req "REQ-29510-6.2.3.2.3.1-171" "REQ-29510-6.2.3.2.3.1-172"]
def requesterFeatures : R :=
  shall "requester-features" (.is "requester supports one of the listed features")

@[req "REQ-29510-6.2.3.2.3.1-173" "REQ-29510-6.2.3.2.3.1-174"]
def udsfParams : List R :=
  [permitted "realm-id" (.is "target UDSF") ["realm id"],
   permitted "storage-id" (.has "realm-id") ["storage id of the realm"]]

@[req "REQ-29510-6.2.3.2.3.1-175" "REQ-29510-6.2.3.2.3.1-176"]
def vsmfIsmfTargets : List String := ["SMF"]

@[req "REQ-29510-6.2.3.2.3.1-177" "REQ-29510-6.2.3.2.3.1-178"]
def nrfDiscUri : R :=
  shall "nrf-disc-uri" (.is "profile held by another NRF") ["NFDiscovery API URI of that NRF"]

/-! ## Vendor specific features -/

/-- Profiles supporting all preferred features come first, then those with one; the others stay. -/
@[req "REQ-29510-6.2.3.2.3.1-179"]
def rankVendorFeatures (offered preferred : List String) : Nat :=
  if supportsAll offered preferred then 0 else if supportsAny offered preferred then 1 else 2

@[req "REQ-29510-6.2.3.2.3.1-180"]
def vendorKey := Profile.smiKey
@[req "REQ-29510-6.2.3.2.3.1-181"]
def vendorEntries {F : Type} := @Profile.vendorFeatures F

/-- The returned profile lists all its vendor specific features. -/
@[req "REQ-29510-6.2.3.2.3.1-182"]
def returnedVendorFeatures {F : Type} (all : List F) : List F := all

@[req "REQ-29510-6.2.3.2.3.1-183" "REQ-29510-6.2.3.2.3.1-184"]
def preferNfVendorFeatures {α : Type} (supportsPreferred : α → Bool) :=
  preferFirst supportsPreferred

@[req "REQ-29510-6.2.3.2.3.1-185"]
def nfVendorEntries {F : Type} := @Profile.vendorFeatures F
@[req "REQ-29510-6.2.3.2.3.1-186"]
def returnedNfVendorFeatures {F : Type} := @returnedVendorFeatures F

/-! ## Keys, analytics, data collection -/

/-- `home-pub-key-id` is only used together with `routing-indicator`. -/
@[req "REQ-29510-6.2.3.2.3.1-187" "REQ-29510-6.2.3.2.3.1-188"]
def homePubKeyId : R := permitted "home-pub-key-id" (.has "routing-indicator")

def homePubKeyOk (keyId indicator : Bool) : Bool := !keyId || indicator

@[req "REQ-29510-6.2.3.2.3.1-189" "REQ-29510-6.2.3.2.3.1-190"]
def analyticsIndTargets : List String := ["NWDAF"]

@[req "REQ-29510-6.2.3.2.3.1-191" "REQ-29510-6.2.3.2.3.1-192"
  "REQ-29510-6.2.3.2.3.1-193" "REQ-29510-6.2.3.2.3.1-194"]
def servingTargets : List String := ["DCCF", "NWDAF", "MFAF"]

@[req "REQ-29510-6.2.3.2.3.1-195" "REQ-29510-6.2.3.2.3.1-196"]
def supportsSomeAnalytics {I : Type} [BEq I] (offered : List I) (requested : Option (List I)) :
    Bool :=
  requested.all (supportsAny offered ·)

/-! ## MBS sessions -/

/-- An MB-SMF profile: the sessions it serves, with their area sessions. -/
structure MbSmf where
  /-- MBS session identifiers with the area session identifiers served. -/
  sessions : List (String × List Nat)
  deriving Repr

/-- The MB-SMFs serving at least one requested session (and the area session when given); none
gives an empty result. -/
@[req "REQ-29510-6.2.3.2.3.1-197" "REQ-29510-6.2.3.2.3.1-198"
  "REQ-29510-6.2.3.2.3.1-199" "REQ-29510-6.2.3.2.3.1-200"]
def servesSession (m : MbSmf) (ids : List String) (area : Option Nat) : Bool :=
  m.sessions.any fun s => ids.contains s.1 && (area.map (s.2.contains ·)).getD true

@[req "REQ-29510-6.2.3.2.3.1-201" "REQ-29510-6.2.3.2.3.1-202"
  "REQ-29510-6.2.3.2.3.1-205" "REQ-29510-6.2.3.2.3.1-206"]
def findMbSmf (ids : Option (List String)) (area : Option Nat) (smfs : List MbSmf) : List MbSmf :=
  smfs.filter fun m => ids.all (servesSession m · area)

theorem findMbSmf_sound (ids : List String) (a : Option Nat) (l : List MbSmf) (m : MbSmf)
    (h : m ∈ findMbSmf (some ids) a l) : servesSession m ids a = true := (List.mem_filter.mp h).2

theorem findMbSmf_isFilter (a : Option Nat) (l : List MbSmf) : IsFilter l (findMbSmf · a l) :=
  IsFilter.of_all (fun ids m => servesSession m ids a) l

/-- `area-session-id` needs exactly one MBS session identifier. -/
@[req "REQ-29510-6.2.3.2.3.1-203" "REQ-29510-6.2.3.2.3.1-204"]
def areaSessionAllowed (target : String) (ids : List String) : Bool :=
  target == "MB-SMF" && ids.length == 1

/-! ## GMLC, EASDF, TAI lists -/

@[req "REQ-29510-6.2.3.2.3.1-207" "REQ-29510-6.2.3.2.3.1-208"]
def gmlcNumber : R := permitted "gmlc-number" (.is "target GMLC") ["GMLC number to support"]

@[req "REQ-29510-6.2.3.2.3.1-209" "REQ-29510-6.2.3.2.3.1-210"]
def upfN6Ip : R := permitted "upf-n6-ip" (.is "target EASDF") ["N6 IP address of the PSA UPF"]

@[req "REQ-29510-6.2.3.2.3.1-211" "REQ-29510-6.2.3.2.3.1-212"]
def servesAllTais {T : Type} [BEq T] (served requested : List T) : Bool :=
  supportsAll served requested

@[req "REQ-29510-6.2.3.2.3.1-213"]
def taiListTargets : List String := ["NEF", "MB-SMF", "AMF", "NWDAF", "DCCF", "MFAF"]

@[req "REQ-29510-6.2.3.2.3.1-214" "REQ-29510-6.2.3.2.3.1-215"]
def nfTaiListInd : R := permitted "nf-tai-list-ind" (.has "tai-list") ["true"]

/-! ## Preference precedence -/

/-- Candidates that only match some preferences are ordered by the precedence of the preferences:
the candidate matching the first differing preference wins. -/
@[req "REQ-29510-6.2.3.2.3.1-216" "REQ-29510-6.2.3.2.3.1-217" "REQ-29510-6.2.3.2.3.1-218"]
def preferredBy {α : Type} (precedence : List (α → Bool)) (a b : α) : Bool :=
  match precedence with
  | [] => false
  | p :: rest => if p a == p b then preferredBy rest a b else p a

theorem preferredBy_irrefl {α : Type} (ps : List (α → Bool)) (a : α) : preferredBy ps a a = false := by
  induction ps with
  | nil => rfl
  | cons p t ih => simp [preferredBy, ih]

@[req "REQ-29510-6.2.3.2.3.1-219"]
def precedenceEligible (name : String) : Bool :=
  "preferred-".isPrefixOf name || "ext-preferred-".isPrefixOf name

#guard precedenceEligible "preferred-tai" && !precedenceEligible "tai-list"

/-! ## Boolean indications -/

/-- `multi-mem-af-sess-qos-ind`, `member-ue-sel-assist-ind` and `uas-nf-functionality-ind` are for
NEF; when present they are `true`. -/
@[req "REQ-29510-6.2.3.2.3.1-220" "REQ-29510-6.2.3.2.3.1-221" "REQ-29510-6.2.3.2.3.1-222"]
def nefQosIndications : List R :=
  [holds "multi-mem-af-sess-qos-ind" ["true"], permitted "uas-nf-functionality-ind" (.is "target NEF")]

@[req "REQ-29510-6.2.3.2.3.1-223" "REQ-29510-6.2.3.2.3.1-224"]
def memberUeSelAssistInd : R := holds "member-ue-sel-assist-ind" ["true"]

@[req "REQ-29510-6.2.3.2.3.1-225"]
def allV2xCapabilities (supported requested : List String) : Bool := supportsAll supported requested
@[req "REQ-29510-6.2.3.2.3.1-226"]
def allProseCapabilities := allV2xCapabilities

@[req "REQ-29510-6.2.3.2.3.1-227"]
def targetHni : R := permitted "target-hni" .always ["Home Network Identifier"]

/-- `target-nw-resolution` set to true makes the NRF find the target PLMN from the MSISDN in
`gpsi` (TS 23.540); false is ignored. -/
@[req "REQ-29510-6.2.3.2.3.1-228" "REQ-29510-6.2.3.2.3.1-229"]
def targetByMsisdn {P : Type} (resolution : Option Bool) (plmnOf : String → Option P)
    (gpsi : String) : Option P :=
  if flag resolution then plmnOf gpsi else none

/-! ## Exclusions -/

/-- Instances, service instances, service sets and NF sets listed for exclusion are not
returned. -/
def exclude {α : Type} (id : α → String) (excluded : List String) (l : List α) : List α :=
  l.filter fun x => !excluded.contains (id x)

@[req "REQ-29510-6.2.3.2.3.1-230" "REQ-29510-6.2.3.2.3.1-231"]
def excludeInstances {α : Type} := @exclude α
@[req "REQ-29510-6.2.3.2.3.1-232" "REQ-29510-6.2.3.2.3.1-233"]
def excludeSets {α : Type} := @exclude α

theorem exclude_not_returned {α : Type} (id : α → String) (ex : List String) (l : List α) (x : α)
    (h : x ∈ exclude id ex l) : id x ∉ ex := by
  simpa using (List.mem_filter.mp h).2

/-- NWDAFs whose supported delay is at most the preferred one come first. -/
@[req "REQ-29510-6.2.3.2.3.1-234" "REQ-29510-6.2.3.2.3.1-235" "REQ-29510-6.2.3.2.3.1-236"]
def preferDelay {α : Type} (delay : α → Nat) (preferred : Nat) :=
  preferOrAll fun x => delay x ≤ preferred

/-! ## NSACF, complete profile, SEPP -/

@[req "REQ-29510-6.2.3.2.3.1-237"]
def highLatencyCom : R := holds "high-latency-com" ["true"]

@[req "REQ-29510-6.2.3.2.3.1-238" "REQ-29510-6.2.3.2.3.1-239"]
def nsacSai : R := permitted "nsac-sai" (.is "target NSACF") ["NSAC service area"]

@[req "REQ-29510-6.2.3.2.3.1-240"]
def nsacSaiRoaming : R := holds "nsac-sai" ["ENTIRE_PLMN"] (.is "discovering the HPLMN NSACF")

@[req "REQ-29510-6.2.3.2.3.1-241" "REQ-29510-6.2.3.2.3.1-242"]
def completeProfile : R := holds "complete-profile" ["true"]

@[req "REQ-29510-6.2.3.2.3.1-243" "REQ-29510-6.2.3.2.3.1-244"]
def n32PurposesParam : R := permitted "n32-purposes" (.is "target SEPP") ["requested N32 purposes"]

@[req "REQ-29510-6.2.3.2.3.1-245"]
def seppSupportsSome (supported : List String) (requested : Option (List String)) : Bool :=
  requested.all (supportsAny supported ·)

@[req "REQ-29510-6.2.3.2.3.1-246"]
def prioritizeFeatures {α : Type} (supportsPreferred : α → Bool) := preferFirst supportsPreferred

/-! ## Remote PLMN for roaming -/

@[req "REQ-29510-6.2.3.2.3.1-247" "REQ-29510-6.2.3.2.3.1-248"]
def remotePlmnRoaming : R :=
  permitted "remote-plmn-id-roaming" (.is "target SMSF or SMF") ["remote PLMN to serve"]

/-- Order of preference of an SMSF or of an SMF for an LBO PDU session: those listing the remote
PLMN first, then those that serve roaming UEs without a list, then the rest. -/
@[req "REQ-29510-6.2.3.2.3.1-249" "REQ-29510-6.2.3.2.3.1-250"]
def roamingRank {P : Type} [BEq P] (ranges : Option (List P)) (servesRoaming : Bool) (plmn : P) :
    Nat :=
  match ranges with
  | some l => if l.contains plmn then 0 else 2
  | none => if servesRoaming then 1 else 2

/-! ## LMF and trusted AF -/

@[req "REQ-29510-6.2.3.2.3.1-251" "REQ-29510-6.2.3.2.3.1-252"
  "REQ-29510-6.2.3.2.3.1-253" "REQ-29510-6.2.3.2.3.1-254"]
def lmfPruRules : List R :=
  [permitted "pru-tai" (.is "target LMF"), permitted "pru-support-ind" (.is "target LMF"),
   holds "preferred-up-positioning-ind" ["true"]]

@[req "REQ-29510-6.2.3.2.3.1-255"]
def afData : R := permitted "af-data" .always ["event supported by the trusted AF"]

@[req "REQ-29510-6.2.3.2.3.1-256" "REQ-29510-6.2.3.2.3.1-257"
  "REQ-29510-6.2.3.2.3.1-258" "REQ-29510-6.2.3.2.3.1-259"]
def trueOnlyAnalyticsAndAdrf : List R :=
  [holds "ml-accuracy-checking-ind" ["true"], holds "analytics-accuracy-checking-ind" ["true"],
   holds "ml-model-storage-ind" ["true"], holds "data-storage-ind" ["true"]]

@[req "REQ-29510-6.2.3.2.3.1-260" "REQ-29510-6.2.3.2.3.1-261" "REQ-29510-6.2.3.2.3.1-262"]
def relocationAndRoamingInd : List R :=
  [holds "data-subscription-relocation-support-ind" ["true"], holds "roaming-exchange-ind" ["true"],
   permitted "roaming-exchange-ind" (.is "target NWDAF")]

@[req "REQ-29510-6.2.3.2.3.1-263" "REQ-29510-6.2.3.2.3.1-264"]
def allMediaCapabilities (served requested : List String) : Bool := supportsAll served requested

@[req "REQ-29510-6.2.3.2.3.1-265" "REQ-29510-6.2.3.2.3.1-266"]
def a2xParams : List R := [holds "a2x-support-ind" ["true"],
  permitted "a2x-capability" (.is "target PCF")]

def allA2xCapabilities := allV2xCapabilities

@[req "REQ-29510-6.2.3.2.3.1-267" "REQ-29510-6.2.3.2.3.1-268"
  "REQ-29510-6.2.3.2.3.1-269" "REQ-29510-6.2.3.2.3.1-270"]
def trueOnlyMisc : List R :=
  [holds "ranging-sl-pos-support-ind" ["true"], holds "complete-search-result" ["true"],
   holds "ursp-delivery-eps-support-ind" ["true"]]

#guard !valid trueOnlyMisc (ctx []) (msg [("complete-search-result", "false")])

/-! ## DNS security and indirect communication -/

/-- EASDFs supporting one of the protocols; if no profile with the IE matches, those without
it. Without `dns-sec-protoc` every candidate stays. -/
@[req "REQ-29510-6.2.3.2.3.1-271" "REQ-29510-6.2.3.2.3.1-272"
  "REQ-29510-6.2.3.2.3.1-273" "REQ-29510-6.2.3.2.3.1-274"]
def dnsSecurityFilter {α : Type} (protocols : α → Option (List String))
    (requested : Option (List String)) (l : List α) : List α :=
  match requested with
  | none => l
  | some r =>
    let hits := l.filter fun x => ((protocols x).map fun p => supportsAny p r).getD false
    if hits.isEmpty then l.filter fun x => (protocols x).isNone else hits

theorem dnsSecurity_isFilter {α : Type} (protocols : α → Option (List String)) (l : List α) :
    IsFilter l (dnsSecurityFilter protocols · l) := by
  refine ⟨rfl, fun r => ?_⟩
  unfold dnsSecurityFilter
  dsimp only
  split <;> exact List.filter_sublist

@[req "REQ-29510-6.2.3.2.3.1-275" "REQ-29510-6.2.3.2.3.1-276" "REQ-29510-6.2.3.2.3.1-277"]
def indComWithDelDisc : R :=
  holds "ind-com-with-del-disc" ["true"] (.is "requester is NRF or SCP")

@[req "REQ-29510-6.2.3.2.3.1-278" "REQ-29510-6.2.3.2.3.1-279" "REQ-29510-6.2.3.2.3.1-280"]
def indComWoDelDisc : R := holds "ind-com-wo-del-disc" ["true"] (.is "requester is NRF or SCP")

@[req "REQ-29510-6.2.3.2.3.1-281" "REQ-29510-6.2.3.2.3.1-282" "REQ-29510-6.2.3.2.3.1-283"]
def vendorIdFilter (ids : Option (List String)) (vendor : String) : Bool :=
  ids.all (·.contains vendor)

theorem vendorIds_isFilter {α : Type} (vendor : α → String) (l : List α) :
    IsFilter l (fun ids => l.filter fun c => vendorIdFilter ids (vendor c)) :=
  IsFilter.of_all (fun (ids : List String) c => ids.contains (vendor c)) l

/-! ## UPF capabilities -/

@[req "REQ-29510-6.2.3.2.3.1-284" "REQ-29510-6.2.3.2.3.1-285"]
def upfOperatorCapabilities (supported required : List String) : Bool :=
  supportsAll supported required
@[req "REQ-29510-6.2.3.2.3.1-286" "REQ-29510-6.2.3.2.3.1-287"]
def preferOperatorCapabilities {α : Type} (matching : α → Bool) := preferFirst matching
@[req "REQ-29510-6.2.3.2.3.1-288" "REQ-29510-6.2.3.2.3.1-289"]
def upfPacketInspection := upfOperatorCapabilities
@[req "REQ-29510-6.2.3.2.3.1-290" "REQ-29510-6.2.3.2.3.1-291"]
def preferPacketInspection {α : Type} (matching : α → Bool) := preferFirst matching

@[req "REQ-29510-6.2.3.2.3.1-292" "REQ-29510-6.2.3.2.3.1-293" "REQ-29510-6.2.3.2.3.1-294"]
def supportServingPlmn {P : Type} [BEq P] (served : List P) (serving : P) : Bool :=
  served.contains serving

@[req "REQ-29510-6.2.3.2.3.1-295" "REQ-29510-6.2.3.2.3.1-296"]
def serves2g3gArea (areas : List String) (area : String) : Bool := areas.contains area

/-! ## Vertical federated learning -/

/-- The VFL role of a candidate. -/
inductive Vfl where
  | server | client | serverAndClient
  deriving DecidableEq, Repr

/-- A request for a server or a client also considers candidates that are both. -/
@[req "REQ-29510-6.2.3.2.3.1-297" "REQ-29510-6.2.3.2.3.1-298" "REQ-29510-6.2.3.2.3.1-299"]
def vflRoleMatches (wanted offered : Vfl) : Bool := offered == wanted || offered == .serverAndClient

/-- With `featureIds` the returned clients together support all requested features. -/
@[req "REQ-29510-6.2.3.2.3.1-300" "REQ-29510-6.2.3.2.3.1-301" "REQ-29510-6.2.3.2.3.1-302"]
def coversFeatures (clients : List (List Nat)) (requested : List Nat) : Bool :=
  requested.all fun f => clients.any (·.contains f)

@[req "REQ-29510-6.2.3.2.3.1-303"]
def contributingClients (clients : List (List Nat)) (requested : Option (List Nat)) :
    List (List Nat) :=
  clients.filter fun c => requested.all (supportsAny c ·)

#guard contributingClients [[1], [2], [3], [4], [1, 2]] (some [1, 2]) == [[1], [2], [1, 2]]
#guard contributingClients [[1], [2]] none == [[1], [2]]

theorem contributingClients_isFilter (clients : List (List Nat)) :
    IsFilter clients (contributingClients clients) :=
  IsFilter.of_all (fun r c => supportsAny c r) clients

theorem contributingClients_cover (clients : List (List Nat)) (req : List Nat)
    (h : coversFeatures clients req = true) :
    coversFeatures (contributingClients clients (some req)) req = true := by
  simp only [coversFeatures, List.all_eq_true, List.any_eq_true] at h ⊢
  intro f hf
  obtain ⟨c, hc, hfc⟩ := h f hf
  refine ⟨c, List.mem_filter.mpr ⟨hc, ?_⟩, hfc⟩
  simp only [Option.all_some, supportsAny, List.any_eq_true]
  exact ⟨f, hf, hfc⟩

/-! ## Local offloading, AIML, PRA, AIoT -/

@[req "REQ-29510-6.2.3.2.3.1-304" "REQ-29510-6.2.3.2.3.1-305"]
def lomTai {T : Type} [BEq T] (served : List T) (requested : Option (List T)) : Bool :=
  requested.all (supportsAny served ·)

@[req "REQ-29510-6.2.3.2.3.1-306" "REQ-29510-6.2.3.2.3.1-307"]
def aimlPositioningInd : R := holds "aiml-positioning-ind" ["true"]

@[req "REQ-29510-6.2.3.2.3.1-308" "REQ-29510-6.2.3.2.3.1-309"]
def supportsSomePra (supported : List String) (requested : Option (List String)) : Bool :=
  requested.all (supportsAny supported ·)

/-- The "at least one of" parameters restrict the candidates only when present: analytics
information, N32 purposes, offloading TAIs and PRA identifiers. -/
theorem supportsSome_isFilter {α I : Type} [BEq I] (offered : α → List I) (l : List α) :
    IsFilter l (fun r => l.filter fun c => r.all (supportsAny (offered c) ·)) :=
  IsFilter.of_all (fun r c => supportsAny (offered c) r) l

@[req "REQ-29510-6.2.3.2.3.1-310"]
def praValueOk := Info.praIdOk

@[req "REQ-29510-6.2.3.2.3.1-311"]
def aiotDevice (served : List String) (device : String) : Bool := served.contains device

/-! ## UE IP address, unsupported parameters, combination -/

/-- With `ip-domain` the private ranges of that domain are searched, else the UE address ranges. -/
@[req "REQ-29510-6.2.3.2.3.1-312" "REQ-29510-6.2.3.2.3.1-313"]
def upfServesAddress (ipDomain : Option String) (privateRanges : String → Nat → Bool)
    (ranges : Nat → Bool) (address : Nat) : Bool :=
  match ipDomain with
  | some d => privateRanges d address
  | none => ranges address

/-- Unsupported parameters are ignored; the others all have to match. -/
@[req "REQ-29510-6.2.3.2.3.1-314" "REQ-29510-6.2.3.2.3.1-315"]
def matchQuery {α : Type} (supported : List String) (query : List (String × (α → Bool)))
    (candidate : α) : Bool :=
  (query.filter fun q => supported.contains q.1).all fun q => q.2 candidate

/-- Omitting every parameter keeps every candidate, and one more parameter only restricts. -/
theorem matchQuery_nil {α : Type} (s : List String) (c : α) : matchQuery s [] c = true := rfl

theorem matchQuery_narrows {α : Type} (s : List String) (n : String) (f : α → Bool)
    (q : List (String × (α → Bool))) (c : α) (h : matchQuery s ((n, f) :: q) c = true) :
    matchQuery s q c = true := by
  simp only [matchQuery, List.filter_cons] at h ⊢
  split at h
  · simp only [List.all_cons, Bool.and_eq_true] at h
    exact h.2
  · exact h

theorem matchQuery_unsupported {α : Type} (s : List String) (n : String) (f : α → Bool)
    (q : List (String × (α → Bool))) (c : α) (h : n ∉ s) :
    matchQuery s ((n, f) :: q) c = matchQuery s q c := by
  simp [matchQuery, h]

/-- An NRF without complex query support rejects `complexQuery` with `INVALID_QUERY_PARAM`. -/
@[req "REQ-29510-6.2.3.2.3.1-316" "REQ-29510-6.2.3.2.3.1-317"]
def complexQueryError (supportsComplex hasComplex : Bool) : Option (String × String) :=
  if hasComplex && !supportsComplex then some ("INVALID_QUERY_PARAM", "complexQuery") else none

end FiveGLean.TS29510.DiscQuery
