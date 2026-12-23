/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23558.Profiles

/-!
# TS 23.558 clause 8.4: registration

Three registrations share one life cycle: the EEC and the EAS register at an EES, and the EES
registers at the ECS. A registration may have an expiration time; it lives as long as an update
arrives before that time, and is otherwise deleted. This is how an abnormal termination is
detected.

* `Registry`: the life cycle, with its invariants.
* `EasRegistry`: EAS registration (clause 8.4.3); an EAS is identified by EASID and end point.
* `EesRegistry`: EES registration at the ECS (clause 8.4.4).
* `Eec`: EEC registration and update at the EES (clause 8.4.2), with EEC context relocation and
  EAS bundles.

The HTTP form of these operations is modelled in `FiveGLean.TS29558`.
-/

namespace FiveGLean.TS23558

open FiveGLean.TS29558 (Timed purge refreshInTime purge_live purge_expired)
open FiveGLean.TS29122.Procs (Store)
open FiveGLean.Spec

/-! ## The life cycle of a registration -/

/-- The registrations held by a server. -/
abbrev Registry (α : Type) := Store (Timed α)

namespace Registry

variable {α : Type}

/-- Accept a registration under an identifier, with the expiration time that the server gives. -/
def register (s : Registry α) (id : String) (a : α) (expiry : Option Nat) : Registry α :=
  s.put id { value := a, expiry }

/-- Update a registration that is still alive at time `now`. -/
def refresh (now : Nat) (s : Registry α) (id : String) (change : α → α) (expiry : Option Nat) :
    Option (Registry α) :=
  match (purge now s).get id with
  | none => none
  | some t => some ((purge now s).put id { value := change t.value, expiry })

/-- Delete a registration on request. -/
def deregister (s : Registry α) (id : String) : Registry α := s.del id

/-- The value of a registration that is alive at time `now`. -/
def lookup (now : Nat) (s : Registry α) (id : String) : Option α :=
  ((purge now s).get id).map (·.value)

theorem lookup_register (now : Nat) (s : Registry α) (id : String) (a : α) (expiry : Option Nat)
    (h : expiry.all (now < ·) = true) : lookup now (register s id a expiry) id = some a := by
  simp [lookup, register, Store.put, purge, Store.get, Timed.live, h]

theorem get_deregister (s : Registry α) (id : String) : (deregister s id).get id = none :=
  Store.get_del s id

end Registry

/-! ## EAS registration at the EES (clause 8.4.3) -/

/-- An EAS registration request: the EAS profile and possibly a proposed expiration time. -/
structure EasRegRequest where
  profile : EasProfile
  proposedExpiry : Option Nat := none
  authorized : Bool := false
  deriving Repr, DecidableEq

/-- The EAS registrations of an EES. -/
abbrev EasRegistry := Registry EasProfile

/-- The registered EASs that are alive. -/
def EasRegistry.alive (now : Nat) (s : EasRegistry) : List EasProfile :=
  (purge now s).map (·.2.value)

/-- The identifier of an EAS registration: EASID and end point identify the EAS uniquely. -/
@[req "REQ-23558-5.2.3.3-003"]
def easRegistrationId (k : EasKey) : String := k.easId ++ "@" ++ k.endpoint

/-- The EES accepts the registration of an authorized EAS. The request carries the profile; the
answer carries the identifier and the expiration time, which the EES may set. -/
@[req "REQ-23558-8.4.3.2.2-001" "REQ-23558-8.4.3.2.2-002" "REQ-23558-5.2.3.3-001"
  "REQ-23558-5.2.6.2-002"]
def registerEas (s : EasRegistry) (r : EasRegRequest) (granted : Option Nat) :
    Option (EasRegistry × String × Option Nat) :=
  if r.authorized then
    let expiry := granted.orElse fun _ => r.proposedExpiry
    let id := easRegistrationId r.profile.key
    some (Registry.register s id r.profile expiry, id, expiry)
  else none

/-- An EAS that is not authorized is not registered. -/
theorem registerEas_unauthorized (s : EasRegistry) (r : EasRegRequest) (g : Option Nat)
    (h : r.authorized = false) : registerEas s r g = none := by
  simp [registerEas, h]

/-- The EAS keeps its registration only by sending the update before the expiration time. -/
@[req "REQ-23558-8.4.3.2.2-003" "REQ-23558-8.4.3.2.3-003"]
def easMustRefresh (sent : Nat) (expiry : Option Nat) : Bool := refreshInTime sent expiry

/-- Without such an update the EES treats the EAS as implicitly de-registered; this is how it
detects the abnormal termination of an EAS. -/
@[req "REQ-23558-8.4.3.2.2-004" "REQ-23558-8.4.3.2.3-004" "REQ-23558-5.2.3.3-005"]
def expireEas (now : Nat) (s : EasRegistry) : EasRegistry := purge now s

theorem expireEas_gone (now T : Nat) (s : EasRegistry) (e : String × Timed EasProfile)
    (hT : e.2.expiry = some T) (h : T ≤ now) : e ∉ expireEas now s :=
  purge_expired now T s e hT h

/-- The update names the registration and may carry a new profile and a new expiration time; the
EES may answer with an updated expiration time. This is how an EAS updates the KPIs that it
published. -/
@[req "REQ-23558-8.4.3.2.3-001" "REQ-23558-8.4.3.2.3-002" "REQ-23558-5.2.10.2-002"]
def updateEasRegistration (now : Nat) (s : EasRegistry) (regId : String)
    (profile : Option EasProfile) (granted : Option Nat) : Option EasRegistry :=
  Registry.refresh now s regId (fun old => profile.getD old) granted

/-- The de-registration names the registration. -/
@[req "REQ-23558-8.4.3.2.4-001" "REQ-23558-5.2.3.3-004"]
def deregisterEas (s : EasRegistry) (regId : String) : EasRegistry := Registry.deregister s regId

/-- An EAS publishes its KPIs in the profile that it registers. -/
@[req "REQ-23558-5.2.10.2-001"]
def publishedResponseMs (now : Nat) (s : EasRegistry) (regId : String) : Option Nat :=
  (Registry.lookup now s regId).bind (·.responseMs)

/-- A published KPI is what the EES returns as long as the registration lives. -/
theorem publishedResponseMs_register (now : Nat) (s : EasRegistry) (id : String)
    (p : EasProfile) (e : Option Nat) (h : e.all (now < ·) = true) :
    publishedResponseMs now (Registry.register s id p e) id = p.responseMs := by
  simp [publishedResponseMs, Registry.lookup_register now s id p e h]

/-! ## EES registration at the ECS (clause 8.4.4) -/

/-- The EES registrations of an ECS. -/
abbrev EesRegistry := Registry EesProfile

/-- The registered EESs that are alive. -/
def EesRegistry.alive (now : Nat) (s : EesRegistry) : List EesProfile :=
  (purge now s).map (·.2.value)

/-- An EES registration request. -/
structure EesRegRequest where
  profile : EesProfile
  proposedExpiry : Option Nat := none
  authorized : Bool := false
  deriving Repr, DecidableEq

/-- The ECS accepts the registration of an authorized EES, which thereby publishes the
information about its EASs. -/
@[req "REQ-23558-8.4.4.2.2-001" "REQ-23558-8.4.4.2.2-002" "REQ-23558-5.2.3.4-001"
  "REQ-23558-5.2.3.4-002"]
def registerEes (s : EesRegistry) (r : EesRegRequest) (granted : Option Nat) :
    Option (EesRegistry × String × Option Nat) :=
  if r.authorized then
    let expiry := granted.orElse fun _ => r.proposedExpiry
    some (Registry.register s r.profile.eesId r.profile expiry, r.profile.eesId, expiry)
  else none

/-- A registration update names the registration and carries the security credentials, and may
carry a new profile (with the updated EAS information) and a proposed expiration time. -/
structure EesUpdateRequest where
  regId : String
  authorized : Bool
  profile : Option EesProfile := none
  proposedExpiry : Option Nat := none
  deriving Repr, DecidableEq

/-- The ECS applies an authorized update and may give an updated expiration time. -/
@[req "REQ-23558-8.4.4.2.3-001" "REQ-23558-8.4.4.2.3-002" "REQ-23558-5.2.3.4-003"]
def updateEesRegistration (now : Nat) (s : EesRegistry) (r : EesUpdateRequest)
    (granted : Option Nat) : Option EesRegistry :=
  if r.authorized then
    Registry.refresh now s r.regId (fun old => r.profile.getD old)
      (granted.orElse fun _ => r.proposedExpiry)
  else none

/-- The EES keeps its registration only by sending the update before the expiration time. -/
@[req "REQ-23558-8.4.4.2.2-003" "REQ-23558-8.4.4.2.3-003"]
def eesMustRefresh (sent : Nat) (expiry : Option Nat) : Bool := refreshInTime sent expiry

/-- Without such an update the ECS treats the EES as implicitly de-registered; this is how it
detects the abnormal termination of an EES. -/
@[req "REQ-23558-8.4.4.2.2-004" "REQ-23558-8.4.4.2.3-004" "REQ-23558-5.2.3.4-005"]
def expireEes (now : Nat) (s : EesRegistry) : EesRegistry := purge now s

theorem expireEes_gone (now T : Nat) (s : EesRegistry) (e : String × Timed EesProfile)
    (hT : e.2.expiry = some T) (h : T ≤ now) : e ∉ expireEes now s :=
  purge_expired now T s e hT h

/-- An EES de-registers from the ECS. -/
@[req "REQ-23558-5.2.3.4-004"]
def deregisterEes (s : EesRegistry) (regId : String) : EesRegistry := Registry.deregister s regId

/-! ## EEC registration at the EES (clause 8.4.2) -/

/-- The source EES and the EEC context that it holds. -/
structure SourceContext where
  eesId : String
  endpoint : String
  contextId : String
  deriving Repr, DecidableEq

/-- An EEC registration request. There is room for a single EEC context identifier. -/
structure EecRegRequest where
  eecId : String
  ueId : String := ""
  ueType : Option String := none
  /-- Security credentials received after authorization for edge computing services. -/
  credentials : Option String := none
  acProfiles : List AcProfile := []
  proposedExpiry : Option Nat := none
  mobilitySupport : Bool := false
  source : Option SourceContext := none
  bundle : Option Bundle := none
  selectionRequested : Bool := false
  deriving Repr, DecidableEq

/-- The request that an EEC builds: it carries the source EES and context identifier that it
moves from, except when the registration is part of an ACR. -/
@[req "REQ-23558-8.4.2.2.2-003" "REQ-23558-8.4.2.2.2-004" "REQ-23558-8.4.2.2.2-007"]
def buildEecRequest (eecId : String) (credentials : Option String) (previous : Option SourceContext)
    (partOfAcr : Bool) : EecRegRequest :=
  { eecId, credentials, source := if partOfAcr then none else previous }

theorem buildEecRequest_acr (e : String) (c : Option String) (p : Option SourceContext) :
    (buildEecRequest e c p true).source = none := rfl

/-- A registered EEC. -/
structure EecRegistration where
  eecId : String
  ueId : String
  ueType : Option String := none
  acProfiles : List AcProfile := []
  mobilitySupport : Bool := false
  contextId : String
  deriving Repr, DecidableEq

/-- What the EES knows and decides by local policy. -/
structure EesPolicy where
  validCredential : String → Bool
  /-- Whether the EES can reserve the resources that the registrations require. -/
  canReserve : EecRegRequest → Bool := fun _ => true
  /-- Policies that depend on the type of the UE. -/
  admitsUeType : Option String → Bool := fun _ => true
  /-- Keep the context identifier received, instead of assigning a new one. -/
  keepContextId : Bool := false
  grantedExpiry : Option Nat := none

/-- The state of an EES for EEC registration. -/
structure EecServer where
  registrations : Registry EecRegistration := []
  eass : EasRegistry := []
  /-- EASs that are not running and can be instantiated. -/
  instantiable : List String := []
  /-- Contexts that were relocated and are stale at this server. -/
  staleContexts : List String := []
  nextId : Nat := 0

/-- A registration can be fulfilled for an AC profile when a registered EAS answers one of the
EASIDs of the AC within the longest response time that the AC accepts. -/
def fulfils (eass : List EasProfile) (ac : AcProfile) : Bool :=
  ac.easIds.isEmpty || eass.any fun e => ac.easIds.contains e.key.easId &&
    ac.minimumResponseMs.all fun m => e.responseMs.all (· ≤ m)

/-- The ACIDs of the AC profiles whose requirements the EES cannot fulfil, with a reason. -/
@[req "REQ-23558-8.4.2.2.2-010" "REQ-23558-8.4.2.2.3-004"]
def unfulfilled (eass : List EasProfile) (acs : List AcProfile) : List (String × String) :=
  (acs.filter fun ac => !fulfils eass ac).map fun ac => (ac.acId, "requirements not fulfilled")

/-- Every AC profile is either fulfilled or reported. -/
theorem unfulfilled_complete (eass : List EasProfile) (acs : List AcProfile) (ac : AcProfile)
    (h : ac ∈ acs) : fulfils eass ac = true ∨ ∃ r, (ac.acId, r) ∈ unfulfilled eass acs := by
  by_cases hf : fulfils eass ac = true
  · exact .inl hf
  · refine .inr ⟨"requirements not fulfilled", ?_⟩
    exact List.mem_map.mpr ⟨ac, List.mem_filter.mpr ⟨h, by simp [hf]⟩, rfl⟩

/-- The members of a bundle that are not registered but can be instantiated: the EES triggers
their instantiation before it answers. -/
@[req "REQ-23558-8.4.2.2.2-005" "REQ-23558-8.12.1-006" "REQ-23558-8.12.1-007"]
def bundleToInstantiate (registered instantiable : List String) (b : Bundle) : List String :=
  let found := b.members.filter registered.contains
  if found.length = b.members.length then []
  else b.members.filter fun m => !registered.contains m && instantiable.contains m

/-- Only missing members are instantiated. -/
theorem bundleToInstantiate_missing (registered instantiable : List String) (b : Bundle)
    (m : String) (h : m ∈ bundleToInstantiate registered instantiable b) :
    m ∈ b.members ∧ m ∉ registered ∧ m ∈ instantiable := by
  unfold bundleToInstantiate at h
  simp only at h
  split at h
  · simp at h
  · simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    obtain ⟨hm, hr, hi⟩ := h
    refine ⟨hm, ?_, List.contains_iff_mem.mp hi⟩
    intro hc
    rw [List.contains_iff_mem.mpr hc] at hr
    exact absurd hr (by decide)

/-- The answer to an EEC registration. -/
inductive EecRegResponse where
  | success (registrationId : String) (contextId : String) (expiry : Option Nat)
      (unfulfilled : List (String × String)) (selected : List EasKey)
      (instantiating : List String)
  | failure (cause : String)
  deriving Repr, DecidableEq

/-- The EAS list of a response to a request with the EAS selection request indicator: a single
selected EAS, or nothing when the EES selects none. -/
@[req "REQ-23558-8.4.2.3.3-001" "REQ-23558-8.4.2.3.3-002"]
def selectedEas (selectionRequested : Bool) (candidates : List EasKey) : List EasKey :=
  if selectionRequested then candidates.take 1 else []

theorem selectedEas_le_one (b : Bool) (c : List EasKey) : (selectedEas b c).length ≤ 1 := by
  unfold selectedEas
  split
  · cases c <;> simp
  · simp

/-- The context identifier that the EES assigns: it may keep the one received or assign a new
one, by local policy. -/
@[req "REQ-23558-7.2.8-001"]
def assignContextId (p : EesPolicy) (fresh : String) (source : Option SourceContext) : String :=
  match source with
  | some src => if p.keepContextId then src.contextId else fresh
  | none => fresh

/-- With a UE type in the request, the EES may apply local policies that depend on it. -/
@[req "REQ-23558-8.4.2.2.2-006"]
def admittedByUeType (p : EesPolicy) (r : EecRegRequest) : Bool := p.admitsUeType r.ueType

/-- Reception of an EEC registration. The EES checks the authorization; when the request names a
source context it pulls that context, and if it cannot reserve the resources it determines the
context information stale and answers with a failure. -/
@[req "REQ-23558-8.4.2.2.2-001" "REQ-23558-8.4.2.2.2-008" "REQ-23558-8.4.2.2.2-009"
  "REQ-23558-5.2.6.2-001"]
def registerEec (p : EesPolicy) (now : Nat) (s : EecServer) (r : EecRegRequest) :
    EecServer × EecRegResponse :=
  if !r.credentials.any p.validCredential then (s, .failure "not authorized")
  else if !admittedByUeType p r then (s, .failure "rejected by local policy")
  else if !p.canReserve r then
    ({ s with staleContexts := (r.source.map (·.contextId)).toList ++ s.staleContexts },
      .failure "resources cannot be reserved")
  else
    let regId := r.eecId ++ "/" ++ toString s.nextId
    let ctx := assignContextId p ("ctx" ++ toString s.nextId) r.source
    let expiry := p.grantedExpiry.orElse fun _ => r.proposedExpiry
    let eass := EasRegistry.alive now s.eass
    let reg : EecRegistration :=
      { eecId := r.eecId, ueId := r.ueId, ueType := r.ueType, acProfiles := r.acProfiles,
        mobilitySupport := r.mobilitySupport, contextId := ctx }
    let toStart := match r.bundle with
      | some b => bundleToInstantiate (eass.map (·.key.easId)) s.instantiable b
      | none => []
    let wanted := r.acProfiles.flatMap (·.easIds)
    let candidates := (eass.filter fun e => wanted.contains e.key.easId).map (·.key)
    ({ s with registrations := Registry.register s.registrations regId reg expiry,
              nextId := s.nextId + 1 },
      .success regId ctx expiry (unfulfilled eass r.acProfiles)
        (selectedEas r.selectionRequested candidates) toStart)

/-- A registration succeeds only for an authorized EEC. -/
theorem registerEec_authorized (p : EesPolicy) (now : Nat) (s s' : EecServer)
    (r : EecRegRequest) (i c : String) (e : Option Nat) (u : List (String × String))
    (sel : List EasKey) (t : List String)
    (h : registerEec p now s r = (s', .success i c e u sel t)) :
    r.credentials.any p.validCredential = true := by
  unfold registerEec at h
  split at h
  · simp at h
  · rename_i ha
    simpa using ha

/-- A failed registration registers nothing. -/
theorem registerEec_failure (p : EesPolicy) (now : Nat) (s s' : EecServer) (r : EecRegRequest)
    (cause : String) (h : registerEec p now s r = (s', .failure cause)) :
    s'.registrations = s.registrations := by
  unfold registerEec at h
  split at h
  · cases h; rfl
  · split at h
    · cases h; rfl
    · split at h
      · cases h; rfl
      · simp at h

/-- A successful registration may carry the expiration time of the registration. -/
@[req "REQ-23558-8.4.2.2.2-011" "REQ-23558-8.4.2.2.3-003"]
def registrationExpiry (r : EecRegResponse) : Option Nat :=
  match r with
  | .success _ _ e _ _ _ => e
  | .failure _ => none

/-- A registration update request: credentials, possibly a new expiration time, AC profiles (with
the selected EAS information) and the mobility support indication. -/
structure EecUpdateRequest where
  registrationId : String
  credentials : Option String := none
  proposedExpiry : Option Nat := none
  acProfiles : Option (List AcProfile) := none
  mobilitySupport : Option Bool := none
  deriving Repr, DecidableEq

/-- The EES validates the update and applies it; the answer carries the updated expiration time
and the AC profiles that cannot be fulfilled. -/
@[req "REQ-23558-8.4.2.2.3-001" "REQ-23558-8.4.2.2.3-002" "REQ-23558-8.4.2.2.2-002"]
def updateEec (p : EesPolicy) (now : Nat) (s : EecServer) (r : EecUpdateRequest) :
    Option (EecServer × Option Nat × List (String × String)) :=
  if !r.credentials.any p.validCredential then none
  else
    let expiry := p.grantedExpiry.orElse fun _ => r.proposedExpiry
    let change (old : EecRegistration) : EecRegistration :=
      { old with acProfiles := r.acProfiles.getD old.acProfiles,
                 mobilitySupport := r.mobilitySupport.getD old.mobilitySupport }
    (Registry.refresh now s.registrations r.registrationId change expiry).map fun regs =>
      ({ s with registrations := regs }, expiry,
        unfulfilled (EasRegistry.alive now s.eass) (r.acProfiles.getD []))

/-- The EEC keeps its registration only by sending the update before the expiration time. -/
@[req "REQ-23558-8.4.2.2.2-012" "REQ-23558-8.4.2.2.3-005"]
def eecMustRefresh (sent : Nat) (expiry : Option Nat) : Bool := refreshInTime sent expiry

/-- Without such an update the EES treats the EEC as implicitly de-registered; this is how it
detects the abnormal termination of an EEC. -/
@[req "REQ-23558-8.4.2.2.2-013" "REQ-23558-8.4.2.2.3-006" "REQ-23558-5.2.3.2-003"]
def expireEec (now : Nat) (s : EecServer) : EecServer :=
  { s with registrations := purge now s.registrations }

theorem expireEec_gone (now T : Nat) (s : EecServer) (e : String × Timed EecRegistration)
    (hT : e.2.expiry = some T) (h : T ≤ now) : e ∉ (expireEec now s).registrations :=
  purge_expired now T _ e hT h

/-- An EEC de-registers from the EES. -/
@[req "REQ-23558-5.2.3.2-002"]
def deregisterEec (s : EecServer) (regId : String) : EecServer :=
  { s with registrations := Registry.deregister s.registrations regId }

/-- An EEC registers on the EES. -/
@[req "REQ-23558-5.2.3.2-001"]
def isRegistered (now : Nat) (s : EecServer) (eecId : String) : Bool :=
  (purge now s.registrations).any fun e => e.2.value.eecId == eecId

/-- One EEC may be registered at several EESs at the same time, on behalf of several ACs. -/
@[req "REQ-23558-8.4.2.1-002"]
def registrationsOf (now : Nat) (servers : List EecServer) (eecId : String) : List String :=
  servers.flatMap fun s =>
    (purge now s.registrations).filterMap fun e =>
      if e.2.value.eecId == eecId then some e.1 else none

end FiveGLean.TS23558
