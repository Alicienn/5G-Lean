/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23558.Context

/-!
# TS 23.558 clauses 8.14 and 8.15: AC services of the EEC and EAS information provisioning

The AC reaches the edge services through the EEC (EDGE-5). The EEC informs the EES about the
EAS that it selected and about the ACR scenarios.
-/

namespace FiveGLean.TS23558

open FiveGLean.TS29122.Procs (Store)
open FiveGLean.Spec

/-! ## The EDGE-5 services (clause 8.14) -/

/-- The services that the EEC offers to an AC. -/
inductive EecService where
  | easDiscovery
  | easDynamicInfo
  | acrTrigger
  deriving Repr, DecidableEq

/-- What the EEC holds about a registered AC. -/
structure AcRegistration where
  credentials : String
  profile : Option AcProfile := none
  filter : Option DiscoveryFilter := none
  services : List EecService := []
  ecsList : List String := []
  deriving Repr, DecidableEq

/-- The ACs registered at the EEC. -/
abbrev AcRegistry := Store AcRegistration

/-- The AC registers and may list the EEC services that it requires. -/
@[req "REQ-23558-8.14.2.2.2-001"]
def registerAc (s : AcRegistry) (id : String) (r : AcRegistration) : AcRegistry := s.put id r

/-- An update names the registration, carries the security credentials and may change the
profile, the discovery filters, the services and the ECS list. -/
structure AcUpdate where
  registrationId : String
  credentials : String
  profile : Option AcProfile := none
  filter : Option DiscoveryFilter := none
  services : Option (List EecService) := none
  ecsList : Option (List String) := none
  deriving Repr, DecidableEq

@[req "REQ-23558-8.14.2.2.3-001"]
def updateAc (s : AcRegistry) (u : AcUpdate) : Option AcRegistry :=
  (s.get u.registrationId).bind fun r =>
    if r.credentials = u.credentials then
      some (s.put u.registrationId
        { r with profile := u.profile.or r.profile, filter := u.filter.or r.filter,
                 services := u.services.getD r.services, ecsList := u.ecsList.getD r.ecsList })
    else none

theorem updateAc_credentials (s s' : AcRegistry) (u : AcUpdate) (h : updateAc s u = some s') :
    ∃ r, s.get u.registrationId = some r ∧ r.credentials = u.credentials := by
  obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · exact ⟨r, hr, by assumption⟩
  · simp at h

/-- A discovery request of an AC. -/
structure AcDiscoveryRequest where
  credentials : String
  profile : Option AcProfile := none
  filter : Option DiscoveryFilter := none
  deriving Repr, DecidableEq

/-- The EEC forms the discovery request towards the EES from what the AC gave; when the AC gave
nothing but had registered, from the profile of its registration. -/
@[req "REQ-23558-8.14.2.3-001" "REQ-23558-8.14.2.3-003" "REQ-23558-8.14.2.3-004"]
def filterFor (registered : Option AcRegistration) (r : AcDiscoveryRequest) : DiscoveryFilter :=
  match r.filter, r.profile.or (registered.bind (·.profile)) with
  | some f, _ => f
  | none, some p => { easIds := p.easIds, maxResponseMs := p.minimumResponseMs }
  | none, none => {}

theorem filterFor_given (reg : Option AcRegistration) (r : AcDiscoveryRequest)
    (f : DiscoveryFilter) (h : r.filter = some f) : filterFor reg r = f := by
  simp [filterFor, h]

/-- The EEC may answer from information that it has cached or preconfigured, and otherwise
queries the EES. -/
@[req "REQ-23558-8.14.2.3-002" "REQ-23558-8.14.2.5.2-003" "REQ-23558-8.14.2.5.4-002"]
def answerAc (now : Nat) (cache : Option (Cached (List EasProfile)))
    (query : Unit → List EasProfile) : List EasProfile :=
  match cache.bind (·.use now) with
  | some l => l
  | none => query ()

/-- An ACR trigger request may name the target EAS. -/
structure AcrTriggerRequest where
  acId : String
  target : Option EasKey := none
  deriving Repr, DecidableEq

@[req "REQ-23558-8.14.2.4-001"]
def acrTriggerRequest (acId : String) (target : Option EasKey) : AcrTriggerRequest :=
  { acId, target }

/-- A subscription of an AC to EAS information. -/
structure AcSubscription where
  easCharacteristics : List DiscoveryFilter := []
  dynamicInfo : List String := []
  services : List EecService := []
  notifyAddress : String := ""
  deriving Repr, DecidableEq

/-- A subscription to EAS discovery or dynamic information carries the list of EAS
characteristics or of dynamic information filters. -/
@[req "REQ-23558-8.14.2.5.2-001"]
def AcSubscription.wellFormed (s : AcSubscription) : Bool :=
  (!s.services.contains .easDiscovery || !s.easCharacteristics.isEmpty) &&
  (!s.services.contains .easDynamicInfo || !s.dynamicInfo.isEmpty)

/-- An update names the subscription, carries the credentials and may change the notification
details or the services. -/
@[req "REQ-23558-8.14.2.5.4-001"]
def updateAcSubscription (s : Store AcSubscription) (id : String)
    (address : Option String) (services : Option (List EecService)) :
    Option (Store AcSubscription) :=
  (s.get id).map fun x =>
    s.put id { x with notifyAddress := address.getD x.notifyAddress,
                      services := services.getD x.services }

/-- The EEC notifies the AC about an imminent ACR, possibly with the target. -/
@[req "REQ-23558-8.14.2.5.2-002"]
def notifyImminentAcr (s : Store AcSubscription) (target : Option EasKey) :
    List (String × Option EasKey) :=
  (s.filter (·.2.services.contains .acrTrigger)).map fun e => (e.2.notifyAddress, target)

/-! ## Selection of the ACR scenarios and EAS information provisioning (clause 8.15) -/

/-- An EAS information provisioning request. -/
structure EasInfoRequest where
  eecId : String
  acId : String
  credentials : Option String := none
  easId : Option String := none
  easEndpoint : Option String := none
  /-- Scenarios selected by the EEC. -/
  selected : List AcrScenario := []
  bundleSelected : List (String × List AcrScenario) := []
  acProfile : Option AcProfile := none
  continuitySupport : Bool := false
  dnais : List String := []
  area : Option ServiceArea := none
  /-- Associated EESs with the EASIDs of the bundle that each holds, for a direct bundle. -/
  associatedEes : List (String × List String) := []
  directBundle : Bool := false
  /-- EESs of the application group, from the service provisioning response. -/
  groupEes : List String := []
  appGroupId : Option String := none
  deriving Repr, DecidableEq

/-- The request of an EEC that selected an EAS: the scenarios (also per EAS of a bundle), the
EAS, the AC profile, the continuity support, the associated EESs, DNAIs and area of the EAS. -/
@[req "REQ-23558-8.15.2.2-001" "REQ-23558-8.15.2.2-002" "REQ-23558-8.15.2.2-003"
  "REQ-23558-8.15.2.2-004"]
def selectionRequest (eecId acId credential : String) (eas : EasKey)
    (selected : List AcrScenario) (bundle : List (String × List AcrScenario))
    (profile : Option AcProfile) (continuity : Bool) (assoc : List (String × List String))
    (dnais : List String) (area : Option ServiceArea) : EasInfoRequest :=
  { eecId, acId, credentials := some credential, easId := some eas.easId,
    easEndpoint := some eas.endpoint, selected, bundleSelected := bundle, acProfile := profile,
    continuitySupport := continuity, associatedEes := assoc, dnais, area }

/-- When the EEC determines the associated EESs of a direct bundle, the request lists them with
the EASIDs, and the EAS to instantiate may be announced by its EASID alone. -/
@[req "REQ-23558-8.15.2.2-005" "REQ-23558-8.15.2.2-011" "REQ-23558-8.15.2.2-013"
  "REQ-23558-8.15.1-005"]
def bundleRequest (eecId acId : String) (assoc : List (String × List String))
    (groupEes : List String) (announcedEasId : Option String) : EasInfoRequest :=
  { eecId, acId, associatedEes := assoc, directBundle := true, groupEes,
    easId := announcedEasId }

/-- The answer of the EES. -/
inductive EasInfoResponse where
  | success (scenarios : List AcrScenario) (commonEas : Option EasKey)
      (instantiating : Option String)
  | failure (cause : String)
  deriving Repr, DecidableEq

/-- The scenarios to use: those that the EEC selected if the EES allows the EEC to select, and
otherwise those that the EES selects from the common ones. -/
@[req "REQ-23558-8.15.1-002" "REQ-23558-8.15.2.2-009" "REQ-23558-8.15.2.2-007"]
def chooseScenarios (eecMaySelect : Bool) (selected common : List AcrScenario) :
    Option (List AcrScenario) :=
  let chosen := if selected.isEmpty then common else selected
  if !selected.isEmpty && !eecMaySelect then none
  else if chosen.all common.contains && !chosen.isEmpty then some chosen
  else none

/-- Whatever is chosen is supported by every entity. -/
theorem chooseScenarios_common (m : Bool) (s c r : List AcrScenario)
    (h : chooseScenarios m s c = some r) : ∀ x ∈ r, x ∈ c := by
  unfold chooseScenarios at h
  simp only at h
  generalize (if s.isEmpty = true then c else s) = chosen at h
  split at h
  · cases h
  · split at h
    · rename_i hc
      simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hc
      cases h
      exact hc.1
    · cases h

/-- The EES records the selected scenarios in the session context of the EEC context and
returns them; without an EEC context it answers with a failure. -/
@[req "REQ-23558-8.15.2.2-010" "REQ-23558-8.15.2.2-016" "REQ-23558-8.15.1-006"]
def provisionEasInfo (context : Option EecContext) (acId : String) (eas : EasKey)
    (chosen : Option (List AcrScenario)) : Option EecContext × EasInfoResponse :=
  match context, chosen with
  | some c, some l =>
    (some (startSession c { acId, eas, scenarios := l }), .success l none none)
  | none, _ => (none, .failure "no EEC context")
  | some c, none => (some c, .failure "no common ACR scenario")

/-- A success is recorded in the context with exactly the scenarios that are returned. -/
theorem provisionEasInfo_recorded (c c' : Option EecContext) (a : String) (e : EasKey)
    (ch : Option (List AcrScenario)) (l : List AcrScenario) (k : Option EasKey)
    (i : Option String) (h : provisionEasInfo c a e ch = (c', .success l k i)) :
    ∃ d, c' = some d ∧ { acId := a, eas := e, scenarios := l } ∈ d.sessions := by
  unfold provisionEasInfo at h
  split at h
  · simp only [Prod.mk.injEq, EasInfoResponse.success.injEq] at h
    obtain ⟨rfl, rfl, _⟩ := h
    exact ⟨_, rfl, List.mem_cons_self⟩
  · simp at h
  · simp at h

/-- For a bundle the selection of scenarios is made for each EAS separately, by the EEC or by
the EES (the main EES when the members are on several EESs). -/
@[req "REQ-23558-8.15.1-003" "REQ-23558-8.15.1-007"]
def chooseBundleScenarios (members : List (String × List AcrScenario)) (eecMaySelect : Bool)
    (selected : String → List AcrScenario) :
    List (String × Option (List AcrScenario)) :=
  members.map fun (e, common) => (e, chooseScenarios eecMaySelect (selected e) common)

/-- The scenarios are combined for the detection in the EEC, the EES and the EAS, which all use
the selected list to determine whether they detect or decide. -/
@[req "REQ-23558-8.15.1-001" "REQ-23558-8.15.2.2-017"]
def participates (d : Detector) (selected : List AcrScenario) : Bool :=
  match d with
  | .eec => selected.any (·.drivenByEec)
  | .sEas => selected.contains .sEasDecided
  | .sEes => selected.contains .sEesExecuted || selected.contains .eecViaSEes
  | .cas => false

/-- The EES may send the ACR selection notification to the subscribed EAS, or to the bundled
EASs, when it allows the selection by the EEC. -/
@[req "REQ-23558-8.15.2.2-006" "REQ-23558-8.15.2.2-008"]
def selectionRecipients (eecSelectionAllowed : Bool) (eas : List (EasKey × Bool)) :
    List EasKey :=
  if eecSelectionAllowed then (eas.filter (·.2)).map (·.1) else []

/-- When the request selects an EAS, the EES may apply the traffic influence, if it was not done
before. -/
@[req "REQ-23558-8.15.2.2-012"]
def influenceOnSelection (r : EasInfoRequest) (kpiNeeded alreadyDone : Bool) :
    List AcrAction :=
  match r.easId, r.easEndpoint with
  | some _, some e => trafficInfluence (kpiNeeded && !alreadyDone) e
  | _, _ => []

/-- With an EASID but no end point, the EES verifies whether an instantiation is needed. -/
@[req "REQ-23558-8.15.2.2-015"]
def instantiateOnSelection (r : EasInfoRequest) (status : String → InstStatus)
    (computing : Nat) : Option InstRequest :=
  match r.easId, r.easEndpoint with
  | some e, none => instantiationRequest (status e) e computing
  | _, _ => none

/-- A common EAS for an application group is announced to the other EESs, in particular when
there is no ECS-ER. -/
@[req "REQ-23558-8.15.2.2-014" "REQ-23558-8.15.2.2-018"]
def announceTargets (r : EasInfoRequest) (ecsEr : Bool) : List String :=
  if ecsEr then [] else r.groupEes

/-- The EES gives a different common EAS only when the EEC indicated the selection for an
application group; it must give it when that EAS is registered at another EES. -/
@[req "REQ-23558-8.15.3.3-001" "REQ-23558-8.15.3.3-002"]
def commonEasIe (r : EasInfoRequest) (known : Option (EasKey × String)) (eesId : String) :
    Option (EasKey × Option String) :=
  match r.appGroupId, known with
  | some _, some (k, home) =>
    if r.easEndpoint = some k.endpoint then none
    else some (k, if home = eesId then none else some home)
  | _, _ => none

theorem commonEasIe_group (r : EasInfoRequest) (k : Option (EasKey × String)) (e : String)
    (x : EasKey × Option String) (h : commonEasIe r k e = some x) :
    r.appGroupId.isSome = true := by
  unfold commonEasIe at h
  split at h
  · rename_i hg
    simp [hg]
  · simp at h

/-- Instantiable EAS information can be part of a discovery response and notification. -/
@[req "REQ-23558-8.15.1-004"]
def instantiableInfo : DiscoveryResponse → List Instantiable
  | .success _ i _ _ => i
  | .reject _ => []

end FiveGLean.TS23558
