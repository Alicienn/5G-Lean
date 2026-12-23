/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23558.AcrEvents

/-!
# TS 23.558 clauses 8.8.1 and 8.8.2: service continuity, detection and scenarios

Application context relocation (ACR) moves the application context of an AC from a source EAS
(S-EAS) to a target EAS (T-EAS), or to and from a cloud application server (CAS).

`Acr` is the relocation state machine: the context is duplicated to the target before the source
drops it, and an ACR with the identity of an ongoing one is not started again. The main results
are `Acr.run_wf`: along every run some server holds the context and no two ongoing ACRs have the
same identity; and `Acr.run_complete`: after a successful relocation the target holds it and the
source does not.

The rest of the module says who detects that an ACR is needed, and what the entities do in each
scenario.
-/

namespace FiveGLean.TS23558

open FiveGLean.Spec

/-! ## The identity of an ACR and its state machine -/

/-- An ACR is identified by the ACID, the EEC or UE, the S-EAS and the T-EAS. -/
structure AcrId where
  acId : String
  ue : String
  sEas : String
  tEas : String
  deriving Repr, DecidableEq

/-- The relocation state of one application context. -/
structure Acr where
  /-- The servers that hold the application context. -/
  holders : List String
  ongoing : List AcrId := []
  deriving Repr, DecidableEq

/-- The events of a relocation. -/
inductive AcrStep where
  | initiate (id : AcrId)
  /-- The context is sent to the target (ACT); how is outside the specification. -/
  | transfer (id : AcrId)
  | succeed (id : AcrId)
  | fail (id : AcrId)
  deriving Repr, DecidableEq

/-- An entity that has received information on an ongoing ACR does not initiate one with the
same identity again. -/
@[req "REQ-23558-8.8.1.1-007" "REQ-23558-8.8.2.2-002" "REQ-23558-8.8.2.3-004"
  "REQ-23558-8.8.2.4-006"]
def Acr.mayInitiate (s : Acr) (id : AcrId) : Bool :=
  !s.ongoing.contains id && s.holders.contains id.sEas && id.sEas != id.tEas

/-- The S-EES and the EEC of the T-EES scenario obey the same rule. -/
@[req "REQ-23558-8.8.2.5-012" "REQ-23558-8.8.2.6-004"]
def Acr.mayInitiateAll (s : Acr) (ids : List AcrId) : List AcrId := ids.filter s.mayInitiate

/-- One step. The source drops the context only when the relocation succeeds, after the target
has received it; a failed relocation leaves the source as it was. -/
def Acr.step (s : Acr) : AcrStep → Acr
  | .initiate id => if s.mayInitiate id then { s with ongoing := id :: s.ongoing } else s
  | .transfer id =>
    if s.ongoing.contains id then { s with holders := id.tEas :: s.holders } else s
  | .succeed id =>
    if s.ongoing.contains id && s.holders.contains id.tEas && id.sEas != id.tEas then
      { holders := s.holders.filter (· != id.sEas), ongoing := s.ongoing.filter (· != id) }
    else s
  | .fail id => { s with ongoing := s.ongoing.filter (· != id) }

/-- A run of the relocation. -/
def Acr.run (s : Acr) (l : List AcrStep) : Acr := l.foldl Acr.step s

/-- The invariant: the context is held somewhere and the ongoing ACRs are distinct. -/
def Acr.WF (s : Acr) : Prop := s.holders ≠ [] ∧ s.ongoing.Nodup

theorem Acr.step_wf (s : Acr) (a : AcrStep) (h : s.WF) : (s.step a).WF := by
  obtain ⟨hh, hn⟩ := h
  cases a with
  | initiate id =>
    unfold Acr.step
    simp only
    split
    · rename_i hm
      refine ⟨hh, List.nodup_cons.mpr ⟨?_, hn⟩⟩
      simp only [Acr.mayInitiate, Bool.and_eq_true] at hm
      intro hc
      have := hm.1.1
      rw [List.contains_iff_mem.mpr hc] at this
      exact absurd this (by decide)
    · exact ⟨hh, hn⟩
  | transfer id =>
    unfold Acr.step
    simp only
    split
    · exact ⟨List.cons_ne_nil _ _, hn⟩
    · exact ⟨hh, hn⟩
  | succeed id =>
    unfold Acr.step
    simp only
    split
    · rename_i hc
      simp only [Bool.and_eq_true, List.contains_iff_mem, bne_iff_ne] at hc
      refine ⟨?_, hn.sublist List.filter_sublist⟩
      have : id.tEas ∈ s.holders.filter (· != id.sEas) :=
        List.mem_filter.mpr ⟨hc.1.2, by simpa using hc.2.symm⟩
      exact List.ne_nil_of_mem this
    · exact ⟨hh, hn⟩
  | fail id => exact ⟨hh, hn.sublist List.filter_sublist⟩

/-- Along every run the application context is never lost and no ACR runs twice. -/
theorem Acr.run_wf (s : Acr) (l : List AcrStep) (h : s.WF) : (s.run l).WF := by
  induction l generalizing s with
  | nil => exact h
  | cons a l ih => exact ih _ (s.step_wf a h)

/-- After initiation, transfer and success, the target holds the context, the source does not,
and the ACR is over. -/
theorem Acr.run_complete (s : Acr) (id : AcrId) (h : s.mayInitiate id = true) :
    let e := s.run [.initiate id, .transfer id, .succeed id]
    id.tEas ∈ e.holders ∧ id.sEas ∉ e.holders ∧ id ∉ e.ongoing := by
  have hne : id.sEas ≠ id.tEas := by
    simp only [Acr.mayInitiate, Bool.and_eq_true, bne_iff_ne] at h
    exact h.2
  have h1 : s.step (.initiate id) = { s with ongoing := id :: s.ongoing } := by
    simp [Acr.step, h]
  simp only [Acr.run, List.foldl_cons, List.foldl_nil, h1]
  have h2 : Acr.step { s with ongoing := id :: s.ongoing } (.transfer id) =
      { holders := id.tEas :: s.holders, ongoing := id :: s.ongoing } := by
    simp [Acr.step]
  have h3 : Acr.step { holders := id.tEas :: s.holders, ongoing := id :: s.ongoing }
      (.succeed id) =
      { holders := (id.tEas :: s.holders).filter (· != id.sEas),
        ongoing := (id :: s.ongoing).filter (· != id) } := by
    simp [Acr.step, hne]
  rw [h2, h3]
  refine ⟨List.mem_filter.mpr ⟨List.mem_cons_self, by simpa using hne.symm⟩, ?_, ?_⟩
  · simp [List.mem_filter]
  · simp [List.mem_filter]

/-- A failed relocation leaves the source with the context. -/
theorem Acr.run_failed (s : Acr) (id : AcrId) (h : s.mayInitiate id = true) :
    id.sEas ∈ (s.run [.initiate id, .transfer id, .fail id]).holders := by
  have hs : id.sEas ∈ s.holders := by
    simp only [Acr.mayInitiate, Bool.and_eq_true, List.contains_iff_mem] at h
    exact h.1.2
  simp [Acr.run, Acr.step, h, hs]

/-- In service continuity planning the context may be duplicated to the T-EAS before the UE
moves to the expected location: the S-EAS still holds it. -/
@[req "REQ-23558-8.8.1.2-004"]
theorem Acr.planned_duplication (s : Acr) (id : AcrId) (h : s.mayInitiate id = true) :
    let e := s.run [.initiate id, .transfer id]
    id.sEas ∈ e.holders ∧ id.tEas ∈ e.holders := by
  have hs : id.sEas ∈ s.holders := by
    simp only [Acr.mayInitiate, Bool.and_eq_true, List.contains_iff_mem] at h
    exact h.1.2
  simp [Acr.run, Acr.step, h, hs]

/-! ## Detection (clause 8.8.1.1A) -/

/-- The entities that can detect that an ACR is needed. -/
inductive Detector where
  | eec
  | sEas
  | sEes
  | cas
  deriving Repr, DecidableEq

/-- The signs of a needed, or potentially needed, ACR. -/
inductive AcrTrigger where
  /-- The UE moved, or is predicted to move, outside the service area of the S-EAS. -/
  | leftServiceArea
  | sscMode3Modification
  | newIpv6Prefix
  | tunnelServerChanged
  | outOfServiceEvent
  | ueLocationApi
  | ueMobilityMonitoring
  | userPlanePathChange
  | ueLocationNotification
  | acrMonitoringEvent
  | edgeLoad
  | easRequest
  deriving Repr, DecidableEq

/-- What the EEC detects: the UE leaving the area, a PDU session modification of SSC mode 3, a
new IPv6 prefix or a change of the tunnel server. -/
@[req "REQ-23558-8.8.1.1A-001" "REQ-23558-8.8.1.1A-002" "REQ-23558-8.8.1.1A-003"
  "REQ-23558-8.8.1.1A-004"]
def eecDetects : AcrTrigger → Bool
  | .leftServiceArea | .sscMode3Modification | .newIpv6Prefix | .tunnelServerChanged => true
  | _ => false

/-- What the EAS detects, with the out of service area event or the UE location API, and the
EES, with the monitoring of UE mobility. -/
@[req "REQ-23558-8.8.1.1A-005" "REQ-23558-8.8.1.1A-006" "REQ-23558-8.8.2.4-004"
  "REQ-23558-8.8.2.5-005"]
def detects : Detector → AcrTrigger → Bool
  | .eec, t => eecDetects t
  | .sEas, t => [.outOfServiceEvent, .ueLocationApi, .userPlanePathChange,
      .ueLocationNotification, .acrMonitoringEvent].contains t
  | .sEes, t => [.ueMobilityMonitoring, .userPlanePathChange, .easRequest,
      .edgeLoad, .outOfServiceEvent].contains t
  | .cas, t => [.acrMonitoringEvent, .userPlanePathChange].contains t

/-- A predicted or expected location may be the reason: then it is compared with the area. -/
@[req "REQ-23558-8.8.2.3-002" "REQ-23558-8.8.2.6-002" "REQ-23558-8.8.2.4-005"
  "REQ-23558-8.8.2.5-007"]
def expectedOutside (sEas : EasProfile) (expected : Option Location) : Bool :=
  expected.any fun l => !sEas.serves l

/-- The EEC detects that an ACR may be required, also for a change of the tunnel server. -/
@[req "REQ-23558-8.8.2.3-001" "REQ-23558-8.8.2.3-003" "REQ-23558-8.8.2.6-001"
  "REQ-23558-8.8.2.6-003"]
def eecNeedsAcr (sEas : EasProfile) (current : Location) (triggers : List AcrTrigger) : Bool :=
  !sEas.serves current || triggers.any eecDetects

/-- The S-EAS detects locally, from the ACR management events of the S-EES or from UE location
notifications. -/
@[req "REQ-23558-8.8.2.4-001" "REQ-23558-8.8.2.4-002" "REQ-23558-8.8.2.4-003"
  "REQ-23558-8.8.2.8-001"]
def sEasNeedsAcr (locallyDetected : Bool) (events : List AcrTrigger) : Bool :=
  locallyDetected || events.any (detects .sEas)

/-- The S-EES detects from the UE mobility, from a user plane path change, from the request of
the S-EAS or from the overload of the EDN. -/
@[req "REQ-23558-8.8.2.5-006" "REQ-23558-8.8.2.5-011"]
def sEesNeedsAcr (overloaded : Bool) (events : List AcrTrigger) : Bool :=
  overloaded || events.any (detects .sEes)

/-- In the scenario executed by the S-EES, the S-EAS, the S-EES and the EEC can all detect the
ACR. -/
@[req "REQ-23558-8.8.2.5-004" "REQ-23558-8.8.2.5-002"]
def eelDetectors : List Detector := [.sEas, .sEes, .eec]

/-- The main S-EAS of a bundle may depend on UE location notifications as well. -/
@[req "REQ-23558-8.8.2.8-002"]
def mainEasNeedsAcr (b : Bundle) (easId : String) (events : List AcrTrigger) : Bool :=
  b.mainEasId == some easId && events.any (detects .sEas)

/-! ## Scenarios (clause 8.8.2) -/

/-- Where the relocation logic of a scenario runs: in the EEC or in the EAS and EES. -/
@[req "REQ-23558-8.8.2.1-001"]
def AcrScenario.drivenByEec : AcrScenario → Bool
  | .eecRegularDiscovery | .eecViaSEes | .eecViaTEes => true
  | .sEasDecided | .sEesExecuted => false

/-- The EEC learns from the EES, or the T-EES, which scenarios the EAS or T-EAS supports, and
takes them into account when it selects an EES and an EAS. -/
@[req "REQ-23558-8.8.2.1-002" "REQ-23558-8.8.2.1-003" "REQ-23558-8.8.2.1-004"]
def usableEas (ac eec : List AcrScenario) (discovered : List EasProfile) :
    List (EasProfile × List AcrScenario) :=
  (discovered.map fun p => (p, commonScenarios ac [eec, p.scenarios])).filter (!·.2.isEmpty)

theorem usableEas_supported (ac eec : List AcrScenario) (l : List EasProfile)
    (p : EasProfile) (s : List AcrScenario) (h : (p, s) ∈ usableEas ac eec l) (x : AcrScenario)
    (hx : x ∈ s) : x ∈ ac ∧ x ∈ eec ∧ x ∈ p.scenarios := by
  obtain ⟨hm, _⟩ := List.mem_filter.mp h
  obtain ⟨q, _, hq⟩ := List.mem_map.mp hm
  cases hq
  obtain ⟨h1, h2⟩ := mem_commonScenarios _ _ _ hx
  exact ⟨h1, h2 eec (by simp), h2 _ (by simp)⟩

/-- The steps of a relocation that the entities of the layer perform. -/
inductive AcrAction where
  | provisionService
  | discoverTargetEas
  | establishPduSession
  | influenceTraffic (tEas : String)
  | notifyActStart (sEas : String)
  | transferContext (tEas : String)
  | recreateSubscriptions (tEes : String)
  | relocateEecContext (tEes : String)
  | continueWithoutContinuity
  | selectOtherTargetEes
  | dnsDiscoverCas
  deriving Repr, DecidableEq

/-- The scenario initiated by the EEC with regular discovery: service provisioning and EAS
discovery find the T-EES and the T-EAS that serve the AC at the new location; how the context is
then transferred is outside the specification. -/
@[req "REQ-23558-8.8.2.2-001" "REQ-23558-8.8.2.2-004"]
def regularDiscoveryFlow (act : String → List AcrAction) (tEas : String) : List AcrAction :=
  [.provisionService, .discoverTargetEas] ++ act tEas

/-- The AF traffic influence with the N6 routing information of the target, when applicable. -/
@[req "REQ-23558-8.8.2.2-003" "REQ-23558-8.8.2.4-007" "REQ-23558-8.8.2.5-015"
  "REQ-23558-8.8.2.6-006"]
def trafficInfluence (applicable : Bool) (tEas : String) : List AcrAction :=
  if applicable then [.influenceTraffic tEas] else []

/-- In the scenario executed by the EEC through the S-EES, the UE may need a new PDU session to
the target EDN; the S-EES influences the traffic and tells the S-EAS to start the ACT. -/
@[req "REQ-23558-8.8.2.3-005" "REQ-23558-8.8.2.3-006" "REQ-23558-8.8.2.6-005"]
def eecViaSEesFlow (needsNewSession applicable : Bool) (sEas tEas : String) : List AcrAction :=
  (if needsNewSession then [.establishPduSession] else []) ++
  trafficInfluence applicable tEas ++ [.notifyActStart sEas, .transferContext tEas]

/-- When the relocation of the EEC context did not succeed, the EEC may perform the EDGE-1
operations again at the T-EES, such as creating its subscriptions. -/
@[req "REQ-23558-8.8.2.2-005" "REQ-23558-8.8.2.3-007" "REQ-23558-8.8.2.4-011"
  "REQ-23558-8.8.2.5-016"]
def eecFollowUp (contextRelocated : Bool) (tEes : String) : List AcrAction :=
  if contextRelocated then [] else [.recreateSubscriptions tEes]

/-- The same holds in the scenario through the T-EES. -/
@[req "REQ-23558-8.8.2.6-008"]
def eecFollowUpViaTEes (status : Option Bool) (tEes : String) : List AcrAction :=
  eecFollowUp (status.getD true) tEes

/-- When the T-EES does not provide the continuity, the EEC may use the discovered T-EAS
without it, or resume with a different T-EES that supports it. -/
@[req "REQ-23558-8.8.2.6-009" "REQ-23558-8.8.2.6-010"]
def onUnsupportedContinuity (others : List EesProfile) : List AcrAction :=
  if others.any (·.continuity) then [.selectOtherTargetEes] else [.continueWithoutContinuity]

/-! ## Decided by the S-EAS or executed by the S-EES -/

/-- What the S-EAS tells the EES after its decision: the ACID and the predicted location or
area. -/
structure SEasReport where
  acId : String
  predicted : Option Location := none
  expectedArea : Option GeoArea := none
  /-- UEs for which the ACR is required, when the S-EAS is overloaded. -/
  ues : List String := []
  tunnel : Option String := none
  deriving Repr, DecidableEq

/-- The S-EAS may send this information to the S-EES, which can then manage the ACR on its
behalf (EEL managed ACR). -/
@[req "REQ-23558-8.8.2.4-008" "REQ-23558-8.8.2.5-008" "REQ-23558-8.8.2.5-003"
  "REQ-23558-8.8.2.5-001"]
def sEasReport (acId : String) (predicted : Option Location) (area : Option GeoArea) :
    SEasReport := { acId, predicted, expectedArea := area }

/-- An overloaded S-EAS lists the UEs of the group for which the S-EES has to perform the ACR,
and the EEC may give the new tunnel information. -/
@[req "REQ-23558-8.8.2.5-010" "REQ-23558-8.8.2.5-009"]
def overloadReport (acId : String) (ues : List String) (tunnel : Option String) : SEasReport :=
  { acId, ues, tunnel }

/-- For an ACR of a common EAS, the S-EES may push the EEC contexts of the UEs of the
application group. -/
@[req "REQ-23558-8.8.2.4-009" "REQ-23558-8.8.2.5-014"]
def pushForGroup (commonEas : Bool) (ues : List String) (tEes : String) :
    List (String × AcrAction) :=
  if commonEas then ues.map (·, .relocateEecContext tEes) else []

/-- The notification to the EEC carries the selected T-EES and the ACID of the target EAS. -/
@[req "REQ-23558-8.8.2.4-010"]
def targetNotification (tEes : Option String) (acId : String) : Option String × String :=
  (tEes, acId)

/-- Without an available T-EAS the S-EES may decide not to perform the ACR. -/
@[req "REQ-23558-8.8.2.5-013"]
def sEesDecides (tEasAvailable : Bool) (needed : Bool) : Bool := needed && tEasAvailable

theorem sEesDecides_target (a n : Bool) (h : sEesDecides a n = true) : a = true := by
  simp only [sEesDecides, Bool.and_eq_true] at h
  exact h.2

/-! ## EAS bundles (clauses 8.8.1.6 and 8.8.2.7 to 8.8.2.9) -/

/-- One main EAS and its main EES initiate the ACR of a bundle, so that the members do not
trigger it from different places at the same time. -/
@[req "REQ-23558-8.8.1.6-001"]
def bundleInitiator (b : Bundle) (requester : String) : Bool :=
  b.mainEasId.all (· == requester)

theorem bundleInitiator_unique (b : Bundle) (m a c : String) (h : b.mainEasId = some m)
    (ha : bundleInitiator b a = true) (hc : bundleInitiator b c = true) : a = c := by
  simp only [bundleInitiator, h, Option.all_some, beq_iff_eq] at ha hc
  rw [← ha, ← hc]

/-- All bundled T-EAS end points go to the corresponding S-EESs, which may influence the traffic
for them. -/
@[req "REQ-23558-8.8.2.7-001" "REQ-23558-8.8.2.8-003"]
def bundleTraffic (applicable : Bool) (tEas : List String) : List AcrAction :=
  tEas.flatMap (trafficInfluence applicable)

/-- The main S-EAS may subscribe to ACR facilitation at the main S-EES, which may notify the
other S-EASs with the selected T-EAS of their service. -/
@[req "REQ-23558-8.8.2.9-001" "REQ-23558-8.8.2.9-002"]
def bundleFacilitation (mainSubscribed : Bool) (targets : List (String × String)) :
    List (String × String) :=
  if mainSubscribed then targets else []

/-- With coordinated discovery required, the discovery of one member of a bundle returns all of
them. -/
@[req "REQ-23558-8.2.10-001"]
def coordinatedDiscovery (b : Bundle) (registered found : List EasProfile) : List EasProfile :=
  if b.coordinatedDiscovery && found.any (b.members.contains ·.key.easId) then
    found ++ registered.filter fun p =>
      b.members.contains p.key.easId && !found.contains p
  else found

/-- Every registered member is then in the answer. -/
theorem coordinatedDiscovery_all (b : Bundle) (reg found : List EasProfile) (p q : EasProfile)
    (hb : b.coordinatedDiscovery = true) (hq : q ∈ found) (hqm : q.key.easId ∈ b.members)
    (hp : p ∈ reg) (hpm : p.key.easId ∈ b.members) : p ∈ coordinatedDiscovery b reg found := by
  have ha : found.any (b.members.contains ·.key.easId) = true :=
    List.any_eq_true.mpr ⟨q, hq, List.contains_iff_mem.mpr hqm⟩
  simp only [coordinatedDiscovery, hb, ha, Bool.and_self, ite_true, List.mem_append,
    List.mem_filter]
  by_cases h : p ∈ found
  · exact .inl h
  · exact .inr ⟨hp, by simp [hpm, h]⟩

/-- With coordinated ACR required, the ACR of one member initiates the ACR of all members. -/
@[req "REQ-23558-8.2.10-002"]
def coordinatedAcrMembers (b : Bundle) (moving : String) : List String :=
  if b.coordinatedAcr && b.members.contains moving then b.members else [moving]

/-- What must be cancelled when the ACR of some member fails: the ACR of all other members, or
nothing, as the bundle requirements say. -/
@[req "REQ-23558-8.2.10-003"]
def cancelledOnFailure (b : Bundle) (failed : List String) : List String :=
  if b.cancelAllOnFailure && !failed.isEmpty then b.members.filter (!failed.contains ·)
  else []

theorem cancelledOnFailure_disjoint (b : Bundle) (f : List String) (m : String)
    (h : m ∈ cancelledOnFailure b f) : m ∈ b.members ∧ m ∉ f := by
  unfold cancelledOnFailure at h
  split at h
  · obtain ⟨h1, h2⟩ := List.mem_filter.mp h
    exact ⟨h1, by simpa using h2⟩
  · simp at h

/-- When the S-EAS and the T-EAS are main EASs of a proxy bundle, the other EASs of the bundle
may transfer their application contexts in the same step. -/
@[req "REQ-23558-8.8.2.6-007"]
def proxyTransfers (b : Bundle) (sEas tEas : String) (other : String → Option String) :
    List (String × String) :=
  if b.mainEasId == some sEas && b.mainEasId == some tEas then
    b.members.filterMap fun m => (other m).map (m, ·)
  else []

/-! ## Unused contexts and changes during planning (clauses 8.8.1.3 and 8.8.1.4) -/

/-- What an entity holds about a planned ACR. -/
structure Plan where
  id : AcrId
  expected : Option Location := none
  deriving Repr, DecidableEq

/-- For an ACR that the EEC initiated, when the expected behaviour changes the EEC re-sends the
ACR request with the current ACR and the updated information. -/
@[req "REQ-23558-8.8.1.3-001" "REQ-23558-8.8.1.4-003" "REQ-23558-8.8.1.4-004"]
def resendOnChange (p : Plan) (observed : Option Location) : Option Plan :=
  if observed = p.expected then none else some { p with expected := observed }

theorem resendOnChange_same (p : Plan) : resendOnChange p p.expected = none := by
  simp [resendOnChange]

/-- For an ACR that the S-EES initiated, the S-EES, acting as AF, detects the change from a
location report or a monitoring event report of the 5GC. -/
@[req "REQ-23558-8.8.1.4-001" "REQ-23558-8.8.1.4-002"]
def sEesPlanChange (p : Plan) (report : Location) : Bool := p.expected != some report

/-- To plan the continuity the EES may use the information of the EEC (AC schedule, expected
area and KPIs, preferred ECSPs) and the capabilities of the core network. -/
structure PlanningInput where
  schedule : List Window := []
  expectedArea : Option GeoArea := none
  acKpiMs : Option Nat := none
  preferredEcsps : List String := []
  core : List CoreCapability := eesCapabilities
  deriving Repr, DecidableEq

@[req "REQ-23558-8.8.1.2-001" "REQ-23558-8.8.1.2-002" "REQ-23558-8.8.1.2-003"]
def planningTargets (p : PlanningInput) (eess : List EesProfile) : List EesProfile :=
  eess.filter fun e => (p.preferredEcsps.isEmpty || p.preferredEcsps.contains e.ecsp) &&
    p.acKpiMs.all fun m => e.responseMs.all (· ≤ m)

/-! ## Capabilities for continuity (clauses 4.6, 5.2.11 and 8.8.1.1) -/

/-- What an EAS may use from its EES for continuity. -/
inductive ContinuityCapability where
  | subscribeEvents
  | discoverTargetEas
  | relocate
  deriving Repr, DecidableEq

@[req "REQ-23558-8.8.1.1-002" "REQ-23558-8.8.1.1-003" "REQ-23558-8.8.1.1-004"
  "REQ-23558-8.8.1.1-005"]
def easContinuityCapabilities : List ContinuityCapability :=
  [.subscribeEvents, .discoverTargetEas, .relocate]

/-- On the 5GC the EES or EAS, acting as AF, may use AF traffic influence. -/
@[req "REQ-23558-8.8.1.1-006"]
def mayInfluenceTraffic (core : CoreKind) : Bool := core == .fiveGc

/-- The kinds of application server that hold a context. -/
inductive ServerKind where
  | eas
  | cas
  deriving Repr, DecidableEq

/-- The relocations that the architecture supports: between EASs, from an EAS to a CAS and from
a CAS to an EAS. -/
@[req "REQ-23558-5.2.11.2-001" "REQ-23558-5.2.11.2-002" "REQ-23558-5.2.11.2-003"]
def relocationSupported : ServerKind → ServerKind → Bool
  | .cas, .cas => false
  | _, _ => true

/-- When no suitable EAS can serve the UE, the service session may move to a CAS. -/
@[req "REQ-23558-4.6-001"]
def serviceTarget (suitable : List EasProfile) (cas : String) : String :=
  match suitable with
  | p :: _ => p.key.endpoint
  | [] => cas

/-! ## Relocation with a CAS (clauses 8.8.2A and 8.8.2B) -/

/-- From an EAS to a CAS, initiated by the EEC: the CAS is found with service provisioning and
DNS, and this is repeated for each active AC without an EAS at the new location. -/
@[req "REQ-23558-8.8.2A.2-001" "REQ-23558-8.8.2A.2-002" "REQ-23558-8.8.2A.3-001"]
def acsNeedingCas (active : List String) (easAvailable : String → Bool) :
    List (String × List AcrAction) :=
  (active.filter (!easAvailable ·)).map (·, [.provisionService, .dnsDiscoverCas])

/-- Every active AC without an EAS is handled, and only those. -/
theorem mem_acsNeedingCas (active : List String) (f : String → Bool) (a : String) :
    (∃ l, (a, l) ∈ acsNeedingCas active f) ↔ a ∈ active ∧ f a = false := by
  constructor
  · rintro ⟨l, h⟩
    obtain ⟨b, hb, he⟩ := List.mem_map.mp h
    cases he
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hb
    exact ⟨h1, by simpa using h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨_, List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨h1, by simp [h2]⟩, rfl⟩⟩

/-- The UE may need a new PDU session to the CAS. -/
@[req "REQ-23558-8.8.2A.2-003" "REQ-23558-8.8.2A.3-002"]
def casSession (connected : Bool) : List AcrAction :=
  if connected then [] else [.establishPduSession]

/-- The S-EES may influence the traffic towards the CAS and tells the S-EAS to start the ACT. -/
@[req "REQ-23558-8.8.2A.2-004" "REQ-23558-8.8.2A.3-003" "REQ-23558-8.8.2A.4-002"
  "REQ-23558-8.8.2A.5-002"]
def toCasFlow (applicable : Bool) (sEas cas : String) : List AcrAction :=
  trafficInfluence applicable cas ++ [.notifyActStart sEas, .transferContext cas]

/-- With a CAS as target the S-EAS may decide after ACR monitoring events or on its own, the
S-EES may manage the ACR for it, or the S-EAS may perform the ACT directly (outside the
specification). -/
inductive ToCasDriver where
  | sEasDecides
  | eelManaged
  | directAct
  deriving Repr, DecidableEq

@[req "REQ-23558-8.8.2A.4-001" "REQ-23558-8.8.2A.5-001" "REQ-23558-8.8.2A.5-003"]
def toCasDriver (eelRequested local_ monitoringEvent : Bool) : ToCasDriver :=
  if eelRequested then .eelManaged
  else if local_ || monitoringEvent then .sEasDecides
  else .directAct

/-- To come back from a CAS, the EEC may obtain an AF specific or Edge UE ID from the S-EES,
which the CAS uses for EAS discovery, and may subscribe to notifications through SEAL for when
it is out of reach of the S-EES. -/
structure ReturnPreparation where
  ueId : Option UeIdentifier
  sealSubscription : Bool
  deriving Repr, DecidableEq

@[req "REQ-23558-8.8.2A.1-001" "REQ-23558-8.8.2A.1-002"]
def prepareReturn (id : IdResult) (mayLoseReach : Bool) : ReturnPreparation :=
  { ueId := match id with | .found i => some i | .notFound => none,
    sealSubscription := mayLoseReach }

/-- The CAS as source: it finds, through the last S-EES, an EES in the service area of the EEC,
then the T-EAS; it detects the need from monitoring events or on its own. -/
@[req "REQ-23558-8.8.2A.6-001" "REQ-23558-8.8.2A.6-002" "REQ-23558-8.8.2A.6-003"
  "REQ-23558-8.8.2A.6-004"]
def fromCasTarget (lastSEes : Option String) (selectTEes : String → Option String)
    (events : List AcrTrigger) : Option String :=
  if events.any (detects .cas) then lastSEes.bind selectTEes else none

/-- The CAS then acts as an S-EAS and may give the UE ID so that the S-EES identifies the UE. -/
@[req "REQ-23558-8.8.2A.6-005"]
def casDiscoveryRequest (cas : String) (ueId : Option String) : DiscoveryRequest :=
  { requestor := ueId.getD cas }

/-- Because an EAS may have a restricted service area, a UE that leaves the edge coverage uses
the CAS; the source EES transfers the context to the CAS through the CES over ECI-4, and later
the CES transfers it to the target EAS through the EES of that EDN. -/
@[req "REQ-23558-8.8.2B.1-001" "REQ-23558-8.8.2B.1-002" "REQ-23558-8.8.2B.1-003"]
def coverageFlow (sEas cas : String) (tEas : Option String) : List AcrStep :=
  let out : AcrId := { acId := "", ue := "", sEas, tEas := cas }
  [.initiate out, .transfer out, .succeed out] ++
  match tEas with
  | some t =>
    let back : AcrId := { acId := "", ue := "", sEas := cas, tEas := t }
    [.initiate back, .transfer back, .succeed back]
  | none => []

/-- The context follows the UE: from the source EAS to the CAS and then to the target EAS. -/
example : ((Acr.run { holders := ["s"] } (coverageFlow "s" "c" (some "t"))).holders) = ["t"] := by
  decide

end FiveGLean.TS23558
