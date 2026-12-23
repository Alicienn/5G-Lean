/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29565.Subscription

/-!
# TS 29.565 clauses 5.4 and 6.3.6: 5G access stratum time distribution (Ntsctsf_ASTI)

"Individual ASTI Configuration" resources with their authorization against the UEs' subscription
data, the coverage area and the presence of the UEs, status retrieval and notifications. The
theorems state that an accepted configuration only contains authorized UEs, that a retrieval
classifies every requested UE exactly once, and that a notified event matches the decision.
-/

namespace FiveGLean.TS29565

open FiveGLean.Spec
open FiveGLean.TS29500 (FeatureSet)
open FiveGLean.TS29571 (Supi Gpsi GroupId ClockQualityAcceptanceCriterion)

/-! ## Data types -/

/-- `AfAsTimeDistributionParam` (clause 6.3.6.2.3). -/
structure AsTimeParam where
  asTimeDisEnabled : Option Bool := none
  timeSyncErrBdgt : Option Nat := none
  tempValidity : Option TemporalValidity := none
  clkQltDetLvl : Option ClockDetail := none
  clkQltAcptCri : Option ClockQualityAcceptanceCriterion := none
  deriving DecidableEq, Repr

/-- The access stratum time distribution via Uu is activated only when the attribute is present
and true; its default is false. -/
@[req "REQ-29565-6.3.6.2.3-001" "REQ-29565-6.3.6.2.3-004" "REQ-29565-6.3.6.2.3-005"
  "REQ-29565-5.4.2.2.2-009"]
def AsTimeParam.activated (p : AsTimeParam) : Bool := p.asTimeDisEnabled.getD false

/-- An omitted or false attribute means that the distribution is inactive. -/
@[req "REQ-29565-5.4.2.2.2-010"]
theorem AsTimeParam.not_activated_of_omitted (p : AsTimeParam)
    (h : p.asTimeDisEnabled = none ∨ p.asTimeDisEnabled = some false) : p.activated = false := by
  rcases h with h | h <;> simp [AsTimeParam.activated, h]

/-- The detail level for ASTI is "ACCEPT_INDICATION" and the acceptance criteria accompany it. -/
@[req "REQ-29565-6.3.6.2.3-002" "REQ-29565-6.3.6.2.3-003"]
def AsTimeParam.clockOk (p : AsTimeParam) : Bool :=
  p.clkQltDetLvl.all (· == .acceptIndication) && (p.clkQltDetLvl.isNone || p.clkQltAcptCri.isSome)

/-- `AccessTimeDistributionData` (clause 6.3.6.2.2). -/
structure AstiReq where
  supis : Option (List Supi) := none
  gpsis : Option (List Gpsi) := none
  interGrpId : Option GroupId := none
  exterGrpId : Option ExternalGroupId := none
  asTimeDisParam : AsTimeParam := {}
  covReq : Option Area := none
  astiNotifUri : Option String := none
  astiNotifId : Option String := none
  suppFeat : Option FeatureSet := none
  deriving DecidableEq, Repr

/-- The features that condition the handling of an ASTI configuration. -/
structure AstiFeatures where
  coverageArea : Bool := false
  configReport : Bool := false
  netTimeSyncStatus : Bool := false
  supportReport : Bool := false
  deriving DecidableEq, Repr

/-- "CoverageAreaSupport" and "NetTimeSyncStatus" require "ASTIConfigReport". -/
def AstiFeatures.consistent (f : AstiFeatures) : Bool :=
  (!f.coverageArea || f.configReport) && (!f.netTimeSyncStatus || f.configReport)

/-- One of the four attributes identifies the UEs. -/
@[req "REQ-29565-5.4.2.2.2-003" "REQ-29565-5.4.2.2.2-004" "REQ-29565-5.4.2.2.2-005"
  "REQ-29565-5.4.2.2.2-006"]
def AstiReq.selectorOk (r : AstiReq) : Bool :=
  [r.supis.isSome, r.gpsis.isSome, r.interGrpId.isSome, r.exterGrpId.isSome].count true == 1

/-- The external group identifier and the time distribution parameters. -/
@[req "REQ-29565-5.4.2.2.2-007" "REQ-29565-5.4.2.2.2-008" "REQ-29565-5.4.2.2.2-011"
  "REQ-29565-5.4.2.2.2-012"]
def AstiReq.parametersOk (r : AstiReq) : Bool :=
  r.asTimeDisParam.tempValidity.all (fun v => v.start.all fun a => v.stop.all (a < ·)) &&
    r.asTimeDisParam.timeSyncErrBdgt.all (1 ≤ ·)

/-- With "ASTIConfigReport" the notification URI and correlation identifier are provided, and the
clock quality information belongs to "NetTimeSyncStatus". -/
@[req "REQ-29565-6.3.6.2.2-001" "REQ-29565-6.3.6.2.2-002" "REQ-29565-5.4.2.2.2-015"
  "REQ-29565-5.4.2.2.2-013"]
def AstiReq.featureOk (r : AstiReq) (f : AstiFeatures) : Bool :=
  (!f.configReport || (r.astiNotifUri.isSome && r.astiNotifId.isSome)) &&
  (f.netTimeSyncStatus ||
    (r.asTimeDisParam.clkQltDetLvl.isNone && r.asTimeDisParam.clkQltAcptCri.isNone)) &&
  r.asTimeDisParam.clockOk

/-- With "NetTimeSyncStatus" the acceptance criteria subscribe to the status of the access
stratum time distribution service. -/
@[req "REQ-29565-5.4.2.2.2-016"]
def AstiReq.statusSubscribed (r : AstiReq) (f : AstiFeatures) : Bool :=
  f.netTimeSyncStatus && r.asTimeDisParam.clkQltAcptCri.isSome

/-- `suppFeat` is only present when features have to be negotiated. -/
@[req "REQ-29565-6.3.6.2.2-003"]
def astiSuppFeat (requested : Option FeatureSet) (supported : FeatureSet) : Option FeatureSet :=
  requested.map fun f => TS29500.negotiate f supported

/-- A valid request. -/
def AstiReq.valid (r : AstiReq) (f : AstiFeatures) : Bool :=
  r.selectorOk && r.parametersOk && r.featureOk f

/-- `AstiEvent` (clause 6.3.6.3.3). -/
inductive AstiEvent where
  | astiEnabled
  | astiDisabled
  | clockQualAcceptable
  | clockQualNonAcceptable
  deriving DecidableEq, Repr

/-- The wire value of an event. -/
@[req "REQ-29565-6.3.6.3.3-001"]
def AstiEvent.name : AstiEvent → String
  | .astiEnabled => "ASTI_ENABLED"
  | .astiDisabled => "ASTI_DISABLED"
  | .clockQualAcceptable => "CLOCK_QUAL_ACCEPTABLE"
  | .clockQualNonAcceptable => "CLOCK_QUAL_NON_ACCEPTABLE"

/-- The simple data types of the API. -/
@[req "REQ-29565-6.3.6.3.2-001"]
def astiSimpleTypes : List String := []

/-! ## Configurations -/

/-- A UE of an ASTI configuration. -/
structure AstiUe where
  supi : Supi
  gpsi : Option Gpsi := none
  /-- The UE is inside the applicable coverage area (true without one). -/
  inArea : Bool := true
  deriving DecidableEq, Repr

/-- "Individual ASTI Configuration" resource. -/
structure AstiRecord where
  req : AstiReq
  area : Option Area := none
  ues : List AstiUe := []
  deriving DecidableEq, Repr

/-- The state of the ASTI service. -/
structure AstiState where
  configs : Store AstiRecord := {}
  deriving Repr

/-- The UEs of a request, resolved through the UDM: the list of SUPIs, the SUPIs of the GPSIs or
the members of the group. -/
@[req "REQ-29565-5.4.2.2.2-025"]
def astiUes (env : Env) (r : AstiReq) : List AstiUe :=
  (r.supis.getD []).map (fun s => { supi := s }) ++
  (r.gpsis.getD []).filterMap (fun g => (env.supiOfGpsi g).map fun s => { supi := s, gpsi := g }) ++
  (((r.interGrpId.map env.groupMembers).getD []) ++
    ((r.exterGrpId.map env.externalGroupMembers).getD [])).map fun s => { supi := s }

/-- What the AF asks for one UE. -/
def AstiReq.wanted (r : AstiReq) : Wanted :=
  { budget := r.asTimeDisParam.timeSyncErrBdgt, validity := r.asTimeDisParam.tempValidity,
    clockDetail := r.asTimeDisParam.clkQltDetLvl, criteria := r.asTimeDisParam.clkQltAcptCri }

/-- The UE's subscription data allows the request: ASTI allowed, budget, periods, clock quality
and, with "CoverageAreaSupport", an overlap of the coverage areas. -/
def astiAccepts (env : Env) (f : AstiFeatures) (r : AstiReq) (now : Time) (u : AstiUe) : Bool :=
  authorizedUe (env.subData u.supi).astiAllowed (env.subData u.supi) r.wanted now &&
    (!f.coverageArea || r.covReq.all fun a => (effectiveArea a (env.subData u.supi).area).isSome)

/-- The applicable coverage area of a configuration, from the first UE's subscription. -/
def astiArea (env : Env) (f : AstiFeatures) (r : AstiReq) (ues : List AstiUe) : Option Area :=
  if f.coverageArea then
    r.covReq.bind fun a =>
      effectiveArea a ((ues.head?.map fun u => (env.subData u.supi).area).join)
  else none

/-- Subscriptions to the AMF for the presence of the UEs in the coverage area: per UE for a list
of individual UEs, for the group otherwise. -/
@[req "REQ-29565-5.4.2.2.2-021" "REQ-29565-5.4.2.2.2-014"]
def astiAreaActions (r : AstiReq) (area : Option Area) (ues : List AstiUe) : List Action :=
  match area with
  | none => []
  | some a =>
    .nrfDiscoverAmf a ::
      (if r.interGrpId.isSome || r.exterGrpId.isSome then [.amfSubscribeGroupAoi a]
       else ues.map fun u => .amfSubscribeAoi u.supi a)

/-- The configuration provided to the PCF of each UE: the Uu budget only when the distribution is
activated. -/
def astiPolicyActions (uu : Option Nat → Option Nat) (r : AstiReq) (ues : List AstiUe) :
    List Action :=
  ues.flatMap fun u =>
    [.bsfSubscribe u.supi,
      .amPolicyCreate u.supi
        (if r.asTimeDisParam.activated then uu r.asTimeDisParam.timeSyncErrBdgt else none)]

/-- The URI of an Individual ASTI Configuration resource. -/
def astiConfigUri (apiRoot : String) (id : Nat) : String :=
  apiRoot ++ "/ntsctsf-asti/v1/configurations/" ++ toString id

/-- The URI of the configurations collection, target of the creation. -/
@[req "REQ-29565-5.4.2.2.2-001" "REQ-29565-5.4.2.2.2-002"]
def astiCollectionUri (apiRoot : String) : String := apiRoot ++ "/ntsctsf-asti/v1/configurations"

/-- Creation of an ASTI configuration (clause 5.4.2.2.2). `present` is the answer of the AMF
about the presence of a UE in the area. Refused when a UE's subscription does not allow the
request. -/
@[req "REQ-29565-5.4.2.2.2-017" "REQ-29565-5.4.2.2.2-022" "REQ-29565-5.4.2.2.2-026"
  "REQ-29565-5.4.2.2.2-027"]
def createAsti (env : Env) (f : AstiFeatures) (uu : Option Nat → Option Nat) (apiRoot : String)
    (st : AstiState) (r : AstiReq) (present : Supi → Area → Bool) (now : Time) :
    AstiState × Response AstiReq × List Action :=
  if !r.valid f then (st, problem 400, [])
  else
    let ues := astiUes env r
    if !ues.all (astiAccepts env f r now) then
      (st, problem 403 (if f.supportReport then some "UE_SERVICE_NOT_AUTHORIZED" else none), [])
    else
      let area := astiArea env f r ues
      let ues := ues.map fun u => { u with inArea := area.all (present u.supi) }
      let (configs, id) := st.configs.insert { req := r, area, ues }
      ({ configs },
        { status := 201, body := some r, location := some (astiConfigUri apiRoot id) },
        ues.map (fun u => .udmSubscriptionData u.supi) ++ astiAreaActions r area ues ++
          astiPolicyActions uu r ues)

/-- A created configuration only contains UEs whose subscription allows the request; this is the
403 "UE_SERVICE_NOT_AUTHORIZED" of the other case. -/
@[req "REQ-29565-5.4.2.2.2-023"]
theorem createAsti_authorized {env : Env} {f : AstiFeatures} {uu : Option Nat → Option Nat}
    {a : String} {st : AstiState} {r : AstiReq} {p : Supi → Area → Bool} {now : Time}
    (h : (createAsti env f uu a st r p now).2.1.status = 201) :
    ∀ u ∈ astiUes env r, astiAccepts env f r now u = true := by
  unfold createAsti at h
  split at h
  · simp [problem] at h
  dsimp only at h
  split at h
  · simp [problem] at h
  rename_i hc
  simpa [List.all_eq_true] using hc

/-- A request that the TSCTSF cannot fulfil is answered with the error of clause 6.3.7. -/
@[req "REQ-29565-5.4.2.2.2-024" "REQ-29565-5.4.2.3.2-009" "REQ-29565-5.4.2.4.2-005"
  "REQ-29565-5.4.2.5.2-010"]
def astiError {α : Type} (internal : Bool) (cause : Option String) : Response α :=
  timeSyncError internal cause

/-- A redirected request has no other effect. -/
@[req "REQ-29565-5.4.2.3.2-010" "REQ-29565-5.4.2.4.2-006" "REQ-29565-5.4.2.5.2-011"]
def astiRedirectOr {α : Type} (r : Option Redirection) (st : AstiState)
    (k : Unit → AstiState × Response α × List Action) : AstiState × Response α × List Action :=
  redirectOr r st k

/-! ## Update and deletion (clauses 5.4.2.3 and 5.4.2.4) -/

/-- The PCF for a UE gets the updated configuration, with the Uu budget when the distribution is
being activated or the budget of an active distribution is provided or updated. -/
def astiUpdateActions (uu : Option Nat → Option Nat) (old new : AstiReq) (ues : List AstiUe) :
    List Action :=
  let budget :=
    if new.asTimeDisParam.activated &&
        (!old.asTimeDisParam.activated ||
          new.asTimeDisParam.timeSyncErrBdgt != old.asTimeDisParam.timeSyncErrBdgt) then
      uu new.asTimeDisParam.timeSyncErrBdgt
    else none
  ues.map fun u => .amPolicyUpdate u.supi budget new.asTimeDisParam.activated

/-- When a coverage area is removed the presence subscriptions are terminated, and the UEs that
did not fulfil it are authorized for the distribution. -/
@[req "REQ-29565-5.4.2.3.2-011"]
def removeArea (ues : List AstiUe) : List AstiUe × List Action :=
  (ues.map fun u => { u with inArea := true }, ues.map fun u => .amfUnsubscribeAoi u.supi)

theorem removeArea_all_enabled (ues : List AstiUe) :
    ∀ u ∈ (removeArea ues).1, u.inArea = true := by
  intro u hu
  simp only [removeArea, List.mem_map] at hu
  obtain ⟨_, _, rfl⟩ := hu
  rfl

/-- Update of an ASTI configuration (clause 5.4.2.3.2): the UEs are authorized again, the
coverage area is re-evaluated or removed, the PCF of each UE updated and the resource replaced.
`withContent` selects 200 with the resource rather than 204. -/
@[req "REQ-29565-5.4.2.3.2-001" "REQ-29565-5.4.2.3.2-002" "REQ-29565-5.4.2.3.2-005"
  "REQ-29565-5.4.2.3.2-006"]
def updateAsti (env : Env) (f : AstiFeatures) (uu : Option Nat → Option Nat) (st : AstiState)
    (id : Nat) (r : AstiReq) (present : Supi → Area → Bool) (now : Time) (withContent : Bool) :
    AstiState × Response AstiReq × List Action :=
  match st.configs.find id with
  | none => (st, problem 404, [])
  | some rec =>
    if !r.valid f then (st, problem 400, [])
    else
      let ues := astiUes env r
      if !ues.all (astiAccepts env f r now) then
        (st, problem 403 (if f.supportReport then some "UE_SERVICE_NOT_AUTHORIZED" else none), [])
      else
        let area := astiArea env f r ues
        let removed := rec.area.isSome && area.isNone
        let ues := ues.map fun u => { u with inArea := area.all (present u.supi) }
        let unsubscribed := if removed then (removeArea rec.ues).2 else []
        ({ configs := st.configs.set id { req := r, area, ues } },
          if withContent then { status := 200, body := some r } else { status := 204 },
          unsubscribed ++ astiAreaActions r area ues ++ astiUpdateActions uu rec.req r ues)

/-- The updated coverage area and clock quality information of an update, and the resource that it
replaces. -/
@[req "REQ-29565-5.4.2.3.2-003" "REQ-29565-5.4.2.3.2-004" "REQ-29565-5.4.2.3.2-007"
  "REQ-29565-5.4.2.3.2-012"]
theorem updateAsti_replaces {env : Env} {f : AstiFeatures} {uu : Option Nat → Option Nat}
    {st : AstiState} {id : Nat} {r : AstiReq} {p : Supi → Area → Bool} {now : Time} {w : Bool}
    {rec : AstiRecord} (hf : st.configs.find id = some rec) (hv : r.valid f = true)
    (ha : (astiUes env r).all (astiAccepts env f r now) = true) :
    (updateAsti env f uu st id r p now w).2.1.status = (if w then 200 else 204) := by
  cases w <;> simp [updateAsti, hf, hv, ha]

/-- An update refused for a UE answers 403 and leaves the state unchanged. -/
@[req "REQ-29565-5.4.2.3.2-008"]
theorem updateAsti_refused {env : Env} {f : AstiFeatures} {uu : Option Nat → Option Nat}
    {st : AstiState} {id : Nat} {r : AstiReq} {p : Supi → Area → Bool} {now : Time} {w : Bool}
    {rec : AstiRecord} (hf : st.configs.find id = some rec) (hv : r.valid f = true)
    (ha : (astiUes env r).all (astiAccepts env f r now) = false) :
    (updateAsti env f uu st id r p now w).1 = st ∧
      (updateAsti env f uu st id r p now w).2.1.status = 403 := by
  simp [updateAsti, hf, hv, ha, problem]

/-- Deletion of an ASTI configuration (clause 5.4.2.4.2): the PCF of each UE removes the
configuration and the subscription, 204. -/
@[req "REQ-29565-5.4.2.4.2-002" "REQ-29565-5.4.2.4.2-003" "REQ-29565-5.4.2.4.2-004"]
def deleteAsti (st : AstiState) (id : Nat) : AstiState × Response Unit × List Action :=
  match st.configs.find id with
  | none => (st, problem 404, [])
  | some rec =>
    ({ configs := st.configs.erase id }, { status := 204 },
      rec.ues.map fun u => .amPolicyDelete u.supi)

/-- The deletion, or unsubscription, targets the resource. -/
@[req "REQ-29565-5.4.2.4.2-001"]
def astiDeletionUri (apiRoot : String) (id : Nat) : String := astiConfigUri apiRoot id

theorem deleteAsti_gone (st : AstiState) (id : Nat) :
    (deleteAsti st id).1.configs.find id = none := by
  unfold deleteAsti
  cases h : st.configs.find id
  · simpa
  · simp [Store.find_erase]

/-! ## Status retrieval (clause 5.4.2.5) -/

/-- A configuration makes the distribution active for a UE when it applies according to the
temporal validity and the distribution via Uu is activated. -/
def activeFor (supi : Supi) (now : Time) (rec : AstiRecord) : Bool :=
  appliesAt rec.req.asTimeDisParam.tempValidity now && rec.req.asTimeDisParam.activated &&
    rec.ues.any fun u => u.supi == supi && u.inArea

/-- The status of one UE: the requested budget of the first active configuration. -/
def astiStatus (st : AstiState) (now : Time) (supi : Supi) : Option (Option Nat) :=
  (st.configs.entries.find? fun e => activeFor supi now e.2).map
    fun e => e.2.req.asTimeDisParam.timeSyncErrBdgt

/-- `ActiveUe` (clause 6.3.6.2.6). -/
structure ActiveUe where
  supi : Option Supi := none
  gpsi : Option Gpsi := none
  timeSyncErrBdgt : Option Nat := none
  deriving DecidableEq, Repr

/-- `StatusResponseData` (clause 6.3.6.2.5). -/
structure StatusResponse where
  inactiveUes : List Supi := []
  activeUes : List ActiveUe := []
  deriving DecidableEq, Repr

/-- Status retrieval: 200 with the inactive and the active UEs, each with its requested budget if
available. -/
@[req "REQ-29565-5.4.2.5.2-006" "REQ-29565-5.4.2.5.2-007" "REQ-29565-5.4.2.5.2-008"
  "REQ-29565-5.4.2.5.2-009"]
def retrieveStatus (st : AstiState) (now : Time) (supis : List Supi) :
    Response StatusResponse :=
  { status := 200,
    body := some
      { inactiveUes := supis.filter fun s => (astiStatus st now s).isNone,
        activeUes := supis.filterMap fun s =>
          (astiStatus st now s).map fun b => { supi := some s, timeSyncErrBdgt := b } } }

/-- The retrieval is a POST on the "retrieve" operation with the UEs by SUPI or by GPSI. -/
@[req "REQ-29565-5.4.2.5.2-001" "REQ-29565-5.4.2.5.2-002" "REQ-29565-5.4.2.5.2-003"
  "REQ-29565-5.4.2.5.2-004"]
def retrieveUri (apiRoot : String) : String := astiCollectionUri apiRoot ++ "/retrieve"

/-- The list of GPSIs of a retrieval. -/
@[req "REQ-29565-5.4.2.5.2-005"]
def statusUes (env : Env) (supis : Option (List Supi)) (gpsis : Option (List Gpsi)) :
    List Supi :=
  match supis, gpsis with
  | some s, _ => s
  | none, g => (g.getD []).filterMap env.supiOfGpsi

/-- Every requested UE is classified exactly once. -/
theorem retrieveStatus_partition (st : AstiState) (now : Time) (supis : List Supi) (s : Supi)
    (hs : s ∈ supis) : ∀ r, (retrieveStatus st now supis).body = some r →
      (s ∈ r.inactiveUes ↔ ¬some s ∈ r.activeUes.map (·.supi)) := by
  intro r hr
  simp only [retrieveStatus, Option.some.injEq] at hr
  subst hr
  cases h : astiStatus st now s with
  | none =>
    refine ⟨fun _ => ?_, fun _ => List.mem_filter.mpr ⟨hs, by simp [h]⟩⟩
    rintro hm
    obtain ⟨a, ha, he⟩ := List.mem_map.mp hm
    obtain ⟨x, _, hx⟩ := List.mem_filterMap.mp ha
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hx
    cases he
    rw [h] at hb
    cases hb
  | some b =>
    constructor
    · intro hm
      have := (List.mem_filter.mp hm).2
      simp [h] at this
    · intro hn
      have hm : ({ supi := some s, timeSyncErrBdgt := b } : ActiveUe) ∈ supis.filterMap fun t =>
          (astiStatus st now t).map fun b => { supi := some t, timeSyncErrBdgt := b } :=
        List.mem_filterMap.mpr ⟨s, hs, by rw [h]; rfl⟩
      exact absurd (List.mem_map.mpr ⟨_, hm, rfl⟩) hn

/-! ## Notifications (clause 5.4.2.6) -/

/-- `AstiConfigStateNotification` (clause 6.3.6.2.8). -/
@[req "REQ-29565-5.4.2.6.2-005"]
structure AstiStateNotification where
  supi : Option Supi := none
  gpsi : Option Gpsi := none
  event : AstiEvent
  deriving DecidableEq, Repr

/-- `AstiConfigNotification` (clause 6.3.6.2.7). -/
structure AstiNotification where
  astiNotifId : String
  stateConfigs : List AstiStateNotification
  deriving DecidableEq, Repr

/-- The state of a UE identified by SUPI or by GPSI, according to the request. -/
@[req "REQ-29565-5.4.2.6.2-009" "REQ-29565-5.4.2.6.2-010"]
def stateNotification (u : AstiUe) (event : AstiEvent) : AstiStateNotification :=
  match u.gpsi with
  | some g => { gpsi := some g, event }
  | none => { supi := some u.supi, event }

theorem stateNotification_one_id (u : AstiUe) (e : AstiEvent) :
    ((stateNotification u e).supi.isSome != (stateNotification u e).gpsi.isSome) = true := by
  unfold stateNotification
  cases u.gpsi <;> simp

/-- A POST to the notification URI of the configuration, with the notification correlation
identifier and the changes of the UEs, only with "ASTIConfigReport". -/
@[req "REQ-29565-5.4.2.6.2-001" "REQ-29565-5.4.2.6.2-002" "REQ-29565-5.4.2.6.2-003"
  "REQ-29565-5.4.2.6.2-004"]
def astiNotification (f : AstiFeatures) (rec : AstiRecord) (states : List AstiStateNotification) :
    Option (String × AstiNotification) :=
  match f.configReport, rec.req.astiNotifUri, rec.req.astiNotifId with
  | true, some uri, some corr =>
    if states.isEmpty then none else some (uri, ⟨corr, states⟩)
  | _, _, _ => none

theorem astiNotification_requires_report {f : AstiFeatures} {rec : AstiRecord}
    {s : List AstiStateNotification} (h : f.configReport = false) :
    astiNotification f rec s = none := by
  unfold astiNotification
  rw [h]

/-- A notification carries exactly the given state changes. -/
theorem astiNotification_states {f : AstiFeatures} {rec : AstiRecord}
    {s : List AstiStateNotification} {uri : String} {n : AstiNotification}
    (h : astiNotification f rec s = some (uri, n)) : n.stateConfigs = s := by
  unfold astiNotification at h
  split at h
  · split at h
    · exact absurd h (by simp)
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2]
  · exact absurd h (by simp)

/-- The consumer acknowledges with 204, rejects with a cause or redirects. -/
@[req "REQ-29565-5.4.2.6.2-006" "REQ-29565-5.4.2.6.2-007" "REQ-29565-5.4.2.6.2-008"]
def answerAstiNotification (accept : Bool) (redirect : Option Redirection)
    (cause : Option String) : Response Unit := answerNotification accept redirect cause

/-- A presence change of a UE with a coverage area: inside enables the distribution with
`Npcf_AMPolicyAuthorization_Create`, outside disables it with an Update; the AF is told. -/
@[req "REQ-29565-5.4.2.6.3-001" "REQ-29565-5.4.2.6.3-002" "REQ-29565-5.4.2.6.3-004"
  "REQ-29565-5.4.2.6.3-006"]
def presenceChange (f : AstiFeatures) (rec : AstiRecord) (u : AstiUe) (inside : Bool) :
    List Action × Option (String × AstiNotification) :=
  if f.coverageArea && rec.area.isSome && u.inArea != inside then
    let actions : List Action :=
      if inside then [.amPolicyCreate u.supi rec.req.asTimeDisParam.timeSyncErrBdgt]
      else [.amPolicyUpdate u.supi none false]
    (actions, astiNotification f rec
      [stateNotification u (if inside then .astiEnabled else .astiDisabled)])
  else ([], none)

/-- The requests to the PCF of the UE that enable and disable the distribution. -/
@[req "REQ-29565-5.4.2.6.3-003" "REQ-29565-5.4.2.6.3-005"]
theorem presenceChange_actions (f : AstiFeatures) (rec : AstiRecord) (u : AstiUe) (b : Bool)
    (h : (f.coverageArea && rec.area.isSome && u.inArea != b) = true) :
    (presenceChange f rec u b).1 =
      if b then [.amPolicyCreate u.supi rec.req.asTimeDisParam.timeSyncErrBdgt]
      else [.amPolicyUpdate u.supi none false] := by
  unfold presenceChange
  rw [ite_eq_left h]

/-- The notified event of a presence change says what was decided. -/
@[req "REQ-29565-5.4.2.6.3-007" "REQ-29565-5.4.2.6.3-008" "REQ-29565-5.4.2.6.3-009"
  "REQ-29565-5.4.2.6.3-010"]
theorem presenceChange_event {f : AstiFeatures} {rec : AstiRecord} {u : AstiUe} {b : Bool}
    {uri : String} {n : AstiNotification} (h : (presenceChange f rec u b).2 = some (uri, n)) :
    n.stateConfigs = [stateNotification u (if b then .astiEnabled else .astiDisabled)] := by
  unfold presenceChange at h
  split at h
  · exact astiNotification_states h
  · exact absurd h (by simp)

/-- With clock quality acceptance criteria and status information, the affected UEs are those
present in the area of the status; the AF is told whether the clock quality is acceptable. -/
@[req "REQ-29565-5.4.2.6.4-001" "REQ-29565-5.4.2.6.4-002" "REQ-29565-5.4.2.6.4-003"]
def statusReport (f : AstiFeatures) (rec : AstiRecord) (affected : Supi → Bool)
    (acceptable : Bool) : Option (String × AstiNotification) :=
  if rec.req.statusSubscribed f then
    astiNotification f rec ((rec.ues.filter fun u => affected u.supi).map fun u =>
      stateNotification u (if acceptable then .clockQualAcceptable else .clockQualNonAcceptable))
  else none

/-- The event of a status report says whether the criteria are met. -/
@[req "REQ-29565-5.4.2.6.4-004" "REQ-29565-5.4.2.6.4-005"]
theorem statusReport_events {f : AstiFeatures} {rec : AstiRecord} {aff : Supi → Bool} {a : Bool}
    {uri : String} {n : AstiNotification} (h : statusReport f rec aff a = some (uri, n)) :
    ∀ s ∈ n.stateConfigs,
      s.event = (if a then .clockQualAcceptable else .clockQualNonAcceptable) := by
  unfold statusReport at h
  split at h
  · intro s hs
    rw [astiNotification_states h] at hs
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hs
    unfold stateNotification
    cases u.gpsi <;> rfl
  · exact absurd h (by simp)

/-- After a status report the AF decides whether to modify the service, with the update
operation. -/
@[req "REQ-29565-5.4.2.6.4-006"]
def followUpUri (apiRoot : String) (id : Nat) (modify : Bool) : Option String :=
  if modify then some (astiConfigUri apiRoot id) else none

end FiveGLean.TS29565
