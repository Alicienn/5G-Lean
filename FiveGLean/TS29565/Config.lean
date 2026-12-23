/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29565.Subscription

/-!
# TS 29.565 clauses 5.2.2.5 to 5.2.2.8: time synchronization configurations

An "Individual Time Synchronization Exposure Configuration" activates a PTP instance for the UEs
of a subscription. It is pending while its temporal validity has not started, active afterwards,
and deleted when the stop time is reached. `tick` is the clock; the theorems state that after it an
active configuration lies inside its validity window.
-/

namespace FiveGLean.TS29565

open FiveGLean.Spec
open FiveGLean.TS29571 (Supi Gpsi ClockQualityAcceptanceCriterion)

/-- What the AF asks of each UE. -/
def ConfigReq.wanted (c : ConfigReq) : Wanted :=
  { budget := c.timeSyncErrBdgt, validity := c.tempValidity, clockDetail := c.clkQltDetLvl,
    criteria := c.clkQltAcptCri }

/-- A UE of a configuration with its matched AF session. -/
structure ConfigUe where
  supi : Supi
  session : Nat
  /-- The AMF reports the UE inside the coverage area (true without a coverage area). -/
  inArea : Bool := true
  deriving DecidableEq, Repr

/-- Whether a configuration waits for its start time. -/
inductive Phase where
  | pending
  | active
  deriving DecidableEq, Repr

/-- "Individual Time Synchronization Exposure Configuration" resource. -/
structure ConfigRecord where
  subscription : Nat
  req : ConfigReq
  area : Option Area := none
  phase : Phase := .active
  ues : List ConfigUe := []
  deriving DecidableEq, Repr

/-- The state of the configurations. -/
structure CfgState where
  configs : Store ConfigRecord := {}
  deriving Repr

/-- The feature support that conditions the handling of a configuration. -/
structure ConfigFeatures where
  coverageArea : Bool := false
  netTimeSyncStatus : Bool := false
  corr : Bool := false
  supportReport : Bool := false
  deriving DecidableEq, Repr

/-- The URI of the configuration collection of a subscription. -/
@[req "REQ-29565-5.2.2.5.2-001" "REQ-29565-5.2.2.5.2-002"]
def configurationsUri (apiRoot : String) (sub : Nat) : String :=
  subscriptionUri apiRoot sub ++ "/configurations"

/-- The URI of an individual configuration, target of the update and of the deletion. -/
@[req "REQ-29565-5.2.2.6.2-001" "REQ-29565-5.2.2.7.2-001"]
def configurationUri (apiRoot : String) (sub id : Nat) : String :=
  configurationsUri apiRoot sub ++ "/" ++ toString id

/-- The sessions that a configuration targets: those of the subscription that suit the requested
PTP instance, as told by `suitable`. -/
def targeted (st : TsState) (rec : SubRecord) (suitable : Session → Bool) : List Session :=
  st.sessions.filter fun s => rec.sessions.contains s.id && suitable s

/-- The coverage area that applies to a UE, given the requested one. A request without coverage
area, or without "CoverageAreaSupport", is not restricted. -/
def areaFor (f : ConfigFeatures) (d : SubData) (requested : Option Area) :
    Option (Option Area) :=
  match f.coverageArea, requested with
  | true, some r => (effectiveArea r d.area).map some
  | _, _ => some none

/-- A UE accepts a configuration: its subscription allows the requested parameters and the
requested coverage area overlaps the authorized one. -/
def acceptsConfig (env : Env) (f : ConfigFeatures) (c : ConfigReq) (now : Time) (s : Session) :
    Bool :=
  authorizedUe (env.subData s.supi).gptpAllowed (env.subData s.supi) c.wanted now &&
    (areaFor f (env.subData s.supi) c.covReq).isSome

/-- The phase with which a configuration enters: it waits when the start time is in the future. -/
@[req "REQ-29565-5.2.2.5.2-019"]
def entryPhase (v : Option TemporalValidity) (now : Time) : Phase :=
  match v.bind (·.start) with
  | some a => if now < a then .pending else .active
  | none => .active

/-- The subscriptions to UPF and NG-RAN time synchronization status, once the requested clock
quality criteria are within the authorized ones. -/
def statusSubscriptions (f : ConfigFeatures) (c : ConfigReq) (u : ConfigUe) : List Action :=
  if f.netTimeSyncStatus && c.clkQltAcptCri.isSome then
    [.upfStatusSubscribe u.session, .ngranStatusSubscribe u.supi]
  else []

/-- The requests that activate a configuration for its UEs inside the coverage area: PTP instance
through the PCF of the PDU session, access stratum time distribution and Uu budget through the PCF
of the UE, subscription to newly registered PCFs, and status reports. -/
def activationActions (f : ConfigFeatures) (uu : Option Nat → Option Nat) (c : ConfigReq)
    (ues : List ConfigUe) : List Action :=
  (ues.filter (·.inArea)).flatMap fun u =>
    [.ptpConfigure u.session, .bsfSubscribe u.supi, .amPolicyCreate u.supi (uu c.timeSyncErrBdgt)]
      ++ statusSubscriptions f c u

/-- The requests that a coverage area needs: discovery of the AMFs serving it and subscription to
the presence of each UE in it. -/
@[req "REQ-29565-5.2.2.5.2-026" "REQ-29565-5.2.2.6.2-033"]
def coverageActions (area : Option Area) (ues : List ConfigUe) : List Action :=
  match area with
  | none => []
  | some a => .nrfDiscoverAmf a :: ues.map fun u => .amfSubscribeAoi u.supi a

/-- Creation of a configuration (clause 5.2.2.5.2). `uu` computes the Uu budget (TS 23.501
clause 5.27.1.9). Refused when a targeted UE does not allow the requested parameters. -/
@[req "REQ-29565-5.2.2.5.2-015" "REQ-29565-5.2.2.5.2-016" "REQ-29565-5.2.2.5.2-017"
  "REQ-29565-5.2.2.5.2-021"]
def createConfig (env : Env) (f : ConfigFeatures) (uu : Option Nat → Option Nat)
    (apiRoot : String) (ts : TsState) (st : CfgState) (sub : Nat) (c : ConfigReq)
    (suitable : Session → Bool) (now : Time) : CfgState × Response ConfigReq × List Action :=
  match ts.subs.find sub with
  | none => (st, problem 404, [])
  | some rec =>
    let sessions := targeted ts rec suitable
    if !c.valid f.corr then (st, problem 400, [])
    else if !sessions.all (acceptsConfig env f c now) then (st, refusal f.supportReport, [])
    else
      let area := sessions.head?.bind fun s => (areaFor f (env.subData s.supi) c.covReq).join
      let ues : List ConfigUe := sessions.map fun s => { supi := s.supi, session := s.id }
      let phase := entryPhase c.tempValidity now
      let (configs, id) := st.configs.insert
        { subscription := sub, req := c, area, phase, ues }
      ({ configs },
        { status := 201, body := some c, location := some (configurationUri apiRoot sub id) },
        coverageActions area ues ++
          (if phase = .active then activationActions f uu c ues else []))

/-- The UEs of a created configuration are exactly UEs whose subscription allows the requested
parameters and whose coverage area overlaps the requested one. -/
@[req "REQ-29565-5.2.2.5.2-023"]
theorem createConfig_authorized {env : Env} {f : ConfigFeatures} {uu : Option Nat → Option Nat}
    {a : String} {ts : TsState} {st : CfgState} {sub : Nat} {c : ConfigReq}
    {suit : Session → Bool} {now : Time} {rec : SubRecord} (hf : ts.subs.find sub = some rec)
    (h : (createConfig env f uu a ts st sub c suit now).2.1.status = 201) :
    ∀ s ∈ targeted ts rec suit, acceptsConfig env f c now s = true := by
  unfold createConfig at h
  simp only [hf] at h
  split at h
  · simp [problem] at h
  split at h
  · simp [refusal, problem] at h
  · rename_i hc
    simpa [List.all_eq_true] using hc

/-- A configuration pending its start time triggers no activation. -/
theorem entryPhase_pending {v : TemporalValidity} {a now : Time} (hv : v.start = some a)
    (h : now < a) : entryPhase (some v) now = .pending := by
  simp [entryPhase, hv, h]

theorem entryPhase_active {v : Option TemporalValidity} {now : Time}
    (h : entryPhase v now = .active) : ∀ x ∈ v, ∀ a ∈ x.start, a ≤ now := by
  intro x hx a ha
  cases hx
  simp only [Option.mem_def] at ha
  simp only [entryPhase, Option.bind_some, ha] at h
  split at h
  · cases h
  · rename_i hn
    exact Nat.le_of_not_lt hn

/-! ## Deletion and the clock -/

/-- The requests that remove a configuration: disable the PTP instance through the PCFs of the PDU
sessions and remove the time synchronization error budget through the PCF of the UEs. -/
@[req "REQ-29565-5.2.2.7.2-004" "REQ-29565-5.2.2.7.2-005"]
def removalActions (rec : ConfigRecord) : List Action :=
  rec.ues.flatMap fun u => [.ptpDisable u.session, .amPolicyDelete u.supi]

/-- Deletion of a configuration (clause 5.2.2.7.2): 204 and removal. -/
@[req "REQ-29565-5.2.2.7.2-002" "REQ-29565-5.2.2.7.2-003"]
def deleteConfig (st : CfgState) (id : Nat) : CfgState × Response Unit × List Action :=
  match st.configs.find id with
  | none => (st, problem 404, [])
  | some rec => ({ configs := st.configs.erase id }, { status := 204 }, removalActions rec)

theorem deleteConfig_gone (st : CfgState) (id : Nat) :
    (deleteConfig st id).1.configs.find id = none := by
  unfold deleteConfig
  cases h : st.configs.find id
  · simpa
  · simp [Store.find_erase]

/-- The stop time of a configuration is reached. -/
def expired (rec : ConfigRecord) (now : Time) : Bool :=
  (rec.req.tempValidity.bind (·.stop)).any (· ≤ now)

/-- A pending configuration whose start time is reached becomes active. -/
def wake (rec : ConfigRecord) (now : Time) : ConfigRecord :=
  if rec.phase = .pending && entryPhase rec.req.tempValidity now = .active then
    { rec with phase := .active } else rec

/-- The clock of the TSCTSF: configurations whose stop time is reached are removed as by a
ConfigDelete without any interaction with the AF, pending ones whose start time is reached are
activated. -/
@[req "REQ-29565-5.2.2.5.2-020" "REQ-29565-5.2.2.6.2-018"]
def tick (f : ConfigFeatures) (uu : Option Nat → Option Nat) (st : CfgState) (now : Time) :
    CfgState × List Action :=
  let gone := st.configs.entries.filter fun e => expired e.2 now
  let kept := st.configs.entries.filter fun e => !expired e.2 now
  let started := kept.filter fun e => e.2.phase = .pending && (wake e.2 now).phase = .active
  ({ configs := { st.configs with entries := kept.map fun e => (e.1, wake e.2 now) } },
    gone.flatMap (fun e => removalActions e.2) ++
      started.flatMap fun e => activationActions f uu e.2.req e.2.ues)

/-- No configuration survives its stop time. -/
theorem tick_not_expired (f : ConfigFeatures) (uu : Option Nat → Option Nat) (st : CfgState)
    (now : Time) : ∀ e ∈ (tick f uu st now).1.configs.entries, expired e.2 now = false := by
  intro e he
  simp only [tick, List.mem_map, List.mem_filter] at he
  obtain ⟨e0, ⟨_, h0⟩, rfl⟩ := he
  have hw : expired (wake e0.2 now) now = expired e0.2 now := by
    unfold wake expired
    split <;> rfl
  simpa [hw] using h0

/-- A configuration that is waiting has a start time in the future and an active one has started:
this holds after every tick. -/
theorem tick_phase (f : ConfigFeatures) (uu : Option Nat → Option Nat) (st : CfgState)
    (now : Time)
    (h : ∀ e ∈ st.configs.entries, e.2.phase = .active →
      entryPhase e.2.req.tempValidity now = .active) :
    ∀ e ∈ (tick f uu st now).1.configs.entries,
      (e.2.phase = .active ↔ entryPhase e.2.req.tempValidity now = .active) := by
  intro e he
  simp only [tick, List.mem_map, List.mem_filter] at he
  obtain ⟨e0, ⟨h0, _⟩, rfl⟩ := he
  have hr : (wake e0.2 now).req = e0.2.req := by unfold wake; split <;> rfl
  simp only [hr]
  cases hp : e0.2.phase
  · by_cases ha : entryPhase e0.2.req.tempValidity now = .active
    · simp [wake, hp, ha]
    · simp [wake, hp, ha]
  · have := h e0 h0 hp
    simp [wake, hp, this]

/-! ## Update of the temporal validity (clause 5.2.2.6.2) -/

/-- What an update of the temporal validity condition makes the TSCTSF do. -/
inductive ValidityPlan where
  /-- Apply the configuration now. -/
  | applyNow
  /-- Keep the authorized configuration until the start time. -/
  | waitForStart
  /-- Remove the applied configuration as by a ConfigDelete, then wait for the new start. -/
  | removeThenWait
  /-- Keep the applied configuration. -/
  | keep
  /-- The stop time is reached: proceed as ConfigDelete. -/
  | remove
  deriving DecidableEq, Repr

/-- The handling of a condition that was not provided before: wait for a future start, apply
otherwise, and remove once the stop time is past. -/
@[req "REQ-29565-5.2.2.6.2-016" "REQ-29565-5.2.2.6.2-017"]
def newValidityPlan (v : TemporalValidity) (now : Time) : ValidityPlan :=
  if v.stop.any (· ≤ now) then .remove
  else if entryPhase (some v) now = .pending then .waitForStart
  else .applyNow

/-- The plan for an update of the temporal validity condition of a configuration in `phase`. A
removed condition is ignored; a configuration that was not applied yet is treated as one whose
condition was not provided before. -/
@[req "REQ-29565-5.2.2.6.2-015" "REQ-29565-5.2.2.6.2-019" "REQ-29565-5.2.2.6.2-020"
  "REQ-29565-5.2.2.6.2-021"]
def validityPlan (old new : Option TemporalValidity) (phase : Phase) (now : Time) :
    ValidityPlan :=
  match old, new with
  | _, none => .applyNow
  | none, some v => newValidityPlan v now
  | some _, some v =>
    match phase with
    | .pending => newValidityPlan v now
    | .active =>
      if v.stop.any (· ≤ now) then .remove
      else if entryPhase (some v) now = .pending then .removeThenWait
      else .keep

/-- A configuration that was waiting for its start time is replanned as a new one. -/
@[req "REQ-29565-5.2.2.6.2-022"]
theorem validityPlan_pending (o v : TemporalValidity) (now : Time) :
    validityPlan (some o) (some v) .pending now = newValidityPlan v now := rfl

/-- The plan never applies or keeps a configuration outside the new window. -/
theorem validityPlan_sound {old new : Option TemporalValidity} {phase : Phase} {now : Time}
    (h : validityPlan old new phase now = .applyNow ∨
      validityPlan old new phase now = .keep) : appliesAt new now = true := by
  cases new with
  | none => rfl
  | some v =>
    have key : v.stop.any (· ≤ now) = false → entryPhase (some v) now ≠ .pending →
        appliesAt (some v) now = true := by
      intro h1 h2
      have ha : entryPhase (some v) now = .active := by
        cases hp : entryPhase (some v) now
        · exact absurd hp h2
        · rfl
      have hs := entryPhase_active ha v rfl
      simp only [appliesAt, TemporalValidity.appliesAt, Option.all_some, Bool.and_eq_true]
      constructor
      · cases hv : v.start with
        | none => rfl
        | some a => simpa using hs a hv
      · cases hv : v.stop with
        | none => rfl
        | some a =>
          rw [hv] at h1
          simp only [Option.any_some, decide_eq_false_iff_not, Nat.not_le] at h1
          simpa using h1
    have hnew : newValidityPlan v now = .applyNow ∨ newValidityPlan v now = .keep →
        appliesAt (some v) now = true := by
      intro hn
      unfold newValidityPlan at hn
      split at hn
      · simp at hn
      split at hn
      · simp at hn
      rename_i h1 h2
      exact key (by simpa using h1) h2
    cases old with
    | none => exact hnew h
    | some o =>
      cases phase with
      | pending => exact hnew h
      | active =>
        simp only [validityPlan] at h
        split at h
        · simp at h
        split at h
        · simp at h
        rename_i h1 h2
        exact key (by simpa using h1) h2

/-! ## Update of a configuration (clause 5.2.2.6.2) -/

/-- The attributes that an update has to carry: the same mandatory ones as the creation. -/
@[req "REQ-29565-5.2.2.6.2-002" "REQ-29565-5.2.2.6.2-003" "REQ-29565-5.2.2.6.2-028"
  "REQ-29565-5.2.2.6.2-029"]
def updateInstanceOk (c : ConfigReq) : Bool := c.instanceOk && c.timeDom.isSome

/-- The notification attributes and the port identifiers of an update. -/
@[req "REQ-29565-5.2.2.6.2-004" "REQ-29565-5.2.2.6.2-030" "REQ-29565-5.2.2.6.2-031"]
def updateTargetsOk (c : ConfigReq) (corr : Bool) : Bool := c.portsOk corr && c.notificationOk

/-- The optional attributes of an update. -/
@[req "REQ-29565-5.2.2.6.2-005" "REQ-29565-5.2.2.6.2-006" "REQ-29565-5.2.2.6.2-007"
  "REQ-29565-5.2.2.6.2-008"]
def updateOptionalOk (c : ConfigReq) : Bool := c.optionalOk

/-- The temporal validity condition of an update. -/
@[req "REQ-29565-5.2.2.6.2-009"]
def updateValidityOk (c : ConfigReq) : Bool := c.validityOk

/-- The updated clock quality criteria are within the authorized ones and no result is available
yet, so the TSCTSF subscribes to the status reports. -/
@[req "REQ-29565-5.2.2.6.2-013" "REQ-29565-5.2.2.6.2-014"]
def clockResubscriptions (env : Env) (f : ConfigFeatures) (c : ConfigReq)
    (resultKnown : Supi → Bool) (ues : List ConfigUe) : List Action :=
  if f.netTimeSyncStatus then
    (ues.filter fun u => c.clkQltAcptCri.isSome &&
      clockOk (env.subData u.supi).clock c.wanted && !resultKnown u.supi).map
      fun u => .upfStatusSubscribe u.session
  else []

/-- Update of a configuration. The UEs are authorized again (coverage area included), the plan of
`validityPlan` decides whether the configuration is applied, kept, deferred or removed, and the
resource is replaced. `withContent` selects 200 with the resource rather than 204. -/
@[req "REQ-29565-5.2.2.6.2-010" "REQ-29565-5.2.2.6.2-011" "REQ-29565-5.2.2.6.2-023"
  "REQ-29565-5.2.2.6.2-032"]
def updateConfig (env : Env) (f : ConfigFeatures) (uu : Option Nat → Option Nat) (st : CfgState)
    (id : Nat) (c : ConfigReq) (ues : List ConfigUe) (sessions : List Session)
    (resultKnown : Supi → Bool) (now : Time) (withContent : Bool) :
    CfgState × Response ConfigReq × List Action :=
  match st.configs.find id with
  | none => (st, problem 404, [])
  | some rec =>
    if !(updateInstanceOk c && updateTargetsOk c f.corr && updateOptionalOk c &&
        updateValidityOk c) then (st, problem 400, [])
    else if !sessions.all (acceptsConfig env f c now) then (st, refusal f.supportReport, [])
    else
      let area := sessions.head?.bind fun s => (areaFor f (env.subData s.supi) c.covReq).join
      let plan := validityPlan rec.req.tempValidity c.tempValidity rec.phase now
      let phase := if plan = .waitForStart ∨ plan = .removeThenWait then Phase.pending
        else .active
      let new : ConfigRecord := { rec with req := c, area, phase, ues }
      let configs :=
        if plan = .remove then st.configs.erase id else st.configs.set id new
      ({ configs },
        if withContent then { status := 200, body := some c } else { status := 204 },
        (if plan = .remove ∨ plan = .removeThenWait then removalActions rec else []) ++
          (if plan = .applyNow then activationActions f uu c ues else []) ++
          coverageActions area ues ++ clockResubscriptions env f c resultKnown ues)

/-- The answers of a successful update: 200 with the configuration or 204. -/
@[req "REQ-29565-5.2.2.6.2-012" "REQ-29565-5.2.2.6.2-034" "REQ-29565-5.2.2.6.2-035"]
theorem updateConfig_status {env : Env} {f : ConfigFeatures} {uu : Option Nat → Option Nat}
    {st : CfgState} {id : Nat} {c : ConfigReq} {ues : List ConfigUe} {ss : List Session}
    {k : Supi → Bool} {now : Time} {w : Bool}
    (h : (updateConfig env f uu st id c ues ss k now w).2.1.ok = true) :
    (updateConfig env f uu st id c ues ss k now w).2.1.status = (if w then 200 else 204) := by
  unfold updateConfig at h ⊢
  cases hf : st.configs.find id with
  | none => simp [hf, problem, Response.ok] at h
  | some rec =>
    simp only [hf] at h ⊢
    split at h
    · simp [problem, Response.ok] at h
    split at h
    · simp [refusal, problem, Response.ok] at h
    rename_i h1 h2
    simp only [h1, h2, Bool.false_eq_true, ite_false]
    cases w <;> simp

/-- An update that names a UE that does not allow the parameters is refused. -/
@[req "REQ-29565-5.2.2.6.2-025"]
theorem updateConfig_refused {env : Env} {f : ConfigFeatures} {uu : Option Nat → Option Nat}
    {st : CfgState} {id : Nat} {c : ConfigReq} {ues : List ConfigUe} {ss : List Session}
    {k : Supi → Bool} {now : Time} {w : Bool}
    (hs : ∃ s ∈ ss, acceptsConfig env f c now s = false) :
    (updateConfig env f uu st id c ues ss k now w).1 = st := by
  have h : ss.all (acceptsConfig env f c now) = false := by
    obtain ⟨s, hm, hf⟩ := hs
    rw [List.all_eq_false]
    exact ⟨s, hm, by simp [hf]⟩
  unfold updateConfig
  split
  · rfl
  split
  · rfl
  simp [h]

/-- The answers that refuse or redirect an update and a creation. -/
@[req "REQ-29565-5.2.2.5.2-024" "REQ-29565-5.2.2.6.2-026" "REQ-29565-5.2.2.7.2-006"]
def configError {α : Type} (internal : Bool) (cause : Option String) : Response α :=
  timeSyncError internal cause

/-- A creation, update or deletion that has to be redirected has no other effect. -/
@[req "REQ-29565-5.2.2.5.2-025" "REQ-29565-5.2.2.6.2-027" "REQ-29565-5.2.2.7.2-007"]
def configRedirectOr {α : Type} (r : Option Redirection) (st : CfgState)
    (k : Unit → CfgState × Response α × List Action) : CfgState × Response α × List Action :=
  redirectOr r st k

/-- Termination of a PDU session removes its AF session from every configuration and removes the
access stratum time distribution parameters of the UE if they were provided. -/
@[req "REQ-29565-5.2.2.5.2-022" "REQ-29565-5.2.2.6.2-024"]
def configSessionTerminated (st : CfgState) (sid : Nat) : CfgState × List Action :=
  let affected := st.configs.entries.flatMap fun e => e.2.ues.filter (·.session == sid)
  ({ configs := st.configs.mapValues fun r =>
      { r with ues := r.ues.filter (·.session != sid) } },
    affected.map fun u => .amPolicyDelete u.supi)

theorem configSessionTerminated_forgets (st : CfgState) (sid : Nat) :
    ∀ e ∈ (configSessionTerminated st sid).1.configs.entries, ∀ u ∈ e.2.ues,
      u.session ≠ sid := by
  intro e he u hu
  simp only [configSessionTerminated, Store.mapValues, List.mem_map] at he
  obtain ⟨e0, _, rfl⟩ := he
  simp only [List.mem_filter, bne_iff_ne] at hu
  exact hu.2

/-- A new matching AF session is added to the configuration when its UE accepts it. -/
@[req "REQ-29565-5.2.2.6.2-036"]
def configSessionJoins (env : Env) (f : ConfigFeatures) (rec : ConfigRecord) (s : Session)
    (now : Time) : ConfigRecord :=
  if acceptsConfig env f rec.req now s then
    { rec with ues := { supi := s.supi, session := s.id } :: rec.ues }
  else rec

theorem configSessionJoins_authorized {env : Env} {f : ConfigFeatures} {rec : ConfigRecord}
    {s : Session} {now : Time} {u : ConfigUe}
    (hu : u ∈ (configSessionJoins env f rec s now).ues) (hn : u ∉ rec.ues) :
    acceptsConfig env f rec.req now s = true ∧ u.session = s.id := by
  unfold configSessionJoins at hu
  split at hu
  · rename_i h
    rcases List.mem_cons.mp hu with rfl | hu
    · exact ⟨h, rfl⟩
    · exact absurd hu hn
  · exact absurd hu hn

/-! ## Notification of the configuration state (clause 5.2.2.8) -/

/-- PTP port states (IEEE 1588). -/
inductive PtpPortState where
  | initializing
  | faulty
  | disabled
  | listening
  | preMaster
  | leader
  | passive
  | uncalibrated
  | follower
  deriving DecidableEq, Repr

/-- A port counts as active when it is Leader, Follower or Passive. -/
def portActive (s : PtpPortState) : Bool :=
  s = .leader || s = .follower || s = .passive

/-- The current state of a configuration from the PTP port states of the NW-TT and of the DS-TTs;
`changed` lists the DS-TTs added to or removed from the PTP instance. -/
@[req "REQ-29565-5.2.2.8.2-004" "REQ-29565-5.2.2.8.2-005" "REQ-29565-5.2.2.8.2-006"]
def stateOfConfig (nwtt : List PtpPortState) (dstts : List (Supi × PtpPortState))
    (changed : List (Supi × Bool)) : StateOfConfiguration :=
  { stateNwtt := if nwtt.any portActive then some true else none,
    stateOfDstts :=
      dstts.map (fun d => { supi := some d.1, state := portActive d.2 }) ++
      changed.map fun c => { supi := some c.1, state := c.2 } }

/-- The `TimeSyncExposureConfigNotif` request: POST to the notification URI of the configuration,
with its correlation identifier, when the PCF reports a change of a PTP instance or the AMF an
NG-RAN time synchronization status update. -/
@[req "REQ-29565-5.2.2.8.2-001" "REQ-29565-5.2.2.8.2-002" "REQ-29565-5.2.2.8.2-003"]
def configNotification (rec : ConfigRecord) (s : StateOfConfiguration) :
    Option (String × ConfigNotif) :=
  match rec.req.configNotifUri, rec.req.configNotifId with
  | some uri, some corr => some (uri, ⟨corr, s⟩)
  | _, _ => none

theorem configNotification_id {rec : ConfigRecord} {s : StateOfConfiguration} {u : String}
    {n : ConfigNotif} (h : configNotification rec s = some (u, n)) :
    rec.req.configNotifId = some n.configNotifId ∧ n.stateOfConfig = s := by
  unfold configNotification at h
  split at h
  · rename_i uri corr _ hn
    cases h
    exact ⟨hn, rfl⟩
  · exact absurd h (by simp)

/-- The consumer rejects a configuration notification with a cause, or redirects it. -/
@[req "REQ-29565-5.2.2.8.2-007" "REQ-29565-5.2.2.8.2-008"]
def answerConfigNotification (accept : Bool) (redirect : Option Redirection)
    (cause : Option String) : Response Unit :=
  answerNotification accept redirect cause

end FiveGLean.TS29565
