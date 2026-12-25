/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 29.244 clause 5.2: provisioning of rules

Traffic endpoints, bidirectional and application detection filters, Multi-Access
Rules, Session Reporting Rules and partial success.
-/

namespace FiveGLean.TS29244.Provisioning

/-! ## Packet detection information (5.2.1A.1, 5.2.1A.2) -/

/-- Parameters that packets are requested to match, by name. -/
inductive PdiParam where
  | localFTeid | networkInstance | ueIp | sdfFilter | applicationId
  | qfi | ethernetFilter | ethernetPduSessionInfo | dnsQueryFilter
  deriving DecidableEq, Repr

/-- A PDI: source interface, its own parameters and referenced Traffic Endpoints. -/
structure Pdi where
  sourceInterface : Nat
  params : List PdiParam
  endpoints : List Nat := []
  deriving DecidableEq, Repr

/-- Traffic Endpoints of a session, by identifier. -/
abbrev Endpoints := List (Nat × List PdiParam)

/-- Traffic Endpoint identifiers are unique within a session. -/
def Endpoints.valid (e : Endpoints) : Bool :=
  decide (e.map (·.1)).Nodup

/-- An identifier greater than every Traffic Endpoint identifier of the session. -/
def Endpoints.freshId (e : Endpoints) : Nat :=
  (e.map (·.1)).foldr max 0 + 1

/-- The CP function creates a Traffic Endpoint in a session, under an identifier that no other
Traffic Endpoint of the session has. -/
def Endpoints.create (e : Endpoints) (params : List PdiParam) : Endpoints :=
  e ++ [(e.freshId, params)]

theorem Endpoints.le_foldr_max (l : List Nat) (n : Nat) (h : n ∈ l) : n ≤ l.foldr max 0 := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

/-- Creating a Traffic Endpoint keeps the identifiers unique within the session. -/
@[req "REQ-29244-5.2.1A.2-002"]
theorem Endpoints.create_valid (e : Endpoints) (params : List PdiParam)
    (h : e.valid = true) : (e.create params).valid = true := by
  have hfresh : e.freshId ∉ e.map (·.1) := by
    intro hm
    have hle := Endpoints.le_foldr_max _ _ hm
    unfold Endpoints.freshId at hle
    omega
  simp only [Endpoints.valid, decide_eq_true_eq] at h ⊢
  simp only [Endpoints.create, List.map_append, List.map_cons, List.map_nil]
  refine List.nodup_append.mpr ⟨h, by simp, ?_⟩
  intro a ha b hb hab
  rw [List.mem_singleton] at hb
  exact hfresh (hb ▸ hab ▸ ha)

/-- Parameters a PDI matches: its own plus those of the referenced endpoints. -/
@[req "REQ-29244-5.2.1A.1-006"]
def Pdi.effective (e : Endpoints) (p : Pdi) : List PdiParam :=
  p.params ++ (e.filter fun x => p.endpoints.contains x.1).flatMap (·.2)

/-- Feature support needed to reference Traffic Endpoints: PDI optimisation,
and MTE for more than one. -/
@[req "REQ-29244-5.2.1A.2-003"]
def Pdi.referencesAllowed (pdiOptimisation mte : Bool) (p : Pdi) : Bool :=
  p.endpoints.isEmpty || (pdiOptimisation && (p.endpoints.length == 1 || mte))

/-- A parameter of a referenced endpoint is not provided again in the PDI. -/
def Pdi.noDuplication (e : Endpoints) (p : Pdi) : Bool :=
  (e.filter fun x => p.endpoints.contains x.1).all fun x => x.2.all fun q => !p.params.contains q

/-- The parameters that every one of the PDIs, given by source interface and parameters, has. -/
def commonParams : List (Nat × List PdiParam) → List PdiParam
  | [] => []
  | p :: ps => p.2.filter fun q => ps.all fun r => r.2.contains q

/-- The CP function provisions several PDIs of one session. With the PDI Optimisation feature
it puts the parameters common to them in one Traffic Endpoint, which each PDI references
instead of providing them again. -/
@[req "REQ-29244-5.2.1A.1-007" "REQ-29244-5.2.1A.2-004"]
def provisionWithEndpoint (pdiOptimisation : Bool) (id : Nat)
    (pdis : List (Nat × List PdiParam)) : Endpoints × List Pdi :=
  let common := commonParams pdis
  if pdiOptimisation && !common.isEmpty then
    ([(id, common)], pdis.map fun p =>
      { sourceInterface := p.1, params := p.2.filter fun q => !common.contains q,
        endpoints := [id] })
  else
    ([], pdis.map fun p => { sourceInterface := p.1, params := p.2 })

/-- No PDI provides again a parameter of the Traffic Endpoint it references. -/
theorem provisionWithEndpoint_noDuplication (opt : Bool) (id : Nat)
    (pdis : List (Nat × List PdiParam)) :
    ∀ p ∈ (provisionWithEndpoint opt id pdis).2,
      p.noDuplication (provisionWithEndpoint opt id pdis).1 = true := by
  intro p hp
  unfold provisionWithEndpoint at hp ⊢
  dsimp only at hp ⊢
  split at hp
  · next h =>
    rw [ite_eq_left h]
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hp
    simp [Pdi.noDuplication]
    exact fun _ hq => Or.inr hq
  · next h =>
    rw [ite_eq_right h]
    simp [Pdi.noDuplication]

/-- The CP function may update a Traffic Endpoint at any time. -/
@[req "REQ-29244-5.2.1A.2-005"]
def Endpoints.update (e : Endpoints) (id : Nat) (params : List PdiParam) : Endpoints :=
  e.map fun x => if x.1 == id then (id, params) else x

/-- Updating keeps the set of identifiers. -/
theorem Endpoints.update_ids (e : Endpoints) (id : Nat) (params : List PdiParam) :
    (e.update id params).map (·.1) = e.map (·.1) := by
  induction e with
  | nil => rfl
  | cons x xs ih =>
    simp only [Endpoints.update, List.map_cons] at ih ⊢
    rw [ih]
    split
    · next h => simp at h; simp [h]
    · rfl

/-- Once a Traffic Endpoint is updated, every PDR that refers to it matches the updated
parameters. -/
@[req "REQ-29244-5.2.1A.2-006"]
theorem Endpoints.update_reaches (e : Endpoints) (id : Nat) (params : List PdiParam) (p : Pdi)
    (hid : id ∈ e.map (·.1)) (hp : id ∈ p.endpoints) (q : PdiParam) (hq : q ∈ params) :
    q ∈ p.effective (e.update id params) := by
  obtain ⟨x, hx, hxid⟩ := List.mem_map.mp hid
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨(id, params), ?_, hq⟩)
  refine List.mem_filter.mpr ⟨?_, by simpa using hp⟩
  exact List.mem_map.mpr ⟨x, hx, by simp [hxid]⟩

/-- F-TEID allocation for an endpoint: the UP function stores it, the CP function
records what it is told and only then reuses the endpoint identifier. -/
structure EndpointState where
  upFTeid : Option Nat := none
  cpFTeid : Option Nat := none
  confirmed : Bool := false
  deriving DecidableEq, Repr

/-- The UP function allocates and the response informs the CP function. -/
def EndpointState.allocate (s : EndpointState) (teid : Nat) : EndpointState :=
  { s with upFTeid := some teid, cpFTeid := some teid, confirmed := true }

theorem EndpointState.allocate_agree (s : EndpointState) (t : Nat) :
    (s.allocate t).cpFTeid = (s.allocate t).upFTeid := rfl

/-- Deleting a Traffic Endpoint deletes the PDRs that refer to it. -/
@[req "REQ-29244-5.2.1A.2-010"]
def deleteEndpoint (pdrs : List (Nat × Pdi)) (id : Nat) : List (Nat × Pdi) :=
  pdrs.filter fun p => !p.2.endpoints.contains id

theorem deleteEndpoint_clean (pdrs : List (Nat × Pdi)) (id : Nat) (p : Nat × Pdi)
    (h : p ∈ deleteEndpoint pdrs id) : id ∉ p.2.endpoints := by
  simp [deleteEndpoint, List.mem_filter] at h
  exact h.2

/-! ## SDF filters (5.2.1A.2A, 5.2.1A.3) -/

/-- Source interface of a PDR. -/
inductive SourceInterface where
  | access | core | sgiLan | cpFunction
  deriving DecidableEq, Repr

/-- A flow description: source and destination address and port. -/
structure Flow where
  src : Nat × Nat
  dst : Nat × Nat
  deriving DecidableEq, Repr

/-- The CP function copies the PCF flow description into the PDI in either direction. -/
def provisionFlow (fromPcf : Flow) : Flow := fromPcf

/-- A provisioned flow description is written from the network side towards
the UE or the PDN. -/
@[req "REQ-29244-5.2.1A.2A-003" "REQ-29244-5.2.1A.2A-004"]
def networkFlow (network ue pdn : Nat × Nat) (toUe : Bool) : Flow :=
  { src := network, dst := if toUe then ue else pdn }

/-- Filter the UP function applies: swapped for uplink (Access), as is otherwise. -/
@[req "REQ-29244-5.2.1A.2A-005" "REQ-29244-5.2.1A.2A-006" "REQ-29244-5.2.1A.2A-007"
  "REQ-29244-5.2.1A.2A-008"]
def applied (i : SourceInterface) (f : Flow) : Flow :=
  match i with
  | .access => { src := f.dst, dst := f.src }
  | _ => f

/-- Applying the uplink view twice gives the provisioned filter back. -/
theorem applied_access_involutive (f : Flow) : applied .access (applied .access f) = f := rfl

/-- Bidirectional SDF filters of a session, by filter identifier. -/
abbrev SdfStore := List (Nat × Flow)

/-- The first provisioning carries the definition with a new identifier. -/
@[req "REQ-29244-5.2.1A.3-002" "REQ-29244-8.2.5-023"]
def SdfStore.define (s : SdfStore) (id : Nat) (f : Flow) : Option SdfStore :=
  if (s.map (·.1)).contains id then none else some ((id, f) :: s)

/-- A later PDR names the filter by identifier only. -/
def SdfStore.lookup (s : SdfStore) (id : Nat) : Option Flow :=
  (s.find? (·.1 == id)).map (·.2)

/-- A modification reaches every PDR that uses the filter identifier. -/
def SdfStore.modify (s : SdfStore) (id : Nat) (f : Flow) : SdfStore :=
  s.map fun x => if x.1 == id then (id, f) else x

/-- A PDR that uses a bidirectional SDF Filter: its identifier and, in the first PDR only, the
filter definition. -/
structure SdfPdr where
  pdr : Nat
  source : SourceInterface
  sdfFilterId : Nat
  definition : Option Flow := none
  deriving DecidableEq, Repr

/-- The PDR for the opposite direction names the filter by identifier and does not provide its
definition again. -/
@[req "REQ-29244-5.2.1A.3-003"]
def SdfPdr.opposite (p : SdfPdr) (newPdr : Nat) : SdfPdr :=
  { pdr := newPdr
    source := if p.source == .access then .core else .access
    sdfFilterId := p.sdfFilterId }

/-- The filter the UP function applies for a PDR. -/
def SdfStore.flowOf (s : SdfStore) (p : SdfPdr) : Option Flow :=
  (s.lookup p.sdfFilterId).map (applied p.source)

/-- A modification of a bidirectional SDF Filter is applied to every PDR that uses it. -/
@[req "REQ-29244-5.2.1A.3-004"]
theorem SdfStore.modify_reaches (s : SdfStore) (id : Nat) (f g : Flow) (p : SdfPdr)
    (hp : p.sdfFilterId = id) (h : s.lookup id = some g) :
    (s.modify id f).flowOf p = some (applied p.source f) := by
  have : (s.modify id f).lookup id = some f := by
    induction s with
    | nil => simp [SdfStore.lookup] at h
    | cons x xs ih =>
      by_cases hx : x.1 = id
      · simp [SdfStore.lookup, SdfStore.modify, hx]
      · have h' : SdfStore.lookup xs id = some g := by
          simpa [SdfStore.lookup, List.find?_cons, hx] using h
        simpa [SdfStore.lookup, SdfStore.modify, List.find?_cons, hx] using ih h'
  simp [SdfStore.flowOf, hp, this]

/-- Deleting a PDR leaves the filter for the other PDRs. -/
@[req "REQ-29244-5.2.1A.3-005"]
def deletePdr (s : SdfStore) (pdrs : List (Nat × Nat)) (pdr : Nat) : SdfStore × List (Nat × Nat) :=
  (s, pdrs.filter (·.1 != pdr))

theorem deletePdr_filters (s : SdfStore) (pdrs : List (Nat × Nat)) (pdr : Nat) :
    (deletePdr s pdrs pdr).1 = s := rfl

/-! ## Packet Flow Descriptions (5.2.1A.4) -/

/-- One PFD Contents IE: each property with its values (several with PFDE). -/
abbrev PfdContents (P : Type) := List (List P)

/-- A PFD Contents IE may carry several values of a property only with PFDE on both sides. -/
@[req "REQ-29244-5.2.1A.4-003"]
def PfdContents.sendable {P : Type} (cpPfde upPfde : Bool) (c : PfdContents P) : Bool :=
  (cpPfde && upPfde) || c.all fun values => values.length ≤ 1

/-- One property is matched by at least one of its values, a PFD Contents by all
its properties, an application by at least one PFD Contents. -/
@[req "REQ-29244-5.2.1A.4-005" "REQ-29244-5.2.1A.4-006" "REQ-29244-5.2.1A.4-007"]
def detected {P : Type} (holds : P → Bool) (pfds : List (PfdContents P)) : Bool :=
  pfds.any fun contents => contents.all fun values => values.any holds

/-- Adding a PFD Contents never removes a detection. -/
theorem detected_mono {P : Type} (holds : P → Bool) (c : PfdContents P)
    (pfds : List (PfdContents P)) (h : detected holds pfds = true) :
    detected holds (c :: pfds) = true := by
  simp only [detected, List.any_cons, Bool.or_eq_true]
  exact Or.inr h

/-! ## Multi-Access Rules (5.2.7.1) -/

/-- Steering modes. -/
inductive SteeringMode where
  | activeStandby | smallestDelay | loadBalancing | priorityBased | redundant
  deriving DecidableEq, Repr

/-- Steering functionalities. -/
inductive Functionality where
  | atsssLl | mptcp | mpquicUdp | mpquicIp | mpquicE
  deriving DecidableEq, Repr

/-- The content of a MAR. -/
structure Mar where
  mode : SteeringMode
  functionality : Functionality
  rttThreshold : Option Nat := none
  plrThreshold : Option Nat := none
  primarySecondary : Bool := false
  autonomousBalance : Bool := false
  ueAssistance : Bool := false
  deriving DecidableEq, Repr

/-- Priority IE values of the Redundant Steering Mode. -/
inductive RedundantRole where
  | primary | secondary
  deriving DecidableEq, Repr

/-- What a MAR provisions for one of the two accesses. -/
structure MarAccess where
  far : Nat
  weight : Option Nat := none
  priority : Option Nat := none
  /-- Priority IE set to "Primary" or "Secondary". -/
  redundantRole : Option RedundantRole := none
  urrIds : List Nat := []
  deriving DecidableEq, Repr

/-- Update Access Forwarding Action Information: the URR ID list, when present, is the whole
list of the URRs to be associated to this access. -/
def updateMarAccess (a : MarAccess) (urrIds : Option (List Nat)) : MarAccess :=
  { a with urrIds := urrIds.getD a.urrIds }

@[req "REQ-29244-7.5.4.16-022"]
theorem updateMarAccess_urrs (a : MarAccess) (ids : List Nat) :
    (updateMarAccess a (some ids)).urrIds = ids := rfl

/-- A Weight is given for load sharing only, a Priority for active-standby and priority-based
steering, and a primary or secondary access for redundant steering only. -/
@[req "REQ-29244-5.2.7.1-009"]
def MarAccess.validFor (mode : SteeringMode) (a : MarAccess) : Bool :=
  (a.weight.isSome == (mode == .loadBalancing)) &&
    (a.priority.isSome == (mode == .activeStandby || mode == .priorityBased)) &&
    (a.redundantRole.isNone || mode == .redundant)

/-- The access specific forwarding action information the CP function provisions: a Weight for
load sharing, a Priority for active-standby and priority-based steering, and the primary or
secondary role for redundant steering. -/
@[req "REQ-29244-5.2.7.1-025" "REQ-29244-5.2.7.1-026"]
def MarAccess.provision (mode : SteeringMode) (far weight priority : Nat)
    (role : Option RedundantRole) : MarAccess :=
  { far := far
    weight := if mode == .loadBalancing then some weight else none
    priority := if mode == .activeStandby || mode == .priorityBased then some priority else none
    redundantRole := if mode == .redundant then role else none }

theorem MarAccess.provision_validFor (mode : SteeringMode) (far weight priority : Nat)
    (role : Option RedundantRole) :
    (MarAccess.provision mode far weight priority role).validFor mode = true := by
  cases mode <;> simp [MarAccess.provision, MarAccess.validFor]

/-- Conditions on the optional parameters of a MAR. -/
def Mar.thresholdsValid (m : Mar) : Bool :=
  ((m.rttThreshold.isNone && m.plrThreshold.isNone) ||
      (m.mode == .loadBalancing && !m.autonomousBalance && !m.ueAssistance) ||
      m.mode == .priorityBased || m.mode == .redundant) &&
    !(m.mode == .redundant && m.rttThreshold.isSome && m.plrThreshold.isSome) &&
    (!m.primarySecondary || m.mode == .redundant)

/-- Steering Mode Indicator flags apply to Load Balancing only. -/
@[req "REQ-29244-5.2.7.1-011" "REQ-29244-5.2.7.1-012"]
def Mar.indicatorValid (m : Mar) : Bool :=
  (!m.autonomousBalance && !m.ueAssistance) || m.mode == .loadBalancing

/-- Redundant steering needs the REDSM feature and excludes ATSSS-LL. -/
def Mar.redundantAllowed (upRedsm : Bool) (m : Mar) : Bool :=
  m.mode != .redundant || (upRedsm && m.functionality != .atsssLl)

/-- The CP function sets the Steering Mode "Redundant" in a MAR, which it may do only with a
steering functionality other than ATSSS-LL and a UP function that supports REDSM. The Steering
Mode Indicator flags of Load Balancing are dropped. -/
@[req "REQ-29244-5.2.7.1-013"]
def Mar.setRedundant (upRedsm : Bool) (m : Mar) : Option Mar :=
  if upRedsm && m.functionality != .atsssLl then
    some { m with mode := .redundant, autonomousBalance := false, ueAssistance := false }
  else none

/-- The CP function provisions the Threshold values of a MAR: an RTT and/or a PLR with fixed
split Load Balancing or Priority-based steering, only one of the two with Redundant steering,
and none otherwise. -/
@[req "REQ-29244-5.2.7.1-008"]
def Mar.withThresholds (m : Mar) (rtt plr : Option Nat) : Option Mar :=
  let m' := { m with rttThreshold := rtt, plrThreshold := plr }
  if m'.thresholdsValid then some m' else none

/-- An ATSSS capable UPF supports MAR. -/
def supportsMar (atsss : Bool) : Bool := atsss

/-- What the CP function provisions in one PDR, as far as its MARs matter. -/
structure MaPdr where
  downlink : Bool
  gbr : Bool
  redundantSteering : Bool
  mars : List Nat
  deriving DecidableEq, Repr

/-- In a UP function that is PDU Session Anchor and supports ATSSS, every downlink PDR of a
session for an MA PDU session has one and only one MAR if its traffic is non-GBR, or GBR with the
Redundant Steering Mode. -/
def marsProvisioned (isMaPdu psaAtsss : Bool) (pdrs : List MaPdr) : Bool :=
  !(isMaPdu && psaAtsss) ||
    pdrs.all fun p => !(p.downlink && (!p.gbr || p.redundantSteering)) || p.mars.length == 1

/-- The CP function provisions the MAR `mar` in the PDRs of a session: in a UP function that is
PDU Session Anchor and supports ATSSS, each downlink PDR of an MA PDU session gets exactly this
MAR if its traffic is non-GBR, or GBR with the Redundant Steering Mode. -/
def provisionMars (isMaPdu psaAtsss : Bool) (mar : Nat) (pdrs : List MaPdr) : List MaPdr :=
  pdrs.map fun p =>
    if isMaPdu && psaAtsss && p.downlink && (!p.gbr || p.redundantSteering) then
      { p with mars := [mar] }
    else p

@[req "REQ-29244-5.2.7.1-002" "REQ-29244-5.2.7.1-003"]
theorem provisionMars_provisioned (isMaPdu psaAtsss : Bool) (mar : Nat) (pdrs : List MaPdr) :
    marsProvisioned isMaPdu psaAtsss (provisionMars isMaPdu psaAtsss mar pdrs) = true := by
  cases isMaPdu <;> cases psaAtsss <;> simp [marsProvisioned, provisionMars]
  intro p _
  cases hd : p.downlink <;> cases hg : p.gbr <;> cases hr : p.redundantSteering <;>
    simp [hd, hg, hr]

/-- The two accesses may be on 5GC only or on 5GC and EPC. -/
inductive AccessCombination where
  | both5gc | with5gcAndEpc
  deriving DecidableEq, Repr

/-- MARs of one session may differ and share FARs; steering functionalities of
different flows get different MARs on separate PDRs. -/
structure SessionMar where
  pdr : Nat
  far : Nat
  mar : Mar
  deriving DecidableEq, Repr

/-- Traffic not steered by MPTCP or MPQUIC uses ATSSS-LL. -/
@[req "REQ-29244-5.2.7.1-019"]
def defaultFunctionality (steeredByMptcp steeredByMpquic : Bool) (other : Functionality) :
    Functionality :=
  if !steeredByMptcp && !steeredByMpquic then .atsssLl else other

/-- Downlink split in percent over 3GPP access: the provisioned weight, unless the
UPF may adjust it autonomously. -/
@[req "REQ-29244-5.2.7.1-021"]
def downlinkShare (m : Mar) (weight : Nat) (upfChoice : Option Nat)
    (available3gpp availableN3gpp : Bool) : Nat :=
  if !available3gpp then 0
  else if !availableN3gpp then 100
  else if m.autonomousBalance then upfChoice.getD weight else weight

/-! ## Session Reporting Rules (5.2.8) -/

/-- An SRR: the events it monitors, each with its control information, or
stopped by a null length one. -/
abbrev Srr := List (Nat × List UInt8)

/-- The optional information IEs of an SRR, each as an opaque value. -/
structure SrrInfo where
  directReportingInfo : Option Nat := none
  reportingControlInfo : Option Nat := none
  deriving DecidableEq, Repr

/-- The CP function adds the Direct Reporting Information when direct reporting to a consumer
is supported and required, and the Reporting Control Information for UE level measurements,
which are sent to the trace collection entity. -/
@[req "REQ-29244-5.2.8.2.1-002" "REQ-29244-5.2.8.2.1-003"]
def provisionSrrInfo (directSupported directRequired ueLevel : Bool)
    (directInfo controlInfo : Nat) : SrrInfo :=
  { directReportingInfo :=
      if directSupported && directRequired then some directInfo else none
    reportingControlInfo := if ueLevel then some controlInfo else none }

/-- A control IE of null length stops its event. -/
def Srr.update (s : Srr) (event : Nat) (control : List UInt8) : Srr :=
  if control.isEmpty then s.filter (·.1 != event)
  else (event, control) :: s.filter (·.1 != event)

/-- After a stop the event is no longer monitored. -/
theorem Srr.update_stop (s : Srr) (event : Nat) :
    ∀ x ∈ Srr.update s event [], x.1 ≠ event := by
  intro x hx
  simp [Srr.update, List.mem_filter] at hx
  exact hx.2

/-- Destination of a report of an SRR event. -/
inductive ReportTarget where
  | cpFunction | consumer | traceCollector
  deriving DecidableEq, Repr

/-- A detected event that the SRR monitors is reported; the SRR stays provisioned. -/
@[req "REQ-29244-5.2.8.3.1-001" "REQ-29244-5.2.8.3.1-002"]
def report (s : Srr) (event : Nat) (direct toTraceCollector : Bool) :
    Option ReportTarget × Srr :=
  (if s.any (·.1 == event) then
     some (if direct then .consumer else if toTraceCollector then .traceCollector
       else .cpFunction)
   else none, s)

/-- The SRRs of a PFCP session, by SRR ID. -/
abbrev SrrTable := List (Nat × Srr)

/-- How the CP function instructs the UP function to stop events: it removes the SRR, or updates
it with a null length control information IE for one event. -/
inductive StopInstruction where
  | removeSrr (srrId : Nat)
  | nullControl (srrId event : Nat)

/-- The SRRs after the UP function has followed a stop instruction. -/
def SrrTable.stop (t : SrrTable) : StopInstruction → SrrTable
  | .removeSrr srrId => t.filter (·.1 != srrId)
  | .nullControl srrId event =>
      t.map fun e => if e.1 == srrId then (e.1, Srr.update e.2 event []) else e

/-- Once instructed to stop an event, by the removal of the SRR or by a null length control
information IE, no SRR with that SRR ID detects and reports it any longer. -/
@[req "REQ-29244-5.2.8.2.1-006"]
theorem stop_instruction_followed (t : SrrTable) (srrId event : Nat)
    (direct toTraceCollector : Bool) (i : StopInstruction)
    (hi : i = .removeSrr srrId ∨ i = .nullControl srrId event) :
    ∀ e ∈ t.stop i, e.1 = srrId → (report e.2 event direct toTraceCollector).1 = none := by
  intro e he hid
  rcases hi with rfl | rfl
  · simp [SrrTable.stop, List.mem_filter, hid] at he
  · simp only [SrrTable.stop, List.mem_map] at he
    obtain ⟨x, _, rfl⟩ := he
    by_cases h : (x.1 == srrId) = true
    · rw [ite_eq_left h]
      simp [report, Srr.update]
    · rw [ite_eq_right h] at hid
      exact absurd (beq_iff_eq.2 hid) h

/-! ## Partial success (5.2.9) -/

/-- Outcome of a session request with possibly failing rules. -/
inductive Outcome where
  | accepted
  | partiallyAccepted (failed : List Nat)
  | rejected
  deriving DecidableEq, Repr

/-- With PSUCC on both sides the request is partially accepted when that is possible, and the
failing rules are reported; otherwise it is rejected. -/
def outcome (cpPsucc upPsucc possible : Bool) (failed : List Nat) : Outcome :=
  if failed.isEmpty then .accepted
  else if cpPsucc && upPsucc && possible then .partiallyAccepted failed
  else .rejected

/-- The rules the CP function considers activated. -/
def activated (requested : List Nat) : Outcome → List Nat
  | .accepted => requested
  | .partiallyAccepted failed => requested.filter fun r => !failed.contains r
  | .rejected => []

/-- A rule reported as failed is never considered activated. -/
theorem activated_not_failed (requested failed : List Nat) (c u possible : Bool) (r : Nat)
    (h : r ∈ failed) : r ∉ activated requested (outcome c u possible failed) := by
  unfold outcome
  have : failed.isEmpty = false := by cases failed <;> simp_all
  simp only [this, Bool.false_eq_true, ite_false]
  split <;> simp [activated, h]

end FiveGLean.TS29244.Provisioning
