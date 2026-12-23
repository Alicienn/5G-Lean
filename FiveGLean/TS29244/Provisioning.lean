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

/-- Parameters a Traffic Endpoint may carry. -/
@[req "REQ-29244-5.2.1A.1-009"]
def PdiParam.inTrafficEndpoint : PdiParam → Bool
  | .localFTeid => true
  | .networkInstance => true
  | .ueIp => true
  | .ethernetPduSessionInfo => true
  | _ => false

/-- A PDI: source interface, its own parameters and referenced Traffic Endpoints. -/
@[req "REQ-29244-5.2.1A.1-001" "REQ-29244-5.2.1A.1-002" "REQ-29244-5.2.1A.1-003"
  "REQ-29244-5.2.1A.1-004"]
structure Pdi where
  sourceInterface : Nat
  params : List PdiParam
  endpoints : List Nat := []
  deriving DecidableEq, Repr

/-- Traffic Endpoints of a session, by identifier. -/
abbrev Endpoints := List (Nat × List PdiParam)

/-- Traffic Endpoint identifiers are unique within a session and carry only
endpoint parameters. -/
@[req "REQ-29244-5.2.1A.2-002"]
def Endpoints.valid (e : Endpoints) : Bool :=
  decide (e.map (·.1)).Nodup && e.all fun p => p.2.all PdiParam.inTrafficEndpoint

/-- Parameters a PDI matches: its own plus those of the referenced endpoints. -/
@[req "REQ-29244-5.2.1A.1-005" "REQ-29244-5.2.1A.1-006" "REQ-29244-5.2.1A.1-007"
  "REQ-29244-5.2.1A.2-006"]
def Pdi.effective (e : Endpoints) (p : Pdi) : List PdiParam :=
  p.params ++ (e.filter fun x => p.endpoints.contains x.1).flatMap (·.2)

/-- Feature support needed to reference Traffic Endpoints: PDI optimisation,
and MTE for more than one. -/
@[req "REQ-29244-5.2.1A.2-001" "REQ-29244-5.2.1A.2-003"]
def Pdi.referencesAllowed (pdiOptimisation mte : Bool) (p : Pdi) : Bool :=
  p.endpoints.isEmpty || (pdiOptimisation && (p.endpoints.length == 1 || mte))

/-- A parameter of a referenced endpoint is not provided again in the PDI. -/
@[req "REQ-29244-5.2.1A.2-004"]
def Pdi.noDuplication (e : Endpoints) (p : Pdi) : Bool :=
  (e.filter fun x => p.endpoints.contains x.1).all fun x => x.2.all fun q => !p.params.contains q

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

/-- F-TEID allocation for an endpoint: the UP function stores it, the CP function
records what it is told and only then reuses the endpoint identifier. -/
@[req "REQ-29244-5.2.1A.2-007" "REQ-29244-5.2.1A.2-008" "REQ-29244-5.2.1A.2-009"]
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
@[req "REQ-29244-5.2.1A.2A-001" "REQ-29244-5.2.1A.2A-002"]
def provisionFlow (fromPcf : Flow) : Flow := fromPcf

/-- A provisioned flow description is written from the network side towards
the UE or the PDN. -/
@[req "REQ-29244-5.2.1A.2A-003" "REQ-29244-5.2.1A.2A-004"]
def networkFlow (network terminal : Nat × Nat) : Flow := { src := network, dst := terminal }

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
@[req "REQ-29244-5.2.1A.3-001" "REQ-29244-5.2.1A.3-002" "REQ-29244-5.2.1A.3-006"]
def SdfStore.define (s : SdfStore) (id : Nat) (f : Flow) : Option SdfStore :=
  if (s.map (·.1)).contains id then none else some ((id, f) :: s)

/-- A later PDR names the filter by identifier only. -/
@[req "REQ-29244-5.2.1A.3-003"]
def SdfStore.lookup (s : SdfStore) (id : Nat) : Option Flow :=
  (s.find? (·.1 == id)).map (·.2)

/-- A modification reaches every PDR that uses the filter identifier. -/
@[req "REQ-29244-5.2.1A.3-004"]
def SdfStore.modify (s : SdfStore) (id : Nat) (f : Flow) : SdfStore :=
  s.map fun x => if x.1 == id then (id, f) else x

/-- Deleting a PDR leaves the filter for the other PDRs. -/
@[req "REQ-29244-5.2.1A.3-005"]
def deletePdr (s : SdfStore) (pdrs : List (Nat × Nat)) (pdr : Nat) : SdfStore × List (Nat × Nat) :=
  (s, pdrs.filter (·.1 != pdr))

theorem deletePdr_filters (s : SdfStore) (pdrs : List (Nat × Nat)) (pdr : Nat) :
    (deletePdr s pdrs pdr).1 = s := rfl

/-! ## Packet Flow Descriptions (5.2.1A.4) -/

/-- One PFD Contents IE: each property with its values (several with PFDE). -/
@[req "REQ-29244-5.2.1A.4-001" "REQ-29244-5.2.1A.4-002" "REQ-29244-5.2.1A.4-003"]
abbrev PfdContents (P : Type) := List (List P)

/-- A PFD Contents IE may carry several values of a property only with PFDE on both sides. -/
def PfdContents.sendable {P : Type} (cpPfde upPfde : Bool) (c : PfdContents P) : Bool :=
  (cpPfde && upPfde) || c.all fun values => values.length ≤ 1

/-- One property is matched by at least one of its values, a PFD Contents by all
its properties, an application by at least one PFD Contents. -/
@[req "REQ-29244-5.2.1A.4-004" "REQ-29244-5.2.1A.4-005" "REQ-29244-5.2.1A.4-006"
  "REQ-29244-5.2.1A.4-007"]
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
@[req "REQ-29244-5.2.7.1-006"]
inductive SteeringMode where
  | activeStandby | smallestDelay | loadBalancing | priorityBased | redundant
  deriving DecidableEq, Repr

/-- Steering functionalities. -/
inductive Functionality where
  | atsssLl | mptcp | mpquicUdp | mpquicIp | mpquicE
  deriving DecidableEq, Repr

/-- The content of a MAR. -/
@[req "REQ-29244-5.2.7.1-023"]
structure Mar where
  mode : SteeringMode
  functionality : Functionality
  rttThreshold : Option Nat := none
  plrThreshold : Option Nat := none
  primarySecondary : Bool := false
  autonomousBalance : Bool := false
  ueAssistance : Bool := false
  deriving DecidableEq, Repr

/-- What a MAR provisions for one of the two accesses. -/
@[req "REQ-29244-5.2.7.1-024" "REQ-29244-5.2.7.1-027"]
structure MarAccess where
  far : Nat
  weight : Option Nat := none
  priority : Option Nat := none
  urrIds : List Nat := []
  deriving DecidableEq, Repr

/-- A Weight is given for load sharing only, a Priority for active-standby and priority-based
steering only. -/
@[req "REQ-29244-5.2.7.1-025" "REQ-29244-5.2.7.1-026"]
def MarAccess.validFor (mode : SteeringMode) (a : MarAccess) : Bool :=
  (a.weight.isSome == (mode == .loadBalancing)) &&
    (a.priority.isSome == (mode == .activeStandby || mode == .priorityBased))

/-- Conditions on the optional parameters of a MAR. -/
@[req "REQ-29244-5.2.7.1-005" "REQ-29244-5.2.7.1-007" "REQ-29244-5.2.7.1-008"
  "REQ-29244-5.2.7.1-009"]
def Mar.thresholdsValid (m : Mar) : Bool :=
  ((m.rttThreshold.isNone && m.plrThreshold.isNone) ||
      m.mode == .loadBalancing || m.mode == .priorityBased || m.mode == .redundant) &&
    !(m.mode == .redundant && m.rttThreshold.isSome && m.plrThreshold.isSome) &&
    (!m.primarySecondary || m.mode == .redundant)

/-- Steering Mode Indicator flags apply to Load Balancing only. -/
@[req "REQ-29244-5.2.7.1-010" "REQ-29244-5.2.7.1-011" "REQ-29244-5.2.7.1-012"]
def Mar.indicatorValid (m : Mar) : Bool :=
  (!m.autonomousBalance && !m.ueAssistance) || m.mode == .loadBalancing

/-- Redundant steering needs the REDSM feature and excludes ATSSS-LL. -/
@[req "REQ-29244-5.2.7.1-013"]
def Mar.redundantAllowed (upRedsm : Bool) (m : Mar) : Bool :=
  m.mode != .redundant || (upRedsm && m.functionality != .atsssLl)

/-- An ATSSS capable UPF supports MAR. -/
@[req "REQ-29244-5.2.7.1-001"]
def supportsMar (atsss : Bool) : Bool := atsss

/-- Number of MARs a downlink PDR of an MA PDU session has: one for non-GBR
traffic, and one for GBR traffic when the Steering Mode is Redundant. -/
@[req "REQ-29244-5.2.7.1-002" "REQ-29244-5.2.7.1-003" "REQ-29244-5.2.7.1-014"]
def requiredMars (gbr redundant : Bool) : Nat := if !gbr || redundant then 1 else 0

/-- The two accesses may be on 5GC only or on 5GC and EPC. -/
@[req "REQ-29244-5.2.7.1-004"]
inductive AccessCombination where
  | both5gc | with5gcAndEpc
  deriving DecidableEq, Repr

/-- MARs of one session may differ and share FARs; steering functionalities of
different flows get different MARs on separate PDRs. -/
@[req "REQ-29244-5.2.7.1-015" "REQ-29244-5.2.7.1-016" "REQ-29244-5.2.7.1-017"
  "REQ-29244-5.2.7.1-018"]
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
@[req "REQ-29244-5.2.7.1-020" "REQ-29244-5.2.7.1-021" "REQ-29244-5.2.7.1-022"]
def downlinkShare (m : Mar) (weight : Nat) (upfChoice : Nat) (available3gpp availableN3gpp : Bool) :
    Nat :=
  if !available3gpp then 0
  else if !availableN3gpp then 100
  else if m.autonomousBalance then upfChoice else weight

/-! ## Session Reporting Rules (5.2.8) -/

/-- An SRR: the events it monitors, each with its control information, or
stopped by a null length one. -/
@[req "REQ-29244-5.2.8.1-001" "REQ-29244-5.2.8.2.1-001" "REQ-29244-5.2.8.2.1-004"]
abbrev Srr := List (Nat × List UInt8)

/-- Direct reporting and trace collection need their control information. -/
@[req "REQ-29244-5.2.8.2.1-002" "REQ-29244-5.2.8.2.1-003"]
def srrComplete (directReporting hasDirectInfo ueLevel hasReportingControl : Bool) : Bool :=
  (!directReporting || hasDirectInfo) && (!ueLevel || hasReportingControl)

/-- A control IE of null length stops its event. -/
@[req "REQ-29244-5.2.8.2.1-005" "REQ-29244-5.2.8.2.1-006"]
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

/-- A detected event is reported; the SRR stays provisioned. -/
@[req "REQ-29244-5.2.8.3.1-001" "REQ-29244-5.2.8.3.1-002"]
def report (s : Srr) (direct : Bool) : ReportTarget × Srr :=
  (if direct then .consumer else .cpFunction, s)

/-! ## Partial success (5.2.9) -/

/-- Outcome of a session request with possibly failing rules. -/
inductive Outcome where
  | accepted
  | partiallyAccepted (failed : List Nat)
  | rejected
  deriving DecidableEq, Repr

/-- With PSUCC on both sides failing rules are reported, otherwise the request
is rejected. -/
@[req "REQ-29244-5.2.9-001" "REQ-29244-5.2.9-002" "REQ-29244-5.2.9-003"
  "REQ-29244-5.2.9-005"]
def outcome (cpPsucc upPsucc : Bool) (failed : List Nat) : Outcome :=
  if failed.isEmpty then .accepted
  else if cpPsucc && upPsucc then .partiallyAccepted failed
  else .rejected

/-- The rules the CP function considers activated. -/
@[req "REQ-29244-5.2.9-004"]
def activated (requested : List Nat) : Outcome → List Nat
  | .accepted => requested
  | .partiallyAccepted failed => requested.filter fun r => !failed.contains r
  | .rejected => []

/-- A rule reported as failed is never considered activated. -/
theorem activated_not_failed (requested failed : List Nat) (c u : Bool) (r : Nat)
    (h : r ∈ failed) : r ∉ activated requested (outcome c u failed) := by
  unfold outcome
  have : failed.isEmpty = false := by cases failed <;> simp_all
  simp only [this, Bool.false_eq_true, ite_false]
  split <;> simp [activated, h]

end FiveGLean.TS29244.Provisioning
