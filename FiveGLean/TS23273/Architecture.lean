/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23273.Requests

/-!
# TS 23.273 clauses 4.3, 4.4, 5.1, 5.7 and 7: entities, LMF and GMLC selection,
concurrent requests

The functions of the entities of the location architecture, the selection of the LMF and of
the GMLC, and the combination of concurrent location requests.

Main properties: `selectLmf_eligible` (the selected LMF satisfies every hard factor),
`combine_is_safe` (a request is combined with another only when its privacy needs no user
interaction and its QoS is no stricter, never for deferred periodic or triggered requests).
-/

namespace FiveGLean.TS23273.Architecture

open FiveGLean.Spec
open FiveGLean.TS23273.Requests

/-! ## Who reaches which service (4.3.2) -/

/-- The interfaces through which location services are reached. -/
inductive Interface where
  | ngmlc | namf | le | nnef | capif | userPlane
  deriving DecidableEq, Repr

/-- The kind of consumer. -/
inductive ConsumerKind where
  | trustedAfOrNf | lcsClient | externalAf
  deriving DecidableEq, Repr

/-- AFs and NFs of the trusted domain use the GMLC or the AMF event exposure; LCS clients use
Le; external AFs use the NEF or CAPIF. -/
@[req "REQ-23273-4.3.2-001" "REQ-23273-4.3.2-002" "REQ-23273-4.3.2-003"]
def interfaces : ConsumerKind → List Interface
  | .trustedAfOrNf => [.ngmlc, .namf]
  | .lcsClient => [.le]
  | .externalAf => [.nnef, .capif]

/-- A client or AF may receive location events from the UE over a user plane connection, in
periodic or triggered MT-LR, when the UE can determine its location. -/
@[req "REQ-23273-4.3.2-004"]
def userPlaneFromUe (periodicOrTriggered ueCanLocate : Bool) : Bool :=
  periodicOrTriggered && ueCanLocate

/-! ## The GMLC (4.3.3, 4.3.4, 4.4.1) -/

/-- There may be several GMLCs in a PLMN, reached directly or through the NEF; it asks the
UDM for routing information and privacy. -/
@[req "REQ-23273-4.3.3-001" "REQ-23273-4.3.3-002" "REQ-23273-4.3.3-003"]
structure Gmlc where
  address : String
  viaNef : Bool := false
  udmQueries : Bool := true
  deriving Repr

/-- The privacy profile of the target UE is always checked in the home PLMN, so in the
HGMLC, before an estimate is delivered. -/
@[req "REQ-23273-4.3.3-004"]
def privacyCheckPlmn (home _visited : String) : String := home

/-- The role of a GMLC in roaming. -/
inductive GmlcRole where
  | home | visited
  deriving DecidableEq, Repr

/-- The additional functions of a GMLC. -/
inductive GmlcFunction where
  | chooseServingAmf | secondRequestOtherAmf | externalMtLr | targetAreaCheck
  | forwardToVisited | receiveEvents | cancelPeriodic | forwardMoLr | relayFromHome
  | rejectRequest | allocateReference | assignPseudonym | resolvePseudonym
  | bulkOperation | userPlaneReporting | cumulativeReports | interSystemContinuity
  | reportingIndication | aggregation | regulatoryReports | localCoordinates
  deriving DecidableEq, Repr

/-- The functions that an HGMLC performs for the home side. -/
@[req "REQ-23273-4.3.3-005" "REQ-23273-4.3.3-006" "REQ-23273-4.3.3-007"
  "REQ-23273-4.3.3-008"]
def homeSelection : List GmlcFunction :=
  [.chooseServingAmf, .secondRequestOtherAmf, .externalMtLr]

/-- The HGMLC functions for deferred location. -/
@[req "REQ-23273-4.3.3-009" "REQ-23273-4.3.3-010" "REQ-23273-4.3.3-011"
  "REQ-23273-4.3.3-012"]
def homeDeferred : List GmlcFunction :=
  [.targetAreaCheck, .forwardToVisited, .receiveEvents, .cancelPeriodic]

/-- Information from the visited network, and the functions of the VGMLC. -/
@[req "REQ-23273-4.3.3-013" "REQ-23273-4.3.3-014" "REQ-23273-4.3.3-015"
  "REQ-23273-4.3.3-016"]
def visitedFunctions : List GmlcFunction := [.forwardMoLr, .relayFromHome]

/-- Rejecting clients, reference numbers and pseudonyms. -/
@[req "REQ-23273-4.3.3-017" "REQ-23273-4.3.3-018" "REQ-23273-4.3.3-019"
  "REQ-23273-4.3.3-020"]
def identityFunctions : List GmlcFunction :=
  [.rejectRequest, .allocateReference, .assignPseudonym, .resolvePseudonym]

/-- Groups, user plane and cumulative reports. -/
@[req "REQ-23273-4.3.3-021" "REQ-23273-4.3.3-022" "REQ-23273-4.3.3-023"
  "REQ-23273-4.3.3-024"]
def aggregateFunctions : List GmlcFunction :=
  [.bulkOperation, .userPlaneReporting, .cumulativeReports, .interSystemContinuity]

/-- Reporting areas, aggregation, regulatory reports and local co-ordinates. -/
@[req "REQ-23273-4.3.3-025" "REQ-23273-4.3.3-026" "REQ-23273-4.3.3-027"
  "REQ-23273-4.3.3-028"]
def reportingFunctions : List GmlcFunction :=
  [.reportingIndication, .aggregation, .regulatoryReports, .localCoordinates]

/-- The functions that each role performs. -/
def functionsOf : GmlcRole → List GmlcFunction
  | .home => homeSelection ++ homeDeferred ++ identityFunctions ++ aggregateFunctions ++
      reportingFunctions
  | .visited => visitedFunctions

/-- Privacy and pseudonym functions are at home only. -/
theorem pseudonym_is_home : GmlcFunction.assignPseudonym ∈ functionsOf .home ∧
    GmlcFunction.assignPseudonym ∉ functionsOf .visited := by
  decide

/-- The Location Retrieval Function, with or without the GMLC, gives routing and correlation
information for an IMS emergency session. -/
@[req "REQ-23273-4.3.4-001"]
structure Lrf where
  collocatedWithGmlc : Bool
  routingInfo : String
  correlationId : Nat
  deriving Repr

/-- The Le reference point may use MLP, or HELD for location in emergency sessions. -/
@[req "REQ-23273-4.4.1-001" "REQ-23273-4.4.1-002"]
def leProtocols (emergencySession : Bool) : List String :=
  if emergencySession then ["MLP", "HELD"] else ["MLP"]

/-! ## The UE (4.3.5) -/

/-- The positioning modes of a UE. -/
@[req "REQ-23273-4.3.5-001" "REQ-23273-4.3.5-002" "REQ-23273-4.3.5-003"]
inductive UeMode where
  /-- The UE measures and sends the measurements to an LMF, which computes. -/
  | ueAssisted
  /-- The UE measures and computes, with assistance data of the PLMN. -/
  | ueBased
  | standalone
  /-- The network measures the signals of the UE and computes. -/
  | networkBased
  deriving DecidableEq, Repr

/-- Who computes the estimate in each mode. -/
@[req "REQ-23273-4.3.5-004" "REQ-23273-4.3.5-005"]
def UeMode.computedByUe : UeMode → Bool
  | .ueBased | .standalone => true
  | .ueAssisted | .networkBased => false

/-- Only UE based positioning needs assistance data among the modes computed by the UE. -/
def UeMode.needsAssistance : UeMode → Bool
  | .ueBased => true
  | _ => false

/-- Capabilities may be passed on to an LMF, or sent directly to a location server, and the UE
may support further functions. -/
@[req "REQ-23273-4.3.5-006" "REQ-23273-4.3.5-007" "REQ-23273-4.3.5-008"]
structure UeSupport where
  modes : List UeMode
  capabilitiesToLmf : Bool := true
  additional : List String := []
  deriving Repr

/-! ## UDM, AMF, LMF, NEF, UDR, PRU and NRF (4.3.6 to 4.3.13) -/

/-- The LCS related subscription data of a UE in the UDM. -/
@[req "REQ-23273-4.3.6-001" "REQ-23273-4.3.6-002" "REQ-23273-5.15-001"]
structure LcsSubscription where
  pruAllowed : Bool := false
  stationaryPru : Bool := false
  lmfIds : List String := []
  userPlanePositioning : Bool := false
  lphap : Bool := false
  deriving DecidableEq, Repr

/-- The AMF decides whether a UE may serve as a PRU from the subscription or local policy,
also for a stationary PRU. -/
@[req "REQ-23273-4.3.7-002" "REQ-23273-4.3.7-003" "REQ-23273-4.3.7-004"]
def amfAllowsPru (sub : LcsSubscription) (policy : Option Bool) (wantStationary : Bool) :
    Bool :=
  policy.getD sub.pruAllowed && (!wantStationary || sub.stationaryPru)

/-- The AMF sends the PRU association or disassociation to the LMF with a verification
indication. -/
@[req "REQ-23273-4.3.7-001" "REQ-23273-4.3.7-005"]
structure PruRelay where
  association : Bool
  verifiedPru : Option Bool
  deriving DecidableEq, Repr

/-- A UE not allowed by subscription cannot be a PRU without local policy. -/
theorem pru_needs_authorisation (s : LcsSubscription) (h : s.pruAllowed = false) (w : Bool) :
    amfAllowsPru s none w = false := by
  simp [amfAllowsPru, h]

/-- The LMF computes or checks the final location, with velocity and achieved accuracy, in
geographical or local co-ordinates. -/
@[req "REQ-23273-4.3.8-001" "REQ-23273-4.3.8-002" "REQ-23273-4.3.8-003"
  "REQ-23273-4.3.8-006"]
def lmfCoordinates (shapesReceived : Option (List String)) : Bool :=
  match shapesReceived with
  | none => true
  | some s => !s.contains "LocalCoordinates"

/-- For a regulatory client the LMF determines a geographical location, possibly with a local
one; for a value added client either or both. -/
@[req "REQ-23273-4.3.8-004" "REQ-23273-4.3.8-005"]
def requiredCoordinates (regulatory : Bool) (geo localOk : Bool) : Bool :=
  if regulatory then geo else geo || localOk

/-- A regulatory result without a geographical location is not enough. -/
theorem regulatory_needs_geo (l : Bool) : requiredCoordinates true false l = false := rfl

/-- The further functions of the LMF: PRU support advertised in its NF profile and updated
when the PRU is stationary, and a request to a PRU to move to a new LMF. -/
@[req "REQ-23273-4.3.8-007" "REQ-23273-4.3.8-008" "REQ-23273-4.3.8-009"]
structure LmfProfileInfo where
  supportsPru : Bool := false
  pruTais : List Nat := []
  newRoutingId : Option String := none
  deriving Repr

/-- The NEF, when the AMF event exposure is used, asks the UDM for routing and privacy
information, and may perform further location functions. -/
@[req "REQ-23273-4.3.9-001" "REQ-23273-4.3.9-002"]
def nefQueriesUdm (viaAmfExposure : Bool) : Bool := viaAmfExposure

/-- A UE may be a PRU, but not while accessing through NR satellite. -/
@[req "REQ-23273-4.3.11-001" "REQ-23273-4.3.11-002"]
def mayOperateAsPru (supportsPru satelliteAccess : Bool) : Bool :=
  supportsPru && !satelliteAccess

/-- A UE on satellite access never acts as a PRU. -/
@[req "REQ-23273-4.3.11-002"]
theorem no_pru_on_satellite (s : Bool) : mayOperateAsPru s true = false := by
  simp [mayOperateAsPru]

/-- The functions of the NRF for location: PRU existence per TAI in LMF profiles, and
discovery of LMFs. -/
@[req "REQ-23273-4.3.12-001" "REQ-23273-4.3.12-002" "REQ-23273-4.3.12-003"]
structure LmfProfile where
  id : String
  tais : List Nat
  pruTais : List Nat := []
  userPlane : Bool := false
  uuPositioning : Bool := true
  aiMl : Bool := false
  mbsr : Bool := false
  mwab : Bool := false
  ranging : Bool := false
  slices : List Nat := []
  gadShapes : List String := []
  location : String := ""
  load : Nat := 0
  deriving DecidableEq, Repr

/-- The discovery of LMFs by the AMF for PRUs. -/
def pruCapable (lmfs : List LmfProfile) : List LmfProfile := lmfs.filter (!·.pruTais.isEmpty)

/-- Discovery by user plane capability. -/
@[req "REQ-23273-4.3.12-004"]
def byUserPlane (lmfs : List LmfProfile) : List LmfProfile := lmfs.filter (·.userPlane)

/-- Discovery of the LMFs whose PRUs are in a target area. -/
@[req "REQ-23273-4.3.12-005"]
def withPruIn (area : List Nat) (lmfs : List LmfProfile) : List LmfProfile :=
  lmfs.filter (fun l => l.pruTais.any area.contains)

/-- Discovery taking into account MBSR support, and AI/ML capability for another LMF. -/
@[req "REQ-23273-4.3.12-006" "REQ-23273-4.3.12-007"]
def byFeature (needMbsr needAiMl : Bool) (lmfs : List LmfProfile) : List LmfProfile :=
  lmfs.filter (fun l => (!needMbsr || l.mbsr) && (!needAiMl || l.aiMl))

/-- The LMF gives data to the NWDAF for model training and monitoring, and may get a model
from it. -/
@[req "REQ-23273-4.3.13-001" "REQ-23273-4.3.13-002"]
inductive LmfNwdaf where
  | provideInputData (forTraining : Bool)
  | obtainModel (modelId : Nat)
  deriving DecidableEq, Repr

/-! ## LMF selection (5.1) -/

/-- Factors on the access and the reporting that the selection may take into account; how
they weigh is left to the implementation. -/
@[req "REQ-23273-5.1-022" "REQ-23273-5.1-023" "REQ-23273-5.1-030" "REQ-23273-5.1-031"]
structure AccessFactors where
  ratType : Option String := none
  anNode : Option String := none
  ranConfiguration : Option String := none
  multipleReports : Bool := false
  reportingDuration : Option Nat := none
  deriving DecidableEq, Repr

/-- The information used to select an LMF. -/
@[req "REQ-23273-5.1-003" "REQ-23273-5.1-004" "REQ-23273-5.1-005" "REQ-23273-5.1-006"]
structure Criteria where
  clientType : String
  accuracy : Option Nat := none
  responseTime : Option Nat := none
  nonThreeGppAccess : Bool := false
  /-- The tracking area of the target UE. -/
  tai : Nat
  needUserPlane : Bool := false
  needAiMl : Bool := false
  needMbsr : Bool := false
  needMwab : Bool := false
  needUu : Bool := false
  needRanging : Bool := false
  snssai : Option Nat := none
  gadShape : Option String := none
  /-- The LMFs with which the UE keeps a user plane connection. -/
  userPlaneLmfs : List String := []
  access : AccessFactors := {}
  deriving DecidableEq, Repr

/-- The access type considered in the selection. -/
@[req "REQ-23273-5.1-007"]
def accessTypes (nonThreeGpp : Bool) : String := if nonThreeGpp then "non-3GPP" else "3GPP"

/-- The LMF has the positioning capabilities that the request needs: Uu positioning,
ranging and sidelink positioning, the user plane and AI/ML. -/
@[req "REQ-23273-5.1-024" "REQ-23273-5.1-025" "REQ-23273-5.1-026" "REQ-23273-5.1-027"]
def capabilitiesMet (c : Criteria) (l : LmfProfile) : Bool :=
  (!c.needUu || l.uuPositioning) && (!c.needRanging || l.ranging) &&
    (!c.needUserPlane || l.userPlane) && (!c.needAiMl || l.aiMl)

/-- The LMF serves the tracking area, the network slice and the requested GAD shape. -/
@[req "REQ-23273-5.1-032" "REQ-23273-5.1-033" "REQ-23273-5.1-034"]
def servesRequest (c : Criteria) (l : LmfProfile) : Bool :=
  l.tais.contains c.tai && c.snssai.all l.slices.contains && c.gadShape.all l.gadShapes.contains

/-- The LMF supports location with an MBSR or an MWAB when one is involved. -/
@[req "REQ-23273-5.1-035" "REQ-23273-5.1-036"]
def featuresMet (c : Criteria) (l : LmfProfile) : Bool :=
  (!c.needMbsr || l.mbsr) && (!c.needMwab || l.mwab)

/-- An LMF is eligible when it serves the request and supports what is required. -/
def eligible (c : Criteria) (l : LmfProfile) : Bool :=
  servesRequest c l && capabilitiesMet c l && featuresMet c l

/-- The least loaded LMF of a list. The load and the location of an LMF are part of its
profile; only the load orders the candidates here. -/
@[req "REQ-23273-5.1-028" "REQ-23273-5.1-029"]
def leastLoaded : List LmfProfile → Option LmfProfile
  | [] => none
  | l :: rest =>
    match leastLoaded rest with
    | none => some l
    | some m => if l.load ≤ m.load then some l else some m

/-- Among candidates, prefer those with which the UE keeps a user plane connection, then
the least loaded. -/
@[req "REQ-23273-5.1-037"]
def preferConnected (connected : List String) (candidates : List LmfProfile) :
    Option LmfProfile :=
  match leastLoaded (candidates.filter (fun l => connected.contains l.id)) with
  | some l => some l
  | none => leastLoaded candidates

/-- Select among the profiles configured locally or obtained from the NRF. -/
@[req "REQ-23273-5.1-002"]
def selectLmf (c : Criteria) (configured fromNrf : List LmfProfile) : Option LmfProfile :=
  match preferConnected c.userPlaneLmfs (configured.filter (eligible c)) with
  | some l => some l
  | none => preferConnected c.userPlaneLmfs (fromNrf.filter (eligible c))

private theorem leastLoaded_mem (l : List LmfProfile) (x : LmfProfile)
    (h : leastLoaded l = some x) : x ∈ l := by
  induction l generalizing x with
  | nil => simp [leastLoaded] at h
  | cons a rest ih =>
    simp only [leastLoaded] at h
    split at h
    · cases h; exact List.mem_cons_self
    · rename_i m hm
      split at h
      · cases h; exact List.mem_cons_self
      · cases h; exact List.mem_cons_of_mem _ (ih _ hm)

private theorem preferConnected_mem (ids : List String) (l : List LmfProfile)
    (x : LmfProfile) (h : preferConnected ids l = some x) : x ∈ l := by
  unfold preferConnected at h
  split at h
  · rename_i y hy
    cases h
    exact (List.mem_filter.mp (leastLoaded_mem _ _ hy)).1
  · exact leastLoaded_mem _ _ h

/-- The selected LMF satisfies every hard factor. -/
theorem selectLmf_eligible (c : Criteria) (a b : List LmfProfile) (l : LmfProfile)
    (h : selectLmf c a b = some l) : eligible c l = true ∧ (l ∈ a ∨ l ∈ b) := by
  unfold selectLmf at h
  split at h
  · rename_i x hx
    cases h
    have := List.mem_filter.mp (preferConnected_mem _ _ _ hx)
    exact ⟨this.2, Or.inl this.1⟩
  · have := List.mem_filter.mp (preferConnected_mem _ _ _ h)
    exact ⟨this.2, Or.inr this.1⟩

/-- The UDM may store the LMF identity of the UE, which the GMLC receives and provides to the
AMF; the GMLC may also choose it. -/
@[req "REQ-23273-5.1-001" "REQ-23273-5.1-008"]
def lmfFromUdm (stored : Option String) (chosenByGmlc : Option String) : Option String :=
  stored.orElse (fun _ => chosenByGmlc)

/-- The GMLC may be configured with LMF identities, per client or per group. -/
@[req "REQ-23273-5.1-009" "REQ-23273-5.1-010" "REQ-23273-5.1-011"]
structure GmlcLmfConfig where
  dedicated : Option String := none
  perClient : List (String × String) := []
  perGroup : List (String × String) := []
  deriving Repr

/-- The LMF of a request: by client, by group, or the dedicated one for everybody. -/
@[req "REQ-23273-5.1-013"]
def GmlcLmfConfig.lmfFor (g : GmlcLmfConfig) (client : String) (group : Option String) :
    Option String :=
  match g.dedicated with
  | some d => some d
  | none =>
    (group.bind (fun x => g.perGroup.lookup x)).orElse (fun _ => g.perClient.lookup client)

/-- A dedicated LMF applies regardless of client and group. -/
theorem dedicated_lmf_wins (g : GmlcLmfConfig) (d c : String) (x : Option String)
    (h : g.dedicated = some d) : g.lmfFor c x = some d := by
  simp [GmlcLmfConfig.lmfFor, h]

/-- The AMF may use a local mapping from the UE identity or group to an LMF. -/
@[req "REQ-23273-5.1-012"]
def amfLocalLmf (table : List (String × String)) (ueOrGroup : String) : Option String :=
  table.lookup ueOrGroup

/-! ## GMLC discovery and selection (5.1) -/

/-- The LCS client may be configured with GMLC addresses or look them up by DNS. -/
@[req "REQ-23273-5.1-014" "REQ-23273-5.1-015"]
def clientGmlc (configured : List String) (dns : String → List String) (name : String) :
    List String :=
  if configured.isEmpty then dns name else configured

/-- NEF, LMF, AMF and GMLC may be configured with GMLC addresses or query the NRF. -/
@[req "REQ-23273-5.1-016" "REQ-23273-5.1-017"]
def nfGmlc (configured fromNrf : List String) : List String :=
  if configured.isEmpty then fromNrf else configured

/-- A GMLC address given by the UE, in an event report or an MO-LR, is the one used. -/
@[req "REQ-23273-5.1-018" "REQ-23273-5.1-019" "REQ-23273-5.1-020"]
def gmlcForUeRequest (fromUe : Option String) (others : List String) : Option String :=
  fromUe.orElse (fun _ => others.head?)

/-- A GMLC address provided by the UE always wins. -/
@[req "REQ-23273-5.1-018"]
theorem ue_gmlc_wins (g : String) (o : List String) : gmlcForUeRequest (some g) o = some g :=
  rfl

/-- The AMF may map a UE identity to a GMLC for an MO-LR. -/
@[req "REQ-23273-5.1-021"]
def amfLocalGmlc (table : List (String × String)) (identity : String) : Option String :=
  table.lookup identity

/-! ## Concurrent location requests (5.7) -/

/-- A location request being handled, for the combination rules. -/
structure Concurrent where
  target : String
  /-- Accuracy in metres that the request needs: smaller is stricter. -/
  accuracy : Nat
  emergencyOrLawful : Bool := false
  priority : Nat := 0
  deferredPeriodicOrTriggered : Bool := false
  /-- A notification or verification by the UE is still outstanding. -/
  privacyInteraction : Bool := false
  deriving DecidableEq, Repr

/-- The result of executing `run` can satisfy `other` without executing it: same target, no
pending privacy interaction, a QoS no stricter than the executed one, and neither is a
periodic or triggered deferred request. -/
def combinable (run other : Concurrent) : Bool :=
  run.target == other.target && !other.privacyInteraction &&
    decide (run.accuracy ≤ other.accuracy) && !run.deferredPeriodicOrTriggered &&
    !other.deferredPeriodicOrTriggered

/-- Any entity may combine concurrent requests when the QoS and privacy allow it. -/
@[req "REQ-23273-5.7.1-001"]
def combine (run : Concurrent) (others : List Concurrent) : List Concurrent :=
  others.filter (combinable run)

/-- A combined request is for the same target, needs no interaction with the UE, is no
stricter in QoS and is not a periodic or triggered deferred one. -/
@[req "REQ-23273-5.7.2-001" "REQ-23273-5.7.2-002" "REQ-23273-5.7.3-001"]
theorem combine_is_safe (run : Concurrent) (os : List Concurrent) (o : Concurrent)
    (h : o ∈ combine run os) : o.target = run.target ∧ o.privacyInteraction = false ∧
      run.accuracy ≤ o.accuracy ∧ o.deferredPeriodicOrTriggered = false := by
  simp only [combine, List.mem_filter, combinable, Bool.and_eq_true, beq_iff_eq,
    Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨_, ⟨⟨⟨⟨h1, h2⟩, h3⟩, _⟩, h5⟩⟩ := h
  exact ⟨h1.symm, h2, h3, h5⟩

/-- A request combined at the LMF or the UE keeps its QoS satisfiable. -/
@[req "REQ-23273-5.7.5-001" "REQ-23273-5.7.6-001"]
theorem combined_qos_met (run o : Concurrent) (os : List Concurrent) (est : Nat)
    (h : o ∈ combine run os) (hm : est ≤ run.accuracy) : est ≤ o.accuracy :=
  Nat.le_trans hm (combine_is_safe run os o h).2.2.1

/-- The AMF combines requests only once the privacy actions of the MT-LR are done. -/
@[req "REQ-23273-5.7.4-001" "REQ-23273-5.7.4-002"]
def amfMayCombine (privacyDone : Bool) (run other : Concurrent) : Bool :=
  privacyDone && combinable run other

/-- Each response is correlated with its own request; requests stay independent. -/
@[req "REQ-23273-5.7.1-002"]
def correlate {α : Type} (responses : List (Nat × α)) (requestId : Nat) : Option α :=
  responses.lookup requestId

/-- When capacity is short, requests of emergency and lawful interception clients have
priority, then the priority of the client. -/
@[req "REQ-23273-5.7.1-003" "REQ-23273-5.7.1-004"]
def morePriority (a b : Concurrent) : Bool :=
  if a.emergencyOrLawful != b.emergencyOrLawful then a.emergencyOrLawful
  else decide (b.priority < a.priority)

/-- An emergency request is preferred over any other. -/
theorem emergency_first (a b : Concurrent) (ha : a.emergencyOrLawful = true)
    (hb : b.emergencyOrLawful = false) :
    morePriority a b = true ∧ morePriority b a = false := by
  simp [morePriority, ha, hb]

/-- A group request can reuse the location obtained by another concurrent request for a UE of
the group. -/
@[req "REQ-23273-5.7.2-003" "REQ-23273-5.7.2-004"]
def reuseForGroup {α : Type} (known : List (String × α)) (ue : String) : Option α := known.lookup ue

/-! ## External identifiers, service identity and codewords (7.1) -/

/-- The service types, assistance data and ciphering data of a subscriber. -/
@[req "REQ-23273-7.1-005" "REQ-23273-7.1-006" "REQ-23273-7.1-007"]
structure MoLrData where
  /-- Assistance data types that may be given in an MO-LR. -/
  assistanceTypes : List String := []
  /-- Assistance data types for which ciphering keys are given on request. -/
  cipheredTypes : List String := []
  deriving DecidableEq, Repr

/-- The broadcast keys a UE gets: only for subscribed types it asks for. -/
def keysFor (d : MoLrData) (asked : List String) : List String :=
  asked.filter d.cipheredTypes.contains

/-- A UE never gets a key for a type it is not subscribed to. -/
theorem keys_subscribed (d : MoLrData) (a : List String) (t : String) (h : t ∈ keysFor d a) :
    t ∈ d.cipheredTypes := by
  simp [keysFor] at h
  exact h.2

/-- A service identity request attribute. -/
@[req "REQ-23273-5.5-008"]
def reliableLocationRequired (asked : Bool) (reliable : Bool) : Bool := !asked || reliable

end FiveGLean.TS23273.Architecture
