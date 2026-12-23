/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23288.Basics

/-!
# TS 23.288 clauses 4 and 5.1: architecture and functional description

What an NWDAF can do, the functions it is made of, how data flows through the DCCF, the
messaging framework and the ADRF, and what may cross a PLMN boundary.
-/

namespace FiveGLean.TS23288

open FiveGLean.Spec

/-! ## Functionalities of the NWDAF (clause 4.1) -/

/-- The functionalities that an NWDAF may support. -/
inductive Functionality where
  | eventCollection
  | dccfCollection
  | repositoryRetrieval
  | lcsLocation
  | adrfStorage
  | mfafCollection
  | nfInformation
  | onDemandAnalytics
  | bulkedData
  | analyticsAccuracy
  | modelAccuracy
  | federatedLearning
  | verticalFederatedLearning
  deriving DecidableEq, Repr

/-- The functions whose events the NWDAF collects data from. -/
@[req "REQ-23288-4.1-001" "REQ-23288-4.1-002"]
def eventSources : List Nf :=
  [.amf, .smf, .upf, .pcf, .udm, .nsacf, .af, .nef, .nrf, .scp, .oam]

/-- The peers each functionality needs. -/
@[req "REQ-23288-4.1-003" "REQ-23288-4.1-004" "REQ-23288-4.1-005"]
def Functionality.peers : Functionality → List Nf
  | .eventCollection => eventSources
  | .dccfCollection => [.dccf]
  | .repositoryRetrieval => [.udr, .udm, .nef]
  | .lcsLocation => [.gmlc, .lmf]
  | .adrfStorage => [.adrf]
  | .mfafCollection => [.mfaf]
  | .nfInformation => [.nrf]
  | .onDemandAnalytics | .bulkedData | .analyticsAccuracy | .modelAccuracy
  | .federatedLearning | .verticalFederatedLearning => []

/-- A deployment of NWDAF instances supporting functionalities. -/
@[req "REQ-23288-4.1-006" "REQ-23288-4.1-007" "REQ-23288-4.1-008" "REQ-23288-4.1-009"]
def supports (declared : List Functionality) (f : Functionality) : Bool := declared.contains f

/-- On-demand analytics, bulked data and accuracy reporting are functionalities like the
others: a deployment declares them. -/
@[req "REQ-23288-4.1-010" "REQ-23288-4.1-011" "REQ-23288-4.1-012" "REQ-23288-4.1-013"]
def allFunctionalities : List Functionality :=
  [.eventCollection, .dccfCollection, .repositoryRetrieval, .lcsLocation, .adrfStorage,
    .mfafCollection, .nfInformation, .onDemandAnalytics, .bulkedData, .analyticsAccuracy,
    .modelAccuracy, .federatedLearning, .verticalFederatedLearning]

/-! ## Logical functions (clause 5.1) -/

/-- One NWDAF instance: the logical functions it contains and the analytics it serves. -/
structure NwdafInstance where
  id : String
  anlf : Bool := false
  mtlf : Bool := false
  analytics : List AnalyticsId := []
  deriving DecidableEq, Repr

/-- A PLMN holds one or more NWDAF instances. -/
@[req "REQ-23288-4.1-014"]
def plmnInstances (all : List NwdafInstance) : Bool := !all.isEmpty

/-- The services an instance exposes follow from its logical functions: inference and
analytics for AnLF, training and model provisioning for MTLF. -/
@[req "REQ-23288-5.1-001" "REQ-23288-5.1-002" "REQ-23288-5.1-003"]
def NwdafInstance.services (n : NwdafInstance) : List String :=
  (if n.anlf then ["Nnwdaf_AnalyticsSubscription", "Nnwdaf_AnalyticsInfo"] else []) ++
    (if n.mtlf then ["Nnwdaf_MLModelProvision", "Nnwdaf_MLModelInfo"] else [])

/-- An MTLF may also provide trained models to the LMF, for AI/ML positioning. -/
@[req "REQ-23288-5.1-004"]
def NwdafInstance.modelConsumers (n : NwdafInstance) : List Nf :=
  if n.mtlf then [.nwdaf, .lmf] else []

/-- Instances may be specialised per analytics: the candidates for one are those listing it. -/
@[req "REQ-23288-5.1-005"]
def specialists (instances : List NwdafInstance) (a : AnalyticsId) : List NwdafInstance :=
  instances.filter fun n => n.analytics.contains a

/-- A data record: the UE it is about and its time. -/
structure Sample where
  supi : String
  time : Int
  value : Int := 0
  deriving DecidableEq, Repr

/-- Input data from an abnormal UE observed in the given window is removed before a new
model or analytics output is generated. -/
@[req "REQ-23288-5.1-006"]
def excludeAbnormal (abnormal : List String) (window : Period) (data : List Sample) :
    List Sample :=
  data.filter fun s =>
    !(abnormal.contains s.supi && decide (window.start ≤ s.time) && decide (s.time ≤ window.stop))

/-- No record of an abnormal UE from the observed window survives the removal. -/
theorem excludeAbnormal_spec (abnormal window data) {s : Sample}
    (h : s ∈ excludeAbnormal abnormal window data) (ha : s.supi ∈ abnormal)
    (h1 : window.start ≤ s.time) : ¬ s.time ≤ window.stop := by
  intro h2
  have := (List.mem_filter.mp h).2
  simp [ha, h1, h2] at this

/-- Subscription data is used by the NWDAF for statistical purposes only. -/
inductive Purpose where
  | statistics
  | other
  deriving DecidableEq, Repr

@[req "REQ-23288-5.1-009"]
def mayUseSubscriptionData : Purpose → Bool
  | .statistics => true
  | .other => false

/-- In a hierarchy without DCCF and MFAF, an NWDAF exposes the data it collected to the
NWDAFs above it. -/
@[req "REQ-23288-5.1-010"]
def dataExposureNwdaf (dccfPresent mfafPresent : Bool) : Bool := !dccfPresent && !mfafPresent

/-- An NWDAF's registrations in UDM: (UE, analytics) pairs it is serving. -/
abbrev UdmRegistrations := List (String × AnalyticsId)

/-- The NWDAF registers in UDM at the time it starts serving the UE or collecting data for
it (Nudm_UECM_Registration). -/
@[req "REQ-23288-5.1-011" "REQ-23288-5.1-012"]
def startServing (regs : UdmRegistrations) (supi : String) (a : AnalyticsId) :
    UdmRegistrations :=
  if regs.contains (supi, a) then regs else (supi, a) :: regs

theorem startServing_registered (regs supi a) : (supi, a) ∈ startServing regs supi a := by
  unfold startServing
  split
  · next h => exact List.contains_iff_mem.mp h
  · exact List.mem_cons_self

/-! ## Data flows (clause 4.2) -/

/-- The path of collected data or analytics to the consumer: through the DCCF itself or
through the messaging framework it controls. -/
@[req "REQ-23288-4.2.0-001" "REQ-23288-4.2.0-002"]
def deliveryPath (source consumer : Nf) (viaMessagingFramework : Bool) : List Nf :=
  if viaMessagingFramework then [source, .mfaf, consumer] else [source, .dccf, consumer]

theorem deliveryPath_ends (s c v) :
    (deliveryPath s c v).head? = some s ∧ (deliveryPath s c v).getLast? = some c := by
  cases v <;> simp [deliveryPath]

/-- The DCCF may choose an ADRF, from the request or its configuration, and reach it
directly or through the messaging framework. -/
@[req "REQ-23288-4.2.1-001"]
def dccfAdrf (requested configured : Option String) : Option String := requested.or configured

/-- The messaging framework's adaptors translate between 3GPP protocols and others. -/
inductive Protocol where
  | sbi3gpp
  | messagingFramework
  deriving DecidableEq, Repr

@[req "REQ-23288-4.2.1-002"]
def adapt : Protocol → Protocol
  | .sbi3gpp => .messagingFramework
  | .messagingFramework => .sbi3gpp

theorem adapt_adapt (p) : adapt (adapt p) = p := by cases p <;> rfl

/-- A consumer may ask a DCCF that data from a source be stored in the ADRF. -/
@[req "REQ-23288-4.2.1-003"]
def storeInAdrf (consumerAsks configured : Bool) : Bool := consumerAsks || configured

/-- The ADRF stores, provides and deletes ML models on request of an NWDAF. -/
inductive ModelOp where
  | store
  | retrieve
  | delete
  deriving DecidableEq, Repr

@[req "REQ-23288-4.2.1-004"]
def adrfModelOps : List ModelOp := [.store, .retrieve, .delete]

/-! ## Roaming (clause 4.3) -/

/-- Data and analytics cross the PLMN boundary only when the operator policy and the local
regulations allow it. -/
@[req "REQ-23288-4.3-001"]
def interPlmnExchange (policyAllows regulationAllows : Bool) : Bool :=
  policyAllows && regulationAllows

end FiveGLean.TS23288
