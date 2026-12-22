/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23288.Aggregation

/-!
# TS 23.288 clauses 6.1B and 6.1C: transfer of analytics context and subscriptions

An analytics subscription moves from a source NWDAF to a target NWDAF, possibly after it was
prepared at several candidates of which only one takes it; the analytics context follows.
-/

namespace FiveGLean.TS23288

open FiveGLean.Spec

/-! ## Triggers (clause 6.1B.1) -/

/-- Who starts a transfer. -/
inductive TransferInitiator where
  | target
  | source
  deriving DecidableEq, Repr

/-- A target that was given information about the transferable subscription may initiate the
context transfer; a source may initiate a subscription transfer for internal or external
reasons. -/
@[req "REQ-23288-6.1B.1-001" "REQ-23288-6.1B.1-002" "REQ-23288-6.1B.1-003"
  "REQ-23288-6.1B.1-004"]
def initiator (consumerGaveOldSubscription sourceTriggered : Bool) : Option TransferInitiator :=
  if consumerGaveOldSubscription then some .target
  else if sourceTriggered then some .source else none

/-- External triggers (such as UE mobility) are learnt by subscribing to NFs. -/
@[req "REQ-23288-6.1B.1-005"]
def externalTriggerSubscriptions (ueMobility nfLoad : Bool) : List Nf :=
  (if ueMobility then [.amf] else []) ++ (if nfLoad then [.nrf] else [])

/-- What an NWDAF that cannot continue does: it hands the subscription over, or it tells the
consumer, which then selects a new NWDAF. -/
inductive Handover where
  | transfer (target : String)
  | notifyConsumer
  | keep
  deriving DecidableEq, Repr

@[req "REQ-23288-6.1B.1-006"]
def handover (canContinue : Bool) (target : Option String) : Handover :=
  if canContinue then .keep else
    match target with
    | some t => .transfer t
    | none => .notifyConsumer

theorem handover_cannot_continue (t) : handover false t ≠ .keep := by
  cases t <;> simp [handover]

/-! ## Context transfer initiated by the target (clause 6.1B.2.1) -/

/-- The kinds of analytics context. -/
inductive ContextType where
  | historicalOutput
  | inputData
  | accuracyInformation
  | modelAccuracyInformation
  deriving DecidableEq, Repr

/-- The services by which the target obtains context or only data. -/
@[req "REQ-23288-6.1B.2.1-001" "REQ-23288-6.1B.2.1-006"]
def contextServices : List (String × List Nf) :=
  [("Nnwdaf_AnalyticsInfo_ContextTransfer", [.nwdaf]),
    ("Nnf_DataManagement_Subscribe", [.adrf, .nwdaf, .dccf])]

/-- Without information about the previous subscription, the previous NWDAF of a UE is
looked up in UDM. -/
@[req "REQ-23288-6.1B.2.1-002"]
def previousNwdaf (known : Option String) (udm : List (String × String)) (ue : String) :
    Option String :=
  known.or (udmServingNwdaf udm ue)

/-- The request for context from the previous NWDAF, with the identifiers received and, when
accuracy information was requested and is supported, the accuracy context types. -/
structure ContextRequest where
  subscriptionCorrelationId : Option Nat
  types : List ContextType
  deriving DecidableEq, Repr

@[req "REQ-23288-6.1B.2.1-003" "REQ-23288-6.1B.2.1-005"]
def contextRequest (id : Option Nat) (accuracySupported accuracyRequested : Bool) :
    ContextRequest :=
  { subscriptionCorrelationId := id,
    types := if accuracySupported && accuracyRequested
      then [.accuracyInformation, .modelAccuracyInformation]
      else [] }

/-- An ADRF or DCCF identifier for collecting historical data may be received. -/
@[req "REQ-23288-6.1B.2.1-004"]
def historicalSourceId (adrf dccf : Option String) : Option String := adrf.or dccf

/-! ## Data and model subscriptions around a transfer -/

/-- Data and model sources still needed by the remaining subscriptions. -/
def stillNeeded (remaining : List (List String)) : List String := remaining.flatten.eraseDups

/-- The source purges the context and unsubscribes from the sources nobody else needs. -/
@[req "REQ-23288-6.1B.2.1-007"]
def sourceReleases (subscribed : List String) (remaining : List (List String)) : List String :=
  subscribed.filter fun s => !(stillNeeded remaining).contains s

theorem sourceReleases_not_needed {s subscribed remaining}
    (h : s ∈ sourceReleases subscribed remaining) : s ∉ stillNeeded remaining := by
  have := (List.mem_filter.mp h).2
  simpa [sourceReleases] using this

/-- The target subscribes to the sources it does not yet have. -/
@[req "REQ-23288-6.1B.2.1-008"]
def targetSubscribes (have_ needed : List String) : List String :=
  needed.filter fun s => !have_.contains s

theorem targetSubscribes_covers (have_ needed : List String) :
    ∀ s ∈ needed, s ∈ have_ ∨ s ∈ targetSubscribes have_ needed := by
  intro s hs
  by_cases h : s ∈ have_
  · exact Or.inl h
  · refine Or.inr (List.mem_filter.mpr ⟨hs, ?_⟩)
    simpa using h

/-! ## Subscription transfer initiated by the source (clause 6.1B.2.2) -/

/-- A source that sees the consumer about to change does not transfer; it may tell the
consumer it will no longer serve the subscription. -/
@[req "REQ-23288-6.1B.2.2-001" "REQ-23288-6.1B.2.2-002"]
def sourceMayTransfer (consumerChangingConcurrently : Bool) : Bool × Bool :=
  (!consumerChangingConcurrently, consumerChangingConcurrently)

/-- The consumer's NF ID or serving area tells whether the procedure applies. -/
@[req "REQ-23288-6.1B.2.2-003"]
def procedureApplicable (servingArea targetArea : List String) : Bool :=
  servingArea.any targetArea.contains

/-- Discovery is skipped when the target was found while preparing; among aggregating
NWDAFs, one already serving the consumer is preferred. -/
@[req "REQ-23288-6.1B.2.2-004" "REQ-23288-6.1B.2.2-005" "REQ-23288-6.1B.2.3-001"]
def chooseTarget (prepared : Option String) (serving candidatesFound : List String) :
    Option String :=
  prepared.or ((candidatesFound.filter serving.contains).head?.or candidatesFound.head?)

theorem chooseTarget_prepared (t s c) : chooseTarget (some t) s c = some t := rfl

/-- The consumer may drop the analytics ID or keep using it without accuracy information. -/
@[req "REQ-23288-6.1B.2.2-006" "REQ-23288-6.1B.2.3-007"]
def consumerKeeps (unsubscribe : Bool) (subscribed : List AnalyticsId) (a : AnalyticsId) :
    List AnalyticsId :=
  if unsubscribe then subscribed.filter (· != a) else subscribed

/-- Information about ML models in a transfer request: the providing MTLFs and, only when
the source itself provided the model, its file address. -/
structure ModelInfo where
  mtlfIds : List String
  fileAddresses : List String
  deriving DecidableEq, Repr

/-- The transfer request. -/
structure TransferRequest where
  dataSources : List String
  models : Option ModelInfo := none
  contextIds : List String := []
  accuracyRequest : Bool := false
  deriving DecidableEq, Repr

/-- The request may carry the active data sources, model information not already sent while
preparing, and the context identifiers. -/
@[req "REQ-23288-6.1B.2.2-007" "REQ-23288-6.1B.2.2-009" "REQ-23288-6.1B.2.3-002"]
def transferRequest (alreadyPrepared : Bool) (sources : List String) (models : Option ModelInfo)
    (contexts : List String) : TransferRequest :=
  { dataSources := sources, models := if alreadyPrepared then none else models,
    contextIds := contexts }

/-- A model file address appears only when the source provided the model itself. -/
@[req "REQ-23288-6.1B.2.2-008"]
def modelInfo (self : String) (models : List (String × String)) : ModelInfo :=
  { mtlfIds := models.map (·.1),
    fileAddresses := (models.filter (·.1 == self)).map (·.2) }

theorem modelInfo_addresses_own {self ms addr} (h : addr ∈ (modelInfo self ms).fileAddresses) :
    (self, addr) ∈ ms := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
  have h1 := List.mem_filter.mp hp
  have : p.1 = self := by simpa using h1.2
  exact this ▸ h1.1

/-- The target may use the accuracy request to start computing accuracy information, and
the model information of the request. -/
@[req "REQ-23288-6.1B.2.2-010" "REQ-23288-6.1B.2.2-011"]
def startsAccuracyCheck (r : TransferRequest) : Bool := r.accuracyRequest

/-- Models are obtained from an MTLF, by identifier or file address, only when that MTLF is
in the locally configured set. -/
@[req "REQ-23288-6.1B.2.2-012" "REQ-23288-6.1B.2.2-013"]
def usableProviders (configured : List String) (info : ModelInfo) : List String :=
  info.mtlfIds.filter configured.contains

theorem usableProviders_configured {c i p} (h : p ∈ usableProviders c i) : p ∈ c :=
  List.contains_iff_mem.mp (List.mem_filter.mp h).2

/-- The target may get the model accuracy information from the source AnLF when that context
type is among the identifiers. -/
@[req "REQ-23288-6.1B.2.2-014" "REQ-23288-6.1B.2.3-004"]
def requestsModelAccuracy (available : List ContextType) : List ContextType :=
  available.filter (· == .modelAccuracyInformation)

/-! ## Prepared subscription transfer (clause 6.1B.2.3) -/

/-- The candidates that have prepared a subscription, and the one that took it. -/
structure Preparation where
  prepared : List String
  accepted : Option String := none
  deriving DecidableEq, Repr

/-- A target that received context identifiers may request the context. -/
@[req "REQ-23288-6.1B.2.3-003"]
def mayRequestContext (contextIds : List String) : Bool := !contextIds.isEmpty

/-- A candidate that no longer needs preparing may be cancelled at any time after it was
prepared. -/
@[req "REQ-23288-6.1B.2.3-005"]
def Preparation.cancel (p : Preparation) (id : String) : Preparation :=
  { p with prepared := p.prepared.filter (· != id) }

/-- Once one target accepts, the source cancels the preparation at all the others. -/
@[req "REQ-23288-6.1B.2.3-006"]
def Preparation.accept (p : Preparation) (id : String) : Preparation :=
  if p.prepared.contains id && p.accepted.isNone then
    { prepared := p.prepared.filter (· == id), accepted := some id }
  else p

/-- After the first acceptance no other candidate keeps a preparation. -/
theorem Preparation.accept_cancels (p : Preparation) (id : String)
    (h : (p.prepared.contains id && p.accepted.isNone) = true) :
    ∀ q ∈ (p.accept id).prepared, q = id := by
  intro q hq
  simp only [Preparation.accept, h, ite_true] at hq
  simpa using (List.mem_filter.mp hq).2

/-- At most one target accepts. -/
theorem Preparation.accept_once (p : Preparation) (a b : String)
    (h : p.accepted = some a) : (p.accept b).accepted = some a := by
  simp [Preparation.accept, h]

/-! ## Analytics context transfer (clause 6.1B.3) -/

/-- A provider that keeps context in ADRF gives the ADRF ID and the types stored there. -/
structure ContextResponse where
  adrfId : Option String := none
  inAdrf : List ContextType := []
  inline : List ContextType := []
  deriving DecidableEq, Repr

@[req "REQ-23288-6.1B.3-001"]
def contextResponse (adrf : Option String) (stored available : List ContextType) :
    ContextResponse :=
  match adrf with
  | some a => { adrfId := some a, inAdrf := stored,
                inline := available.filter fun t => !stored.contains t }
  | none => { inline := available }

/-- What the receiver may do with the context. -/
inductive ContextUse where
  | deliverPending
  | generateFromHistory
  | activateAccuracy
  deriving DecidableEq, Repr

@[req "REQ-23288-6.1B.3-002" "REQ-23288-6.1B.3-003" "REQ-23288-6.1B.3-004"
  "REQ-23288-6.1B.3-005"]
def usesOf : ContextType → List ContextUse
  | .historicalOutput => [.deliverPending, .generateFromHistory]
  | .inputData => [.generateFromHistory]
  | .accuracyInformation | .modelAccuracyInformation => [.activateAccuracy]

/-! ## De-registration from UDM (clause 6.1C.3) -/

/-- An NWDAF removes its registration for a UE when it purged the context, stopped collecting
data, or an administrator asks. -/
@[req "REQ-23288-6.1C.3-001"]
def deregister (regs : UdmRegistrations) (supi : String) (a : AnalyticsId)
    (contextPurged collecting administrative : Bool) : UdmRegistrations :=
  if contextPurged || !collecting || administrative then regs.filter (· != (supi, a)) else regs

theorem deregister_removes (regs supi a) :
    (supi, a) ∉ deregister regs supi a true true false := by
  simp [deregister]

end FiveGLean.TS23288
