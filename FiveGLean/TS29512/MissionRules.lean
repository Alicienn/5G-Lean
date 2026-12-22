/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29512.PriorityRules
import FiveGLean.TS29512.TrafficSteering

/-!
# TS 29.512 clauses 4.2.6.2.19 to 4.2.6.2.24: mission critical services,
preliminary service information, L4S, round trip latency, AF requested QoS and
payload header handling

The mission critical procedures follow the multimedia priority ones with the MCS
priority level, so they reuse the definitions of clause 4.2.6.2.12.
-/

namespace FiveGLean.TS29512

/-! ## Mission critical services (4.2.6.2.19) -/

/-- The priority information for mission critical services. -/
def mcsContext (support : Bool) (level : Option Nat) (ims imsDnn af : Bool) :
    PriorityContext :=
  { mpsSupport := support, mpsLevel := level, imsPriority := ims, imsDnn := imsDnn,
    afInvoked := af }

/-- Invocation from the subscription needs both support and the MCS level. -/
@[req "REQ-29512-4.2.6.2.19.1-005" "REQ-29512-4.2.6.2.19.1-007"]
theorem mcs_invoked (l : Nat) (i d a : Bool) :
    priorityInvoked (mcsContext true (some l) i d a) = true := rfl

/-- MCS and other rules follow the normal provisioning, with priority QoS for
MCS ones. -/
@[req "REQ-29512-4.2.6.2.19.1-001" "REQ-29512-4.2.6.2.19.1-002" "REQ-29512-4.2.6.2.19.1-008"]
def deriveMcsRule (prioritized normal : DefaultQos) (mcs : Bool) : MpsRule :=
  deriveMpsRule prioritized normal mcs

@[req "REQ-29512-4.2.6.2.19.1-003" "REQ-29512-4.2.6.2.19.1-004"]
def mcsQos (kind : MpsQosKind) (fiveQi level : Nat) (arp : Arp) : DefaultQos :=
  mpsQos kind fiveQi level arp

@[req "REQ-29512-4.2.6.2.19.1-010"]
def mcsImsSignalling (c : PriorityContext) : Bool := imsSignallingPriority c

@[req "REQ-29512-4.2.6.2.19.1-009"]
def mcsImsArp (c : PriorityContext) (priority defaultArp : Arp) (signalling : List Arp) :
    Arp × List Arp :=
  imsSignallingArp c priority defaultArp signalling

@[req "REQ-29512-4.2.6.2.19.1-006" "REQ-29512-4.2.6.2.19.1-011"]
def onMcsSubscriptionChange (old new : PriorityContext) (priority normal : DefaultQos) :
    Option DefaultQos :=
  onPrioritySubscriptionChange old new priority normal

/-- The default flow is at least at the priority of every MCS rule. -/
@[req "REQ-29512-4.2.6.2.19.1-012"]
theorem defaultArpForMcs_dominates (n : Arp) (l : List MpsRule) :
    ∀ r ∈ l, r.mps = true →
      (defaultArpForMps n l).priorityLevel ≤ r.qos.arp.priorityLevel :=
  defaultArpForMps_dominates n l

@[req "REQ-29512-4.2.6.2.19.1-013"]
theorem defaultArpForMcs_preempt (n : Arp) (l : List MpsRule) (r : MpsRule) (hr : r ∈ l)
    (hm : r.mps = true) (hc : r.qos.arp.preemptCap = true) :
    (defaultArpForMps n l).preemptCap = true := by
  simp only [defaultArpForMps, Bool.or_eq_true, List.any_eq_true, List.mem_map,
    List.mem_filter]
  exact Or.inr ⟨r.qos.arp, ⟨r, ⟨hr, hm⟩, rfl⟩, hc⟩

@[req "REQ-29512-4.2.6.2.19.2-001" "REQ-29512-4.2.6.2.19.2-002" "REQ-29512-4.2.6.2.19.2-003"
  "REQ-29512-4.2.6.2.19.2-004"]
def invokeMcs (priority : DefaultQos) (change5qi : Bool) (s : MpsState) : MpsState :=
  invokeMps priority change5qi s

@[req "REQ-29512-4.2.6.2.19.2-005" "REQ-29512-4.2.6.2.19.2-006"]
theorem invokeMcs_rules (p : DefaultQos) (s : MpsState) :
    ∀ r ∈ (invokeMcs p true s).rules, r.qos.fiveQi = p.fiveQi :=
  invokeMps_fiveQi p s

@[req "REQ-29512-4.2.6.2.19.2-007" "REQ-29512-4.2.6.2.19.2-008" "REQ-29512-4.2.6.2.19.2-009"
  "REQ-29512-4.2.6.2.19.2-010"]
def revokeMcs (normal : DefaultQos) (restore : MpsRule → DefaultQos) (s : MpsState) :
    MpsState :=
  revokeMps normal restore s

@[req "REQ-29512-4.2.6.2.19.2-011" "REQ-29512-4.2.6.2.19.2-012"]
theorem revokeMcs_rules (n f s) : ∀ r ∈ (revokeMcs n f s).rules, r.mps = false :=
  revokeMps_restores n f s

@[req "REQ-29512-4.2.6.2.19.2-013" "REQ-29512-4.2.6.2.19.2-014" "REQ-29512-4.2.6.2.19.2-015"]
def provisionMcs (s : MpsState) : Option DefaultQos × List DefaultQos := provisionMps s

@[req "REQ-29512-4.2.6.2.19.3-001"]
def applyImsMcs (priority : DefaultQos) (signalling : List MpsRule) :
    DefaultQos × List MpsRule :=
  applyImsMps priority signalling

@[req "REQ-29512-4.2.6.2.19.3-002"]
def imsMcsRules (mcsSession : Option Nat) (imsActive : Bool) (qos : Nat → DefaultQos)
    (defaultLevel : Nat) : List MpsRule :=
  imsMpsRules mcsSession imsActive qos defaultLevel

@[req "REQ-29512-4.2.6.2.19.3-003" "REQ-29512-4.2.6.2.19.3-004" "REQ-29512-4.2.6.2.19.3-005"]
def releaseImsMcs (sessions : Nat) (imsActive : Bool) (current normal : DefaultQos)
    (signalling media : List MpsRule) : DefaultQos × List MpsRule :=
  releaseImsMps sessions imsActive current normal signalling media

/-! ## Preliminary service information (4.2.6.2.20) -/

/-- Why the PCF authorizes a request of the SMF without final service
information. -/
inductive PreliminaryAuth where
  /-- Authorization based on the preliminary information of an AF session. -/
  | fromPreliminaryInfo
  /-- Preliminary rules with wildcarded or requested filters, under a timer. -/
  | preliminaryRules (filters : List String) (chargingKey : Option Nat)
  | rejected
  deriving DecidableEq, Repr

@[req "REQ-29512-4.2.6.2.20-001" "REQ-29512-4.2.6.2.20-002" "REQ-29512-4.2.6.2.20-003"
  "REQ-29512-4.2.6.2.20-004"]
def authorizePreliminary (afServicesAllowed sufficientInfo : Bool) (requested : List String)
    (preliminaryKey : Option Nat) : PreliminaryAuth :=
  if !afServicesAllowed then .rejected
  else if sufficientInfo then .fromPreliminaryInfo
  else .preliminaryRules (if requested.isEmpty then ["permit any"] else requested)
    preliminaryKey

/-- The preliminary rules carry a charging key that may be corrected later. -/
@[req "REQ-29512-4.2.6.2.20-005"]
theorem authorizePreliminary_key (req k) (h : req ≠ []) :
    authorizePreliminary true false req k = .preliminaryRules req k := by
  simp [authorizePreliminary, h]

/-- Events during the grace period. -/
inductive GraceEvent where
  /-- AF service information: the timer stops and the rules are updated. -/
  | serviceInfo (finalRules : List PccRuleData)
  | expiry
  deriving DecidableEq, Repr

@[req "REQ-29512-4.2.6.2.20-006" "REQ-29512-4.2.6.2.20-007" "REQ-29512-4.2.6.2.20-008"]
def onGraceEvent (unknownServicePolicy : PccRuleData → Option PccRuleData)
    (preliminary : List PccRuleData) : GraceEvent → List PccRuleData
  | .serviceInfo r => r
  | .expiry => preliminary.filterMap unknownServicePolicy

/-! ## L4S (4.2.6.2.21) -/

/-- Directions marked for L4S ("l4sInd"). -/
inductive L4sInd where
  | ul | dl | ulDl
  deriving DecidableEq, Repr

/-- The indication from the AF or local policy, per direction. -/
@[req "REQ-29512-4.2.6.2.21-001" "REQ-29512-4.2.6.2.21-004"]
def l4sIndication (ul dl : Bool) : Option L4sInd :=
  match ul, dl with
  | true, true => some .ulDl
  | true, false => some .ul
  | false, true => some .dl
  | false, false => none

/-- Explicit support goes with "l4sInd" in the traffic control data of an
installed rule, implicit support with the rule alone. -/
@[req "REQ-29512-4.2.6.2.21-002" "REQ-29512-4.2.6.2.21-003"]
def l4sProvisioning (explicit : Bool) (ind : L4sInd) (r : PccRuleData) :
    PccRuleData × Option L4sInd :=
  (r, if explicit then some ind else none)

/-- Where the SMF enables marking: in the access network or in the UPF, keeping
the method after a change when the targets support it. -/
inductive L4sMethod where
  | accessNetwork | upf
  deriving DecidableEq, Repr

@[req "REQ-29512-4.2.6.2.21-005" "REQ-29512-4.2.6.2.21-006" "REQ-29512-4.2.6.2.21-007"]
def l4sMethodAfter (current : L4sMethod) (ranSupports upfSupports : Bool) : Option L4sMethod :=
  match current with
  | .accessNetwork =>
    if ranSupports then some .accessNetwork else if upfSupports then some .upf else none
  | .upf => if upfSupports then some .upf else if ranSupports then some .accessNetwork else none

/-- A change of availability reported with "L4S_SUPP". -/
structure L4sSupportInfo where
  notifType : String
  refPccRuleIds : List String
  deriving DecidableEq, Repr

@[req "REQ-29512-4.2.6.2.21-008" "REQ-29512-4.2.6.2.21-009" "REQ-29512-4.2.6.2.21-010"
  "REQ-29512-4.2.6.2.21-011"]
def l4sReport (provisioned : List String) (wasAvailable available : Bool)
    (rules : List String) : Option (List String × L4sSupportInfo) :=
  if provisioned.contains "L4S_SUPP" && wasAvailable != available then
    some (["L4S_SUPP"],
      { notifType := if available then "AVAILABLE" else "NOT_AVAILABLE",
        refPccRuleIds := rules })
  else none

@[req "REQ-29512-4.2.6.2.21-012"]
def l4sNotifyAf (subscribed : Bool) (i : L4sSupportInfo) : Option L4sSupportInfo :=
  if subscribed then some i else none

/-! ## Round trip latency (4.2.6.2.22) -/

/-- The packet delay budgets of the two directions. -/
structure RtSplit where
  ulPdb : Nat
  dlPdb : Nat
  deriving DecidableEq, Repr

/-- The round trip requirement: twice the single direction requirement for one
flow, the sum of both for two flows, from the QoS reference or the parameters of
the AF. -/
@[req "REQ-29512-4.2.6.2.22-002" "REQ-29512-4.2.6.2.22-003" "REQ-29512-4.2.6.2.22-004"
  "REQ-29512-4.2.6.2.22-005"]
def rtRequirement (ulDelay : Nat) (dlDelay : Option Nat) : Nat :=
  match dlDelay with
  | none => 2 * ulDelay
  | some d => ulDelay + d

/-- A split of the requirement into two budgets, possibly unequal, whose sum does
not exceed it; with "RTLatency". -/
@[req "REQ-29512-4.2.6.2.22-001" "REQ-29512-4.2.6.2.22-006" "REQ-29512-4.2.6.2.22-007"]
def splitRt (f : Features) (requirement ulShare : Nat) : Option RtSplit :=
  if f.has "RTLatency" then
    some { ulPdb := min ulShare requirement, dlPdb := requirement - min ulShare requirement }
  else none

theorem splitRt_sum (f r u s) (h : splitRt f r u = some s) : s.ulPdb + s.dlPdb ≤ r := by
  unfold splitRt at h
  split at h
  · cases h; simp only []; omega
  · simp at h

/-- The rules of both directions get packet delay monitoring decisions with the
same reporting period, and the budgets may be adjusted from the reports within the
requirement. -/
@[req "REQ-29512-4.2.6.2.22-008" "REQ-29512-4.2.6.2.22-009" "REQ-29512-4.2.6.2.22-010"]
def rtMonitoring (f : Features) (requirement measuredUl period : Nat) (ul dl : PccRuleData) :
    (PccRuleData × PccRuleData) × List (String × Nat) × Option RtSplit :=
  (({ ul with refQosMon := ["qos-mon-ul-delay"] },
    { dl with refQosMon := ["qos-mon-dl-delay"] }),
   [("qos-mon-ul-delay", period), ("qos-mon-dl-delay", period)],
   splitRt f requirement measuredUl)

/-! ## AF requested QoS for UEs not identified by address (4.2.6.2.23) -/

/-- Where the requested QoS data come from. -/
inductive QosDataSource where
  | tsctsf | udr
  deriving DecidableEq, Repr

/-- The PCF takes the data into account with triggers or rule changes. -/
@[req "REQ-29512-4.2.6.2.23-001" "REQ-29512-4.2.6.2.23-002"]
def applyAfQos (data : Option String) (triggers : List String) (ops : List RuleOperation) :
    List String × List RuleOperation :=
  if data.isSome then (triggers, ops) else ([], [])

/-- Reports are forwarded to the TSCTSF or the AF according to the source. -/
@[req "REQ-29512-4.2.6.2.23-003"]
def notifyDestination : QosDataSource → String
  | .tsctsf => "TSCTSF"
  | .udr => "AF/NEF"

/-! ## Payload header handling (4.2.6.2.24) -/

/-- The AF request for header handling. -/
structure HeaderRequest where
  ueAddress : Option String := none
  handling : String
  deriving DecidableEq, Repr

/-- With "HeaderHandling": the session found by binding, when the subscription
allows it, gets rules whose traffic control data carry "payloadHdrReq". -/
@[req "REQ-29512-4.2.6.2.24-001" "REQ-29512-4.2.6.2.24-002" "REQ-29512-4.2.6.2.24-003"
  "REQ-29512-4.2.6.2.24-004"]
def headerHandling (f : Features) (bind : String → Option Nat) (allowed : Bool)
    (r : HeaderRequest) : Option (Nat × String) :=
  if f.has "HeaderHandling" && allowed then (r.ueAddress.bind bind).map (·, r.handling)
  else none

/-- The rules identify the traffic and are provisioned as usual. -/
@[req "REQ-29512-4.2.6.2.24-005" "REQ-29512-4.2.6.2.24-006"]
def headerRules (id qos tc : String) (app : Option String) (flows : List FlowInfo) :
    MapChange PccRuleData :=
  pccRulesAttribute [.provide
    { pccRuleId := id, appId := app, flowInfos := flows, refQosData := some qos,
      refTcData := some tc }]

/-- Temporal and spatial validity are handled as for local routing. -/
@[req "REQ-29512-4.2.6.2.24-007" "REQ-29512-4.2.6.2.24-008" "REQ-29512-4.2.6.2.24-009"
  "REQ-29512-4.2.6.2.24-010"]
def headerValidity (now start stop : Nat) (area : List String) (near : String → Bool)
    (rules : List PccRuleData) : List RuleOperation × (List String × List String) :=
  (temporalInstall now start stop rules, areaOfInterest area near)

/-- The SMF starts header handling at the UPF. -/
@[req "REQ-29512-4.2.6.2.24-011"]
def smfHeaderActions (handling : Option String) : List String :=
  handling.toList.map fun h => "UPF header handling: " ++ h

/-- Header handling with steering: in home routed roaming with "SFC", otherwise
with "TSC" or "SFC". -/
@[req "REQ-29512-4.2.6.2.24-012" "REQ-29512-4.2.6.2.24-013"]
def headerWithSteering (f : Features) (homeRouted : Bool) : Bool :=
  if homeRouted then f.has "SFC" else f.has "TSC" || f.has "SFC"

end FiveGLean.TS29512
