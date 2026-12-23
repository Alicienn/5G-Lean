/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29512.CreatePolicy
import FiveGLean.TS29512.DecisionEncoding

/-!
# TS 29.512 clauses 4.2.6.2.1 to 4.2.6.2.5: provisioning of PCC rules, gating,
authorized QoS, redirection and usage monitoring
-/

namespace FiveGLean.TS29512

/-! ## The PCC rule with its references (4.2.6.2.1) -/

/-- A packet filter of the service data flow template. -/
structure FlowInfo where
  description : String
  uplink : Bool := true
  downlink : Bool := true
  /-- "packetFilterUsage": the filter is signalled to the UE. -/
  packetFilterUsage : Bool := false
  /-- Whether the filter can be expressed towards the UE. -/
  signallable : Bool := true
  deriving DecidableEq, Repr

/-- A dynamic or predefined PCC rule with its references. -/
structure PccRuleData where
  pccRuleId : String
  precedence : Option Nat := none
  flowInfos : List FlowInfo := []
  appId : Option String := none
  refQosData : Option String := none
  refAltQosParams : List String := []
  refTcData : Option String := none
  refChgData : Option String := none
  refUmData : Option String := none
  refQosMon : List String := []
  refCondData : Option String := none
  traffParaData : Option String := none
  /-- ATSSS rule application descriptor. -/
  appDescriptor : Option String := none
  /-- Order of TFT packet filter allocation. -/
  packFiltAllPrec : Option Nat := none
  deriving DecidableEq, Repr

/-- In a MA PDU session a rule with an application identifier has an application descriptor. -/
@[req "REQ-29512-5.6.2.6-001"]
def PccRuleData.appDescriptorOk (maPduSession : Bool) (r : PccRuleData) : Bool :=
  !(maPduSession && r.appId.isSome) || r.appDescriptor.isSome

/-- With "PackFiltAllocPrecedence" every rule carries `packFiltAllPrec` when the rules of the
PDU session are first installed (Table 5.6.2.6-1, NOTE 8). -/
def packFiltPrecedenceOk (featureSupported : Bool) (installed : List PccRuleData) : Bool :=
  !featureSupported || installed.all (·.packFiltAllPrec.isSome)

/-- The decision data and condition data referred by a rule. -/
@[req "REQ-29512-4.2.6.2.1-011" "REQ-29512-4.2.6.2.1-013" "REQ-29512-4.2.6.2.1-015"
  "REQ-29512-4.2.6.2.1-017"]
def PccRuleData.refs (r : PccRuleData) : List DataRef :=
  (r.refQosData.toList ++ r.refAltQosParams).map (⟨.qosDecs, ·⟩) ++
    r.refTcData.toList.map (⟨.traffContDecs, ·⟩) ++
    r.refChgData.toList.map (⟨.chgDecs, ·⟩) ++
    r.refUmData.toList.map (⟨.umDecs, ·⟩) ++
    r.refQosMon.map (⟨.qosMonDecs, ·⟩) ++
    r.refCondData.toList.map (⟨.conds, ·⟩)

/-- Content of a new dynamic PCC rule: flows or an application, one QoS and one
traffic control decision, at most one QoS monitoring decision (three with
"EnQoSMon"), and traffic parameters only with "PowerSaving". -/
@[req "REQ-29512-4.2.6.2.1-007" "REQ-29512-4.2.6.2.1-010" "REQ-29512-4.2.6.2.1-021"
  "REQ-29512-4.2.6.2.1-025"]
def validNewRule (f : Features) (r : PccRuleData) : Bool :=
  (!r.flowInfos.isEmpty || r.appId.isSome) && r.refQosData.isSome && r.refTcData.isSome &&
    decide (r.refQosMon.length ≤ if f.has "EnQoSMon" then 3 else 1) &&
    (r.traffParaData.isNone || f.has "PowerSaving")

/-- Activating a predefined rule gives only its identifier and, if applicable,
the condition data reference. -/
@[req "REQ-29512-4.2.6.2.1-005" "REQ-29512-4.2.6.2.1-023"]
def activationEntry (id : String) (cond : Option String) : PccRuleData :=
  { pccRuleId := id, refCondData := cond }

theorem activationEntry_refs (id : String) (cond : Option String) :
    (activationEntry id cond).refs = cond.toList.map (⟨.conds, ·⟩) := by
  simp [activationEntry, PccRuleData.refs]

/-- An operation on a PCC rule. -/
inductive RuleOperation where
  | provide (rule : PccRuleData)
  | remove (id : String)
  deriving DecidableEq, Repr

/-- The "pccRules" map entry: a value installs, activates or modifies, "NULL"
removes or deactivates. The key is the rule identifier. -/
@[req "REQ-29512-4.2.6.2.1-002" "REQ-29512-4.2.6.2.1-003" "REQ-29512-4.2.6.2.1-004"
  "REQ-29512-4.2.6.2.1-008"]
def pccRulesEntry : RuleOperation → String × Option PccRuleData
  | .provide r => (r.pccRuleId, some r)
  | .remove id => (id, none)

/-- The "pccRules" attribute of one or more operations combined in a message. -/
@[req "REQ-29512-4.2.6.2.1-001" "REQ-29512-4.2.6.2.1-032"]
def pccRulesAttribute (ops : List RuleOperation) : MapChange PccRuleData :=
  ops.map pccRulesEntry

/-- The decisions and conditions to include with the rules: those they refer to
that were not provided before. -/
@[req "REQ-29512-4.2.6.2.1-006" "REQ-29512-4.2.6.2.1-012" "REQ-29512-4.2.6.2.1-014"
  "REQ-29512-4.2.6.2.1-016"]
def dataToInclude (provided : List DataRef) (rules : List PccRuleData) : List DataRef :=
  (rules.flatMap PccRuleData.refs).filter fun d => !provided.contains d

/-- After the message, every reference of the provisioned rules is known. -/
@[req "REQ-29512-4.2.6.2.1-018" "REQ-29512-4.2.6.2.1-020" "REQ-29512-4.2.6.2.1-022"
  "REQ-29512-4.2.6.2.1-024"]
theorem refs_resolved (provided : List DataRef) (rules : List PccRuleData) :
    ∀ r ∈ rules, ∀ d ∈ r.refs, d ∈ provided ++ dataToInclude provided rules := by
  intro r hr d hd
  by_cases h : d ∈ provided
  · exact List.mem_append_left _ h
  · apply List.mem_append_right
    simp only [dataToInclude, List.mem_filter, List.mem_flatMap]
    exact ⟨⟨r, hr, hd⟩, by simpa using h⟩

/-- Two rules whose filters are signalled to the UE have different precedences. -/
@[req "REQ-29512-4.2.6.2.1-009"]
def precedenceDistinct (rules : List PccRuleData) : Bool :=
  decide (((rules.filter fun r => r.flowInfos.any (·.packetFilterUsage)).filterMap
    (·.precedence)).Nodup)

/-- A modification gives the changed attributes; the others remain. -/
structure PccRuleChange where
  precedence : AttrChange Nat := none
  refQosData : AttrChange String := none
  refTcData : AttrChange String := none
  refChgData : AttrChange String := none
  refUmData : AttrChange String := none
  refCondData : AttrChange String := none
  flowInfos : Option (List FlowInfo) := none
  appId : AttrChange String := none
  refAltQosParams : Option (List String) := none
  refQosMon : Option (List String) := none
  traffParaData : AttrChange String := none

@[req "REQ-29512-4.2.6.2.1-026" "REQ-29512-4.2.6.2.1-027" "REQ-29512-4.2.6.2.1-028"
  "REQ-29512-4.2.6.2.1-031"]
def modifyRule (c : PccRuleChange) (r : PccRuleData) : PccRuleData :=
  { r with
    precedence := applyAttr r.precedence c.precedence
    refQosData := applyAttr r.refQosData c.refQosData
    refTcData := applyAttr r.refTcData c.refTcData
    refChgData := applyAttr r.refChgData c.refChgData
    refUmData := applyAttr r.refUmData c.refUmData
    refCondData := applyAttr r.refCondData c.refCondData
    flowInfos := c.flowInfos.getD r.flowInfos
    appId := applyAttr r.appId c.appId
    refAltQosParams := c.refAltQosParams.getD r.refAltQosParams
    refQosMon := c.refQosMon.getD r.refQosMon
    traffParaData := applyAttr r.traffParaData c.traffParaData }

theorem modifyRule_empty (r : PccRuleData) : modifyRule {} r = r := rfl

/-- Changing only the content of decisions or conditions sends them alone, without
the rules that refer to them. -/
@[req "REQ-29512-4.2.6.2.1-029" "REQ-29512-4.2.6.2.1-030"]
def contentOnlyUpdate (changed : List DataRef) : MapChange PccRuleData × List DataRef :=
  ([], changed)

/-! ## Default QoS flow and packet filters -/

/-- The SMF keeps at least one rule bound to the default QoS flow, activating a
predefined rule of its own when none of the PCF ones is bound to it. The pairs
give each rule of the PCF and whether it is bound to the default flow. -/
@[req "REQ-29512-4.2.6.2.1-033" "REQ-29512-4.2.6.2.1-034"]
def rulesOnDefaultFlow (fromPcf : List (String × Bool)) (localPredefined : String) :
    List String :=
  let bound := (fromPcf.filter (·.2)).map (·.1)
  if bound.isEmpty then [localPredefined] else bound

theorem rulesOnDefaultFlow_ne_nil (l p) : rulesOnDefaultFlow l p ≠ [] := by
  simp only [rulesOnDefaultFlow]
  split
  · exact List.cons_ne_nil _ _
  · rename_i h
    intro e
    exact h (by rw [e]; rfl)

/-- With a GBR or delay critical GBR default QoS, exactly one authorized rule may
be on the default flow, and the SMF binds no other one. -/
@[req "REQ-29512-4.2.6.2.1-035" "REQ-29512-4.2.6.2.1-036"]
def validDefaultBinding (gbrDefault : Bool) (bound : List String) : Bool :=
  if gbrDefault then bound.length == 1 else decide (1 ≤ bound.length)

/-- The packet filters signalled to the UE reflect the binding, except those
that cannot be expressed to it; "packetFilterUsage" forces the signalling. -/
@[req "REQ-29512-4.2.6.2.1-037" "REQ-29512-4.2.6.2.1-038"]
def signalledFilters (bound : List PccRuleData) : List FlowInfo :=
  (bound.flatMap (·.flowInfos)).filter fun i => i.signallable || i.packetFilterUsage

/-- The filters explicitly marked with "packetFilterUsage". -/
def usageFilters (rules : List PccRuleData) : List FlowInfo :=
  (rules.flatMap (·.flowInfos)).filter (·.packetFilterUsage)

/-- Filter set of the default QoS rule. -/
inductive DefaultFilterSet where
  | matchAll | fromFlows (filters : List FlowInfo)
  deriving DecidableEq, Repr

/-- The default QoS rule allows all uplink packets, or uses the filters that have
"packetFilterUsage". -/
@[req "REQ-29512-4.2.6.2.1-039"]
def defaultFilterSet (allowAll : Bool) (bound : List PccRuleData) : DefaultFilterSet :=
  if allowAll then .matchAll else .fromFlows (usageFilters bound)

/-! ## Gate function (4.2.6.2.2) -/

/-- The "flowStatus" of traffic control data. -/
inductive FlowStatus where
  | enabledUplink | enabledDownlink | enabled | disabled | removed
  deriving DecidableEq, Repr

/-- Whether the uplink gate is open. -/
@[req "REQ-29512-4.2.6.2.2-004" "REQ-29512-4.2.6.2.2-005"]
def FlowStatus.uplinkOpen : FlowStatus → Bool
  | .enabledUplink | .enabled => true
  | _ => false

@[req "REQ-29512-4.2.6.2.2-004" "REQ-29512-4.2.6.2.2-005"]
def FlowStatus.downlinkOpen : FlowStatus → Bool
  | .enabledDownlink | .enabled => true
  | _ => false

/-- The gates a rule describes: by direction of its flows, or for the detected
application traffic. -/
@[req "REQ-29512-4.2.6.2.2-001" "REQ-29512-4.2.6.2.2-002" "REQ-29512-4.2.6.2.2-003"]
def gates (r : PccRuleData) : Bool × Bool :=
  (r.appId.isSome || r.flowInfos.any (·.uplink), r.appId.isSome || r.flowInfos.any (·.downlink))

/-- Whether packets of a direction of a rule pass. -/
def passes (r : PccRuleData) (s : FlowStatus) (uplink : Bool) : Bool :=
  if uplink then (gates r).1 && s.uplinkOpen else (gates r).2 && s.downlinkOpen

theorem passes_disabled (r : PccRuleData) (b : Bool) : passes r .disabled b = false := by
  cases b <;> simp [passes, FlowStatus.uplinkOpen, FlowStatus.downlinkOpen]

/-! ## Authorized QoS per PCC rule (4.2.6.2.3) -/

/-- The rule and the decision provisioned to authorize its QoS. -/
@[req "REQ-29512-4.2.6.2.3-001" "REQ-29512-4.2.6.2.3-002" "REQ-29512-4.2.6.2.3-003"
  "REQ-29512-4.2.6.2.3-004"]
def authorizeRuleQos (r : PccRuleData) (qosId : String) : PccRuleData × DataRef :=
  ({ r with refQosData := some qosId }, ⟨.qosDecs, qosId⟩)

theorem authorizeRuleQos_refs (r : PccRuleData) (q : String) :
    (authorizeRuleQos r q).2 ∈ (authorizeRuleQos r q).1.refs := by
  simp [authorizeRuleQos, PccRuleData.refs]

/-- What the SMF derives from an authorized QoS: the profile for the access
network, the QoS rule for the UE and the QoS information for the UPF. -/
@[req "REQ-29512-4.2.6.2.3-005"]
def smfDeriveQos (accessNetwork ue : Bool) : List EnforcementTarget :=
  (if accessNetwork then [.accessNetwork] else []) ++ (if ue then [.ue] else []) ++ [.upf]

/-! ## Redirection (4.2.6.2.4) -/

/-- The "RedirectInformation" data structure. -/
structure RedirectInformation where
  redirectEnabled : Option Bool := none
  redirectAddressType : Option String := none
  redirectServerAddress : Option String := none
  deriving DecidableEq, Repr

/-- The redirect part of traffic control data. -/
structure RedirectData where
  redirectInfo : Option RedirectInformation := none
  addRedirectInfo : List RedirectInformation := []
  deriving DecidableEq, Repr

/-- The initial provisioning, with "ADC": enabled, with an optional address. The
additional instances need "ADCmultiRedirection". -/
@[req "REQ-29512-4.2.6.2.4-001" "REQ-29512-4.2.6.2.4-002" "REQ-29512-4.2.6.2.4-005"
  "REQ-29512-4.2.6.2.4-009"]
def provisionRedirect (f : Features) (addressType address : Option String)
    (additional : List RedirectInformation) : Option RedirectData :=
  if f.has "ADC" then
    some { redirectInfo := some { redirectEnabled := some true,
                                  redirectAddressType := addressType,
                                  redirectServerAddress := address }
           addRedirectInfo := if f.has "ADCmultiRedirection" then additional else [] }
  else none

/-- Whether redirection is in force. -/
@[req "REQ-29512-4.2.6.2.4-003" "REQ-29512-4.2.6.2.4-004"]
def RedirectData.active (d : RedirectData) : Bool :=
  d.redirectInfo.any fun i => i.redirectEnabled != some false

/-- The destination: the one of the dynamic rule overrides the preconfigured one. -/
@[req "REQ-29512-4.2.6.2.4-006" "REQ-29512-4.2.6.2.4-007"]
def redirectDestination (d : RedirectData) (preconfigured : Option String) : Option String :=
  (d.redirectInfo.bind (·.redirectServerAddress)).or preconfigured

/-- What the SMF does with a rule that refers to redirect data: instruct the UPF,
or report "MISS_REDI_SER_ADDR" without any address. -/
@[req "REQ-29512-4.2.6.2.4-008" "REQ-29512-4.2.6.2.4-010" "REQ-29512-4.2.6.2.4-011"]
def smfRedirect (d : RedirectData) (preconfigured : Option String) :
    Sum String (Option String) :=
  if d.active then
    match redirectDestination d preconfigured with
    | some a => .inr (some a)
    | none => .inl "MISS_REDI_SER_ADDR"
  else .inr none

/-- Disabling by setting "redirectEnabled" to false on the referred data, only
when redirection is disabled for all the rules that refer to it. -/
@[req "REQ-29512-4.2.6.2.4-014"]
def disableRedirect (referring disabling : List String) (d : RedirectData) : RedirectData :=
  if referring.all disabling.contains then
    { d with redirectInfo := d.redirectInfo.map fun i => { i with redirectEnabled := some false } }
  else d

theorem disableRedirect_inactive (r l : List String) (d : RedirectData) (p : Option String)
    (h : r.all l.contains = true) : smfRedirect (disableRedirect r l d) p = .inr none := by
  cases e : d.redirectInfo <;>
    simp [smfRedirect, disableRedirect, h, RedirectData.active, e]

/-- Disabling by pointing the rule to traffic control data without redirection. -/
@[req "REQ-29512-4.2.6.2.4-012" "REQ-29512-4.2.6.2.4-013"]
def repointTrafficControl (r : PccRuleData) (tcWithoutRedirect : String) : PccRuleData :=
  { r with refTcData := some tcWithoutRedirect }

/-- A predefined rule carries its redirection in its local definition, used while
the rule is active. -/
@[req "REQ-29512-4.2.6.2.4-015" "REQ-29512-4.2.6.2.4-016"]
def predefinedRedirect (active : Bool) (definition : Option String) : Option String :=
  if active then definition else none

/-! ## Usage monitoring per PCC rule (4.2.6.2.5) -/

/-- The usage monitoring instance of a rule: from the provisioned reference of a
dynamic rule, or from the definition of a predefined one at the SMF. -/
@[req "REQ-29512-4.2.6.2.5-002" "REQ-29512-4.2.6.2.5-003" "REQ-29512-4.2.6.2.5-004"
  "REQ-29512-4.2.6.2.1-019"]
def usageInstance (localDefinition : String → Option String) (predefined : Bool)
    (r : PccRuleData) : Option String :=
  if predefined then localDefinition r.pccRuleId else r.refUmData

/-- Usage is counted for the flows of the active rules that refer to an instance,
including rules with activation or deactivation times while active. -/
@[req "REQ-29512-4.2.6.2.5-001" "REQ-29512-4.2.6.2.5-005"]
def monitoredRules (active : PccRuleData → Bool) (inst : PccRuleData → Option String)
    (id : String) (rules : List PccRuleData) : List PccRuleData :=
  rules.filter fun r => active r && inst r == some id

end FiveGLean.TS29512
