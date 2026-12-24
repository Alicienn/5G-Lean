/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.SM.NetModMbs
import FiveGLean.TS24501.IE.SmA
import FiveGLean.TS24501.IE.Common2A

/-!
# TS 24.501 clause 6.3.2.2: the SMF creates the PDU SESSION MODIFICATION COMMAND

`buildCommand` computes, from the facts the SMF knows (`CmdFacts`), which information elements the
PDU SESSION MODIFICATION COMMAND carries (`Command`; the payload of an IE is abstracted to its
presence, except for the contents that the clause fixes: PTI, 5GSM cause, Always-on PDU session
indication, Alternative S-NSSAI, MBS entries, EPCO items). The optional behaviours ("may") are
fields of `CmdFacts` chosen by the implementation; the mandatory ones are computed.
-/

namespace FiveGLean.TS24501.SM.NetMod

open FiveGLean.Core FiveGLean.TS24501.SM.ModRel FiveGLean.Spec

/-! ## Packet filters, traffic segregation -/

/-- The authorized QoS rules respect the maximum number of packet filters. -/
def filtersWithinMax (used max : Nat) : Bool := used ≤ max

/-- The packet filters of a QoS rule are listed by identifier. -/
structure SegRule where
  qri : Nat
  filters : List Nat
  deriving DecidableEq, Repr

/-- Binding of the service data flows for which the UE requested traffic segregation: all go to
one QoS flow, the dedicated one the SMF chose to use (at most one), otherwise an existing one. -/
@[req "REQ-24501-6.3.2.2-004" "REQ-24501-6.3.2.2-005" "REQ-24501-6.3.2.2-006"
  "REQ-24501-6.3.2.2-007"]
def bindSegregated (dedicated : Option Nat) (existing : Nat) (sdfs : List Nat) :
    List (Nat × Nat) :=
  sdfs.map fun s => (s, dedicated.getD existing)

/-- If traffic segregation is allowed for the service data flows `seg`, a new authorized QoS rule
with these flows is created and their packet filters are removed from the other rules. -/
@[req "REQ-24501-6.3.2.2-008"]
def segregate (rules : List SegRule) (newQri : Nat) (seg : List Nat) : List SegRule :=
  (rules.map fun r => { r with filters := r.filters.filter fun f => !(seg.contains f) }) ++
    [⟨newQri, seg⟩]

theorem bindSegregated_single_flow (d : Option Nat) (e : Nat) (sdfs : List Nat) :
    ∀ p ∈ bindSegregated d e sdfs, p.2 = d.getD e := by
  intro p hp
  simp only [bindSegregated, List.mem_map] at hp
  obtain ⟨s, _, rfl⟩ := hp
  rfl

theorem segregate_exclusive (rules : List SegRule) (q : Nat) (seg : List Nat) :
    ∀ r ∈ segregate rules q seg, r.qri ≠ q → ∀ f ∈ seg, f ∉ r.filters := by
  intro r hr hq f hf hfr
  simp only [segregate, List.mem_append, List.mem_map, List.mem_singleton] at hr
  rcases hr with ⟨r0, _, rfl⟩ | rfl
  · simp only [List.mem_filter, Bool.not_eq_true'] at hfr
    have := hfr.2
    simp [hf] at this
  · exact hq rfl

theorem segregate_new_rule (rules : List SegRule) (q : Nat) (seg : List Nat) :
    (⟨q, seg⟩ : SegRule) ∈ segregate rules q seg := by simp [segregate]

/-! ## Facts the SMF takes into account -/

/-- The new authorized QoS rule created for a new QoS flow (clause 6.3.2.2, items a to d). -/
structure NewFlow where
  gbr : Bool := false
  /-- The QFI of the new QoS flow. -/
  qfi : Nat := 1
  /-- The 5QI of the QoS flow identified by the QFI. -/
  fiveQi : Nat := 1
  mapsToEps : Bool := false
  relay : Bool := false
  deriving DecidableEq, Repr

/-- The SMF shall include the authorized QoS flow description of the new QoS flow when the new
flow is GBR, its QFI differs from its 5QI, it can be mapped to an EPS bearer, or it is for a
relaying PDU session. In the other cases it is up to the SMF (NOTE 0). -/
def mustDescribeFlow (n : NewFlow) : Bool := n.gbr || n.qfi != n.fiveQi || n.mapsToEps || n.relay

/-- What the UE says in the 5GSM capability IE of a PDU SESSION MODIFICATION REQUEST. -/
structure UeCaps where
  rqos : Bool
  mh6 : Bool
  deriving DecidableEq, Repr

/-- What the SMF considers of the UE for the PDU session. -/
structure SessCaps where
  rqos : Bool := false
  mh6 : Bool := false
  deriving DecidableEq, Repr

/-- When the procedure is triggered by a UE-requested modification whose request includes the
5GSM capability IE, the SMF considers the RQoS and MH6-PDU bits (supported or not supported). -/
@[req "REQ-24501-6.3.2.2-018" "REQ-24501-6.3.2.2-019" "REQ-24501-6.3.2.2-020"
  "REQ-24501-6.3.2.2-021" "REQ-24501-6.3.2.2-022"]
def considerCaps (t : Trigger) (known : SessCaps) : Option UeCaps → SessCaps
  | some c => if t.byUe then ⟨c.rqos, c.mh6⟩ else known
  | none => known

/-- Always-on PDU session indication IE. -/
inductive AlwaysOn where
  | required
  | notAllowed
  deriving DecidableEq, Repr

/-- The EAS rediscovery indication: without indicated impact, or with impacted EAS IPv4 address
ranges, IPv6 address ranges and FQDNs. The values are opaque. -/
structure EasInd where
  noImpact : Bool := false
  v4 : List Bytes := []
  v6 : List Bytes := []
  fqdn : List Bytes := []
  deriving DecidableEq, Repr

/-- The kinds of impacted ranges the UE supports. -/
structure EasSupport where
  v4 : Bool := false
  v6 : Bool := false
  fqdn : Bool := false
  deriving DecidableEq, Repr

/-- The indication with only the kinds of ranges that are supported. -/
def EasInd.restrict (i : EasInd) (s : EasSupport) : EasInd :=
  { noImpact := i.noImpact, v4 := if s.v4 then i.v4 else [], v6 := if s.v6 then i.v6 else [],
    fqdn := if s.fqdn then i.fqdn else [] }

/-- The EAS rediscovery indication: the impacted ranges the SMF wants and the UE supports, or,
when the SMF wants no impacted range or the UE supports none of them, the indication without
indicated impact. -/
@[req "REQ-24501-6.3.2.2-066" "REQ-24501-6.3.2.2-067" "REQ-24501-6.3.2.2-068"
  "REQ-24501-6.3.2.2-069" "REQ-24501-6.3.2.2-070" "REQ-24501-6.3.2.2-071"]
def easIndication (needed ueSupports : Bool) (wanted : EasInd) (ue : EasSupport) :
    Option EasInd :=
  if needed && ueSupports then
    let r := wanted.restrict ue
    if r.noImpact || (r.v4.isEmpty && r.v6.isEmpty && r.fqdn.isEmpty) then
      some { noImpact := true }
    else some r
  else none

/-- Items of the Extended protocol configuration options IE of the command. -/
structure Epco where
  edcAllowed : Bool := false
  edcRequired : Bool := false
  /-- The ECS configuration information. -/
  ecs : Option Bytes := none
  /-- The DNS server addresses. -/
  dns : List Bytes := []
  eas : Option EasInd := none
  pcscf : Bool := false
  /-- The PDU session address lifetime. -/
  addressLifetime : Option Nat := none
  deriving DecidableEq, Repr

/-- The Service-level-AA container IE of the command. -/
structure Slaa where
  /-- The service-level-AA response: the SLAR and C2AR fields (clause 9.11.2.14). -/
  response : FiveGLean.TS24501.IE.Common2.ServiceLevelAAResponse
  payload : Option Bytes := none
  payloadType : Option Bytes := none
  deviceId : Option Bytes := none
  deriving DecidableEq, Repr

/-- The contents of the PDU SESSION MODIFICATION COMMAND. -/
structure Command where
  pti : Pti
  cause : Option Nat := none
  qosRules : Bool := false
  qosFlows : Bool := false
  /-- The QFI of the new QoS flow whose authorized QoS flow description is in that IE. -/
  describedNewFlow : Option Nat := none
  sessionAmbr : Bool := false
  mappedEps : Bool := false
  ebiInFlows : Bool := false
  rqTimer : Option Nat := none
  alwaysOn : Option AlwaysOn := none
  /-- The contents of the Port management information container IE. -/
  portContainer : Option Bytes := none
  atsss : Bool := false
  mbs : List MbsInfo := []
  slaa : Option Slaa := none
  altSnssai : Option AltSnssai := none
  epco : Epco := {}
  n3qai : Bool := false
  protocolDescription : Bool := false
  ecnL4s : Bool := false
  ipHeaderCompression : Bool := false
  ethHeaderCompression : Bool := false
  srtpFilter : Bool := false
  deriving DecidableEq, Repr

/-- Everything the SMF knows and chooses when it creates the command. -/
structure CmdFacts where
  trigger : Trigger := .network
  -- QoS, AMBR, EPS
  rulesChanged : Bool := false
  flowsChanged : Bool := false
  newFlow : Option NewFlow := none
  optionalFlowDesc : Bool := false
  ambrModified : Bool := false
  epsInterworking : Bool := false
  epsCtxModified : Bool := false
  epsAssocChanged : Bool := false
  -- UE capabilities and reflective QoS
  sessCaps : SessCaps := {}
  ueCaps : Option UeCaps := none
  rqTimerValue : Option Nat := none
  /-- The port management information container to be delivered, if any. -/
  portInfo : Option Bytes := none
  ueTpmic : Bool := false
  -- the PDN connection and the change from S1 mode to N1 mode
  establishedInS1 : Bool := false
  changedS1ToN1 : Bool := false
  /-- A UE-requested PDU session modification has been successfully performed since the change. -/
  ueModDoneSinceChange : Bool := false
  alwaysOnWanted : Bool := false
  alwaysOnRequestedByUe : Bool := false
  ueEdc : Bool := false
  edcAllowed : Bool := false
  edcRequired : Bool := false
  urllcFlow : Bool := false
  alwaysOnRequiredBefore : Bool := false
  singleAccessIp : Bool := false
  protocolDescriptionChoice : Bool := false
  -- multicast
  mbs : List MbsInfo := []
  atsssUpdate : Bool := false
  -- SSC mode and S-NSSAI
  ssc : Ssc := .mode1
  anchorRelocation : Bool := false
  snssaiReplace : Bool := false
  replacedAvailable : Bool := false
  reestablishOnAlternative : Bool := false
  /-- The PDU session address lifetime the SMF chooses to include. -/
  addressLifetime : Option Nat := none
  -- other items
  c2Auth : Bool := false
  /-- The service-level-AA procedure of an established PDU session for UAS services is triggered
  with re-authentication purpose. -/
  uuaaReauth : Bool := false
  /-- The UAS-NF provided the successful UUAA-SM result. -/
  uuaaSmSuccess : Bool := false
  slaaPayload : Option Bytes := none
  slaaPayloadType : Option Bytes := none
  slaaDeviceId : Option Bytes := none
  cpCiot : Bool := false
  ipHcInRequest : Bool := false
  ethHcInRequest : Bool := false
  smfSupportsHc : Bool := false
  hcChoice : Bool := false
  ecsNeeded : Bool := false
  ueEcs : Bool := false
  ecsChoice : Bool := false
  ecsInfo : Bytes := []
  dnsNeeded : Bool := false
  dnsAddresses : List Bytes := []
  ueDnsRequest : Bool := false
  easNeeded : Bool := false
  ueEas : Bool := false
  easWanted : EasInd := {}
  easUe : EasSupport := {}
  pcscfRestoration : Bool := false
  uePcscfRequest : Bool := false
  n3qaiDecision : Bool := false
  ueSrtp : Bool := false
  srtpChoice : Bool := false
  wirelineL4s : Bool := false
  ecnChoice : Bool := false
  deriving Repr

/-! ## The decisions -/

/-- The situation of a PDN connection established in S1 mode, after the inter-system change to N1
mode, where the procedure is triggered by a UE-requested modification and none has been
successfully performed yet. -/
def CmdFacts.firstUeModAfterS1 (f : CmdFacts) : Bool :=
  f.establishedInS1 && f.changedS1ToN1 && f.trigger.byUe && !f.ueModDoneSinceChange

/-- Number of packet filters the UE supports for the PDU session: the value of the Maximum number
of supported packet filters IE of the request in the situation `firstUeModAfterS1` when the PDU
session type is IPv4, IPv6, IPv4v6 or Ethernet; 16 otherwise in that situation. Outside that
situation the value is the one already known to the SMF (`known`). -/
@[req "REQ-24501-6.3.2.2-025"]
def maxFilters (f : CmdFacts) (ty : FiveGLean.TS24501.IE.Sm.PduSessionType) (ie known : Option Nat) :
    Nat :=
  if f.firstUeModAfterS1 then
    (if ty == .ipv4 || ty == .ipv6 || ty == .ipv4v6 || ty == .ethernet then ie.getD 16 else 16)
  else known.getD 16

/-- The Always-on PDU session indication: for a PDN connection established in S1 mode and the
first (network-requested) modification upon the change to N1 mode, "required" if the session needs
to be always-on, "not allowed" if it must not be and the UE asked for it, absent if it must not be
and the UE did not ask; a QoS flow for URLLC forces "required" unless it was already provided. -/
@[req "REQ-24501-6.3.2.2-027" "REQ-24501-6.3.2.2-029" "REQ-24501-6.3.2.2-030"
  "REQ-24501-6.3.2.2-033"]
def alwaysOnInd (f : CmdFacts) : Option AlwaysOn :=
  if f.urllcFlow && !f.alwaysOnRequiredBefore then some .required
  else if f.firstUeModAfterS1 then
    (if f.alwaysOnWanted then some .required
     else if f.alwaysOnRequestedByUe then some .notAllowed else none)
  else none

/-- The user-plane integrity protection maximum data rates the UE supports are valid for the
lifetime of the PDU session (in the S1 mode to N1 mode situation). -/
def integrityRatesForLifetime (f : CmdFacts) : Bool := f.firstUeModAfterS1

/-- The 5GSM cause and the Alternative S-NSSAI IE (SSC mode 3 reactivation, and retention of the
PDU session with replaced S-NSSAI). -/
@[req "REQ-24501-6.3.2.2-050" "REQ-24501-6.3.2.2-073" "REQ-24501-8.3.9.18-001"]
def reactivation (f : CmdFacts) : Option Nat × Option AltSnssai :=
  let alt := if f.snssaiReplace then some (if f.replacedAvailable then AltSnssai.replaced
                else AltSnssai.alternative) else none
  if f.ssc == .mode3 && (f.anchorRelocation || (f.snssaiReplace && f.reestablishOnAlternative))
  then (some Cause.reactivationRequested, alt)
  else (none, alt)

/-- The Service-level-AA container: for C2 authorization, the C2AR field is set to "successful";
for a re-authentication with a successful UUAA-SM result, the SLAR field. The payload, payload type
and device ID are included when the UAS-NF provided them. -/
@[req "REQ-24501-6.3.2.2-055" "REQ-24501-6.3.2.2-056" "REQ-24501-6.3.2.2-057"
  "REQ-24501-6.3.2.2-058" "REQ-24501-8.3.9.17-001"]
def slaaContainer (f : CmdFacts) : Option Slaa :=
  let uuaa := f.uuaaReauth && f.uuaaSmSuccess
  if f.c2Auth || uuaa then
    some { response := { slar := if uuaa then .successful else .noInformation,
                         c2ar := if f.c2Auth then .successful else .noInformation },
           payload := f.slaaPayload,
           payloadType := f.slaaPayloadType, deviceId := f.slaaDeviceId }
  else none

/-- The Extended protocol configuration options of the command. -/
@[req "REQ-24501-6.3.2.2-031" "REQ-24501-6.3.2.2-032" "REQ-24501-6.3.2.2-059"
  "REQ-24501-6.3.2.2-065"]
def epcoOf (f : CmdFacts) (cause : Option Nat) : Epco where
  edcAllowed := f.firstUeModAfterS1 && f.ueEdc && f.edcAllowed && !f.edcRequired
  edcRequired := f.firstUeModAfterS1 && f.ueEdc && f.edcRequired
  ecs := if f.ecsNeeded && f.ueEcs && f.ecsChoice then some f.ecsInfo else none
  dns := if f.dnsNeeded && f.ueDnsRequest then f.dnsAddresses else []
  eas := easIndication f.easNeeded f.ueEas f.easWanted f.easUe
  pcscf := f.pcscfRestoration && f.uePcscfRequest
  addressLifetime := if cause == some Cause.reactivationRequested then f.addressLifetime else none

/-- Create the PDU SESSION MODIFICATION COMMAND (clause 6.3.2.2). -/
@[req "REQ-24501-6.3.2.2-001" "REQ-24501-6.3.2.2-023" "REQ-24501-6.3.2.2-024"
  "REQ-24501-6.3.2.2-035" "REQ-24501-6.3.2.2-048" "REQ-24501-6.3.2.2-053" "REQ-24501-6.3.2.2-054"
  "REQ-24501-6.3.2.2-074" "REQ-24501-6.3.2.2-075" "REQ-24501-6.3.2.2-076" "REQ-24501-6.3.2.2-077"]
def buildCommand (f : CmdFacts) : Command :=
  let r := reactivation f
  let caps := considerCaps f.trigger f.sessCaps f.ueCaps
  let multicastFlows := f.mbs.any fun m => m.decision == .joinAccepted
  let described := f.newFlow.bind fun n =>
    if mustDescribeFlow n || f.optionalFlowDesc then some n.qfi else none
  let flows := f.flowsChanged || multicastFlows || described.isSome
  { pti := commandPti f.trigger
    cause := r.1
    qosRules := f.rulesChanged
    qosFlows := flows
    describedNewFlow := described
    sessionAmbr := f.ambrModified
    mappedEps := f.epsInterworking && f.epsCtxModified
    ebiInFlows := f.epsAssocChanged
    rqTimer := if caps.rqos then f.rqTimerValue else none
    alwaysOn := alwaysOnInd f
    portContainer := if f.ueTpmic then f.portInfo else none
    atsss := f.atsssUpdate
    mbs := f.mbs
    slaa := slaaContainer f
    altSnssai := r.2
    epco := epcoOf f r.1
    n3qai := flows && f.n3qaiDecision
    protocolDescription := f.singleAccessIp && f.protocolDescriptionChoice
    ecnL4s := f.wirelineL4s && f.singleAccessIp && f.ecnChoice
    ipHeaderCompression := f.cpCiot && f.ipHcInRequest && f.smfSupportsHc && f.hcChoice
    ethHeaderCompression := f.cpCiot && f.ethHcInRequest && f.smfSupportsHc && f.hcChoice
    srtpFilter := f.ueSrtp && f.srtpChoice && f.rulesChanged }

/-- When a new authorized QoS rule is created for a new QoS flow, the command includes the
description of that flow if the rule is for a GBR flow or the QFI is not the 5QI of the flow. -/
@[req "REQ-24501-6.3.2.2-010" "REQ-24501-6.3.2.2-011" "REQ-24501-6.3.2.2-012"]
theorem buildCommand_describes_gbr_or_qfi (f : CmdFacts) (n : NewFlow) (h : f.newFlow = some n)
    (hc : n.gbr = true ∨ n.qfi ≠ n.fiveQi) :
    (buildCommand f).describedNewFlow = some n.qfi ∧ (buildCommand f).qosFlows = true := by
  have hm : mustDescribeFlow n = true := by
    rcases hc with hc | hc <;> simp [mustDescribeFlow, hc]
  simp [buildCommand, h, hm]

/-- The same when the new flow can be mapped to an EPS bearer or is for a relaying PDU session. -/
@[req "REQ-24501-6.3.2.2-010" "REQ-24501-6.3.2.2-013" "REQ-24501-6.3.2.2-014"]
theorem buildCommand_describes_eps_or_relay (f : CmdFacts) (n : NewFlow) (h : f.newFlow = some n)
    (hc : n.mapsToEps = true ∨ n.relay = true) :
    (buildCommand f).describedNewFlow = some n.qfi ∧ (buildCommand f).qosFlows = true := by
  have hm : mustDescribeFlow n = true := by
    rcases hc with hc | hc <;> simp [mustDescribeFlow, hc]
  simp [buildCommand, h, hm]

end FiveGLean.TS24501.SM.NetMod
