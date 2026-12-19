/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.SM.NetModMbs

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

/-- Number of packet filters the UE supports for the PDU session: the value of the Maximum number
of supported packet filters IE when the procedure is triggered by the UE-requested modification
upon an inter-system change from S1 mode to N1 mode (first modification not yet performed), the
IE is present and the PDU session type is IPv4, IPv6, IPv4v6 or Ethernet; 16 otherwise in that
situation. Outside that situation the value is the one already known to the SMF (`known`). -/
@[req "REQ-24501-6.3.2.2-025"]
def maxFilters (s1n1 typeOk : Bool) (ie known : Option Nat) : Nat :=
  if s1n1 then (if typeOk then ie.getD 16 else 16) else known.getD 16

/-- The authorized QoS rules respect the maximum number of packet filters. -/
@[req "REQ-24501-6.3.2.2-003"]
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
  qfiNot5qi : Bool := false
  mapsToEps : Bool := false
  relay : Bool := false
  deriving DecidableEq, Repr

/-- The SMF shall include the authorized QoS flow description of the new QoS flow when the new
flow is GBR, its QFI differs from its 5QI, it can be mapped to an EPS bearer, or it is for a
relaying PDU session. In the other cases it is up to the SMF (NOTE 0). -/
@[req "REQ-24501-6.3.2.2-010" "REQ-24501-6.3.2.2-011" "REQ-24501-6.3.2.2-012"
  "REQ-24501-6.3.2.2-013" "REQ-24501-6.3.2.2-014"]
def mustDescribeFlow (n : NewFlow) : Bool := n.gbr || n.qfiNot5qi || n.mapsToEps || n.relay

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

/-- The EAS rediscovery indication: without indicated impact, or with the impacted ranges the UE
supports. -/
structure EasInd where
  noImpact : Bool := false
  v4 : Bool := false
  v6 : Bool := false
  fqdn : Bool := false
  deriving DecidableEq, Repr

/-- The impacted ranges the SMF may include are the ones the UE supports. -/
@[req "REQ-24501-6.3.2.2-066" "REQ-24501-6.3.2.2-067" "REQ-24501-6.3.2.2-068"
  "REQ-24501-6.3.2.2-069" "REQ-24501-6.3.2.2-070" "REQ-24501-6.3.2.2-071"]
def easIndication (needed ueSupports : Bool) (wanted ue : EasInd) : Option EasInd :=
  if needed && ueSupports then
    some { noImpact := wanted.noImpact, v4 := wanted.v4 && ue.v4, v6 := wanted.v6 && ue.v6,
           fqdn := wanted.fqdn && ue.fqdn }
  else none

/-- Items of the Extended protocol configuration options IE of the command. -/
structure Epco where
  edcAllowed : Bool := false
  edcRequired : Bool := false
  ecs : Bool := false
  dns : Bool := false
  eas : Option EasInd := none
  pcscf : Bool := false
  addressLifetime : Bool := false
  deriving DecidableEq, Repr

/-- The Service-level-AA container IE of the command. -/
structure Slaa where
  c2ar : Bool := false
  slar : Bool := false
  payload : Bool := false
  payloadType : Bool := false
  deviceId : Bool := false
  deriving DecidableEq, Repr

/-- The contents of the PDU SESSION MODIFICATION COMMAND. -/
structure Command where
  pti : Pti
  cause : Option Nat := none
  qosRules : Bool := false
  qosFlows : Bool := false
  sessionAmbr : Bool := false
  mappedEps : Bool := false
  ebiInFlows : Bool := false
  rqTimer : Option Nat := none
  alwaysOn : Option AlwaysOn := none
  portContainer : Bool := false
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
  portNeeded : Bool := false
  ueTpmic : Bool := false
  -- the UE-requested modification upon S1 mode to N1 mode, not yet successfully performed
  s1n1 : Bool := false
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
  addressLifetime : Bool := false
  -- other items
  c2Auth : Bool := false
  uuaaReauth : Bool := false
  slaaPayload : Bool := false
  slaaPayloadType : Bool := false
  slaaDeviceId : Bool := false
  cpCiot : Bool := false
  ipHcInRequest : Bool := false
  ethHcInRequest : Bool := false
  smfSupportsHc : Bool := false
  hcChoice : Bool := false
  ecsNeeded : Bool := false
  ueEcs : Bool := false
  ecsChoice : Bool := false
  dnsNeeded : Bool := false
  ueDnsRequest : Bool := false
  easNeeded : Bool := false
  ueEas : Bool := false
  easWanted : EasInd := {}
  easUe : EasInd := {}
  pcscfRestoration : Bool := false
  uePcscfRequest : Bool := false
  n3qaiDecision : Bool := false
  ueSrtp : Bool := false
  srtpChoice : Bool := false
  wirelineL4s : Bool := false
  ecnChoice : Bool := false
  deriving Repr

/-! ## The decisions -/

/-- The Always-on PDU session indication: for a PDN connection established in S1 mode and the
first (network-requested) modification upon the change to N1 mode, "required" if the session needs
to be always-on, "not allowed" if it must not be and the UE asked for it, absent if it must not be
and the UE did not ask; a QoS flow for URLLC forces "required" unless it was already provided. -/
@[req "REQ-24501-6.3.2.2-027" "REQ-24501-6.3.2.2-028" "REQ-24501-6.3.2.2-029"
  "REQ-24501-6.3.2.2-030" "REQ-24501-6.3.2.2-033"]
def alwaysOnInd (f : CmdFacts) : Option AlwaysOn :=
  if f.urllcFlow && !f.alwaysOnRequiredBefore then some .required
  else if f.s1n1 then
    (if f.alwaysOnWanted then some .required
     else if f.alwaysOnRequestedByUe then some .notAllowed else none)
  else none

/-- The user-plane integrity protection maximum data rates the UE supports are valid for the
lifetime of the PDU session (in the S1 mode to N1 mode situation). -/
@[req "REQ-24501-6.3.2.2-026"]
def integrityRatesForLifetime (f : CmdFacts) : Bool := f.s1n1

/-- The 5GSM cause and the Alternative S-NSSAI IE (SSC mode 3 reactivation, and retention of the
PDU session with replaced S-NSSAI). -/
@[req "REQ-24501-6.3.2.2-049" "REQ-24501-6.3.2.2-050" "REQ-24501-6.3.2.2-051"
  "REQ-24501-6.3.2.2-073"]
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
  "REQ-24501-6.3.2.2-058"]
def slaaContainer (f : CmdFacts) : Option Slaa :=
  if f.c2Auth || f.uuaaReauth then
    some { c2ar := f.c2Auth, slar := !f.c2Auth && f.uuaaReauth, payload := f.slaaPayload,
           payloadType := f.slaaPayloadType, deviceId := f.slaaDeviceId }
  else none

/-- The Extended protocol configuration options of the command. -/
@[req "REQ-24501-6.3.2.2-031" "REQ-24501-6.3.2.2-032" "REQ-24501-6.3.2.2-059"
  "REQ-24501-6.3.2.2-060" "REQ-24501-6.3.2.2-061" "REQ-24501-6.3.2.2-062"
  "REQ-24501-6.3.2.2-063" "REQ-24501-6.3.2.2-064" "REQ-24501-6.3.2.2-065"
  "REQ-24501-6.3.2.2-072"]
def epcoOf (f : CmdFacts) (cause : Option Nat) : Epco where
  edcAllowed := f.s1n1 && f.ueEdc && f.edcAllowed && !f.edcRequired
  edcRequired := f.s1n1 && f.ueEdc && f.edcRequired
  ecs := f.ecsNeeded && f.ueEcs && f.ecsChoice
  dns := f.dnsNeeded && f.ueDnsRequest
  eas := easIndication f.easNeeded f.ueEas f.easWanted f.easUe
  pcscf := f.pcscfRestoration && f.uePcscfRequest
  addressLifetime := cause == some Cause.reactivationRequested && f.addressLifetime

/-- Create the PDU SESSION MODIFICATION COMMAND (clause 6.3.2.2). -/
@[req "REQ-24501-6.3.2.2-001" "REQ-24501-6.3.2.2-002" "REQ-24501-6.3.2.2-009"
  "REQ-24501-6.3.2.2-015" "REQ-24501-6.3.2.2-016" "REQ-24501-6.3.2.2-017"
  "REQ-24501-6.3.2.2-023" "REQ-24501-6.3.2.2-024" "REQ-24501-6.3.2.2-034"
  "REQ-24501-6.3.2.2-035" "REQ-24501-6.3.2.2-047" "REQ-24501-6.3.2.2-048"
  "REQ-24501-6.3.2.2-053" "REQ-24501-6.3.2.2-054" "REQ-24501-6.3.2.2-074"
  "REQ-24501-6.3.2.2-075" "REQ-24501-6.3.2.2-076" "REQ-24501-6.3.2.2-077"]
def buildCommand (f : CmdFacts) : Command :=
  let r := reactivation f
  let caps := considerCaps f.trigger f.sessCaps f.ueCaps
  let multicastFlows := f.mbs.any fun m => m.decision == .joinAccepted
  let flows := f.flowsChanged || multicastFlows ||
    (match f.newFlow with
     | some n => mustDescribeFlow n || f.optionalFlowDesc
     | none => false)
  { pti := commandPti f.trigger
    cause := r.1
    qosRules := f.rulesChanged
    qosFlows := flows
    sessionAmbr := f.ambrModified
    mappedEps := f.epsInterworking && f.epsCtxModified
    ebiInFlows := f.epsAssocChanged
    rqTimer := if caps.rqos then f.rqTimerValue else none
    alwaysOn := alwaysOnInd f
    portContainer := f.portNeeded && f.ueTpmic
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

end FiveGLean.TS24501.SM.NetMod
