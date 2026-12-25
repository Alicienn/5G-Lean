/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS23502.Handover

/-!
# TS 23.502: handover between 5GS and EPS over N26 (clauses 4.11.1.1 and 4.11.1.2)

The radio capability handling reuses the inter NG-RAN handover model of
`Handover.lean`.
-/

namespace FiveGLean.TS23502.EpsN26Handover

open FiveGLean.Spec
open FiveGLean.TS23502.Handover (RadioCapability usedCapability cacheAfter)

/-- QoS flow of a PDU session relevant to EPS bearer allocation. -/
structure Flow where
  qfi : Nat
  precedence : Nat
  needsEbi : Bool
  isDefault : Bool
  deriving DecidableEq, Repr

/-- The QoS profile of a QoS Flow. -/
structure QosProfile where
  /-- The QoS Flow. -/
  qfi : Nat
  /-- It is a GBR flow. -/
  gbr : Bool
  /-- 5QI. -/
  fiveQi : Nat
  deriving DecidableEq, Repr

/-- The operator policy on EPS Bearer IDs. -/
structure EbiPolicy where
  /-- GBR flows get an EPS Bearer ID. -/
  gbrFlows : Bool
  /-- 5QIs whose flows get an EPS Bearer ID. -/
  fiveQis : List Nat
  deriving DecidableEq, Repr

/-- The SMF determines the QoS Flows that require EPS Bearer IDs from their QoS profiles and the
operator policy. -/
@[req "REQ-23502-4.11.1.1-002"]
def flowsRequiringEbi (policy : EbiPolicy) (profiles : List QosProfile) : List Nat :=
  (profiles.filter fun p => (policy.gbrFlows && p.gbr) || policy.fiveQis.contains p.fiveQi).map
    (·.qfi)

/-- With PCC deployed, the PCF may provide the 5G QoS parameters to the SMF+PGW-C. -/
@[req "REQ-23502-4.11.1.1-005"]
def qosFromPcf (pccDeployed pcfProvides : Bool) (profile : QosProfile) : Option QosProfile :=
  if pccDeployed && pcfProvides then some profile else none

/-- A downlink only bearer always gets, besides its downlink filters, a TFT filter
that disallows useful uplink. -/
@[req "REQ-23502-4.11.1.1-001"]
def tftForBearer (downlinkOnly : Bool) (filters : List Nat) (dropAll : Nat) : List Nat :=
  if downlinkOnly then filters ++ [dropAll] else filters

/-- When a limit on the number of TFT packet filters may be hit and PCC is
deployed, the PCF may include the Precedence for TFT packet filter allocation,
and the SMF+PGW-C then allocates in that order. -/
@[req "REQ-23502-4.11.1.1-003"]
def allocationOrder (restrictionPossible pccDeployed includePrecedence : Bool)
    (tftPrecedence : Nat → Nat) (rules : List Flow) : List Flow :=
  if restrictionPossible && pccDeployed && includePrecedence then
    rules.mergeSort fun a b => decide (tftPrecedence a.qfi ≤ tftPrecedence b.qfi)
  else rules

/-- With UP integrity Required, the SMF may run the EBI allocation procedure only if
the UE and the AMF support user plane integrity protection with EPS. -/
@[req "REQ-23502-4.11.1.1-004"]
def ebiAllocationForIntegrity (required ueAndAmfSupport run : Bool) : Bool :=
  run && (!required || ueAndAmfSupport)

/-- In roaming with a VPLMN supporting N26 the UE uses single registration. -/
@[req "REQ-23502-4.11.1.1-006"]
def singleRegistration (roaming n26 : Bool) : Bool := roaming && n26

/-- Downlink data forwarding during 5GS to EPS handover. -/
inductive Forwarding where
  | direct
  | indirect
  | none
  deriving DecidableEq, Repr

/-- Forwarding is direct when a direct path exists, else indirect if possible. -/
@[req "REQ-23502-4.11.1.1-007" "REQ-23502-4.11.1.1-008"]
def forwarding (directPath indirectPossible : Bool) : Forwarding :=
  if directPath then .direct else if indirectPossible then .indirect else .none

/-- The data forwarding indications of the N2 SM information container. -/
structure ForwardingIndications where
  /-- "Data forwarding not possible". -/
  notPossible : Bool
  /-- "Direct Forwarding Path Availability". -/
  directPathAvailable : Bool
  deriving DecidableEq, Repr

/-- The SMF includes "Data forwarding not possible" when neither forwarding applies, and the
direct path indication when it was told that direct forwarding applies. -/
@[req "REQ-23502-4.11.1.2.2.2-004" "REQ-23502-4.11.1.2.2.2-005"]
def forwardingIndications (directApplicable indirectApplicable : Bool) : ForwardingIndications :=
  ⟨!directApplicable && !indirectApplicable, directApplicable⟩

/-- The N2 SM information says that data forwarding is not possible or that a
direct path is available. -/
def smIndication : Forwarding → Option String
  | .none => some "Data forwarding not possible"
  | .direct => some "Direct Forwarding Path Availability"
  | .indirect => Option.none

/-- Small Data Rate Control status returned in the context response, taken from
the UPF or SCEF+NEF, stored by the AMF. -/
def smallDataStatus (used : Bool) (fromUpf fromNef : Option Nat) : Option Nat :=
  if used then fromUpf.orElse fun _ => fromNef else Option.none

/-- The AMF finds the SMF instance with a discovery query on the FQDN of its S5/S8 interface,
received from the MME. Each instance is an identifier and the FQDNs it registered. -/
@[req "REQ-23502-4.11.1.1-009"]
def discoverSmf (instances : List (Nat × List String)) (s5s8Fqdn : String) : Option Nat :=
  (instances.find? fun i => i.2.contains s5s8Fqdn).map (·.1)

/-- The Small Data Rate Control Statuses that the AMF stores after the context response of the
SMF+PGW-C, which carries the status from the PGW-U+UPF or from the SCEF+NEF. -/
@[req "REQ-23502-4.11.1.1-010"]
def storeRateStatus (stored : List (Nat × Nat)) (session : Nat) (used : Bool)
    (fromUpf fromNef : Option Nat) : List (Nat × Nat) :=
  match smallDataStatus used fromUpf fromNef with
  | some s => (session, s) :: stored
  | none => stored

/-- The `Handover Required` of the source NG-RAN towards a shared EPS network. -/
structure HandoverRequired where
  /-- PLMN ID of the target TAI: the selected PLMN. -/
  plmn : Nat
  /-- Tracking area code. -/
  tac : Nat
  deriving DecidableEq, Repr

/-- Towards a shared EPS network the source NG-RAN selects a PLMN and tells it to the AMF in
the TAI of `Handover Required`. -/
@[req "REQ-23502-4.11.1.2.1-001"]
def sharedHandoverRequired (sharedPlmns : List Nat) (suitable : Nat → Bool) (tac : Nat) :
    Option HandoverRequired :=
  (sharedPlmns.find? suitable).map fun p => ⟨p, tac⟩

/-- From a shared NG-RAN the AMF may indicate 5GS PLMN preference to the MME. -/
@[req "REQ-23502-4.11.1.2.1-002"]
def preferredPlmnHint (shared provide : Bool) (plmn : Nat) : Option Nat :=
  if shared && provide then some plmn else Option.none

/-- During the handover the AMF rejects SMF+PGW-C N2 requests as temporarily
rejected. -/
@[req "REQ-23502-4.11.1.2.1-003"]
def amfRejectsDuringHandover (inProgress : Bool) : Option String :=
  if inProgress then some "temporarily rejected due to handover" else Option.none

/-- Handover to EPC may be triggered by radio conditions, load or a voice flow,
and the NG-RAN decides it. -/
@[req "REQ-23502-4.11.1.2.1-004" "REQ-23502-4.11.1.2.1-007"]
def toEpc (radio load voice : Bool) : Bool := radio || load || voice

/-- PDU session types that have no EPS PDN type. -/
inductive PduType where
  | ip
  | ethernet
  | unstructured
  deriving DecidableEq, Repr

/-- EPS PDN type of a mapped bearer context. -/
inductive PdnType where
  | ip
  | nonIp
  deriving DecidableEq, Repr

/-- Ethernet and Unstructured sessions become non-IP PDN connections, locally
remembered as Ethernet or Unstructured in UE and SMF. -/
@[req "REQ-23502-4.11.1.2.1-006"]
def toPdnType : PduType → PdnType × Option PduType
  | .ip => (.ip, Option.none)
  | t => (.nonIp, some t)

/-- When EPS supports the PDN type non-IP but not Ethernet, the SMF also sets the
PDN Type of the EPS bearer context of an Ethernet session to non-IP. -/
@[req "REQ-23502-4.11.1.2.1-005"]
def smfBearerPdnType (t : PduType) (epsNonIp epsEthernet : Bool) : Option PdnType :=
  if t == .ethernet && epsNonIp && !epsEthernet then some .nonIp else Option.none

/-- Back to 5GS, a non-IP connection associated to Ethernet or Unstructured keeps
that PDU session type. -/
@[req "REQ-23502-4.11.1.2.2.1-002" "REQ-23502-4.11.1.2.2.2-006"
  "REQ-23502-4.11.1.2.2.2-007"]
def fromPdnType (t : PdnType) (local_ : Option PduType) : PduType :=
  match t, local_ with
  | .nonIp, some l => l
  | .nonIp, Option.none => .unstructured
  | .ip, _ => .ip

/-- The PDU session type survives a round trip through EPS. -/
theorem pduType_roundtrip (t : PduType) :
    fromPdnType (toPdnType t).1 (toPdnType t).2 = t := by cases t <;> rfl

/-- The source node may send capabilities it had to retrieve, within the limit. -/
@[req "REQ-23502-4.11.1.2.1-008"]
def capabilityToTarget (retrieved : Bool) (limit : Nat) (cap : List UInt8) :
    Option (List UInt8) :=
  Handover.sendCapability retrieved limit cap

/-- Source to Target Transparent Container of an emergency fallback handover. -/
structure FallbackContainer where
  emergencyIndication : Bool
  deriving DecidableEq, Repr

/-- At a handover for emergency fallback NG-RAN may forward the Emergency
indication in the transparent container, and the target eNB allocates radio
bearer resources with the indication received. -/
@[req "REQ-23502-4.11.1.2.1-009"]
def emergencyFallbackHandover (emergencyFallback forward : Bool)
    (enbAllocates : Bool → List Nat) : FallbackContainer × List Nat :=
  let container : FallbackContainer := ⟨emergencyFallback && forward⟩
  (container, enbAllocates container.emergencyIndication)

/-- EPS bearer contexts returned to the AMF. -/
structure BearerContext where
  ebi : Nat
  flows : List Nat
  isDefault : Bool
  upIntegrityRequired : Bool
  deriving DecidableEq, Repr

/-- No PDN connection context at all if the default bearer's EBI is not to be
transferred; otherwise the listed bearers are dropped. -/
@[req "REQ-23502-4.11.1.2.1-010"]
def contextForEps (notToTransfer : List Nat) (bearers : List BearerContext) :
    Option (List BearerContext) :=
  if bearers.any (fun b => b.isDefault && notToTransfer.contains b.ebi) then Option.none
  else some (bearers.filter fun b => !notToTransfer.contains b.ebi)

/-- A returned context never contains a bearer that must not be transferred. -/
theorem contextForEps_excludes (n : List Nat) (bs r : List BearerContext)
    (h : contextForEps n bs = some r) : ∀ b ∈ r, n.contains b.ebi = false := by
  unfold contextForEps at h
  split at h
  · simp at h
  · simp only [Option.some.injEq] at h
    subst h
    intro b hb
    simpa using (List.mem_filter.mp hb).2

/-- With UP integrity Required a bearer context is given only if both MME and UE
support user plane integrity protection in EPS. -/
@[req "REQ-23502-4.11.1.2.1-011"]
def integrityFilter (mme ue : Bool) (bearers : List BearerContext) : List BearerContext :=
  bearers.filter fun b => !b.upIntegrityRequired || (mme && ue)

/-- The part of the `Forward Relocation Request` that this clause adds. -/
structure ForwardRelocation where
  /-- Target tracking area. -/
  targetTai : Nat
  /-- The "Return preferred" parameter is present. -/
  returnPreferred : Bool
  deriving DecidableEq, Repr

/-- The AMF may include "Return preferred" in the `Forward Relocation Request`. -/
@[req "REQ-23502-4.11.1.2.1-012"]
def forwardRelocation (targetTai : Nat) (includesReturnPreferred : Bool) : ForwardRelocation :=
  ⟨targetTai, includesReturnPreferred⟩

/-- Subject to operator policy, when the secondary RAT access restriction condition is the same
in EPS and 5GS, the AMF may set the EPS condition from the subscription of the UE. -/
@[req "REQ-23502-4.11.1.2.1-014"]
def epsRestrictionFromSubscription (policyAllows sameCondition amfChooses subscribed : Bool) :
    Option Bool :=
  if policyAllows && sameCondition && amfChooses then some subscribed else none

/-- The `Handover Request` towards the target eNB. -/
structure EpsHandoverRequest where
  /-- PLMN IDs of the Handover Restriction List, when present. -/
  restrictionPlmns : Option (List Nat)
  deriving DecidableEq, Repr

/-- The `Handover Request` may carry a Handover Restriction List with PLMN IDs. -/
@[req "REQ-23502-4.11.1.2.1-015"]
def epsHandoverRequest (restrictedPlmns : List Nat) (includes : Bool) : EpsHandoverRequest :=
  ⟨if includes then some restrictedPlmns else none⟩

/-- A timer at the AMF supervises release of NG-RAN resources. -/
@[req "REQ-23502-4.11.1.2.1-018"]
def releaseRan (elapsed timer : Nat) : Bool := timer ≤ elapsed

/-- The target eNB establishes the E-RABs of the bearers that the MME listed, whether or not
the source to target container has them. -/
@[req "REQ-23502-4.11.1.2.1-016"]
def erabsToEstablish (fromMme _fromContainer : List Nat) : List Nat := fromMme

/-- With indirect forwarding the SMF+PGW-C may select an intermediate PGW-U+UPF for it. -/
@[req "REQ-23502-4.11.1.2.1-017"]
def selectForwardingUpf (indirect chooses : Bool) (candidates : List Nat) : Option Nat :=
  if indirect && chooses then candidates.head? else none

/-- The subscribed events that occurred, which the SMF+PGW-C reports to the PCF with an SMF
initiated SM Policy Association Modification. -/
@[req "REQ-23502-4.11.1.2.1-019"]
def eventsToReport (subscribed occurred : List Nat) : Option (List Nat) :=
  let report := occurred.filter subscribed.contains
  if report.isEmpty then none else some report

/-- With PCC, the PCF may provide the removed PCC rules again, and the SMF+PGW-C then activates
dedicated bearers for them: the rules provided and the bearers activated. -/
@[req "REQ-23502-4.11.1.2.1-020"]
def restoreRules (pccDeployed pcfRestores : Bool) (removed : List Nat) : List Nat × List Nat :=
  if pccDeployed && pcfRestores then (removed, removed) else ([], [])

/-- A supporting MME may tell the AMF that the source EPS PLMN is preferred, and
the AMF may then store it. -/
@[req "REQ-23502-4.11.1.2.2.2-001"]
def storedEpsPlmn (returnPreferred store : Bool) (plmn : Nat) : Option Nat :=
  if returnPreferred && store then some plmn else Option.none

/-- A supporting MME may tell the AMF over N26 that the source EPS PLMN is preferred at a later
change of the UE to an EPS shared network. -/
@[req "REQ-23502-4.11.1.2.2.1-001"]
def mmeReturnPreferred (mmeSupports provides : Bool) (sourcePlmn : Nat) : Option Nat :=
  if mmeSupports && provides then some sourcePlmn else none

/-- What a target node does with the stored E-UTRA capabilities of the UE. -/
inductive CapabilityAction where
  /-- Retrieve them again from the UE. -/
  | retrieveFromUe
  /-- Use the stored ones. -/
  | useStored
  deriving DecidableEq, Repr

/-- A target node, in either direction of the handover, that knows that the applicable E-UTRA
capabilities may differ from those stored in the source node retrieves them again from the
UE. -/
@[req "REQ-23502-4.11.1.2.2.1-003" "REQ-23502-4.11.1.2.2.1-004"]
def targetEutraCapability (knowsMayDiffer : Bool) : CapabilityAction :=
  if knowsMayDiffer then .retrieveFromUe else .useStored

/-- MME UE context transferred in preparation. -/
structure MmeContext where
  imsi : Nat
  imei : Nat
  securityContext : Nat
  networkCapability : Nat
  bearers : List Nat
  lteM : Bool
  deriving DecidableEq, Repr

/-- The context holds IMSI, ME identity, security context, UE network capability
and bearers, and may include the LTE-M indication. -/
@[req "REQ-23502-4.11.1.2.2.2-002" "REQ-23502-4.11.1.3.3-004"]
def mmeContext (imsi imei sec cap : Nat) (bearers : List Nat) (lteM : Bool) : MmeContext :=
  ⟨imsi, imei, sec, cap, bearers, lteM⟩

/-- The initial AMF may reselect a target AMF from the S-NSSAI and then relocate
the UE context to it. -/
def reselectTarget (snssai : Nat) (serves : Nat → Bool) (initial other : Nat) : Nat :=
  if serves snssai then initial else other

/-- A request of the SMF+PGW-C to the PCF for an SM Policy Association Modification. -/
structure PolicyModificationRequest where
  /-- The PDU Session. -/
  session : Nat
  deriving DecidableEq, Repr

/-- With dynamic PCC the SMF+PGW-C may initiate an SM Policy Modification towards the PCF. -/
@[req "REQ-23502-4.11.1.2.2.2-003"]
def initiatePolicyModification (dynamicPcc chooses : Bool) (session : Nat) :
    Option PolicyModificationRequest :=
  if dynamicPcc && chooses then some ⟨session⟩ else none

/-- What the VPLMN can accept, from the SLA with the HPLMN and the QoS values it supports. -/
structure VplmnQosPolicy where
  /-- Highest Session-AMBR accepted. -/
  maxSessionAmbr : Nat
  /-- 5QI values accepted. -/
  fiveQis : List Nat
  deriving DecidableEq, Repr

/-- In home routed roaming the V-SMF may apply the VPLMN policy to what the H-SMF requests: the
Session-AMBR is held to the accepted value and QoS Flows with a 5QI that is not accepted are not
taken. The result is the Session-AMBR and the (QFI, 5QI) of the accepted flows. -/
@[req "REQ-23502-4.11.1.2.2.2-008" "REQ-23502-4.11.1.3.3-014"]
def vsmfApplyPolicy (homeRouted chooses : Bool) (policy : VplmnQosPolicy) (sessionAmbr : Nat)
    (flows : List (Nat × Nat)) : Nat × List (Nat × Nat) :=
  if homeRouted && chooses then
    (min sessionAmbr policy.maxSessionAmbr, flows.filter fun f => policy.fiveQis.contains f.2)
  else (sessionAmbr, flows)

/-- What the initial AMF tells about one PDU Session when it relocates the UE context. -/
structure RelocatedSession where
  /-- PDU Session ID. -/
  id : Nat
  /-- S-NSSAI of the VPLMN. -/
  snssai : Nat
  /-- S-NSSAI of the HPLMN, for a home routed session. -/
  hplmnSnssai : Option Nat
  /-- SMF+PGW-C ID. -/
  smfId : Nat
  /-- Default V-SMF ID, for a home routed session. -/
  vsmfId : Option Nat
  /-- SM Context ID. -/
  smContextId : Nat
  /-- Allocated EPS Bearer IDs. -/
  ebis : List Nat
  deriving DecidableEq, Repr

/-- The content of `Namf_Communication_RelocateUEContext` that the initial AMF holds. -/
structure RelocateContent where
  /-- SUPI. -/
  supi : Nat
  /-- Target 5G-AN Node ID. -/
  targetNodeId : Nat
  /-- PDU Session ID and S-NSSAI of each N2 SM Information received from the SMF+PGW-C. -/
  n2SmSessions : List (Nat × Nat)
  /-- Source to Target Transparent Container. -/
  sourceToTarget : Nat
  /-- 5GS MM Context. -/
  mmContext : Nat
  /-- MME Tunnel Endpoint Identifier for the control plane. -/
  mmeTeid : Nat
  /-- MME address for the control plane. -/
  mmeAddress : Nat
  /-- The data of each PDU Session. -/
  sessions : List RelocatedSession
  /-- Allowed NSSAI received from the NSSF. -/
  allowedNssai : List Nat
  deriving DecidableEq, Repr

/-- `Namf_Communication_RelocateUEContext` request of the initial AMF. -/
structure RelocateUeContext where
  /-- The selected target AMF. -/
  targetAmf : Nat
  /-- The content of the request. -/
  content : RelocateContent
  deriving DecidableEq, Repr

/-- The initial AMF may reselect a target AMF from the S-NSSAI (`reselects` is its choice); when it
does and the target AMF is another one, it relocates the UE context to it. -/
@[req "REQ-23502-4.11.1.2.2.2-009"]
def relocateToReselected (reselects : Bool) (snssai : Nat) (serves : Nat → Bool)
    (initial other : Nat) (content : RelocateContent) : Option RelocateUeContext :=
  let t := reselectTarget snssai serves initial other
  if reselects && t != initial then some ⟨t, content⟩ else none

/-- The target AMF gives NG-RAN a PLMN list with at least the serving PLMN, and
the last used EPS PLMN when preferred. -/
@[req "REQ-23502-4.11.1.2.2.2-010"]
def plmnList (serving : Nat) (lastEps : Option Nat) : List Nat := serving :: lastEps.toList

/-- The serving PLMN is always in the list. -/
theorem plmnList_serving (s : Nat) (l : Option Nat) : s ∈ plmnList s l := by
  simp [plmnList]

/-- The NG-RAN asks for unknown capabilities of an ID without containing them. -/
@[req "REQ-23502-4.11.1.2.2.2-011"]
def fetchCapability (c : RadioCapability) : Option Nat :=
  if c.received.isNone && c.stored.isNone then c.id else Option.none

/-- The target node selects capabilities like in the NG-RAN handover and does not
reuse the source ones for other UEs. -/
@[req "REQ-23502-4.11.1.2.2.2-012" "REQ-23502-4.11.1.2.2.2-013" "REQ-23502-4.11.1.2.2.2-015"]
def targetCapability (c : RadioCapability) (fromCore : Option (List UInt8)) :
    Option (List UInt8) :=
  usedCapability c fromCore

/-- With an ID whose capabilities are not stored, the T-RAN may request the full capabilities
from the core network. -/
@[req "REQ-23502-4.11.1.2.2.2-014"]
def requestCapabilityFromCore (c : RadioCapability) (chooses : Bool) : Option Nat :=
  if chooses then Handover.capabilityRequest c else none

/-- Source capabilities are never cached. -/
@[req "REQ-23502-4.11.1.2.2.2-016"]
def capabilityCache (c : RadioCapability) (fromCore : Option (List UInt8)) :
    Option (List UInt8) :=
  cacheAfter c fromCore

/-- The QoS Flows that the SMF removes by a PDU Session Modification once the handover is
complete, because the target NG-RAN did not accept them. -/
@[req "REQ-23502-4.11.1.2.2.2-017"]
def flowsToRemoveAfterHandover (completed : Bool) (flows accepted : List Nat) :
    Option (List Nat) :=
  let rejected := flows.filter (!accepted.contains ·)
  if completed && !rejected.isEmpty then some rejected else none

/-- A PDU Session Modification for PDU Set based handling. -/
structure PduSetModification where
  /-- PDU Set QoS parameters for NG-RAN. -/
  ranParameters : Option (List Nat)
  /-- The PSA UPF identifies and marks downlink PDU Sets. -/
  upfMarking : Bool
  deriving DecidableEq, Repr

/-- After the handover the SMF may modify the session according to the PDU Set Based Handling
Support Indication: parameters to NG-RAN, and marking on or off at the PSA UPF. -/
@[req "REQ-23502-4.11.1.2.2.2-018"]
def pduSetModification (completed chooses indication : Bool) (parameters : List Nat) :
    Option PduSetModification :=
  if completed && chooses then
    some ⟨if indication then some parameters else none, indication⟩
  else none

/-- The UE resumes uplink only for flows and sessions with radio resources. -/
@[req "REQ-23502-4.11.1.2.2.3-001"]
def uplinkResumable (resourced : List (Nat × Nat)) (session qfi : Nat) : Bool :=
  resourced.contains (session, qfi)

/-- With indirect forwarding a timer in the SMF supervises release of the
forwarding resources in the UPF. -/
@[req "REQ-23502-4.11.1.2.2.3-002"]
def releaseForwarding (indirect : Bool) (elapsed timer : Nat) : Bool :=
  indirect && timer ≤ elapsed

/-- A native 5G-GUTI known to the UE, with the PLMN that assigned it. -/
structure Guti where
  value : Nat
  plmn : Nat
  deriving DecidableEq, Repr

/-- Choice of the additional GUTI in decreasing preference: assigned by the
registering PLMN, by an equivalent PLMN, then by any other PLMN. -/
@[req "REQ-23502-4.11.1.2.2.3-003" "REQ-23502-4.11.1.2.2.3-004"
  "REQ-23502-4.11.1.2.2.3-005" "REQ-23502-4.11.1.2.2.3-006"]
def additionalGuti (target : Nat) (equivalent : List Nat) (gutis : List Guti) : Option Guti :=
  (gutis.find? (·.plmn == target)).orElse fun _ =>
    (gutis.find? fun g => equivalent.contains g.plmn).orElse fun _ => gutis.head?

/-- A GUTI is selected whenever the UE holds one. -/
theorem additionalGuti_some (t : Nat) (e : List Nat) (g : Guti) (gs : List Guti) :
    (additionalGuti t e (g :: gs)).isSome = true := by
  unfold additionalGuti
  cases (g :: gs).find? (·.plmn == t) with
  | some _ => rfl
  | none =>
    cases (g :: gs).find? (fun g => e.contains g.plmn) <;> rfl

/-- State of a handover for cancellation purposes. -/
structure Progress where
  commandSent : Bool
  failedAtUe : Bool
  deriving DecidableEq, Repr

/-- The source node may cancel until the command is sent, for a timer or another
internal event, and must send a cancel when the UE returns or contact is lost
after the command. -/
@[req "REQ-23502-4.11.1.2.3-001" "REQ-23502-4.11.1.2.3-003"]
def cancelMessage (p : Progress) (wantsToCancel : Bool) : Bool :=
  (!p.commandSent && wantsToCancel) || (p.commandSent && p.failedAtUe)

/-- Why the source node cancels. -/
inductive CancelReason where
  /-- A timer expired. -/
  | timerExpiry
  /-- Another event in the source node. -/
  | internalEvent
  deriving DecidableEq, Repr

/-- The source core node that receives the cancel. -/
inductive CoreNode where
  /-- AMF, for an NG-RAN source. -/
  | amf
  /-- MME, for an E-UTRAN source. -/
  | mme
  deriving DecidableEq, Repr

/-- The source node starts a cancellation by sending a handover cancel message, with its reason,
to its core node. -/
@[req "REQ-23502-4.11.1.2.3-002"]
def initiateCancel (commandSent fromNgRan : Bool) (reason : CancelReason) :
    Option (CancelReason × CoreNode) :=
  if commandSent then none else some (reason, if fromNgRan then .amf else .mme)

/-- A session resource held in the SMF UPF. -/
structure Resource where
  /-- Identifier. -/
  id : Nat
  /-- It was established during the handover preparation. -/
  fromPreparation : Bool
  deriving DecidableEq, Repr

/-- On a Relocation Cancel Indication in non-roaming and local breakout, the SMF deletes the
resources established during preparation and stops the handover timers: what is left of
both. -/
@[req "REQ-23502-4.11.1.2.3-004"]
def onRelocationCancel (homeRouted : Bool) (resources : List Resource) (timers : List Nat) :
    List Resource × List Nat :=
  if homeRouted then (resources, timers)
  else (resources.filter (!·.fromPreparation), [])

end FiveGLean.TS23502.EpsN26Handover
