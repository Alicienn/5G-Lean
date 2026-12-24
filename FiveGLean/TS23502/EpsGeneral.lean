/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.502: EPS interworking, general part (clause 4.11.0)

Executable model of the common rules of clause 4.11.0: PGW selection, URSP
provisioning in EPS, restrictions, S-NSSAI selection, ECS addresses and PDU
Session ID uniqueness.
-/

namespace FiveGLean.TS23502.EpsGeneral

open FiveGLean.Spec

/-- QoS given as 5G parameters and their mapped EPS parameters. -/
structure Qos where
  fiveQi : Nat
  qci : Nat
  deriving DecidableEq, Repr

/-- The 5G QoS that the SMF+PGW-C receives in PCC Rules and in PDU Session policy
information. -/
structure PolicyQos where
  /-- Rule identifier and 5QI of each PCC Rule. -/
  ruleQos : List (Nat × Nat)
  /-- 5QI of the default QoS in the session policy. -/
  default5qi : Option Nat
  /-- Session-AMBR in the session policy. -/
  sessionAmbr : Option Nat
  deriving DecidableEq, Repr

/-- The EPS QoS information mapped from it. -/
structure EpsPolicyQos where
  /-- Rule identifier and QoS of each PCC Rule. -/
  rules : List (Nat × Qos)
  /-- QoS of the default EPS bearer. -/
  defaultBearer : Option Qos
  /-- APN-AMBR mapped from the Session-AMBR. -/
  apnAmbr : Option Nat
  deriving DecidableEq, Repr

/-- The 5G QoS information of the PCC Rules and of the session policy is mapped into EPS QoS
information: each 5QI gets its QCI and the Session-AMBR becomes the APN-AMBR. The 5QI to QCI
mapping is that of clause 4.11.1.1 and Annex C, given as `qciOf`. -/
@[req "REQ-23502-4.11.0-001" "REQ-23502-4.11.0-002" "REQ-23502-4.11.0-003"]
def mapPolicyToEps (qciOf : Nat → Nat) (p : PolicyQos) : EpsPolicyQos :=
  ⟨p.ruleQos.map fun r => (r.1, ⟨r.2, qciOf r.2⟩),
    p.default5qi.map fun q => ⟨q, qciOf q⟩, p.sessionAmbr⟩

/-- URSP provisioning in EPS is an optional capability; when supported, the PCFs
for the UE and for the PDU Session may be discovered through NRF with that
capability, both at EPS attach and at 5GS registration. -/
@[req "REQ-23502-4.11.0-005"]
def ursppDiscovery (smfSupports : Bool) (pcfs : List (Nat × Bool)) : List Nat :=
  if smfSupports then (pcfs.filter (·.2)).map (·.1) else []

/-- At initial registration in 5GS, when 5GS supports URSP provisioning in EPS, the PCFs that
indicate the capability may be discovered through the NRF. -/
@[req "REQ-23502-4.11.0-006"]
def discoverPcfsAtRegistration (fiveGsSupports : Bool) (pcfs : List (Nat × Bool)) : List Nat :=
  ursppDiscovery fiveGsSupports pcfs

/-- Events at which the PCF for the PDU Session may establish the UE Policy
Association towards the PCF for the UE. -/
inductive UrspTrigger where
  | fiveGsToEps
  | bearerResourceModification
  | handoverOrIdleToEps
  deriving DecidableEq, Repr

/-- The association is set up when URSP provisioning in EPS is supported and one
of the triggers occurs, notably on a RAT type change notified by the SMF+PGW-C. -/
@[req "REQ-23502-4.11.0-007" "REQ-23502-4.11.0-008" "REQ-23502-4.11.0-012"
  "REQ-23502-4.11.0-014"]
def establishUePolicy (supported : Bool) (t : UrspTrigger) : Bool :=
  supported && (t == .fiveGsToEps || t == .handoverOrIdleToEps ||
    t == .bearerResourceModification)

/-- A UE requested bearer resource modification is one of the triggers. -/
@[req "REQ-23502-4.11.0-013"]
def onBearerResourceModification (supported : Bool) : Bool :=
  establishUePolicy supported .bearerResourceModification

/-- UE policy state held for a UE in EPS. -/
structure UePolicy where
  epsIndication : Bool
  associationExists : Bool
  ratIsEps : Bool
  pcrts : List Nat
  deriving DecidableEq, Repr

/-- The PCF stores the URSP-in-EPS support indication of the SMF+PGW-C for later
use. -/
@[req "REQ-23502-4.11.0-009"]
def storeIndication (p : UePolicy) (indication : Bool) : UePolicy :=
  { p with epsIndication := p.epsIndication || indication }

/-- The PCF for the PDU Session may receive from the PCF for the UE a UE Policy Container,
updated Policy Control Request Triggers, or both. -/
@[req "REQ-23502-4.11.0-010"]
def onUePcfMessage (p : UePolicy) (container : Option Nat) (triggers : Option (List Nat)) :
    UePolicy × Option Nat :=
  ({ p with pcrts := triggers.getD p.pcrts }, container)

/-- To deliver URSP rules in EPS, the PCF for the PDU Session may establish a UE Policy
Association towards the PCF for the UE. -/
@[req "REQ-23502-4.11.0-011"]
def establishAssociation (p : UePolicy) (chooses : Bool) : UePolicy :=
  if p.epsIndication && chooses then { p with associationExists := true } else p

/-- A UE Policy Container. -/
structure PolicyContainer where
  /-- The UE policy information that it carries. -/
  information : List Nat
  deriving DecidableEq, Repr

/-- The (H-)PCF creates the UE Policy Container from the UE policy information, when there is
some. -/
@[req "REQ-23502-4.11.0-015" "REQ-23502-4.11.0-018"]
def createContainer (information : List Nat) : Option PolicyContainer :=
  if information.isEmpty then none else some ⟨information⟩

/-- The (H-)PCF creates a UE policy container and, for a UE in EPS as seen from the
RAT type of the association, sends it with an update notification. -/
@[req "REQ-23502-4.11.0-016" "REQ-23502-4.11.0-019"]
def containerNotification (p : UePolicy) (container : Nat) : Option Nat :=
  if p.associationExists && p.ratIsEps then some container else none

/-- The (H-)PCF may give updated triggers over the UE Policy Association. -/
@[req "REQ-23502-4.11.0-017"]
def provideTriggers (p : UePolicy) (triggers : List Nat) : Option UePolicy :=
  if p.associationExists then some { p with pcrts := triggers } else none

/-- The PCF for the UE may notify each PCF for a PDU Session that the UE Policy Association was
removed, with `Npcf_UEPolicyControl_UpdateNotify`. -/
@[req "REQ-23502-4.11.0-020"]
def notifyAssociationRemoval (sessionPcfs : List Nat) (association : Nat) (chooses : Bool) :
    List (Nat × Nat) :=
  if chooses then sessionPcfs.map (·, association) else []

/-- The message that delivers a UE Policy Container. -/
structure ContainerDelivery where
  /-- The container. -/
  container : PolicyContainer
  /-- The "Result of UE Policy Container delivery via EPS" trigger is included. -/
  reportDeliveryResult : Bool
  deriving DecidableEq, Repr

/-- When the AF asked the PCF for the UE to report the outcome of the delivery, the delivery
message includes the result trigger. -/
@[req "REQ-23502-4.11.0-021"]
def deliverContainer (container : PolicyContainer) (afAskedReport : Bool) : ContainerDelivery :=
  ⟨container, afAskedReport⟩

/-- Subscription restrictions for NR in 5GS and for the core network type. -/
structure Restrictions where
  nrRestricted : Bool
  fiveGcRestricted : Bool
  deriving DecidableEq, Repr

/-- A restriction in the subscription of the UE. -/
inductive RestrictionKind where
  /-- Access restriction for NR in 5GS. -/
  | nrIn5gs
  /-- Restriction for the Core Network Type 5GC. -/
  | fiveGc
  deriving DecidableEq, Repr

/-- The restrictions that the subscription may include. -/
@[req "REQ-23502-4.11.0-022"]
def subscriptionRestrictions (r : Restrictions) : List RestrictionKind :=
  (if r.nrRestricted then [.nrIn5gs] else []) ++ (if r.fiveGcRestricted then [.fiveGc] else [])

/-- MME and E-UTRAN use the restrictions to decide whether mobility to 5GS or to
NR connected to 5GS is permitted. -/
@[req "REQ-23502-4.11.0-023"]
def mobilityPermitted (r : Restrictions) (toNr : Bool) : Bool :=
  !r.fiveGcRestricted && !(toNr && r.nrRestricted)

/-- Kind of packet gateway selected. -/
inductive Gateway where
  | combined
  | standalone
  deriving DecidableEq, Repr

/-- Inputs of the MME gateway selection. -/
structure GwSelection where
  emergency : Bool
  ue5gcNas : Bool
  subscriptionInterworking : Bool
  restricted : Bool
  localConfig5gc : Bool
  deriving DecidableEq, Repr

/-- The MME selects the SMF+PGW-C from the 5GC NAS support, the subscription and,
for emergency, local configuration; it may prefer the SMF+PGW-C when the
subscription indicates interworking for the APN. -/
@[req "REQ-23502-4.11.0-024" "REQ-23502-4.11.0-026"]
def selectGateway (s : GwSelection) : Gateway :=
  if s.emergency then
    if s.ue5gcNas || s.localConfig5gc then .combined else .standalone
  else if s.subscriptionInterworking && !s.restricted && s.ue5gcNas then .combined
  else .standalone

/-- With both a PGW-C and an SMF+PGW-C available, the MME may select the SMF+PGW-C when the
subscription indicates interworking with 5GS for the APN. -/
@[req "REQ-23502-4.11.0-025"]
def preferCombined (bothAvailable subscriptionInterworking chooses : Bool) : Option Gateway :=
  if bothAvailable && subscriptionInterworking && chooses then some .combined else none

/-- Identity of an SMF+PGW-C. -/
inductive NodeIdentity where
  | fqdn (name : String)
  | ip (address : Nat)
  deriving DecidableEq, Repr

/-- A UE with N1 mode disabled may still allocate a PDU Session ID and send it in
PCO. -/
@[req "REQ-23502-4.11.0-028"]
def pcoSessionId (n1Disabled allocate : Bool) (id : Nat) : Option Nat :=
  if !n1Disabled || allocate then some id else none

/-- A subscribed S-NSSAI as seen by the SMF+PGW-C. -/
structure Snssai where
  id : Nat
  interworks : Bool
  nssaa : Bool
  deriving DecidableEq, Repr

/-- S-NSSAIs usable for the APN: subscribed, interworking with EPC and not subject
to slice-specific authentication. -/
@[req "REQ-23502-4.11.0-029"]
def usableSnssais (supported subscribed : List Snssai) : List Snssai :=
  supported.filter fun s => subscribed.contains s && s.interworks && !s.nssaa

/-- The connection is rejected when every supported S-NSSAI requires NSSAA. -/
@[req "REQ-23502-4.11.0-030"]
def rejectForNssaa (supported : List Snssai) : Bool :=
  !supported.isEmpty && supported.all (·.nssaa)

/-- Without 5GC NAS, the SMF+PGW-C proceeds as above or takes any S-NSSAI of the
APN. -/
def legacySnssai (useRule : Bool) (usable apnSlices : List Snssai) : Option Snssai :=
  if useRule then usable.head? else apnSlices.head?

/-- For a UE with a 5GS subscription but no 5GC NAS on E-UTRAN, when both the SMF+PGW-C and the
APN have more than one S-NSSAI, the S-NSSAI is chosen as above or is any one of the APN. -/
@[req "REQ-23502-4.11.0-037"]
def snssaiForLegacyUe (has5gsSubscription ue5gcNas viaEutran useRule : Bool)
    (supported usable apnSlices : List Snssai) : Option Snssai :=
  if has5gsSubscription && !ue5gcNas && viaEutran && 1 < supported.length &&
      1 < apnSlices.length then
    legacySnssai useRule usable apnSlices
  else none

/-- ECS addresses exchanged in the PCO. -/
structure EcsInfo where
  addresses : List Nat
  deriving DecidableEq, Repr

/-- What the UE puts in the PCO about ECS addresses. -/
structure EcsPco where
  /-- It can receive ECS addresses over NAS and pass them to the EEC. -/
  receivesOverNas : Bool
  deriving DecidableEq, Repr

/-- A UE that hosts an EEC may indicate in the PCO that it can receive ECS addresses over NAS
and pass them to the EEC. -/
@[req "REQ-23502-4.11.0-031"]
def uePcoIndication (hostsEec chooses : Bool) : EcsPco := ⟨hostsEec && chooses⟩

/-- When the UE indicated the ability, the SMF+PGW-C may give it the ECS Address Configuration
Information in the PCO. -/
@[req "REQ-23502-4.11.0-032"]
def ecsProvision (pco : EcsPco) (chooses : Bool) (information : EcsInfo) : Option EcsInfo :=
  if pco.receivesOverNas && chooses then some information else none

/-- A bearer modification that carries a PCO. -/
structure PcoModification where
  /-- The updated ECS information in the PCO. -/
  information : EcsInfo
  /-- The procedure updates the bearer QoS. -/
  updatesBearerQos : Bool
  deriving DecidableEq, Repr

/-- The SMF+PGW-C may send updated ECS information by the bearer modification procedure without
a bearer QoS update. -/
@[req "REQ-23502-4.11.0-034"]
def ecsUpdateModification (chooses : Bool) (updated : EcsInfo) : Option PcoModification :=
  if chooses then some ⟨updated, false⟩ else none

/-- A UE hosting EEC may indicate ECS support in the PCO; the SMF+PGW-C then may
give the configuration, derived from local configuration, location or
subscription. -/
@[req "REQ-23502-4.11.0-033"]
def ecsAnswer (ueSupports : Bool) (config location subscription : List Nat) :
    Option EcsInfo :=
  if ueSupports then some ⟨config ++ location ++ subscription⟩ else none

/-- With a 5GS subscription the SMF may be configured to fetch the IP index and
the user plane security policy from the UDM. -/
@[req "REQ-23502-4.11.0-035" "REQ-23502-4.11.0-036"]
def udmFetch (fiveGsSubscription ipIndex upPolicy : Bool) : List String :=
  if fiveGsSubscription then
    (if ipIndex then ["ipIndex"] else []) ++ (if upPolicy then ["upSecurityPolicy"] else [])
  else []

/-- When handover between EPS and EPC/ePDG is required and the operator configured it, the
SMF+PGW-C gets from the UDM the PDU Session IDs already registered for the UE
(`Nudm_UECM_Get`). -/
@[req "REQ-23502-4.11.0-039" "REQ-23502-4.11.0-040"]
def queryRegisteredIds (epdgHandoverRequired configured : Bool) (udmGet : Unit → List Nat) :
    Option (List Nat) :=
  if epdgHandoverRequired && configured then some (udmGet ()) else none

/-- No 5GS related parameter is given to a UE without 5GC NAS. -/
@[req "REQ-23502-4.11.0-038"]
def fiveGsParameters (ue5gcNas : Bool) (params : List Nat) : List Nat :=
  if ue5gcNas then params else []

/-- With handover to EPC/ePDG the SMF+PGW-C may ask the UDM for registered PDU
Session IDs and picks one that does not collide, outside the values a UE with 5GC
NAS can create: the core network uses 64 and above (TS 24.007 11.2.3.1b). -/
@[req "REQ-23502-4.11.0-041"]
def freshSessionId (registered : List Nat) : Nat := (registered.foldl max 63) + 1

theorem le_foldl_max (l : List Nat) (a : Nat) : a ≤ l.foldl max a ∧
    ∀ x ∈ l, x ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨h1, h2⟩ := ih (max a y)
    refine ⟨?_, ?_⟩
    · simp only [List.foldl_cons]; omega
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · simp only [List.foldl_cons]; omega
      · exact h2 x hx

/-- The new PDU Session ID collides with no registered one. -/
theorem freshSessionId_fresh (l : List Nat) : freshSessionId l ∉ l := by
  intro h
  have := (le_foldl_max l 63).2 _ h
  unfold freshSessionId at this
  omega

/-- The identifier is never one a UE with 5GC NAS could have created. -/
theorem freshSessionId_reserved (l : List Nat) : 64 ≤ freshSessionId l := by
  have := (le_foldl_max l 63).1
  unfold freshSessionId
  omega

/-- With UP integrity required, the MME reports whether UE, eNB and MME support
user plane integrity protection. -/
@[req "REQ-23502-4.11.0-043"]
def upIntegritySupport (ue enb mme : Bool) : Bool := ue && enb && mme

/-- After a failed negotiation the UE may include the URSP-in-EPS indication again in the next
PDN connectivity requests; once a negotiation succeeded on a PDN connection that is not
released, it does not include it. -/
@[req "REQ-23502-4.11.0-044"]
def repeatUrspIndication (succeeded connectionReleased chooses : Bool) : Bool :=
  !(succeeded && !connectionReleased) && chooses

/-- What the DN-AAA Server answers to the SMF+PGW-C. -/
inductive DnAaaDecision where
  /-- Release the session. -/
  | release
  /-- Keep it. -/
  | keep
  deriving DecidableEq, Repr

/-- After a re-authentication request that cannot be served in EPS, the SMF+PGW-C does not
release the PDN connection by itself: only a release request of the DN-AAA Server does. -/
@[req "REQ-23502-4.11.0-045"]
def releaseAfterReauthInEps (decision : Option DnAaaDecision) : Bool :=
  decision == some .release

/-- When interworking becomes supported and a standalone PGW was selected, the MME
may disconnect with reactivation required. -/
@[req "REQ-23502-4.11.0-046"]
def reactivate (nowSupported : Bool) (current : Gateway) (choose : Bool) : Bool :=
  nowSupported && current == .standalone && choose

/-- A step of the PDN Connection Release. -/
inductive ReleaseStep where
  /-- Release of the bearers. -/
  | bearers
  /-- `Nudm_UECM_Deregistration`. -/
  | udmDeregistration
  deriving DecidableEq, Repr

/-- An SMF+PGW-C that registered with the UDM deregisters during the PDN Connection Release. -/
@[req "REQ-23502-4.11.0-047"]
def pdnReleaseSteps (registeredWithUdm : Bool) : List ReleaseStep :=
  if registeredWithUdm then [.bearers, .udmDeregistration] else [.bearers]

end FiveGLean.TS23502.EpsGeneral
