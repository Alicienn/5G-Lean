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

/-- The SMF+PGW-C may receive 5G QoS in PCC rules and policy and maps it to EPS
QoS. -/
@[req "REQ-23502-4.11.0-001" "REQ-23502-4.11.0-002" "REQ-23502-4.11.0-003"]
def mapQos (map5qi : Nat → Nat) (fiveQi : Nat) : Qos := ⟨fiveQi, map5qi fiveQi⟩

/-- URSP provisioning in EPS is an optional capability; when supported, the PCFs
for the UE and for the PDU Session may be discovered through NRF with that
capability, both at EPS attach and at 5GS registration. -/
@[req "REQ-23502-4.11.0-004" "REQ-23502-4.11.0-005" "REQ-23502-4.11.0-006"]
def ursppDiscovery (smfSupports : Bool) (pcfs : List (Nat × Bool)) : List Nat :=
  if smfSupports then (pcfs.filter (·.2)).map (·.1) else []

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

/-- Trigger on UE requested bearer resource modification. -/
@[req "REQ-23502-4.11.0-013"]
def ueRequestedTrigger : UrspTrigger := .bearerResourceModification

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

/-- The PCF for the PDU Session may receive a UE Policy Container and updated
triggers, and may establish an association towards the PCF for the UE. -/
@[req "REQ-23502-4.11.0-010" "REQ-23502-4.11.0-011"]
def receiveFromUePcf (p : UePolicy) (triggers : List Nat) : UePolicy :=
  { p with associationExists := true, pcrts := triggers }

/-- The (H-)PCF creates a UE policy container and, for a UE in EPS as seen from the
RAT type of the association, sends it with an update notification. -/
@[req "REQ-23502-4.11.0-015" "REQ-23502-4.11.0-016" "REQ-23502-4.11.0-018"
  "REQ-23502-4.11.0-019"]
def containerNotification (p : UePolicy) (container : Nat) : Option Nat :=
  if p.associationExists && p.ratIsEps then some container else none

/-- Updated triggers may be provided over the UE policy association. -/
@[req "REQ-23502-4.11.0-017"]
def updateTriggers (p : UePolicy) (t : List Nat) : UePolicy := { p with pcrts := t }

/-- The PCF for the UE may notify removal of the association; the message
includes the delivery result trigger when the AF asked for a report. -/
@[req "REQ-23502-4.11.0-020" "REQ-23502-4.11.0-021"]
def removalNotification (afAskedReport : Bool) : List String :=
  "removal" :: (if afAskedReport then ["resultOfUePolicyDeliveryViaEps"] else [])

/-- Subscription restrictions for NR in 5GS and for the core network type. -/
structure Restrictions where
  nrRestricted : Bool
  fiveGcRestricted : Bool
  deriving DecidableEq, Repr

/-- MME and E-UTRAN use the restrictions to decide whether mobility to 5GS or to
NR connected to 5GS is permitted. -/
@[req "REQ-23502-4.11.0-022" "REQ-23502-4.11.0-023"]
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
@[req "REQ-23502-4.11.0-024" "REQ-23502-4.11.0-025" "REQ-23502-4.11.0-026"]
def selectGateway (s : GwSelection) : Gateway :=
  if s.emergency then
    if s.ue5gcNas || s.localConfig5gc then .combined else .standalone
  else if s.subscriptionInterworking && !s.restricted && s.ue5gcNas then .combined
  else .standalone

/-- Identity of an SMF+PGW-C. -/
inductive NodeIdentity where
  | fqdn (name : String)
  | ip (address : Nat)
  deriving DecidableEq, Repr

/-- The identity is an FQDN or an IP address. -/
@[req "REQ-23502-4.11.0-027"]
def identityKind : NodeIdentity → Bool
  | .fqdn _ => true
  | .ip _ => false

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
@[req "REQ-23502-4.11.0-037"]
def legacySnssai (useRule : Bool) (usable apnSlices : List Snssai) : Option Snssai :=
  if useRule then usable.head? else apnSlices.head?

/-- ECS addresses exchanged in the PCO. -/
structure EcsInfo where
  addresses : List Nat
  deriving DecidableEq, Repr

/-- A UE hosting EEC may indicate ECS support in the PCO; the SMF+PGW-C then may
give the configuration, derived from local configuration, location or
subscription. -/
@[req "REQ-23502-4.11.0-031" "REQ-23502-4.11.0-032" "REQ-23502-4.11.0-033"]
def ecsAnswer (ueSupports : Bool) (config location subscription : List Nat) :
    Option EcsInfo :=
  if ueSupports then some ⟨config ++ location ++ subscription⟩ else none

/-- An update of the addresses can be sent with a bearer modification without
bearer QoS update. -/
@[req "REQ-23502-4.11.0-034"]
def ecsUpdate (old new : EcsInfo) : Option (EcsInfo × Bool) :=
  if old == new then none else some (new, false)

/-- With a 5GS subscription the SMF may be configured to fetch the IP index and
the user plane security policy from the UDM. -/
@[req "REQ-23502-4.11.0-035" "REQ-23502-4.11.0-036"]
def udmFetch (fiveGsSubscription ipIndex upPolicy : Bool) : List String :=
  if fiveGsSubscription then
    (if ipIndex then ["ipIndex"] else []) ++ (if upPolicy then ["upSecurityPolicy"] else [])
  else []

/-- No 5GS related parameter is given to a UE without 5GC NAS. -/
@[req "REQ-23502-4.11.0-038"]
def fiveGsParameters (ue5gcNas : Bool) (params : List Nat) : List Nat :=
  if ue5gcNas then params else []

/-- With handover to EPC/ePDG the SMF+PGW-C may ask the UDM for registered PDU
Session IDs and picks one that does not collide, outside the values a UE with 5GC
NAS can create: the core network uses 64 and above (TS 24.007 11.2.3.1b). -/
@[req "REQ-23502-4.11.0-039" "REQ-23502-4.11.0-040" "REQ-23502-4.11.0-041"]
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

/-- An SMF+PGW-C may support L2TP as in clause 4.3.2.4. -/
@[req "REQ-23502-4.11.0-042"]
def supportsL2tp (configured : Bool) : Bool := configured

/-- With UP integrity required, the MME reports whether UE, eNB and MME support
user plane integrity protection. -/
@[req "REQ-23502-4.11.0-043"]
def upIntegritySupport (ue enb mme : Bool) : Bool := ue && enb && mme

/-- If the URSP-in-EPS negotiation failed, the UE retries on the next PDN
connectivity request until it succeeds; then it stops while that connection
lives. -/
@[req "REQ-23502-4.11.0-044"]
def includeUrsppIndication (succeededAndKept : Bool) : Bool := !succeededAndKept

/-- On a DN-AAA request the SMF+PGW-C does not release the connection itself; the
DN-AAA decides. -/
@[req "REQ-23502-4.11.0-045"]
def smfReleasesOnAaaReply (aaaRequestsRelease : Bool) : Bool := aaaRequestsRelease

/-- When interworking becomes supported and a standalone PGW was selected, the MME
may disconnect with reactivation required. -/
@[req "REQ-23502-4.11.0-046"]
def reactivate (nowSupported : Bool) (current : Gateway) (choose : Bool) : Bool :=
  nowSupported && current == .standalone && choose

/-- An SMF+PGW-C registered with the UDM deregisters during PDN connection
release. -/
@[req "REQ-23502-4.11.0-047"]
def deregisterOnRelease (registered : Bool) : Bool := registered

end FiveGLean.TS23502.EpsGeneral
