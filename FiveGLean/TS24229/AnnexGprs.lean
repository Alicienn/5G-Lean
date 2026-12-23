/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 24.229 annexes A, B and C: profile status, GPRS access and UICC

Status codes of the profile tables, the use of PDP contexts for SIP signalling and media,
3GPP PS data off, the P-CSCF procedures for GPRS and the UICC access to IMS.
-/

namespace FiveGLean.TS24229

open FiveGLean.Spec

/-! ## Profile status codes (annex A) -/

/-- The status codes of the profile tables. -/
inductive ProfileStatus where
  | mandatory
  | optional
  | notApplicable
  | prohibited
  | irrelevant
  | oneOf (group : Nat)
  deriving DecidableEq, Repr

/-- Whether an implementation may, must or must not have a capability. -/
inductive Obligation where
  | must
  | may
  | mustNot
  | noAnswer
  | passUnchanged
  deriving DecidableEq, Repr

/-- A mandatory status is a static obligation, an "i" status forbids changing the content. -/
@[req "REQ-24229-A.1.2-001" "REQ-24229-A.1.2-004"]
def ProfileStatus.obligation : ProfileStatus → Obligation
  | .mandatory => .must
  | .optional => .may
  | .notApplicable => .noAnswer
  | .prohibited => .mustNot
  | .irrelevant => .passUnchanged
  | .oneOf _ => .may

/-- "i" is meant for transparent parameters in received PDUs; other uses keep the content. -/
def forwardContent (status : ProfileStatus) (content changed : String) : String :=
  if status = .irrelevant then content else changed

theorem irrelevant_unchanged (c d : String) : forwardContent .irrelevant c d = c := rfl

/-- At least one option of a qualified group is supported. -/
@[req "REQ-24229-A.2.1.4.7-001"]
def groupSatisfied (supported : List Nat) (group : List Nat) : Bool :=
  group.any supported.contains

/-- A "Profile status" normally strengthens the "RFC status". -/
@[req "REQ-24229-A.1.1-001"]
def strengthens : Obligation → Obligation → Bool
  | .may, .must => true
  | .may, .mustNot => true
  | a, b => a == b

/-! ## The PDP context for SIP signalling (annex B.2.2.1) -/

/-- A PDP context. -/
structure PdpContext where
  signallingFlag : Bool := false
  secondaryOf : Option Nat := none
  active : Bool := true
  tokens : List (Nat × List Nat) := []
  deriving DecidableEq, Repr

/-- A dedicated context sets the IM CN subsystem signalling flag; a general purpose one does
not, and may carry media too. -/
@[req "REQ-24229-B.2.2.1-006" "REQ-24229-B.2.2.1-009"]
def signallingContext (dedicated : Bool) : PdpContext := { signallingFlag := dedicated }

/-- A context whose flag was not echoed is general purpose. -/
def isDedicated (flagReceived : Bool) : Bool := flagReceived

/-- The context for SIP signalling exists before IMS and stays active while registered; it
gives the UE what it needs to build an address. -/
@[req "REQ-24229-B.2.2.1-003"]
def imsReady (registered active : Bool) : Bool := !registered || active

/-- The access point name comes from the configured reading rule when the UE has one; the
bearer establishment options are the UE's choice. -/
@[req "REQ-24229-B.2.2.1-011" "REQ-24229-L.2.2.1-002" "REQ-24229-O.2.2.1-017"
  "REQ-24229-R.2.2.1-027"]
def accessPointName (ruleSupported : Bool) (ruled default_ : String) : String :=
  if ruleSupported then ruled else default_

/-- The UE asks for a P-CSCF address in the protocol configuration options and ranks the
list it receives top down. -/
@[req "REQ-24229-B.2.2.1-014" "REQ-24229-L.2.2.1-017" "REQ-24229-U.2.2.1-009"]
def preferredPcscf (list : List String) : Option String := list.head?

/-- P-CSCF discovery methods of GPRS. -/
inductive GprsDiscovery where
  | methodI
  | methodII
  | methodIII
  | methodIV
  | free
  deriving DecidableEq, Repr

/-- The facts that decide the discovery method. -/
structure DiscoveryFacts where
  homeSought : Bool := false
  roaming : Bool := false
  moPresent : Bool := false
  moHasList : Bool := false
  isimHasList : Bool := false
  deriving DecidableEq, Repr

/-- Method IV when the management object has the list, method III (ISIM) when it does not,
both when the home P-CSCF is sought while roaming. -/
@[req "REQ-24229-B.2.2.1-015" "REQ-24229-B.2.2.1-017"
  "REQ-24229-B.2.2.1-018" "REQ-24229-B.2.2.1-019"]
def discoveryMethod (f : DiscoveryFacts) : GprsDiscovery :=
  if f.homeSought && f.roaming then
    if f.moPresent && f.moHasList then .methodIV
    else if f.isimHasList then .methodIII else .free
  else .free

@[req "REQ-24229-B.2.2.1-020" "REQ-24229-B.2.2.1-021"
  "REQ-24229-B.2.2.1-022" "REQ-24229-B.2.2.1-023"]
theorem isim_method (f : DiscoveryFacts) (h1 : f.homeSought = true) (h2 : f.roaming = true)
    (h3 : f.moHasList = false) (h4 : f.isimHasList = true) : discoveryMethod f = .methodIII := by
  simp [discoveryMethod, h1, h2, h3, h4]

/-- Method I selects by the SIP server option order; received method II addresses are
ignored or used without a DHCP query. -/
def usesDhcp (receivedByMethodII : Bool) : Bool := !receivedByMethodII

/-- When all method II P-CSCFs are used up the signalling only bearer is released (not the
emergency one), discovery is redone and the UE registers anew. -/
inductive Recovery where
  | releaseSignallingBearer
  | rediscover
  | initialRegistration
  deriving DecidableEq, Repr

@[req "REQ-24229-B.2.2.1-026" "REQ-24229-B.2.2.1-027"
  "REQ-24229-B.2.2.1-028" "REQ-24229-B.2.2.1-029"]
def allPcscfsUsed (onlySignalling emergency : Bool) : List Recovery :=
  (if onlySignalling && !emergency then [.releaseSignallingBearer] else []) ++
    [.rediscover, .initialRegistration]

/-- A DNS server address may be requested, and the addresses of another IP-CAN are kept. -/
@[req "REQ-24229-B.2.2.1-032"]
def keepsPcscfs (sameAddress registered : Bool) (old new : List String) : List String :=
  if sameAddress && registered then old else new

/-! ## Modification and re-establishment (annexes B.2.2.1A to B.2.2.1C) -/

/-- The options of a MODIFY PDP CONTEXT REQUEST. -/
structure ModifyOptions where
  signallingFlag : Bool := false
  pcscfRequest : Bool := false
  deriving DecidableEq, Repr

/-- A modification neither changes the dedicated or general nature, nor sets the flag, nor
asks for a P-CSCF. -/
@[req "REQ-24229-B.2.2.1A-002" "REQ-24229-B.2.2.1A-003"]
def modifyOptions : ModifyOptions := {}

@[req "REQ-24229-B.2.2.1A-004" "REQ-24229-L.2.2.1A-005" "REQ-24229-U.2.2.1A-005"
  "REQ-24229-O.2.2.1A-003"]
def pcscfFromModifyResponse (_ : List String) : Option String := none

/-- After a network deactivation the signalling context is activated again; if it was
dedicated, the media contexts are removed, and the UE registers anew. -/
@[req "REQ-24229-B.2.2.1B-003"]
def reactivate (dedicated allDeactivated available : Bool) (media : List Nat) :
    List Nat × Bool :=
  (if dedicated then [] else media, allDeactivated && available)

theorem reactivate_dedicated (a b : Bool) (m : List Nat) : (reactivate true a b m).1 = [] := rfl

/-- A new list from the network replaces a P-CSCF that is no longer in it; with "P-CSCF
Re-selection support" any received address may be chosen. -/
@[req "REQ-24229-B.2.2.1C-001" "REQ-24229-B.2.2.1C-002"
  "REQ-24229-B.2.2.1C-003" "REQ-24229-B.2.2.1C-004"]
def pcscfFromList (usedMethodII reselection : Bool) (current : String)
    (list : List String) : Option String :=
  if !usedMethodII then some current
  else if reselection then list.head?
  else if list.contains current then some current else list.head?

theorem pcscfFromList_keeps (c : String) (l : List String) (h : l.contains c = true) :
    pcscfFromList true false c l = some c := by
  unfold pcscfFromList
  rw [h]
  rfl

/-- A silent P-CSCF is replaced using method I, III or IV; the registration waits for the end
of an ongoing session only after a network provided list. -/
@[req "REQ-24229-B.2.2.1C-007"]
def registersNow (fromNetworkList ongoingSession : Bool) : Bool :=
  !(fromNetworkList && ongoingSession)

/-! ## Session, mobility and cell selection (annexes B.2.2.2 to B.2.2.4) -/

/-- The TS 24.008 and radio specification procedures apply unchanged. -/
def underlyingProcedures : List String := ["TS 24.008", "TS 25.304", "TS 44.018"]

/-! ## Media PDP contexts (annexes B.2.2.5 and B.2A) -/

/-- Additional contexts for media are secondary to the signalling context. -/
@[req "REQ-24229-B.2.2.5.1-002"]
def mediaContext (signallingId : Nat) : PdpContext := { secondaryOf := some signallingId }

/-- A UE configured not to initiate allocation waits for the network. -/
@[req "REQ-24229-B.2.2.5.1A-001"]
def mayActivate (configuredNotToInitiate bothAllow networkSilent : Bool) : Bool :=
  !(configuredNotToInitiate && bothAllow) || networkSilent

/-- Grouped media (RFC 3524) get one context per group; ungrouped media may be grouped
freely, and a UE unable to do it negotiates by RFC 3264 or RFC 3388. -/
@[req "REQ-24229-B.2.2.5.1A-002"]
def contextsForMedia (groups : Option (List (List Nat))) (media : List Nat)
    (canSplit : Bool) : List (List Nat) :=
  match groups with
  | some g => if canSplit then g else [media]
  | none => [media]

/-- A media authorization token is sent in a context without another token unless grouping
is not required. -/
@[req "REQ-24229-B.2.2.5.1A-006" "REQ-24229-B.2.2.5.1A-007"
  "REQ-24229-B.2.2.5.1A-008" "REQ-24229-B.2.2.5.1A-009"]
def contextForToken (groupingRequired : Bool) (existingWithToken free : Option Nat) :
    Option Nat :=
  if groupingRequired then none else existingWithToken.or free

/-- A modification for a new token lists all tokens and flow identifiers of the sessions on
the context. -/
@[req "REQ-24229-B.2.2.5.1A-010" "REQ-24229-B.2.2.5.1A-013"]
def addToken (c : PdpContext) (token : Nat) (flows : List Nat) : PdpContext :=
  { c with tokens := c.tokens ++ [(token, flows)] }

theorem addToken_keeps (c : PdpContext) (t : Nat) (f : List Nat) :
    ∀ x ∈ c.tokens, x ∈ (addToken c t f).tokens := by
  intro x hx
  simp [addToken, hx]

/-- Background or interactive classes need no token; then modification only for QoS. -/
@[req "REQ-24229-B.2.2.5.1A-015"]
def needsModification (backgroundOrInteractive qosChange : Bool) : Bool :=
  !backgroundOrInteractive || qosChange

/-- When a session ends its token and flow identifiers are removed. -/
@[req "REQ-24229-B.2.2.5.1A-017" "REQ-24229-B.2.2.5.1A-018" "REQ-24229-B.2.2.5.1A-019"]
def removeToken (c : PdpContext) (token : Nat) : PdpContext :=
  { c with tokens := c.tokens.filter (·.1 != token) }

theorem removeToken_gone (c : PdpContext) (t : Nat) :
    ∀ x ∈ (removeToken c t).tokens, x.1 ≠ t := by
  intro x hx
  simpa [removeToken] using (List.mem_filter.mp hx).2

/-- The received token goes transparently to the core network in the traffic flow template
with the flow identifiers; only the first of several tokens counts, and the signalling flag
is never set for media. -/
@[req "REQ-24229-B.2.2.5.1A-020"]
def tokenForTemplate (received : List Nat) : Option Nat := received.head?

@[req "REQ-24229-B.2.2.5.1A-024"]
theorem tokenForTemplate_first (t : Nat) (r : List Nat) : tokenForTemplate (t :: r) = some t :=
  rfl

/-- The UE ties a network activated or modified context to the ongoing SIP session. -/
@[req "REQ-24229-B.2.2.5.1B-001"]
def correlatedSession (templateFlows : List Nat) (sessions : List (Nat × List Nat)) :
    Option Nat :=
  (sessions.find? fun s => templateFlows.any s.2.contains).map (·.1)

/-- What a further provisional response needs from the contexts. -/
inductive ContextAction where
  | nothing
  | modify
  | establish
  deriving DecidableEq, Repr

@[req "REQ-24229-B.2.2.5.2-001" "REQ-24229-B.2.2.5.2-002"
  "REQ-24229-B.2.2.5.2-003" "REQ-24229-B.2.2.5.2-004"]
def onFurtherProvisional (fitsExisting newFlows : Bool) : ContextAction :=
  if fitsExisting then .nothing else if newFlows then .establish else .modify

@[req "REQ-24229-B.2.2.5.2-006" "REQ-24229-B.2.2.5.2-007"]
theorem forked_new_flows : onFurtherProvisional false true = .establish := rfl

/-- The first 200 (OK) releases the unneeded resources. -/
@[req "REQ-24229-B.2.2.5.2-008" "REQ-24229-B.2.2.5.2-009"]
def keptResources (dialog : Nat) (resources : List (Nat × Nat)) : List (Nat × Nat) :=
  resources.filter (·.1 == dialog)

/-- On a policy related error the UE handles the failure or retransmits up to three times. -/
@[req "REQ-24229-B.2.2.5.3-001"]
def mayRetransmit (retransmissions : Nat) : Bool := retransmissions < 3

/-- A network activation that changes a media description leads to a new offer on every
dialog; a network modification is followed. -/
@[req "REQ-24229-B.2A.1-001" "REQ-24229-B.2A.1-002"]
def dialogsToReoffer (changed : Bool) (dialogs : List Nat) : List Nat :=
  if changed then dialogs else []

/-- With network initiated reservation and unmet local resources the terminating UE answers
without waiting. -/
def answersWithoutReserving (offerMeetsRemote preconditions networkInitiated : Bool) : Bool :=
  offerMeetsRemote && preconditions && networkInitiated

/-! ## Emergency service (annex B.2.2.6 and B.5) -/

/-- The emergency bearers are used for signalling and media when supported; the UE first
registers for emergency on a context for emergency bearer services. -/
def emergencyContext (coreSupports : Bool) : Option PdpContext :=
  if coreSupports then some {} else none

/-- The UE is in a visited network for emergency purposes when the PLMN differs from that of
its IMSI. -/
@[req "REQ-24229-B.2.2.6.1-004" "REQ-24229-B.2.2.6.1-005"]
def isVisited (imsiPlmn attachedPlmn : String × String) : Bool := imsiPlmn != attachedPlmn

theorem home_not_visited (p : String × String) : isVisited p p = false := by
  simp [isVisited]

/-- A dialled number in the ME, the USIM or the local emergency number list is an emergency
call. -/
@[req "REQ-24229-B.2.2.6.1-006"]
def isEmergencyNumber (me usim local_ : List String) (n : String) : Bool :=
  me.contains n || usim.contains n || local_.contains n

/-- The emergency context is released when the registration expires, and a failed call goes
to domain selection again. -/
@[req "REQ-24229-B.2.2.6.1-008"]
def onEmergencyOutcome (status : Nat) : Bool := 300 ≤ status && status != 380

/-- A number without a service type maps to "urn:service:sos"; with several types the home
PLMN picks one and the visited PLMN uses the generic URN. -/
@[req "REQ-24229-B.2.2.6.1A-001" "REQ-24229-B.2.2.6.1A-002"
  "REQ-24229-B.2.2.6.1A-003" "REQ-24229-B.2.2.6.1A-004"]
def emergencyUrnFor (visited : Bool) (types : List String) : String :=
  match visited, types with
  | _, [] => "urn:service:sos"
  | _, [t] => "urn:service:sos." ++ t
  | true, _ => "urn:service:sos"
  | false, t :: _ => "urn:service:sos." ++ t

/-- A matching local emergency number maps to one of its types. -/
@[req "REQ-24229-B.2.2.6.1A-005"]
def localEmergencyUrn (types : List String) : String := emergencyUrnFor false types

#guard emergencyUrnFor true ["police", "fire"] == "urn:service:sos"
#guard emergencyUrnFor false ["police", "fire"] == "urn:service:sos.police"

@[req "REQ-24229-B.2.2.6.2-001"]
def sendableUrn (urn : String) : Bool :=
  urn != "urn:service:sos.ecall.manual" && urn != "urn:service:sos.ecall.automatic"

/-- In the circuit switched domain an emergency call follows TS 24.008. -/
def csEmergencySpecification : String := "TS 24.008"

/-! ## Registration and data off (annex B.3) -/

/-- Changing to an IP-CAN of annex R reregisters. -/
def reregisterOnChange (toAnnexRAccess : Bool) : Bool := toAnnexRAccess

/-- With data off active only exempt services appear in the ICSI feature tag, and the status
is in every REGISTER. -/
@[req "REQ-24229-B.3.1.0-003"]
def registeredServices (dataOff : Bool) (exempt services : List String) : List String :=
  if dataOff then services.filter exempt.contains else services

theorem dataOff_only_exempt (e s : List String) :
    ∀ x ∈ registeredServices true e s, x ∈ e := by
  intro x hx
  simp only [registeredServices, ↓reduceIte, List.mem_filter] at hx
  simpa using hx.2

/-- The registration handling policy of the USIM, ISIM or management object; the EF file
wins. -/
@[req "REQ-24229-B.3.1.0-007" "REQ-24229-B.3.1.0-008" "REQ-24229-B.3.1.0-009"
  "REQ-24229-B.3.1.0-010"]
def registrationPolicy (usimFile isimFile managementObject : Option Bool) : Option Bool :=
  (usimFile.or isimFile).or managementObject

theorem file_takes_precedence (v : Bool) (i m : Option Bool) :
    registrationPolicy (some v) i m = some v := rfl

/-- Without voice over PS support and no ongoing session the UE reregisters with the
independent feature tags only, or deregisters; after an ongoing session otherwise. -/
inductive VopsReaction where
  | waitForSessionEnd
  | reregisterIndependent
  | deregister
  deriving DecidableEq, Repr

def onNoVoPS (ongoingSession deregisterPolicy : Bool) : VopsReaction :=
  if ongoingSession then .waitForSessionEnd
  else if deregisterPolicy then .deregister else .reregisterIndependent

def includesAccessInfo (requiredByClause51 : Bool) : Bool := requiredByClause51

/-- The session description carried by the 183 (Session Progress) response. -/
inductive ProgressSdp where
  | answer
  | generatedOffer
  deriving DecidableEq, Repr

/-- The 183 (Session Progress) response of a terminating UE that waits for resources. -/
structure EarlyProgress where
  code : Nat
  reliable : Bool
  alertsUser : Bool
  waitsForReservation : Bool
  sdp : ProgressSdp
  deriving DecidableEq, Repr

/-- The INVITE request announces no preconditions and the IP-CAN reserves the resources. -/
def reservesWithoutPrecondition (supported required networkInitiated : Bool) : Bool :=
  !supported && !required && networkInitiated

/-- Without an SDP offer, and with reliable provisional responses supported, the UE
generates the offer. -/
@[req "REQ-24229-B.3.1.4-005"]
def terminatingGeneratesOffer (supported required networkInitiated offerInInvite
    reliableSupported : Bool) : Bool :=
  reservesWithoutPrecondition supported required networkInitiated && !offerInInvite &&
    reliableSupported

/-- The response sent while the local resources are not available. -/
def progressWithoutResources (supported required networkInitiated offerInInvite
    resourcesAvailable reliableSupported : Bool) : Option EarlyProgress :=
  if !reservesWithoutPrecondition supported required networkInitiated || resourcesAvailable then
    none
  else if offerInInvite then
    some { code := 183, reliable := reliableSupported, alertsUser := false,
           waitsForReservation := false, sdp := .answer }
  else if reliableSupported then
    some { code := 183, reliable := true, alertsUser := false, waitsForReservation := false,
           sdp := .generatedOffer }
  else none

/-- An INVITE request with an offer is answered without alerting the user. -/
@[req "REQ-24229-B.3.1.4-001" "REQ-24229-B.3.1.4-002" "REQ-24229-B.3.1.4-003"
  "REQ-24229-B.3.1.4-004"]
theorem progress_answers_offer (reliableSupported : Bool) :
    progressWithoutResources false false true true false reliableSupported =
      some { code := 183, reliable := reliableSupported, alertsUser := false,
             waitsForReservation := false, sdp := .answer } := rfl

/-- An INVITE request without an offer gets the offer of the UE, reliably. -/
@[req "REQ-24229-B.3.1.4-006" "REQ-24229-B.3.1.4-007" "REQ-24229-B.3.1.4-008"]
theorem progress_sends_offer :
    progressWithoutResources false false true false false true =
      some { code := 183, reliable := true, alertsUser := false, waitsForReservation := false,
             sdp := .generatedOffer } := rfl

/-! ### 3GPP PS data off (annex B.3.1.5, shared with annexes L and U) -/

/-- The exempt service lists a UE may be configured with: the management object nodes of
TS 24.167 and the nodes of the USIM file of TS 31.102. -/
structure ExemptConfig where
  moExempt : Option (List String) := none
  moRoaming : Option (List String) := none
  fileExempt : Option (List String) := none
  fileRoaming : Option (List String) := none
  snpnExempt : Option (List String) := none
  snpnNonSubscribedExempt : Option (List String) := none
  deriving DecidableEq, Repr

/-- Where the UE is registered. -/
inductive DataOffLocation where
  /-- HPLMN or EHPLMN. -/
  | home
  | visited
  | subscribedSnpn
  | nonSubscribedSnpn
  deriving DecidableEq, Repr

/-- The services exempt at a location. A node of the USIM file takes precedence over the node
of the same name in the management object; the non-roaming node also serves a visited network
for which no roaming node of the same source is configured. -/
def exemptServices (c : ExemptConfig) : DataOffLocation → List String
  | .home => (c.fileExempt.or c.moExempt).getD []
  | .visited =>
    (match c.fileExempt with
      | some l => if c.fileRoaming.isNone then l else []
      | none => if c.moRoaming.isNone then c.moExempt.getD [] else []) ++
    (c.fileRoaming.or c.moRoaming).getD []
  | .subscribedSnpn => c.snpnExempt.getD []
  | .nonSubscribedSnpn => (c.snpnNonSubscribedExempt.or c.snpnExempt).getD []

/-- Whether an initial request of a service may be sent. -/
def maySendRequest (dataOff enforcing emergency : Bool) (exempt : List String)
    (service : String) : Bool :=
  !dataOff || enforcing || emergency || exempt.contains service

@[req "REQ-24229-B.3.1.5-001" "REQ-24229-B.3.1.5-002"]
theorem dataOff_only_allowed (enforcing emergency : Bool) (ex : List String) (s : String)
    (h : maySendRequest true enforcing emergency ex s = true) :
    enforcing = true ∨ emergency = true ∨ s ∈ ex := by
  simpa [maySendRequest, or_assoc] using h

@[req "REQ-24229-B.3.1.5-008"]
theorem dataOff_emergency_allowed (d e : Bool) (ex : List String) (s : String) :
    maySendRequest d e true ex s = true := by
  simp [maySendRequest]

@[req "REQ-24229-B.3.1.5-009"]
theorem mo_exempt_applies (c : ExemptConfig) (l : List String) (h : c.moExempt = some l)
    (hf : c.fileExempt = none) :
    exemptServices c .home = l ∧ (c.moRoaming = none → l <+: exemptServices c .visited) := by
  refine ⟨by simp [exemptServices, h, hf], fun hr => ?_⟩
  simp [exemptServices, h, hf, hr]

@[req "REQ-24229-B.3.1.5-010"]
theorem mo_roaming_applies (c : ExemptConfig) (l : List String) (h : c.moRoaming = some l)
    (hf : c.fileRoaming = none) : l <:+ exemptServices c .visited := by
  simp [exemptServices, h, hf]

@[req "REQ-24229-B.3.1.5-011"]
theorem file_exempt_applies (c : ExemptConfig) (l : List String) (h : c.fileExempt = some l) :
    exemptServices c .home = l ∧
      (c.fileRoaming = none → l <+: exemptServices c .visited) := by
  refine ⟨by simp [exemptServices, h], fun hr => ?_⟩
  simp [exemptServices, h, hr]

@[req "REQ-24229-B.3.1.5-012"]
theorem file_roaming_applies (c : ExemptConfig) (l : List String)
    (h : c.fileRoaming = some l) : l <:+ exemptServices c .visited := by
  simp [exemptServices, h]

/-- With both sources configured the management object node does not matter. -/
@[req "REQ-24229-B.3.1.5-003" "REQ-24229-B.3.1.5-006"]
theorem file_exempt_precedence (c : ExemptConfig) (l m : List String)
    (h : c.fileExempt = some l) (loc : DataOffLocation) :
    exemptServices { c with moExempt := some m } loc = exemptServices c loc := by
  cases loc <;> simp [exemptServices, h]

theorem file_roaming_precedence (c : ExemptConfig) (l m : List String)
    (h : c.fileRoaming = some l) (hf : c.fileExempt.isSome) (loc : DataOffLocation) :
    exemptServices { c with moRoaming := some m } loc = exemptServices c loc := by
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hf
  cases loc <;> simp [exemptServices, h, he]

/-- Going active releases the dialogs that are not allowed. -/
@[req "REQ-24229-B.3.1.5-005"]
def releasedOnDataOff (allowed : Nat → Bool) (dialogs : List Nat) : List Nat :=
  dialogs.filter (!allowed ·)

/-! ## P-CSCF on GPRS (annex B.3.2) -/

/-- The P-CSCF reads the originating network from P-Access-Network-Info. -/
@[req "REQ-24229-B.3.2.1-001"]
def originatingPlmn (mcc mnc : Option String) : Option (String × String) :=
  match mcc, mnc with
  | some c, some n => some (c, n)
  | _, _ => none

/-- A non emergency REGISTER on an emergency connection is refused. -/
@[req "REQ-24229-B.3.2.3-001"]
def emergencyBearerCheck (emergencyConnection emergencyRegister : Bool) : Option Nat :=
  if emergencyConnection && !emergencyRegister then some 403 else none

/-- Resource and priority sharing follow annex L when supported, with PCC and by policy. -/
@[req "REQ-24229-B.3.2.6-001" "REQ-24229-B.3.2.7-001" "REQ-24229-O.3.2.6-001"]
def appliesSharing (supported pcc policy : Bool) : Bool := supported && pcc && policy

/-! ## UICC (annex C) -/

/-- The identities derived from a USIM when there is no ISIM. -/
structure DerivedIdentities where
  privateId : String
  temporaryPublicId : String
  homeDomain : String
  deriving DecidableEq, Repr

/-- They are derived anew at every UICC change and discarded when it is removed. -/
@[req "REQ-24229-C.2-001" "REQ-24229-C.2-002" "REQ-24229-C.2-003"]
def deriveIdentities (imsi domain : String) : DerivedIdentities :=
  { privateId := imsi ++ "@" ++ domain, temporaryPublicId := "sip:" ++ imsi ++ "@" ++ domain,
    homeDomain := domain }

@[req "REQ-24229-C.2-005"]
def onUiccChange (imsi : Option String) (domain : String) : Option DerivedIdentities :=
  imsi.map (deriveIdentities · domain)

theorem removed_discards (d : String) : onUiccChange none d = none := rfl

/-- IARIs of the UICC applications are added to those of the ME at registration, and the
requests of UICC applications are sent with the header fields the procedures need. -/
@[req "REQ-24229-C.3A-001"]
def registeredIaris (uicc me : List String) : List String := (uicc ++ me).eraseDups

/-- A change of EFUICCIARI reregisters; other changes wait for a network or user initiated
deregistration. -/
def reactsToEfChange (efUiccIari : Bool) : Bool := efUiccIari

/-- Once the network-triggered activation has finished, the bearer procedures run again and,
with a P-CSCF, the UE registers. -/
theorem reactivate_registers (media : List Nat) :
    (reactivate false true true media).2 = true := rfl

/-- Method IV: the P-CSCF is sought in the home network, the UE roams and the management object
has the list. -/
@[req "REQ-24229-B.2.2.1-016"]
theorem discoveryMethod_methodIV (f : DiscoveryFacts) (h : f.homeSought = true)
    (r : f.roaming = true) (p : f.moPresent = true) (l : f.moHasList = true) :
    discoveryMethod f = .methodIV := by
  simp [discoveryMethod, h, r, p, l]

/-- Without an ISIM the private and temporary public user identities are derived from the
IMSI. -/
@[req "REQ-24229-5.1.1.1A-003" "REQ-24229-5.1.1.1A-004"]
def identitiesWithoutIsim (imsi domain : String) : DerivedIdentities :=
  deriveIdentities imsi domain

/-- In the VPLMN the roaming exempt node of the USIM file is used instead of the one of the
management object, whatever the latter contains. -/
@[req "REQ-24229-B.3.1.5-004" "REQ-24229-B.3.1.5-007"]
theorem file_roaming_node_wins (c : ExemptConfig) (l m m' : List String)
    (h : c.fileRoaming = some l) (loc : DataOffLocation) :
    exemptServices { c with moRoaming := some m } loc =
        exemptServices { c with moRoaming := some m' } loc ∧
      ∀ x ∈ l, x ∈ exemptServices { c with moRoaming := some m } .visited := by
  refine ⟨by cases loc <;> simp [exemptServices, h], fun x hx => ?_⟩
  simp [exemptServices, h, hx]

end FiveGLean.TS24229
