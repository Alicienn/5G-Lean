/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24229.AnnexGprs
import FiveGLean.TS24229.Sip

/-!
# TS 24.229 annex L: EPS access

The EPS bearer for SIP signalling and media, emergency numbers, data off, restricted local
operator services (RLOS) at the UE, P-CSCF and S-CSCF, resource and priority sharing and
paging policy differentiation. The procedures shared with GPRS (annex B) are reused.
-/

namespace FiveGLean.TS24229

open FiveGLean.Spec

/-! ## The EPS bearer context for SIP signalling (annex L.2.2.1) -/

/-- The policy on the PDN connection of the attach, from the USIM or ISIM file or from the
management object, the files winning. -/
@[req "REQ-24229-L.2.2.1-004" "REQ-24229-L.2.2.1-006" "REQ-24229-L.2.2.1-007"]
def attachPolicy (usimFile isimFile managementObject : Option Bool) : Option Bool :=
  (usimFile.or isimFile).or managementObject

/-- Only a UE that supports the policy takes it from those sources. -/
@[req "REQ-24229-L.2.2.1-003"]
def configuredAttachPolicy (supportsPolicy : Bool)
    (usimFile isimFile managementObject : Option Bool) : Option Bool :=
  if supportsPolicy then attachPolicy usimFile isimFile managementObject else none

theorem attachPolicy_file (v : Bool) (i m : Option Bool) : attachPolicy (some v) i m = some v :=
  rfl

/-- The bearer for SIP signalling is available before IMS and stays active; it gives the UE
what it needs to build an address. -/
@[req "REQ-24229-L.2.2.1-011"]
def epsBearerReady (registered active : Bool) : Bool := !registered || active

/-- How the UE asks for the signalling bearer. -/
structure EpsRequest where
  forSipSignalling : Bool := false
  imCnFlag : Bool := false
  pcscfRequest : Bool := true
  deriving DecidableEq, Repr

/-- Without a default bearer it asks for SIP signalling, with one it sets the flag for a
dedicated bearer; the P-CSCF addresses are requested in the options. -/
@[req "REQ-24229-L.2.2.1-013"]
def epsSignallingRequest (defaultAvailable : Bool) : EpsRequest :=
  if defaultAvailable then { imCnFlag := true } else { forSipSignalling := true }

@[req "REQ-24229-L.2.2.1-016"]
theorem eps_requests_pcscf (d : Bool) : (epsSignallingRequest d).pcscfRequest = true := by
  cases d <;> rfl

/-- The discovery method is chosen as for GPRS. -/
@[req "REQ-24229-L.2.2.1-018" "REQ-24229-L.2.2.1-019"
  "REQ-24229-L.2.2.1-020" "REQ-24229-L.2.2.1-021"]
def epsDiscovery (f : DiscoveryFacts) : GprsDiscovery := discoveryMethod f

@[req "REQ-24229-L.2.2.1-022" "REQ-24229-L.2.2.1-023"]
theorem eps_isim (f : DiscoveryFacts) (h1 : f.homeSought = true) (h2 : f.roaming = true)
    (h3 : f.moHasList = false) (h4 : f.isimHasList = true) : epsDiscovery f = .methodIII :=
  isim_method f h1 h2 h3 h4

def epsUsesDhcp (receivedByMethodII : Bool) : Bool := usesDhcp receivedByMethodII

/-- With all method II P-CSCFs used up, several PDN connections and a bearer that other
applications do not use: a bearer carrying only SIP signalling (never an emergency one) is
released; unless the UE no longer needs the service it discovers a P-CSCF again and registers
anew. -/
@[req "REQ-24229-L.2.2.1-026" "REQ-24229-L.2.2.1-027" "REQ-24229-L.2.2.1-029"]
def epsAllPcscfsUsed (severalPdn inUse onlySignalling emergency serviceNeeded : Bool) :
    List Recovery :=
  if severalPdn && !inUse then
    (if onlySignalling && !emergency then [.releaseSignallingBearer] else []) ++
      (if serviceNeeded then [.rediscover, .initialRegistration] else [])
  else []

@[req "REQ-24229-L.2.2.1-032"]
def epsKeepsPcscfs (sameAddress registered : Bool) (old new : List String) : List String :=
  keepsPcscfs sameAddress registered old new

/-- Whether a roaming UE may move the IMS PDN connection between WLAN and EPS. -/
inductive HandoverPolicy where
  | notInSession
  | allowedInSession
  | never
  deriving DecidableEq, Repr

@[req "REQ-24229-L.2.2.1-034" "REQ-24229-L.2.2.1-036"]
def mayHandover (roaming inSession : Bool) : HandoverPolicy → Bool
  | .never => !roaming
  | .notInSession => !(roaming && inSession)
  | .allowedInSession => true

theorem never_roaming (s : Bool) : mayHandover true s .never = false := rfl

/-- The policy may be configured from the USIM, ISIM or management object; the files win. -/
@[req "REQ-24229-L.2.2.1-038" "REQ-24229-L.2.2.1-039" "REQ-24229-L.2.2.1-040"]
def handoverPolicyFrom (usimFile isimFile managementObject : Option HandoverPolicy) :
    Option HandoverPolicy := (usimFile.or isimFile).or managementObject

/-- Only a UE that supports the policy takes it from those sources. -/
@[req "REQ-24229-L.2.2.1-037"]
def configuredHandoverPolicy (supportsPolicy : Bool)
    (usimFile isimFile managementObject : Option HandoverPolicy) : Option HandoverPolicy :=
  if supportsPolicy then handoverPolicyFrom usimFile isimFile managementObject else none

theorem handoverPolicy_file (v : HandoverPolicy) (i m : Option HandoverPolicy) :
    handoverPolicyFrom (some v) i m = some v := rfl

/-! ## Modification, re-establishment and restoration (annexes L.2.2.1A to L.2.2.1C) -/

/-- A signalling only bearer stays so, and later messages neither set the flag nor ask for a
P-CSCF; what the network sends in these fields is ignored. -/
def epsModifyOptions : ModifyOptions := modifyOptions

@[req "REQ-24229-L.2.2.1A-002" "REQ-24229-L.2.2.1A-004"]
theorem epsModify_silent :
    epsModifyOptions.signallingFlag = false ∧ epsModifyOptions.pcscfRequest = false :=
  ⟨rfl, rfl⟩

/-- How the resources are released after the signalling bearer is lost. -/
inductive EpsRelease where
  | bearerResourceModification
  | pdnDisconnect
  | nothing
  deriving DecidableEq, Repr

@[req "REQ-24229-L.2.2.1B-002" "REQ-24229-L.2.2.1B-003" "REQ-24229-L.2.2.1B-004"]
def releaseAfterLoss (recoveryFailed dedicated onlySipBearers : Bool) : EpsRelease :=
  if !(recoveryFailed && dedicated) then .nothing
  else if onlySipBearers then .pdnDisconnect else .bearerResourceModification

/-- Losing the default bearer of the signalling PDN means a new initial registration once
the P-CSCF address is obtained. -/
@[req "REQ-24229-L.2.2.1B-005"]
def registersAfterLoss (defaultLost bearerAvailable pcscfAcquired : Bool) : Bool :=
  defaultLost && bearerAvailable && pcscfAcquired

@[req "REQ-24229-L.2.2.1C-001" "REQ-24229-L.2.2.1C-002"
  "REQ-24229-L.2.2.1C-003" "REQ-24229-L.2.2.1C-004"]
def epsPcscfFromList (usedMethodII reselection : Bool) (current : String)
    (list : List String) : Option String := pcscfFromList usedMethodII reselection current list

@[req "REQ-24229-L.2.2.1C-007"]
def epsRegistersNow (fromNetworkList ongoingSession : Bool) : Bool :=
  registersNow fromNetworkList ongoingSession

/-- TS 24.301 and TS 36.304 procedures apply unchanged. -/
def epsUnderlyingProcedures : List String := ["TS 24.301", "TS 36.304"]

/-! ## Media bearers (annexes L.2.2.5 and L.2A) -/

/-- A UE configured not to initiate allocation waits for the network. -/
@[req "REQ-24229-L.2.2.5.1A-001"]
def epsMayRequest (configuredNotToInitiate networkSilent : Bool) : Bool :=
  !configuredNotToInitiate || networkSilent

/-- A network activated or modified bearer is tied to the ongoing session by its template. -/
@[req "REQ-24229-L.2.2.5.1B-001"]
def epsCorrelatedSession (templateFlows : List Nat) (sessions : List (Nat × List Nat)) :
    Option Nat := correlatedSession templateFlows sessions

/-- Restricted media are not sent; the policy may come from the files or the management
object, the files winning. -/
def allowedMedia (restricted media : List String) : List String :=
  media.filter fun m => !restricted.contains m

/-- A UE that supports the restriction policy does not send the restricted media. -/
@[req "REQ-24229-L.2.2.5.1D-002"]
def epsAllowedMedia (supportsPolicy : Bool) (restricted media : List String) : List String :=
  if supportsPolicy then allowedMedia restricted media else media

@[req "REQ-24229-L.2.2.5.1D-005" "REQ-24229-L.2.2.5.1D-006" "REQ-24229-L.2.2.5.1D-007"
  "REQ-24229-L.2.2.5.1D-004"]
def epsRestrictionPolicy (usimFile isimFile managementObject : Option (List String)) :
    List String := ((usimFile.or isimFile).or managementObject).getD []

theorem restricted_not_sent (r m : List String) : ∀ x ∈ allowedMedia r m, x ∉ r := by
  intro x hx
  simpa [allowedMedia] using (List.mem_filter.mp hx).2

@[req "REQ-24229-L.2.2.5.2-001" "REQ-24229-L.2.2.5.2-002"
  "REQ-24229-L.2.2.5.2-003" "REQ-24229-L.2.2.5.2-004"]
def epsOnFurtherProvisional (fitsExisting newFlows : Bool) : ContextAction :=
  onFurtherProvisional fitsExisting newFlows

@[req "REQ-24229-L.2.2.5.2-006" "REQ-24229-L.2.2.5.2-007"]
theorem eps_new_flows : epsOnFurtherProvisional false true = .establish := rfl

@[req "REQ-24229-L.2.2.5.2-008" "REQ-24229-L.2.2.5.2-009"]
def epsKeptResources (dialog : Nat) (resources : List (Nat × Nat)) : List (Nat × Nat) :=
  keptResources dialog resources

@[req "REQ-24229-L.2.2.5.3-001"]
def epsMayRetransmit (retransmissions : Nat) : Bool := mayRetransmit retransmissions

@[req "REQ-24229-L.2A.1-001"]
def epsDialogsToReoffer (changed : Bool) (dialogs : List Nat) : List Nat :=
  dialogsToReoffer changed dialogs

def epsAnswersWithoutReserving (offerMeetsRemote preconditions networkInitiated : Bool) :
    Bool := answersWithoutReserving offerMeetsRemote preconditions networkInitiated

/-! ## Emergency service (annex L.2.2.6) -/

/-- Emergency bearers carry signalling and media, after an emergency registration on an
emergency PDN connection. -/
def epsEmergencyContext (coreSupports : Bool) : Option PdpContext :=
  emergencyContext coreSupports

@[req "REQ-24229-L.2.2.6.1-004" "REQ-24229-L.2.2.6.1-005"]
def epsIsVisited (imsiPlmn attachedPlmn : String × String) : Bool :=
  isVisited imsiPlmn attachedPlmn

/-- Which emergency procedure a dialled number starts: from the extended local emergency
number list, or from the ME and USIM numbers. -/
inductive EmergencyProcedure where
  | extendedList
  | categoryValue
  | either
  | none_
  deriving DecidableEq, Repr

@[req "REQ-24229-L.2.2.6.1-007" "REQ-24229-L.2.2.6.1-008" "REQ-24229-L.2.2.6.1-009"]
def emergencyProcedure (inExtendedList inMeOrUsim : Bool) : EmergencyProcedure :=
  if inExtendedList then (if inMeOrUsim then .either else .extendedList)
  else if inMeOrUsim then .categoryValue else .none_

def epsIsEmergencyNumber (me usim local_ : List String) (n : String) : Bool :=
  isEmergencyNumber me usim local_ n

/-- A number that is not in the Extended Local Emergency Number List but is in the ME, the
USIM or the Local Emergency Number List is recognised as an emergency call and handled by the
category value procedures (L.2.2.6.1A). -/
@[req "REQ-24229-L.2.2.6.1-010"]
def categoryValueProcedureApplies (extended me usim local_ : List String) (n : String) : Bool :=
  !extended.contains n && epsIsEmergencyNumber me usim local_ n

def epsOnEmergencyOutcome (status : Nat) : Bool := onEmergencyOutcome status

/-- After a failed INVITE for a UE detectable emergency call the UE performs domain selection
again (TS 23.167 annex H). -/
@[req "REQ-24229-L.2.2.6.1-012"]
def epsReattemptsByDomainSelection (ueDetectable : Bool) (status : Nat) : Bool :=
  ueDetectable && epsOnEmergencyOutcome status

@[req "REQ-24229-L.2.2.6.1A-001" "REQ-24229-L.2.2.6.1A-002"
  "REQ-24229-L.2.2.6.1A-003" "REQ-24229-L.2.2.6.1A-004"]
def epsEmergencyUrnFor (visited : Bool) (types : List String) : String :=
  emergencyUrnFor visited types

@[req "REQ-24229-L.2.2.6.1A-005"]
def epsLocalEmergencyUrn (types : List String) : String := localEmergencyUrn types

/-- The extended list carries the sub-services of the service URN. -/
@[req "REQ-24229-L.2.2.6.1B-001" "REQ-24229-L.2.2.6.1B-002"]
def extendedListUrn (subServices : String) : String :=
  if subServices.isEmpty then "urn:service:sos" else "urn:service:sos." ++ subServices

#guard extendedListUrn "" == "urn:service:sos"
#guard extendedListUrn "police" == "urn:service:sos.police"

/-- Without the eCall support indication and with the circuit switched domain available the
eCall URNs are not sent. -/
@[req "REQ-24229-L.2.2.6.2-001"]
def epsMaySendEcall (indicated csAvailable : Bool) : Bool := indicated || !csAvailable

/-! ## Registration, access information and data off (annex L.3.1) -/

def epsReregisterOnChange (toAnnexRorW : Bool) : Bool := toAnnexRorW

@[req "REQ-24229-L.3.1.0-003"]
def epsRegisteredServices (dataOff : Bool) (exempt services : List String) : List String :=
  registeredServices dataOff exempt services

/-- ANBR support implies RAN-assisted codec adaptation; the network announces it with the
"g.3gpp.anbr" capability. -/
structure AnbrState where
  ueSupports : Bool := false
  ranAdaptation : Bool := false
  networkIndicated : Bool := false
  deriving DecidableEq, Repr

@[req "REQ-24229-L.3.1.0-005"]
def anbrState (supports indicated : Bool) : AnbrState :=
  { ueSupports := supports, ranAdaptation := supports,
    networkIndicated := supports && indicated }

/-- A UE supporting ANBR assumes RAN-assisted codec adaptation in the network when the 200
(OK) response to the REGISTER request carries the g.3gpp.anbr feature-capability
indicator. -/
@[req "REQ-24229-L.3.1.0-006"]
def anbrNetworkAdaptation (supports : Bool) (response : Msg) : Bool :=
  supports && response.code? == some 200 &&
    (response.all "Feature-Caps").any (·.hasParam "+g.3gpp.anbr")

theorem anbr_needs_ran (s i : Bool) (h : (anbrState s i).ueSupports = true) :
    (anbrState s i).ranAdaptation = true := h

@[req "REQ-24229-L.3.1.0-009" "REQ-24229-L.3.1.0-010" "REQ-24229-L.3.1.0-011"]
def epsRegistrationPolicy (usimFile isimFile managementObject : Option Bool) : Option Bool :=
  registrationPolicy usimFile isimFile managementObject

/-- A UE supporting the IMS registration handling policy may be configured with it; a UE
that does not support it has none. -/
@[req "REQ-24229-L.3.1.0-008"]
def epsSupportedRegistrationPolicy (supportsPolicy : Bool)
    (usimFile isimFile managementObject : Option Bool) : Option Bool :=
  if supportsPolicy then epsRegistrationPolicy usimFile isimFile managementObject else none

theorem eps_file_precedence (v : Bool) (i m : Option Bool) :
    epsRegistrationPolicy (some v) i m = some v := rfl

def epsOnNoVoPS (ongoingSession deregisterPolicy : Bool) : VopsReaction :=
  onNoVoPS ongoingSession deregisterPolicy

def epsIncludesAccessInfo (requiredByClause51 : Bool) : Bool := requiredByClause51

/-- A UE performs an initial registration over the SIP signalling bearer when it is in PS
mode 1, or in CS/PS mode 1 and attached for EPS services only, and speech codecs are
available. -/
@[req "REQ-24229-L.3.1.2-002" "REQ-24229-L.3.1.2-003" "REQ-24229-L.3.1.2-004"
  "REQ-24229-L.3.1.2-005"]
def availableForCalls (psMode1 csPsMode1 epsOnly audio codecs restricted : Bool) : Bool :=
  (psMode1 || (csPsMode1 && epsOnly)) && audio && codecs && !restricted

@[req "REQ-24229-L.3.1.2-006"]
theorem restricted_audio_not_available (p m e a c : Bool) :
    availableForCalls p m e a c true = false := by
  simp [availableForCalls]

@[req "REQ-24229-L.3.1.4-005"]
def epsGeneratesOffer (supported required networkInitiated offerInInvite
    reliableSupported : Bool) : Bool :=
  terminatingGeneratesOffer supported required networkInitiated offerInInvite reliableSupported

def epsProgressWithoutResources (supported required networkInitiated offerInInvite
    resourcesAvailable reliableSupported : Bool) : Option EarlyProgress :=
  progressWithoutResources supported required networkInitiated offerInInvite resourcesAvailable
    reliableSupported

/-- An INVITE request with an offer is answered without alerting the user. -/
@[req "REQ-24229-L.3.1.4-001" "REQ-24229-L.3.1.4-002" "REQ-24229-L.3.1.4-003"
  "REQ-24229-L.3.1.4-004"]
theorem eps_progress_answers_offer (reliableSupported : Bool) :
    epsProgressWithoutResources false false true true false reliableSupported =
      some { code := 183, reliable := reliableSupported, alertsUser := false,
             waitsForReservation := false, sdp := .answer } := rfl

/-- An INVITE request without an offer gets the offer of the UE, reliably. -/
@[req "REQ-24229-L.3.1.4-006" "REQ-24229-L.3.1.4-007" "REQ-24229-L.3.1.4-008"]
theorem eps_progress_sends_offer :
    epsProgressWithoutResources false false true false false true =
      some { code := 183, reliable := true, alertsUser := false, waitsForReservation := false,
             sdp := .generatedOffer } := rfl

/-- Over EPS, access to restricted local operator services is allowed too. -/
@[req "REQ-24229-L.3.1.5-009"]
def epsMaySendRequest (dataOff enforcing emergency rlos : Bool) (exempt : List String)
    (service : String) : Bool :=
  maySendRequest dataOff enforcing emergency exempt service || rlos

@[req "REQ-24229-L.3.1.5-001" "REQ-24229-L.3.1.5-002"]
theorem eps_dataOff_only_allowed (enforcing emergency rlos : Bool) (ex : List String)
    (s : String) (h : epsMaySendRequest true enforcing emergency rlos ex s = true) :
    enforcing = true ∨ emergency = true ∨ rlos = true ∨ s ∈ ex := by
  simp only [epsMaySendRequest, Bool.or_eq_true] at h
  rcases h with h | h
  · rcases dataOff_only_allowed enforcing emergency ex s h with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr h))
  · exact .inr (.inr (.inl h))

@[req "REQ-24229-L.3.1.5-008"]
theorem eps_dataOff_emergency_allowed (d e : Bool) (ex : List String) (s : String) :
    maySendRequest d e true ex s = true :=
  dataOff_emergency_allowed d e ex s

@[req "REQ-24229-L.3.1.5-010"]
theorem eps_mo_exempt_applies (c : ExemptConfig) (l : List String) (h : c.moExempt = some l)
    (hf : c.fileExempt = none) :
    exemptServices c .home = l ∧ (c.moRoaming = none → l <+: exemptServices c .visited) :=
  mo_exempt_applies c l h hf

@[req "REQ-24229-L.3.1.5-011"]
theorem eps_mo_roaming_applies (c : ExemptConfig) (l : List String) (h : c.moRoaming = some l)
    (hf : c.fileRoaming = none) : l <:+ exemptServices c .visited :=
  mo_roaming_applies c l h hf

@[req "REQ-24229-L.3.1.5-012"]
theorem eps_file_exempt_applies (c : ExemptConfig) (l : List String)
    (h : c.fileExempt = some l) :
    exemptServices c .home = l ∧
      (c.fileRoaming = none → l <+: exemptServices c .visited) :=
  file_exempt_applies c l h

@[req "REQ-24229-L.3.1.5-013"]
theorem eps_file_roaming_applies (c : ExemptConfig) (l : List String)
    (h : c.fileRoaming = some l) : l <:+ exemptServices c .visited :=
  file_roaming_applies c l h

@[req "REQ-24229-L.3.1.5-003" "REQ-24229-L.3.1.5-006"]
theorem eps_file_exempt_precedence (c : ExemptConfig) (l m : List String)
    (h : c.fileExempt = some l) (loc : DataOffLocation) :
    exemptServices { c with moExempt := some m } loc = exemptServices c loc :=
  file_exempt_precedence c l m h loc

theorem eps_file_roaming_precedence (c : ExemptConfig) (l m : List String)
    (h : c.fileRoaming = some l) (hf : c.fileExempt.isSome) (loc : DataOffLocation) :
    exemptServices { c with moRoaming := some m } loc = exemptServices c loc :=
  file_roaming_precedence c l m h hf loc

@[req "REQ-24229-L.3.1.5-005"]
def epsReleasedOnDataOff (allowed : Nat → Bool) (dialogs : List Nat) : List Nat :=
  releasedOnDataOff allowed dialogs

/-! ## Restricted local operator services at the UE (annex L.3.1.7) -/

/-- The header fields of the RLOS registration. -/
structure RlosRegister where
  unprotected : Bool
  contactRlos : Bool
  bundledAuth : Bool
  requestUri : String := ""
  toUri : String := ""
  fromUri : String := ""
  deriving DecidableEq, Repr

/-- With a UICC the usual registration adds "+g.3gpp.rlos"; without one the UE builds the
home domain from the serving PLMN and uses the unavailable identity. -/
@[req "REQ-24229-L.3.1.7.2-001" "REQ-24229-L.3.1.7.2-002" "REQ-24229-L.3.1.7.2-003"
  "REQ-24229-L.3.1.7.2-006"]
def rlosRegister (hasUicc : Bool) (userUri domain : String) : RlosRegister :=
  if hasUicc then
    { unprotected := true, contactRlos := true, bundledAuth := false,
      requestUri := "sip:" ++ domain, toUri := userUri, fromUri := userUri }
  else
    { unprotected := true, contactRlos := true, bundledAuth := true,
      requestUri := "sip:" ++ domain, toUri := "sip:unavailable@unknown.invalid",
      fromUri := "sip:unavailable@unknown.invalid" }

@[req "REQ-24229-L.3.1.7.2-005" "REQ-24229-L.3.1.7.2-007"]
theorem rlos_anonymous (u d : String) :
    (rlosRegister false u d).toUri = "sip:unavailable@unknown.invalid" ∧
    (rlosRegister false u d).contactRlos = true := ⟨rfl, rfl⟩

/-- What the UE learns from the RLOS registration response. -/
inductive RlosOutcome where
  | sessionPossible
  | establishUnregistered
  | abandon
  deriving DecidableEq, Repr

@[req "REQ-24229-L.3.1.7.2-008" "REQ-24229-L.3.1.7.2-009"]
def onRlosResponse (status : Nat) (fromSCscf : Bool) : RlosOutcome :=
  if status = 200 then .sessionPossible
  else if status = 403 && fromSCscf then .establishUnregistered else .abandon

/-- A session without registration is only allowed after an RLOS registration answered with
403 (Forbidden) by an S-CSCF. -/
@[req "REQ-24229-L.3.1.7.3.2-001"]
def mayStartUnregisteredRlos (initiatedRlosRegistration : Bool) (status : Nat)
    (fromSCscf : Bool) : Bool :=
  initiatedRlosRegistration && status == 403 && fromSCscf

/-- The transport of the RLOS signalling: same address and unprotected port, the advertised
or default SIP port, and the P-CSCF of the registration. -/
@[req "REQ-24229-L.3.1.7.3.2-006"]
def rlosPort (advertised : Option Nat) : Nat := advertised.getD 5060

#guard rlosPort none == 5060

/-- The header fields of an RLOS INVITE request of an unregistered UE. -/
structure RlosInvite where
  requestUri : String
  fromUri : String
  toUri : String
  preferredService : String := "urn:urn-7:3gpp-service.ims.icsi.rlos"
  acceptContactIcsi : String := "urn:urn-7:3gpp-service.ims.icsi.rlos"
  preferredIdentity : String
  sipInstance : Option String := none
  gruu : Bool := false
  route : List String
  deriving DecidableEq, Repr

@[req "REQ-24229-L.3.1.7.3.2-008" "REQ-24229-L.3.1.7.3.2-010" "REQ-24229-L.3.1.7.3.2-016"
  "REQ-24229-L.3.1.7.3.2-018"]
def rlosInvite (registeredIdentity requestUri imeiUri instanceId pcscf : String) : RlosInvite :=
  { requestUri, fromUri := registeredIdentity, toUri := requestUri, preferredIdentity := imeiUri,
    sipInstance := some instanceId, route := [pcscf] }

@[req "REQ-24229-L.3.1.7.3.2-011" "REQ-24229-L.3.1.7.3.2-026" "REQ-24229-L.3.1.7.3.2-027"]
theorem rlosInvite_service (r q i s p : String) :
    (rlosInvite r q i s p).preferredService = "urn:urn-7:3gpp-service.ims.icsi.rlos" ∧
    (rlosInvite r q i s p).route = [p] := ⟨rfl, rfl⟩

@[req "REQ-24229-L.3.1.7.3.2-020"]
theorem rlosInvite_contact (r q i s p : String) : (rlosInvite r q i s p).gruu = false := rfl

/-- Whether a message carries the "P-Access-Network-Info" header field. -/
inductive PaniUse where
  | mandatory
  | optional
  | excluded
  deriving DecidableEq, Repr

/-- All requests and responses carry it, except CANCEL; in the ACK request it is optional. -/
@[req "REQ-24229-L.3.1.7.3.2-013" "REQ-24229-L.3.1.7.3.2-014"]
def rlosAccessInfo (isCancel isAck : Bool) : PaniUse :=
  if isCancel then .excluded else if isAck then .optional else .mandatory

/-- The Via carries the address and unprotected port, with "rport" for UDP. -/
def rlosViaRport (udp : Bool) : Bool := udp

/-- The Geolocation is given only when known, with routing allowed. -/
@[req "REQ-24229-L.3.1.7.3.2-023" "REQ-24229-L.3.1.7.3.2-024"
  "REQ-24229-L.3.1.7.3.2-025"]
def rlosGeolocation (location : Option String) : List (String × String) :=
  match location with
  | some l => [("Geolocation", l), ("Geolocation-Routing", "yes")]
  | none => []

theorem rlos_no_location : rlosGeolocation none = [] := rfl

/-- A transaction timeout may be handled as timer F; a NAT found in the response keeps TCP
open or starts keep-alives. -/
@[req "REQ-24229-L.3.1.7.3.2-030"]
def rlosKeepAlive (detectedNotBehindNat : Bool) (keepValue : Option Nat) : Option Nat :=
  if detectedNotBehindNat then none else keepValue

/-- A registered UE uses the dummy MSISDN as Request-URI and To, with the RLOS service. -/
@[req "REQ-24229-L.3.1.7.3.3-003" "REQ-24229-L.3.1.7.3.3-004"]
def rlosRegisteredInvite (dummyMsisdn identity : String) : RlosInvite :=
  { requestUri := dummyMsisdn, fromUri := identity, toUri := dummyMsisdn,
    preferredService := "urn:urn-7:3gpp-service.ims.icsi.rlos",
    preferredIdentity := identity, route := [] }

@[req "REQ-24229-L.3.1.7.3.3-005"]
theorem rlosRegistered_accept (d i : String) :
    (rlosRegisteredInvite d i).acceptContactIcsi = "urn:urn-7:3gpp-service.ims.icsi.rlos" := rfl

/-! ## P-CSCF (annex L.3.2) -/

/-- A P-CSCF handling emergency requests takes the network of the originating user from the
Rx interface or from P-Access-Network-Info. -/
@[req "REQ-24229-L.3.2.1-002" "REQ-24229-L.3.2.1-003"]
def epsOriginatingPlmn (handlesEmergency : Bool) (fromRx fromPani : Option (String × String)) :
    Option (String × String) :=
  if handlesEmergency then fromRx.or fromPani else none

@[req "REQ-24229-L.3.2.3-001"]
def epsEmergencyBearerCheck (emergencyConnection emergencyRegister : Bool) : Option Nat :=
  emergencyBearerCheck emergencyConnection emergencyRegister

/-- Paging policy differentiation marks the packets of audio requests. `offerHasAudio` is
`none` when the request has no SDP offer. -/
@[req "REQ-24229-L.3.2.4-001" "REQ-24229-L.3.2.4-002" "REQ-24229-L.3.2.4-003"
  "REQ-24229-U.3.2.4-001"]
def marksPackets (supports policy : Bool) (offerHasAudio : Option Bool)
    (featureHint telephony : Bool) : Bool :=
  supports && policy &&
    match offerHasAudio with
    | some audio => audio && telephony
    | none => featureHint

/-- What the P-CSCF marks for an identified request. -/
inductive MarkingStep where
  | markInvitePackets
  | turnOnBeforeInvite
  | mayTurnOnBeforeInvite
  deriving DecidableEq, Repr

/-- Over an unreliable transport the packets with the INVITE request are marked; over a new
reliable connection the marking is turned on before the INVITE request is sent. -/
@[req "REQ-24229-L.3.2.4-005" "REQ-24229-L.3.2.4-006"]
def markingStep (unreliable newConnection : Bool) : MarkingStep :=
  if unreliable then .markInvitePackets
  else if newConnection then .turnOnBeforeInvite
  else .mayTurnOnBeforeInvite

/-! ### Resource sharing (annex L.3.2.6) -/

@[req "REQ-24229-L.3.2.6.1-001"]
def epsResourceShareRegister (pcc supports : Bool) : Option String :=
  if pcc && supports then some "supported" else none

/-- The sharing rules of a message and the sharing key that identifies them. -/
structure SharingStore where
  rules : List (Nat × String) := []
  active : Bool := true
  deriving DecidableEq, Repr

/-- A Resource-Share header field with its value and "origin" header field parameter. -/
def resourceShare (value : String) (origin : Option String) : Header :=
  { name := "Resource-Share", value, params := origin.toList.map (pv "origin") }

/-- The header field has this value and this "origin". -/
def shareIs (share : Option Header) (value origin : String) : Bool :=
  share.any fun h => h.value == value && h.paramValue? "origin" == some origin

/-- The rule is stored under its sharing key. -/
def storeRule (key : Nat) (rule : String) (s : SharingStore) : SharingStore :=
  { s with rules := s.rules ++ [(key, rule)] }

/-- UE-originating case: the first response to the initial INVITE request, with the SDP
answer. -/
def onOriginatingShare (supports localConfig : Bool) (share : Option Header) (key : Nat)
    (rule : String) (s : SharingStore) : SharingStore :=
  if !supports then s
  else if shareIs share "media-sharing" "session-initiator" then storeRule key rule s
  else if shareIs share "no-media-sharing" "session-initiator" then { s with active := false }
  else if share.isNone && localConfig then storeRule key rule s
  else s

/-- UE-terminating case: the header field of the initial INVITE request. Local policy says
whether resources are reserved on this SDP. -/
def onTerminatingInviteShare (supports reservationRequired localConfig : Bool)
    (share : Option Header) (key : Nat) (rule : String) (s : SharingStore) : SharingStore :=
  if !supports then s
  else if shareIs share "media-sharing" "session-receiver" then
    if reservationRequired then storeRule key rule s else s
  else if shareIs share "no-media-sharing" "session-receiver" then { s with active := false }
  else if share.isNone && localConfig then storeRule key rule s
  else s

/-- UE-terminating case: the PRACK or ACK request that carries the SDP answer. -/
def onTerminatingAckShare (supports localConfig : Bool) (share : Option Header) (key : Nat)
    (rule : String) (s : SharingStore) : SharingStore :=
  if !supports then s
  else if shareIs share "media-sharing" "session-receiver" then storeRule key rule s
  else if share.any (·.value == "no-media-sharing") then { s with active := false }
  else if share.isNone && localConfig then storeRule key rule s
  else s

@[req "REQ-24229-L.3.2.6.2-001"]
theorem originating_stores (l : Bool) (k : Nat) (r : String) (s : SharingStore) :
    onOriginatingShare true l (some (resourceShare "media-sharing" (some "session-initiator")))
      k r s = storeRule k r s := rfl

@[req "REQ-24229-L.3.2.6.2-002"]
theorem originating_stops (l : Bool) (k : Nat) (r : String) (s : SharingStore) :
    (onOriginatingShare true l
      (some (resourceShare "no-media-sharing" (some "session-initiator"))) k r s).active =
      false := rfl

@[req "REQ-24229-L.3.2.6.2-003"]
theorem originating_local (k : Nat) (r : String) (s : SharingStore) :
    onOriginatingShare true true none k r s = storeRule k r s := rfl

@[req "REQ-24229-L.3.2.6.3.1-001" "REQ-24229-L.3.2.6.3.1-002" "REQ-24229-L.3.2.6.3.1-005"]
theorem terminating_stores (l : Bool) (k : Nat) (r : String) (s : SharingStore) :
    onTerminatingInviteShare true true l
      (some (resourceShare "media-sharing" (some "session-receiver"))) k r s =
      storeRule k r s := rfl

@[req "REQ-24229-L.3.2.6.3.1-007"]
theorem terminating_stops (p l : Bool) (k : Nat) (r : String) (s : SharingStore) :
    (onTerminatingInviteShare true p l
      (some (resourceShare "no-media-sharing" (some "session-receiver"))) k r s).active =
      false := rfl

@[req "REQ-24229-L.3.2.6.3.1-008"]
theorem terminating_local (p : Bool) (k : Nat) (r : String) (s : SharingStore) :
    onTerminatingInviteShare true p true none k r s = storeRule k r s := rfl

@[req "REQ-24229-L.3.2.6.3.2-006"]
theorem ack_stores (l : Bool) (k : Nat) (r : String) (s : SharingStore) :
    onTerminatingAckShare true l
      (some (resourceShare "media-sharing" (some "session-receiver"))) k r s =
      storeRule k r s := rfl

@[req "REQ-24229-L.3.2.6.3.2-008"]
theorem ack_stops (l : Bool) (origin : Option String) (k : Nat) (r : String)
    (s : SharingStore) :
    (onTerminatingAckShare true l (some (resourceShare "no-media-sharing" origin)) k r
      s).active = false := by
  cases origin <;> rfl

@[req "REQ-24229-L.3.2.6.3.2-009"]
theorem ack_local (k : Nat) (r : String) (s : SharingStore) :
    onTerminatingAckShare true true none k r s = storeRule k r s := rfl

/-- Temporary rules use keys no other stream of the UE uses. -/
@[req "REQ-24229-L.3.2.6.3.2-002"]
def freshSharingKey (used : List Nat) : Nat := used.foldl max 0 + 1

@[req "REQ-24229-L.3.2.6.3.2-003"]
def temporaryRule (used : List Nat) (direction : String) : Nat × String :=
  (freshSharingKey used, direction)

/-- A conflict between the served UE and the instructions received over Rx stops the
resource sharing for all media streams of the session. -/
@[req "REQ-24229-L.3.2.6.4-002"]
def onSharingConflict (conflict : Bool) (s : SharingStore) : SharingStore :=
  if conflict then { rules := [], active := false } else s

@[req "REQ-24229-L.3.2.6.5-001"]
def epsUpdateSharing (s : SharingStore) (update : Option (List (Nat × String))) : SharingStore :=
  { s with rules := update.getD s.rules }

/-! ### Priority sharing and RLOS (annexes L.3.2.7 to L.3.2.9) -/

@[req "REQ-24229-L.3.2.7.1-002"]
def removePriorityShare (supports : Bool) (headers : List String) : List String :=
  if supports then headers.filter (· != "Priority-Share") else headers

@[req "REQ-24229-L.3.2.7.2-001"]
def priorityShareCapability (supports policy : Bool) : Option String :=
  if supports && policy then some "g.3gpp.priority-share" else none

/-- With operator policy, priority sharing follows the value of the Priority-Share header
field of the request or response. -/
@[req "REQ-24229-L.3.2.7.3-001" "REQ-24229-L.3.2.7.4-001"
  "REQ-24229-L.3.2.7.4-002"]
def priorityShareValue (m : Msg) (policy : Bool) : Option String :=
  if policy then (m.header? "Priority-Share").map (·.value) else none

/-- How the P-CSCF handles an RLOS REGISTER request. -/
inductive RlosRegisterHandling where
  | reject403
  /-- The request with the Route header field of the preconfigured S-CSCF, which it is
  forwarded to. -/
  | forwardToPreconfigured (scscfUri : String) (request : Msg)
  | normal
  deriving DecidableEq, Repr

@[req "REQ-24229-L.3.2.8.2-003"]
def rlosRegisterAtPcscf (rlosAllowed roamingAgreement : Bool) (scscfOrigUri : String)
    (m : Msg) : RlosRegisterHandling :=
  if !rlosAllowed then .reject403
  else if roamingAgreement then .normal
  else .forwardToPreconfigured scscfOrigUri
    { m with headers := hdr "Route" scscfOrigUri :: m.headers }

/-- The temporary unauthenticated subscriber record. -/
structure UnauthenticatedRecord where
  identity : String
  contact : String
  /-- The identity asserted for requests received from the UE. -/
  defaultIdentity : String
  scscf : String
  chargingAddresses : List String
  deriving DecidableEq, Repr

/-- A 403 (Forbidden) response to a REGISTER request with "+g.3gpp.rlos" creates the
record. -/
@[req "REQ-24229-L.3.2.8.2-004" "REQ-24229-L.3.2.8.2-005"
  "REQ-24229-L.3.2.8.2-006" "REQ-24229-L.3.2.8.2-007"]
def rlosRecordOn (status : Nat) (contactHadRlos : Bool) (identity contact scscf : String)
    (charging : List String) : Option UnauthenticatedRecord :=
  if status = 403 && contactHadRlos then
    some { identity, contact, defaultIdentity := identity, scscf,
           chargingAddresses := charging }
  else none

@[req "REQ-24229-L.3.2.8.2-008"]
theorem record_keeps_charging (i a s : String) (c : List String) :
    (rlosRecordOn 403 true i a s c).map (·.chargingAddresses) = some c := rfl

/-- A P-CSCF supporting RLOS accepts unprotected requests on the advertised address, on the
advertised port or the SIP default port. -/
@[req "REQ-24229-L.3.2.8.3.1-001"]
def acceptsRlosRequest (supportsRlos : Bool) (advertisedIp : String) (advertisedPort : Nat)
    (ip : String) (port : Nat) : Bool :=
  supportsRlos && ip == advertisedIp && (port == advertisedPort || port == 5060)

/-- A request is for RLOS when the Request-URI has the dummy MSISDN or an RLOS dial string
and the request carries the RLOS service. -/
@[req "REQ-24229-L.3.2.8.3.2-002"]
def indicatesRlos (dummyOrDialString : String → Bool) (m : Msg) : Bool :=
  (match m.start with
    | .request _ uri => dummyOrDialString uri
    | .response _ => false) &&
    m.hasValue "P-Preferred-Service" "urn:urn-7:3gpp-service.ims.icsi.rlos"

/-- The value of an empty "keep" parameter of a Via header field tells that keep-alives are
accepted. -/
def addKeepValue (value : String) (h : Header) : Header :=
  if h.name == "Via" && h.hasParam "keep" then
    { h with params := h.params.map fun p =>
        if p.name == "keep" then { p with value := some value } else p }
  else h

/-- An RLOS request of an unregistered user with a stored record goes to the S-CSCF of the
record, with the identity of the record asserted and, behind a NAT, keep-alives accepted. -/
@[req "REQ-24229-L.3.2.8.3.2-003" "REQ-24229-L.3.2.8.3.2-008" "REQ-24229-L.3.2.8.3.2-009"]
def forwardRlosRequest (r : UnauthenticatedRecord) (behindNat : Bool) (keepValue : String)
    (m : Msg) : Msg :=
  let headers := hdr "Route" r.scscf :: m.headers ++ [hdr "P-Asserted-Identity" r.identity]
  { m with headers := if behindNat then headers.map (addKeepValue keepValue) else headers }

def registeredRlosProcedure : String := "5.2.6"

/-- A P-CSCF configured to indicate ANBR support adds the g.3gpp.anbr feature-capability
indicator to the 200 (OK) response to the REGISTER request. -/
@[req "REQ-24229-L.3.2.9-001"]
def indicateAnbr (configured : Bool) (response : Msg) : Msg :=
  if configured && response.code? == some 200 then
    response.add [{ name := "Feature-Caps", value := "*", params := [flag "+g.3gpp.anbr"] }]
  else response

/-! ## S-CSCF (annex L.3.3) -/

/-- The temporary record of an RLOS user at the S-CSCF. -/
structure ScscfRlosRecord where
  identity : String
  registered : Bool
  serviceProfile : String
  validity : Nat
  deriving DecidableEq, Repr

/-- Without GPRS-IMS bundled authentication and without a roaming agreement the identity is
registered, with a default service profile, for an implementation specific time. -/
@[req "REQ-24229-L.3.3.2.2-004"]
def scscfTemporaryRecord (bundledSupported roamingAgreement : Bool) (identity : String)
    (implementationTime : Nat) : Option ScscfRlosRecord :=
  if !bundledSupported && !roamingAgreement then
    some { identity, registered := true, serviceProfile := "default",
           validity := implementationTime }
  else none

/-- Without an Authorization header field the authentication is skipped and the private
identity is derived from the public one. -/
@[req "REQ-24229-L.3.3.2.2-006" "REQ-24229-5.4.1.2.1E-003"]
def derivePrivateIdentity (publicUri : List Char) : List Char :=
  (publicUri.dropWhile (· != ':')).drop 1 |>.takeWhile fun c => c != ':' && c != ';'

#guard derivePrivateIdentity "sip:a@b.net:5060;x=1".toList == "a@b.net".toList

/-- The address or prefix of the Via must still be the one stored at registration; after a
query of the HSS a mismatch is refused. -/
def epsViaAddress (received : Option String) (sentBy : String) : String := received.getD sentBy

@[req "REQ-24229-L.3.3.2.2-012" "REQ-24229-L.3.3.2.2-007"]
def checkRlosAddress (stored : String) (received : Option String) (sentBy fromHss : String) :
    Option Nat :=
  let fromVia := epsViaAddress received sentBy
  if fromVia = stored || fromVia = fromHss then none else some 403

/-- The registration time may be reduced, or refused as too brief. -/
@[req "REQ-24229-L.3.3.2.2-013"]
def rlosExpires (requested minimum maximum : Nat) : Nat × Option (Nat × Nat) :=
  if requested < minimum then (requested, some (423, minimum))
  else (min requested maximum, none)

theorem rlosExpires_bounded (r lo hi : Nat) (h : lo ≤ r) : (rlosExpires r lo hi).1 ≤ hi := by
  have : ¬ r < lo := Nat.not_lt.mpr h
  simp only [rlosExpires, this, ↓reduceIte]
  exact Nat.min_le_right _ _

/-- The Path header field gives the preloaded Route list, kept in order. -/
def epsPreloadedRoute (path : List String) : List String := path

theorem epsPreloadedRoute_order (p : List String) : epsPreloadedRoute p = p := rfl

/-- With a running authentication timer, only a matching Call-ID and response proceed. -/
@[req "REQ-24229-L.3.3.2.2-016" "REQ-24229-L.3.3.2.2-017"]
def challengeProceeds (callId challengeCallId : String) (responseIncluded : Bool) : Bool :=
  callId == challengeCallId && responseIncluded

@[req "REQ-24229-L.3.3.2.2-020" "REQ-24229-L.3.3.2.2-021"]
def challengeFailed (responseIncluded responseMatches : Bool) : Bool :=
  responseIncluded && !responseMatches

/-- The private user identity of the answer is its "username" parameter. -/
def rlosPrivateIdentity (params : List (String × String)) : Option String :=
  params.lookup "username"

@[req "REQ-24229-L.3.3.2.2-019"]
theorem rlosPrivateIdentity_username (u : String) (rest : List (String × String)) :
    rlosPrivateIdentity (("username", u) :: rest) = some u := by
  simp [rlosPrivateIdentity]

/-- The "icid-value" of the REGISTER is stored with the registration. -/
def rlosStoreIcid (stored received : Option String) : Option String := received.or stored

@[req "REQ-24229-L.3.3.2.2-030"]
theorem rlosStoreIcid_received (s : Option String) (i : String) :
    rlosStoreIcid s (some i) = some i := rfl

/-- What the replacement of a registration flow sends: the BYE requests of the dialogs of
the flow with their Reason header field, and a NOTIFY request. -/
structure FlowReplacement where
  byes : List (Nat × Header)
  notifySubscribers : Bool
  deriving DecidableEq, Repr

/-- A new flow replaces the old one: the dialogs of that flow end with 480 and the
registration subscribers are notified; a refresh leaves it intact. -/
@[req "REQ-24229-L.3.3.2.2-022" "REQ-24229-L.3.3.2.2-023" "REQ-24229-L.3.3.2.2-024"]
def epsReplaceFlow (isRefresh : Bool) (dialogs : List Nat) : FlowReplacement :=
  if isRefresh then { byes := [], notifySubscribers := false }
  else
    { byes := dialogs.map fun d => (d, hdr "Reason" "SIP;cause=480"),
      notifySubscribers := true }

def rlosForbidden : Nat × String := (403, "fe")

/-- The initial filter criteria come from the temporary unauthenticated record. -/
def filterCriteriaSource (temporaryRecord : Bool) : String :=
  if temporaryRecord then "temporary-record" else "user-profile"

/-- After the pending activation the bearer procedures run again, then registration. -/
theorem eps_registers_after_loss (avail acquired : Bool) :
    registersAfterLoss true avail acquired = (avail && acquired) := by
  cases avail <;> rfl

/-- The authentication challenge response is the "response" parameter. -/
def rlosChallengeResponse (params : List (String × String)) : Option String :=
  params.lookup "response"

@[req "REQ-24229-L.3.3.2.2-032"]
theorem rlosChallengeResponse_param (r : String) (rest : List (String × String)) :
    rlosChallengeResponse (("response", r) :: rest) = some r := by
  simp [rlosChallengeResponse]

/-- The policy can come from the ISIM file. -/
@[req "REQ-24229-L.2.2.1-005"]
theorem attachPolicy_isim (v : Bool) (mo : Option Bool) :
    attachPolicy none (some v) mo = some v := rfl

/-- A file of the USIM or ISIM takes precedence over the management object. -/
@[req "REQ-24229-L.3.1.0-012"]
theorem epsRegistrationPolicy_file (usim isim mo : Option Bool) (v : Bool)
    (h : (usim.or isim) = some v) : epsRegistrationPolicy usim isim mo = some v := by
  simp [epsRegistrationPolicy, registrationPolicy, h]

/-- The roaming exempt node of the USIM file takes precedence, as for GPRS. -/
@[req "REQ-24229-L.3.1.5-004" "REQ-24229-L.3.1.5-007"]
theorem eps_file_roaming_node_wins (c : ExemptConfig) (l m m' : List String)
    (h : c.fileRoaming = some l) (loc : DataOffLocation) :
    exemptServices { c with moRoaming := some m } loc =
        exemptServices { c with moRoaming := some m' } loc ∧
      ∀ x ∈ l, x ∈ exemptServices { c with moRoaming := some m } .visited :=
  file_roaming_node_wins c l m m' h loc

/-- A further SDP answer that the requested resources cannot accommodate, because of another
QoS or an additional flow, makes the UE request further resources. -/
@[req "REQ-24229-L.2.2.5.2-005"]
theorem eps_further_resources (fitsExisting newFlows : Bool) (h : fitsExisting = false) :
    epsOnFurtherProvisional fitsExisting newFlows =
      if newFlows then .establish else .modify := by
  subst h
  cases newFlows <;> rfl

/-- With no "received" parameter in the Via header field, the "sent-by" address is compared
with the stored UE IP address (and the one from the HSS). -/
@[req "REQ-24229-L.3.3.2.2-009"]
theorem rlos_sent_by_compared (stored hss sentBy : String) :
    checkRlosAddress stored none sentBy hss =
      if sentBy = stored || sentBy = hss then none else some 403 := rfl

/-- The request answering the challenge carries an Authorization header field with the
private user identity of the user in "username". -/
@[req "REQ-24229-5.4.1.2.2-015"]
def carriesPrivateIdentity (privateId : String) (m : Msg) : Bool :=
  (m.header? "Authorization").bind (·.paramValue? "username") == some privateId

end FiveGLean.TS24229
