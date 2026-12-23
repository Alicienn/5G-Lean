/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24229.AnnexEps

/-!
# TS 24.229 annex U: 5GS access

The QoS flow for SIP signalling and media, emergency calls in single and dual registration
mode, registration and data off, and the P-CSCF procedures. What annex U shares with
annexes B and L is reused.
-/

namespace FiveGLean.TS24229

open FiveGLean.Spec

/-! ## The QoS flow for SIP signalling (annex U.2.2.1) -/

/-- A PDU session with its QoS flow for SIP signalling is available before IMS and stays
active while registered. -/
@[req "REQ-24229-U.2.2.1-003"]
def fiveGsFlowReady (registered active : Bool) : Bool := epsBearerReady registered active

/-- A service needing session continuity uses SSC mode 1; the request sets the IM CN
subsystem signalling flag and asks for a P-CSCF address. -/
structure PduRequest where
  sscMode : Option Nat
  imCnFlag : Bool
  pcscfRequest : Bool
  deriving DecidableEq, Repr

@[req "REQ-24229-U.2.2.1-005" "REQ-24229-U.2.2.1-006" "REQ-24229-U.2.2.1-008"]
def fiveGsPduRequest (continuityNeeded sipSignallingFlow : Bool) : PduRequest :=
  { sscMode := if continuityNeeded then some 1 else none
    imCnFlag := sipSignallingFlow
    pcscfRequest := true }

theorem continuity_is_ssc1 (s : Bool) : (fiveGsPduRequest true s).sscMode = some 1 := rfl

/-- The received P-CSCF list is ordered by preference and the discovery method is chosen as
for GPRS. -/
@[req "REQ-24229-U.2.2.1-010" "REQ-24229-U.2.2.1-011" "REQ-24229-U.2.2.1-012"]
def fiveGsDiscovery (f : DiscoveryFacts) : GprsDiscovery := discoveryMethod f

@[req "REQ-24229-U.2.2.1-013" "REQ-24229-U.2.2.1-014"
  "REQ-24229-U.2.2.1-015"]
theorem fiveGs_isim (f : DiscoveryFacts) (h1 : f.homeSought = true) (h2 : f.roaming = true)
    (h3 : f.moHasList = false) (h4 : f.isimHasList = true) : fiveGsDiscovery f = .methodIII :=
  isim_method f h1 h2 h3 h4

def fiveGsUsesDhcp (receivedByMethodII : Bool) : Bool := usesDhcp receivedByMethodII

/-- With all method II P-CSCFs used up the signalling only PDU session is released (never an
emergency one) and the UE discovers and registers anew. -/
@[req "REQ-24229-U.2.2.1-018" "REQ-24229-U.2.2.1-019" "REQ-24229-U.2.2.1-021"]
def fiveGsAllPcscfsUsed (inUse emergency serviceNeeded : Bool) : List Recovery :=
  if inUse then []
  else (if !emergency then [.releaseSignallingBearer] else []) ++
    (if serviceNeeded then [.rediscover, .initialRegistration] else [])

@[req "REQ-24229-U.2.2.1-024"]
def fiveGsKeepsPcscfs (sameAddress registered : Bool) (old new : List String) : List String :=
  keepsPcscfs sameAddress registered old new

/-- A roaming UE in a session hands the IMS session over only as the policy allows; the
policy is read for PDU sessions and PDN connections, the files winning. -/
@[req "REQ-24229-U.2.2.1-026" "REQ-24229-U.2.2.1-027" "REQ-24229-U.2.2.1-028"]
def fiveGsPduHandoverPolicy (usimFile isimFile mo : Option HandoverPolicy) :
    Option HandoverPolicy := handoverPolicyFrom usimFile isimFile mo

@[req "REQ-24229-U.2.2.1-029" "REQ-24229-U.2.2.1-030"
  "REQ-24229-U.2.2.1-031"]
def fiveGsPdnHandoverPolicy (usimFile isimFile mo : Option HandoverPolicy) :
    Option HandoverPolicy := handoverPolicyFrom usimFile isimFile mo

/-- Only a UE that supports the policy takes it from those sources. -/
@[req "REQ-24229-U.2.2.1-025"]
def fiveGsConfiguredHandoverPolicy (supportsPolicy : Bool)
    (usimFile isimFile mo : Option HandoverPolicy) : Option HandoverPolicy :=
  if supportsPolicy then handoverPolicyFrom usimFile isimFile mo else none

theorem fiveGs_handover_file (v : HandoverPolicy) (i m : Option HandoverPolicy) :
    fiveGsPduHandoverPolicy (some v) i m = some v ∧
    fiveGsPdnHandoverPolicy (some v) i m = some v := ⟨rfl, rfl⟩

/-! ## Modification, re-establishment and restoration (annexes U.2.2.1A to U.2.2.4) -/

/-- Once the QoS flow for SIP signalling is established, a later PDU SESSION MODIFICATION
REQUEST for that DNN neither sets the IM CN subsystem signalling flag nor asks for a
P-CSCF address. -/
@[req "REQ-24229-U.2.2.1A-002" "REQ-24229-U.2.2.1A-004"]
def fiveGsModificationRequest (signallingFlowEstablished : Bool) (wanted : ModifyOptions) :
    ModifyOptions :=
  if signallingFlowEstablished then { signallingFlag := false, pcscfRequest := false }
  else wanted

/-- How the resources of the SIP sessions are released. -/
inductive FiveGsRelease where
  /-- PDU SESSION MODIFICATION REQUEST. -/
  | pduSessionModificationRequest
  /-- PDU SESSION RELEASE REQUEST. -/
  | pduSessionReleaseRequest
  | none
  deriving DecidableEq, Repr

/-- The QoS flow for SIP signalling could not be restored: if it was not the one of the
default QoS rule, the resources of the SIP sessions are released. -/
@[req "REQ-24229-U.2.2.1B-002"]
def fiveGsReleaseAfterLoss (recoveryFailed notDefaultFlow onlySipFlows : Bool) :
    FiveGsRelease :=
  if !(recoveryFailed && notDefaultFlow) then .none
  else if onlySipFlows then .pduSessionReleaseRequest else .pduSessionModificationRequest

@[req "REQ-24229-U.2.2.1B-005"]
def fiveGsRegistersAfterLoss (defaultLost flowAvailable pcscfAcquired : Bool) : Bool :=
  defaultLost && flowAvailable && pcscfAcquired

@[req "REQ-24229-U.2.2.1C-001" "REQ-24229-U.2.2.1C-002"
  "REQ-24229-U.2.2.1C-003" "REQ-24229-U.2.2.1C-004"]
def fiveGsPcscfFromList (usedMethodII reselection : Bool) (current : String)
    (list : List String) : Option String := pcscfFromList usedMethodII reselection current list

@[req "REQ-24229-U.2.2.1C-007"]
def fiveGsRegistersNow (fromNetworkList ongoingSession : Bool) : Bool :=
  registersNow fromNetworkList ongoingSession

/-- TS 24.501, TS 38.304 and TS 36.304 procedures apply. -/
def fiveGsUnderlyingProcedures : List String := ["TS 24.501", "TS 38.304", "TS 36.304"]

/-! ## Media QoS flows (annexes U.2.2.5 and U.2A) -/

@[req "REQ-24229-U.2.2.5.1A-001"]
def fiveGsMayRequest (configuredNotToInitiate networkSilent : Bool) : Bool :=
  epsMayRequest configuredNotToInitiate networkSilent

@[req "REQ-24229-U.2.2.5.1B-001"]
def fiveGsCorrelatedSession (templateFlows : List Nat) (sessions : List (Nat × List Nat)) :
    Option Nat := correlatedSession templateFlows sessions

@[req "REQ-24229-U.2.2.5.1D-002"]
def fiveGsAllowedMedia (supportsPolicy : Bool) (restricted media : List String) :
    List String := epsAllowedMedia supportsPolicy restricted media

@[req "REQ-24229-U.2.2.5.1D-005" "REQ-24229-U.2.2.5.1D-006" "REQ-24229-U.2.2.5.1D-007"
  "REQ-24229-U.2.2.5.1D-004"]
def fiveGsRestrictionPolicy (usimFile isimFile mo : Option (List String)) : List String :=
  epsRestrictionPolicy usimFile isimFile mo

@[req "REQ-24229-U.2.2.5.2-001" "REQ-24229-U.2.2.5.2-002"
  "REQ-24229-U.2.2.5.2-003" "REQ-24229-U.2.2.5.2-004"]
def fiveGsOnFurtherProvisional (fitsExisting newFlows : Bool) : ContextAction :=
  onFurtherProvisional fitsExisting newFlows

@[req "REQ-24229-U.2.2.5.2-006" "REQ-24229-U.2.2.5.2-007"]
theorem fiveGs_new_flows : fiveGsOnFurtherProvisional false true = .establish := rfl

@[req "REQ-24229-U.2.2.5.2-008" "REQ-24229-U.2.2.5.2-009"]
def fiveGsKeptResources (dialog : Nat) (resources : List (Nat × Nat)) : List (Nat × Nat) :=
  keptResources dialog resources

@[req "REQ-24229-U.2.2.5.3-001"]
def fiveGsMayRetransmit (retransmissions : Nat) : Bool := mayRetransmit retransmissions

@[req "REQ-24229-U.2A.1-001"]
def fiveGsDialogsToReoffer (changed : Bool) (dialogs : List Nat) : List Nat :=
  dialogsToReoffer changed dialogs

def fiveGsAnswersWithoutReserving (meetsRemote preconditions networkInitiated : Bool) : Bool :=
  answersWithoutReserving meetsRemote preconditions networkInitiated

/-! ## Emergency service (annex U.2.2.6) -/

def fiveGsEmergencySession (coreSupports : Bool) : Option PdpContext :=
  emergencyContext coreSupports

@[req "REQ-24229-U.2.2.6.1-004" "REQ-24229-U.2.2.6.1-005"]
def fiveGsVisitedPlmn (imsiPlmn attachedPlmn : String × String) : Bool :=
  isVisited imsiPlmn attachedPlmn

/-- In SNPN access mode the UE is visited when the attached SNPN is not the selected entry;
with a PLMN subscription it is always visited. -/
@[req "REQ-24229-U.2.2.6.1-006" "REQ-24229-U.2.2.6.1-007"
  "REQ-24229-U.2.2.6.1-008"]
def fiveGsVisitedSnpn (plmnSubscription : Bool) (selected attached : String) : Bool :=
  plmnSubscription || selected != attached

theorem snpn_home (s : String) : fiveGsVisitedSnpn false s s = false := by
  simp [fiveGsVisitedSnpn]

@[req "REQ-24229-U.2.2.6.1-009" "REQ-24229-U.2.2.6.1-010"
  "REQ-24229-U.2.2.6.1-011"]
def fiveGsEmergencyProcedure (inExtendedList inMeOrUsim : Bool) : EmergencyProcedure :=
  emergencyProcedure inExtendedList inMeOrUsim

@[req "REQ-24229-U.2.2.6.1-012"]
def fiveGsIsEmergencyNumber (me usim local_ : List String) (n : String) : Bool :=
  isEmergencyNumber me usim local_ n

@[req "REQ-24229-U.2.2.6.1-015"]
def fiveGsOnEmergencyOutcome (status : Nat) : Bool := onEmergencyOutcome status

@[req "REQ-24229-U.2.2.6.1A-001" "REQ-24229-U.2.2.6.1A-002"
  "REQ-24229-U.2.2.6.1A-003" "REQ-24229-U.2.2.6.1A-004"]
def fiveGsEmergencyUrnFor (visited : Bool) (types : List String) : String :=
  emergencyUrnFor visited types

@[req "REQ-24229-U.2.2.6.1A-005"]
def fiveGsLocalEmergencyUrn (types : List String) : String := localEmergencyUrn types

@[req "REQ-24229-U.2.2.6.1B-001" "REQ-24229-U.2.2.6.1B-002"]
def fiveGsExtendedListUrn (subServices : String) : String := extendedListUrn subServices

@[req "REQ-24229-U.2.2.6.2-001"]
def fiveGsMaySendEcall (indicated csAvailable : Bool) : Bool :=
  epsMaySendEcall indicated csAvailable

/-! ### Single registration mode (annex U.2.2.6.4) -/

/-- The radio access technologies of 5GCN. -/
inductive Rat where
  | nr
  | eutra
  deriving DecidableEq, Repr

def Rat.other : Rat → Rat
  | .nr => .eutra
  | .eutra => .nr

/-- What the emergency services indicators (EMC or EMF) offer. -/
structure Offered where
  onNr : Bool := false
  onEutra : Bool := false
  deriving DecidableEq, Repr

def Offered.on (o : Offered) : Rat → Bool
  | .nr => o.onNr
  | .eutra => o.onEutra

/-- What the UE does to place an emergency call. -/
inductive EmergencyPath where
  | emergencySession (rat : Rat)
  | fallback (rat : Rat)
  | selectEpc
  | disableN1SelectEpc
  deriving DecidableEq, Repr

/-- The facts of a UE registered to 5GS when an emergency call is recognised. -/
structure EmergencyFacts where
  cell : Rat
  emc : Offered := {}
  emf : Offered := {}
  esfbSupported : Bool := false
  esfbAvailable : Bool := false
  capableOfRat : Bool := true
  deriving DecidableEq, Repr

/-- Single registration mode: a supported emergency session on the serving radio is used;
else fallback when supported and available, else fallback towards the radio the EMF names,
else EPC with the N1 mode disabled. -/
@[req "REQ-24229-U.2.2.6.4-040" "REQ-24229-U.2.2.6.4-020" "REQ-24229-U.2.2.6.4-008"
  "REQ-24229-U.2.2.6.4-028"]
def singleRegistrationPath (f : EmergencyFacts) : EmergencyPath :=
  if f.emc.on f.cell then .emergencySession f.cell
  else if f.esfbSupported && f.esfbAvailable then .fallback f.cell
  else if f.esfbSupported && f.emf.on f.cell.other && f.capableOfRat then .fallback f.cell.other
  else .disableN1SelectEpc

@[req "REQ-24229-U.2.2.6.4-001" "REQ-24229-U.2.2.6.4-012"
  "REQ-24229-U.2.2.6.4-021" "REQ-24229-U.2.2.6.4-032"]
theorem fallback_when_available (f : EmergencyFacts) (h : f.emc.on f.cell = false)
    (hs : f.esfbSupported = true) (ha : f.esfbAvailable = true) :
    singleRegistrationPath f = .fallback f.cell := by
  simp [singleRegistrationPath, h, hs, ha]

/-- A failed fallback is handled as if fallback were not available. -/
@[req "REQ-24229-U.2.2.6.4-002" "REQ-24229-U.2.2.6.4-022"]
def afterFallbackFailure (f : EmergencyFacts) : EmergencyPath :=
  singleRegistrationPath { f with esfbAvailable := false }

@[req "REQ-24229-U.2.2.6.4-004"]
def fallbackCandidates (target : Rat) (cellFound : Bool) : List EmergencyPath :=
  if cellFound then [.fallback target] else [.selectEpc]

@[req "REQ-24229-U.2.2.6.4-024"]
theorem cell_found_keeps_target (r : Rat) : fallbackCandidates r true = [.fallback r] := rfl

/-- Without fallback support the N1 mode is disabled and an EPC cell is selected. -/
theorem no_support_disables_n1 (f : EmergencyFacts) (h : f.emc.on f.cell = false)
    (hs : f.esfbSupported = false) : singleRegistrationPath f = .disableN1SelectEpc := by
  simp [singleRegistrationPath, h, hs]

/-- What the UE does once it has found an E-UTRA cell connected to EPC. -/
inductive EpcEmergencyStep where
  /-- Activate an EPS bearer context for the emergency registration (annex L.2.2.6). -/
  | activateEpsBearerL226
  | none
  deriving DecidableEq, Repr

@[req "REQ-24229-U.2.2.6.4-006" "REQ-24229-U.2.2.6.4-007"
  "REQ-24229-U.2.2.6.4-017" "REQ-24229-U.2.2.6.4-037"]
def onEpcCellFound (cellFound emcBearerSupported : Bool) : EpcEmergencyStep :=
  if cellFound && emcBearerSupported then .activateEpsBearerL226 else .none

/-- With fallback supported only on the other radio, the UE either selects a cell of that
radio connected to 5GCN and falls back there, or selects an E-UTRA cell connected to EPC. -/
@[req "REQ-24229-U.2.2.6.4-041" "REQ-24229-U.2.2.6.4-042" "REQ-24229-U.2.2.6.4-043"
  "REQ-24229-U.2.2.6.4-044"]
def otherRatChoices (cell : Rat) : List EmergencyPath := [.fallback cell.other, .selectEpc]

@[req "REQ-24229-U.2.2.6.4-003"]
theorem nr_cell_choices (f : EmergencyFacts) (hc : f.cell = .nr) (h : f.emc.on .nr = false)
    (ha : f.esfbAvailable = false) (hs : f.esfbSupported = true)
    (he : f.emf.on .eutra = true) (hr : f.capableOfRat = true) :
    singleRegistrationPath f ∈ otherRatChoices .nr ∧
      otherRatChoices .nr = [.fallback .eutra, .selectEpc] := by
  simp [singleRegistrationPath, otherRatChoices, Rat.other, hc, h, ha, hs, he, hr]

@[req "REQ-24229-U.2.2.6.4-023"]
theorem eutra_cell_choices (f : EmergencyFacts) (hc : f.cell = .eutra)
    (h : f.emc.on .eutra = false) (ha : f.esfbAvailable = false) (hs : f.esfbSupported = true)
    (he : f.emf.on .nr = true) (hr : f.capableOfRat = true) :
    singleRegistrationPath f ∈ otherRatChoices .eutra ∧
      otherRatChoices .eutra = [.fallback .nr, .selectEpc] := by
  simp [singleRegistrationPath, otherRatChoices, Rat.other, hc, h, ha, hs, he, hr]

def onNoCellFound : List EmergencyPath := [.selectEpc]

@[req "REQ-24229-U.2.2.6.4-018" "REQ-24229-U.2.2.6.4-038"]
theorem incapable_disables_n1 (f : EmergencyFacts) (h : f.emc.on f.cell = false)
    (ha : f.esfbAvailable = false) (hc : f.capableOfRat = false) :
    singleRegistrationPath f = .disableN1SelectEpc := by
  simp [singleRegistrationPath, h, ha, hc]

@[req "REQ-24229-U.2.2.6.4-009" "REQ-24229-U.2.2.6.4-019"
  "REQ-24229-U.2.2.6.4-029" "REQ-24229-U.2.2.6.4-039"]
theorem epc_bearer_activation : onEpcCellFound true true = .activateEpsBearerL226 := rfl

/-! ### Dual registration mode (annex U.2.2.6.5) -/

/-- Dual registration adds the EPS attach state and its emergency bearer support. -/
structure DualFacts extends EmergencyFacts where
  epsAttached : Bool := false
  epsBearerSupported : Bool := false
  deriving DecidableEq, Repr

/-- With EPS emergency bearers the UE may use annex L.2.2.6 or, when 5GS supports it, an
emergency PDU session; without them it looks for 5GCN emergency services. -/
@[req "REQ-24229-U.2.2.6.5-001" "REQ-24229-U.2.2.6.5-006"]
def dualRegistrationPaths (f : DualFacts) : List EmergencyPath :=
  if f.epsAttached && f.epsBearerSupported then
    if f.emc.on f.cell then [.emergencySession f.cell, .selectEpc] else [.selectEpc]
  else [singleRegistrationPath f.toEmergencyFacts]

theorem dual_fallback (f : DualFacts) (h0 : f.epsBearerSupported = false)
    (h : f.emc.on f.cell = false) (hs : f.esfbSupported = true)
    (ha : f.esfbAvailable = true) : dualRegistrationPaths f = [.fallback f.cell] := by
  simp [dualRegistrationPaths, h0, fallback_when_available f.toEmergencyFacts h hs ha]

theorem dual_no_support (f : DualFacts) (h0 : f.epsBearerSupported = false)
    (h : f.emc.on f.cell = false) (hs : f.esfbSupported = false) :
    dualRegistrationPaths f = [.disableN1SelectEpc] := by
  simp [dualRegistrationPaths, h0, no_support_disables_n1 f.toEmergencyFacts h hs]

@[req "REQ-24229-U.2.2.6.5-018" "REQ-24229-U.2.2.6.5-019" "REQ-24229-U.2.2.6.5-020"]
theorem dual_eps_choice (f : DualFacts) (h1 : f.epsAttached = true)
    (h2 : f.epsBearerSupported = true) (h : f.emc.on f.cell = true) :
    dualRegistrationPaths f = [.emergencySession f.cell, .selectEpc] := by
  simp [dualRegistrationPaths, h1, h2, h]

@[req "REQ-24229-U.2.2.6.5-011" "REQ-24229-U.2.2.6.5-027"]
def searchCell (target : Rat) (capable : Bool) : List EmergencyPath :=
  if capable then [.emergencySession target] else [.selectEpc]

@[req "REQ-24229-U.2.2.6.5-015" "REQ-24229-U.2.2.6.5-031"]
theorem incapable_searches_epc (r : Rat) : searchCell r false = [.selectEpc] := rfl

@[req "REQ-24229-U.2.2.6.5-016" "REQ-24229-U.2.2.6.5-030" "REQ-24229-U.2.2.6.5-032"
  "REQ-24229-U.2.2.6.5-005"]
def dualOnEpcCell (epsBearerSupported : Bool) : EpcEmergencyStep :=
  onEpcCellFound true epsBearerSupported

@[req "REQ-24229-U.2.2.6.5-003" "REQ-24229-U.2.2.6.5-010"]
def dualAfterFailure (f : DualFacts) : List EmergencyPath :=
  dualRegistrationPaths { f with esfbAvailable := false }

@[req "REQ-24229-U.2.2.6.5-008" "REQ-24229-U.2.2.6.5-012" "REQ-24229-U.2.2.6.5-028"]
theorem eutra_or_nr_session (r : Rat) : searchCell r true = [.emergencySession r] := rfl

/-! ## Registration, access information and data off (annex U.3.1) -/

def fiveGsReregisterOnChange (toAnnexRorW : Bool) : Bool := toAnnexRorW

@[req "REQ-24229-U.3.1.0-003"]
def fiveGsRegisteredServices (dataOff : Bool) (exempt services : List String) : List String :=
  registeredServices dataOff exempt services

@[req "REQ-24229-U.3.1.0-005" "REQ-24229-U.3.1.0-006"]
def fiveGsAnbrState (supports indicated : Bool) : AnbrState := anbrState supports indicated

@[req "REQ-24229-U.3.1.0A-003" "REQ-24229-U.3.1.0A-004" "REQ-24229-U.3.1.0A-005"
  "REQ-24229-U.3.1.0A-006"]
def fiveGsRegistrationPolicy (usimFile isimFile mo : Option Bool) : Option Bool :=
  registrationPolicy usimFile isimFile mo

theorem fiveGs_file_precedence (v : Bool) (i m : Option Bool) :
    fiveGsRegistrationPolicy (some v) i m = some v := rfl

def fiveGsOnNoVoPS (ongoingSession deregisterPolicy : Bool) : VopsReaction :=
  onNoVoPS ongoingSession deregisterPolicy

def fiveGsIncludesAccessInfo (requiredByClause51 : Bool) : Bool := requiredByClause51

/-- A media type of the CS domain usable through some IP-CAN: via NR, E-UTRA or, after an EPS
fallback, the EPS; an "audio" type also needs speech codecs and no media type restriction. -/
def fiveGsVoiceMediaUsable (viaNr viaEutra viaEps audio codecs restricted : Bool) : Bool :=
  (viaNr || viaEutra || viaEps) && (!audio || (codecs && !restricted))

@[req "REQ-24229-U.3.1.2-002" "REQ-24229-U.3.1.2-003" "REQ-24229-U.3.1.2-004"]
theorem voiceMedia_any_ipcan (nr eutra eps : Bool)
    (h : fiveGsVoiceMediaUsable nr eutra eps false false false = true) :
    nr = true ∨ eutra = true ∨ eps = true := by
  simp only [fiveGsVoiceMediaUsable, Bool.not_false, Bool.true_or, Bool.and_true,
    Bool.or_eq_true] at h
  exact h.elim (fun h => h.elim .inl fun h => .inr (.inl h)) fun h => .inr (.inr h)

@[req "REQ-24229-U.3.1.2-005" "REQ-24229-U.3.1.2-006" "REQ-24229-U.3.1.2-007"]
theorem voiceMedia_audio (nr eutra eps codecs restricted : Bool)
    (h : fiveGsVoiceMediaUsable nr eutra eps true codecs restricted = true) :
    codecs = true ∧ restricted = false := by
  simp only [fiveGsVoiceMediaUsable, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    Bool.not_eq_eq_eq_not, Bool.not_true] at h
  exact h.2

@[req "REQ-24229-U.3.1.4-005"]
def fiveGsGeneratesOffer (supported required networkInitiated offerInInvite
    reliableSupported : Bool) : Bool :=
  terminatingGeneratesOffer supported required networkInitiated offerInInvite reliableSupported

def fiveGsProgressWithoutResources (supported required networkInitiated offerInInvite
    resourcesAvailable reliableSupported : Bool) : Option EarlyProgress :=
  progressWithoutResources supported required networkInitiated offerInInvite resourcesAvailable
    reliableSupported

/-- An INVITE request with an offer is answered without alerting the user. -/
@[req "REQ-24229-U.3.1.4-001" "REQ-24229-U.3.1.4-002" "REQ-24229-U.3.1.4-003"
  "REQ-24229-U.3.1.4-004"]
theorem fiveGs_progress_answers_offer (reliableSupported : Bool) :
    fiveGsProgressWithoutResources false false true true false reliableSupported =
      some { code := 183, reliable := reliableSupported, alertsUser := false,
             waitsForReservation := false, sdp := .answer } := rfl

/-- An INVITE request without an offer gets the offer of the UE, reliably. -/
@[req "REQ-24229-U.3.1.4-006" "REQ-24229-U.3.1.4-007" "REQ-24229-U.3.1.4-008"]
theorem fiveGs_progress_sends_offer :
    fiveGsProgressWithoutResources false false true false false true =
      some { code := 183, reliable := true, alertsUser := false, waitsForReservation := false,
             sdp := .generatedOffer } := rfl

@[req "REQ-24229-U.3.1.5-001" "REQ-24229-U.3.1.5-002"]
theorem fiveGs_dataOff_only_allowed (enforcing emergency : Bool) (ex : List String) (s : String)
    (h : maySendRequest true enforcing emergency ex s = true) :
    enforcing = true ∨ emergency = true ∨ s ∈ ex :=
  dataOff_only_allowed enforcing emergency ex s h

@[req "REQ-24229-U.3.1.5-008"]
theorem fiveGs_dataOff_emergency_allowed (d e : Bool) (ex : List String) (s : String) :
    maySendRequest d e true ex s = true :=
  dataOff_emergency_allowed d e ex s

@[req "REQ-24229-U.3.1.5-009"]
theorem fiveGs_mo_exempt_applies (c : ExemptConfig) (l : List String) (h : c.moExempt = some l)
    (hf : c.fileExempt = none) :
    exemptServices c .home = l ∧ (c.moRoaming = none → l <+: exemptServices c .visited) :=
  mo_exempt_applies c l h hf

@[req "REQ-24229-U.3.1.5-010"]
theorem fiveGs_mo_roaming_applies (c : ExemptConfig) (l : List String) (h : c.moRoaming = some l)
    (hf : c.fileRoaming = none) : l <:+ exemptServices c .visited :=
  mo_roaming_applies c l h hf

@[req "REQ-24229-U.3.1.5-011"]
theorem fiveGs_file_exempt_applies (c : ExemptConfig) (l : List String)
    (h : c.fileExempt = some l) :
    exemptServices c .home = l ∧
      (c.fileRoaming = none → l <+: exemptServices c .visited) :=
  file_exempt_applies c l h

@[req "REQ-24229-U.3.1.5-012"]
theorem fiveGs_file_roaming_applies (c : ExemptConfig) (l : List String)
    (h : c.fileRoaming = some l) : l <:+ exemptServices c .visited :=
  file_roaming_applies c l h

@[req "REQ-24229-U.3.1.5-003" "REQ-24229-U.3.1.5-006"]
theorem fiveGs_file_exempt_precedence (c : ExemptConfig) (l m : List String)
    (h : c.fileExempt = some l) (loc : DataOffLocation) :
    exemptServices { c with moExempt := some m } loc = exemptServices c loc :=
  file_exempt_precedence c l m h loc

theorem fiveGs_file_roaming_precedence (c : ExemptConfig) (l m : List String)
    (h : c.fileRoaming = some l) (hf : c.fileExempt.isSome) (loc : DataOffLocation) :
    exemptServices { c with moRoaming := some m } loc = exemptServices c loc :=
  file_roaming_precedence c l m h hf loc

@[req "REQ-24229-U.3.1.5-005"]
def fiveGsReleasedOnDataOff (allowed : Nat → Bool) (dialogs : List Nat) : List Nat :=
  releasedOnDataOff allowed dialogs

@[req "REQ-24229-U.3.1.5-013"]
theorem fiveGs_snpn_exempt (c : ExemptConfig) (l : List String) (h : c.snpnExempt = some l) :
    exemptServices c .subscribedSnpn = l ∧
      (c.snpnNonSubscribedExempt = none → exemptServices c .nonSubscribedSnpn = l) := by
  refine ⟨by simp [exemptServices, h], fun hn => ?_⟩
  simp [exemptServices, h, hn]

@[req "REQ-24229-U.3.1.5-014"]
theorem fiveGs_snpn_non_subscribed_exempt (c : ExemptConfig) (l : List String)
    (h : c.snpnNonSubscribedExempt = some l) : exemptServices c .nonSubscribedSnpn = l := by
  simp [exemptServices, h]

/-- A failed redirection from NG-RAN to E-UTRAN cancels the INVITE request with a Reason. -/
def onRedirectionFailure (aware : Bool) : Option (String × String) :=
  if aware then some ("CANCEL", "Reason") else none

/-- Under access barring, registration and subscription wait for the barring to be lifted. -/
@[req "REQ-24229-U.3.1.8-001" "REQ-24229-U.3.1.8-002"]
def startsAfterBarring (lifted needed : Bool) : Bool := lifted && needed

/-- An abnormal case aborts the MO-IMS registration signalling and may retry elsewhere. -/
@[req "REQ-24229-U.3.1.9-002"]
def onSignallingAbort (alternativeAccess : Bool) : List String :=
  "MO-IMS-registration-related-signalling-ended" :: (if alternativeAccess then ["retry"] else [])

/-! ## P-CSCF (annex U.3.2) -/

@[req "REQ-24229-U.3.2.1-002" "REQ-24229-U.3.2.1-003"]
def fiveGsOriginatingPlmn (handlesEmergency : Bool) (fromRx fromPani : Option (String × String)) :
    Option (String × String) := epsOriginatingPlmn handlesEmergency fromRx fromPani

@[req "REQ-24229-U.3.2.3-001"]
def fiveGsEmergencySessionCheck (emergencySession emergencyRegister : Bool) : Option Nat :=
  emergencyBearerCheck emergencySession emergencyRegister

@[req "REQ-24229-U.3.2.4-002" "REQ-24229-U.3.2.4-003"]
def fiveGsMarksPackets (supports policy : Bool) (offerHasAudio : Option Bool)
    (featureHint telephony : Bool) : Bool :=
  marksPackets supports policy offerHasAudio featureHint telephony

@[req "REQ-24229-U.3.2.4-005" "REQ-24229-U.3.2.4-006"]
def fiveGsMarkingStep (unreliable newConnection : Bool) : MarkingStep :=
  markingStep unreliable newConnection

@[req "REQ-24229-U.3.2.9-001"]
def fiveGsIndicateAnbr (configured : Bool) (response : Msg) : Msg :=
  indicateAnbr configured response

theorem fiveGs_registers_after_loss (avail acquired : Bool) :
    fiveGsRegistersAfterLoss true avail acquired = (avail && acquired) := by
  cases avail <;> rfl

/-- A suitable EPC cell with emergency bearer services activates an EPS bearer context. -/
@[req "REQ-24229-U.2.2.6.4-011" "REQ-24229-U.2.2.6.4-026" "REQ-24229-U.2.2.6.4-027"
  "REQ-24229-U.2.2.6.4-031"]
theorem onEpcCellFound_activates (b : Bool) (h : b = true) :
    onEpcCellFound true b = .activateEpsBearerL226 := by
  subst h
  rfl

/-- Without emergency services or fallback here, a capable UE selects a 5GCN cell of the other
radio access. -/
@[req "REQ-24229-U.2.2.6.4-014" "REQ-24229-U.2.2.6.4-034"]
theorem singleRegistration_other_rat (f : EmergencyFacts) (he : f.emc.on f.cell = false)
    (ha : f.esfbAvailable = false) (hs : f.esfbSupported = true)
    (hm : f.emf.on f.cell.other = true) (hc : f.capableOfRat = true) :
    singleRegistrationPath f = .fallback f.cell.other := by
  simp [singleRegistrationPath, he, ha, hs, hm, hc]

/-- In dual registration too a suitable EPC cell activates an EPS bearer context. -/
@[req "REQ-24229-U.2.2.6.5-014" "REQ-24229-U.2.2.6.5-024"]
theorem dualOnEpcCell_activates :
    dualOnEpcCell true = .activateEpsBearerL226 := rfl

/-- With emergency services on the serving cell an emergency PDU session is established. -/
@[req "REQ-24229-U.2.2.6.5-033"]
theorem dualRegistration_emergency_session (f : DualFacts) (h : f.emc.on f.cell = true) :
    .emergencySession f.cell ∈ dualRegistrationPaths f := by
  cases ha : f.epsAttached && f.epsBearerSupported <;>
    simp [dualRegistrationPaths, singleRegistrationPath, ha, h]

/-- The roaming exempt node of the USIM file takes precedence, as for GPRS. -/
@[req "REQ-24229-U.3.1.5-004" "REQ-24229-U.3.1.5-007"]
theorem fiveGs_file_roaming_node_wins (c : ExemptConfig) (l m m' : List String)
    (h : c.fileRoaming = some l) (loc : DataOffLocation) :
    exemptServices { c with moRoaming := some m } loc =
        exemptServices { c with moRoaming := some m' } loc ∧
      ∀ x ∈ l, x ∈ exemptServices { c with moRoaming := some m } .visited :=
  file_roaming_node_wins c l m m' h loc

/-- A media stream that needs another QoS modifies the resources. -/
@[req "REQ-24229-U.2.2.5.2-005"]
theorem fiveGs_different_qos : fiveGsOnFurtherProvisional false false = .modify := rfl

/-- Not attached for EPS services, a UE camping on a cell without emergency support uses
emergency services fallback when it can. -/
@[req "REQ-24229-U.2.2.6.5-002" "REQ-24229-U.2.2.6.5-009" "REQ-24229-U.2.2.6.5-021"
  "REQ-24229-U.2.2.6.5-025"]
theorem dual_fallback_not_attached (f : DualFacts) (h : f.epsAttached = false)
    (he : f.emc.on f.cell = false) (hs : f.esfbSupported = true) (ha : f.esfbAvailable = true) :
    dualRegistrationPaths f = [.fallback f.cell] := by
  simp [dualRegistrationPaths, singleRegistrationPath, h, he, hs, ha]

/-- Without EPS services or EPS emergency bearers, the UE uses an emergency PDU session on a
cell that supports it. -/
@[req "REQ-24229-U.2.2.6.5-017"]
theorem dual_session_without_eps (f : DualFacts)
    (h : f.epsAttached = false ∨ f.epsBearerSupported = false) (he : f.emc.on f.cell = true) :
    dualRegistrationPaths f = [.emergencySession f.cell] := by
  rcases h with h | h <;> simp [dualRegistrationPaths, singleRegistrationPath, h, he]

/-- With the handover leaf configured in both the management object and the ISIM or USIM file,
the file takes precedence. -/
@[req "REQ-24229-L.2.2.1-041" "REQ-24229-U.2.2.1-032" "REQ-24229-U.2.2.1-033"]
def handoverPolicyPrecedence (usimFile isimFile managementObject : Option Bool) : Option Bool :=
  attachPolicy usimFile isimFile managementObject

/-- All P-CSCF addresses used over EPS or 5GS: a new discovery is performed. -/
@[req "REQ-24229-L.2.2.1-028" "REQ-24229-U.2.2.1-020"]
def rediscoverAllUsed (onlySignalling emergency : Bool) : List Recovery :=
  allPcscfsUsed onlySignalling emergency

end FiveGLean.TS24229
