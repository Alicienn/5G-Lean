/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29273.StaMessages

/-!
# TS 29.273 clause 5.1.2.1.2: the 3GPP AAA Server on STa

The processing of a first DER: the access network identity check, the equipment check, the HSS
errors, the trust decision, the authorization checks of the access to a Trusted WLAN, the TWAN
connection mode, the emergency ladder, ERP and priority.
-/

namespace FiveGLean.TS29273.Sta

open FiveGLean.Spec FiveGLean.TS29273 FiveGLean.TS29273.Swx

/-! ## Access Network Identity -/

/-- The check of the ANID: it must be defined by 3GPP and the requester entitled to use it. -/
def anidCheck (defined entitled : Bool) : Option Result :=
  if defined && entitled then none else some .unableToComply

/-- A value which is not defined, or which the requester may not use, ends the procedure. -/
@[req "REQ-29273-5.1.2.1.2-001" "REQ-29273-5.1.2.1.2-003"]
theorem anid_rejected (d e : Bool) : anidCheck d e = some .unableToComply ↔
    d = false ∨ e = false := by
  cases d <;> cases e <;> simp [anidCheck]

/-- Local configuration may select the values the visited network may use. -/
def anidEntitled (allowed : String → List String) (visited anid : String) : Bool :=
  (allowed visited).contains anid

@[req "REQ-29273-5.1.2.1.2-002"]
theorem anidEntitled_config (allowed : String → List String) (v a : String)
    (h : a ∈ allowed v) : anidEntitled allowed v a = true := by
  simp [anidEntitled, h]

/-- The data needed for authentication are taken from the server, else from the HSS. -/
def needsSwx (haveValid : Bool) : Bool := !haveValid

@[req "REQ-29273-5.1.2.1.2-004" "REQ-29273-5.1.2.1.2-005"
  "REQ-29273-5.1.2.1.2-024" "REQ-29273-5.1.2.1.2-025"]
theorem swx_when_missing : needsSwx false = true ∧ needsSwx true = false := ⟨rfl, rfl⟩

/-! ## Mobile Equipment check -/

/-- Whether the server itself checks the equipment, asks the VPLMN to, or does nothing. -/
inductive ImeiAction where
  | checkHere
  | askVplmn
  | nothing
  deriving DecidableEq, Repr

/-- The action for a first DER. -/
def imeiAction (required twanHome requiredInVplmn : Bool) : ImeiAction :=
  if required && twanHome then .checkHere
  else if requiredInVplmn && !twanHome then .askVplmn
  else .nothing

/-- In the HPLMN the server retrieves the IMEI(SV); in the VPLMN, when the DER says so, it asks
the VPLMN with IMEI-Check-Request-In-VPLMN. -/
@[req "REQ-29273-5.1.2.1.2-006" "REQ-29273-5.1.2.1.2-007"
  "REQ-29273-5.1.2.1.2-012" "REQ-29273-5.1.2.1.2-013"]
theorem imei_action (r : Bool) :
    imeiAction true true r = .checkHere ∧ imeiAction r false true = .askVplmn := by
  cases r <;> exact ⟨rfl, rfl⟩

/-- A prohibited equipment stops the procedure: the UE is told, and the TWAN receives
DIAMETER_ERROR_ILLEGAL_EQUIPMENT. -/
def imeiStops (status : Option EquipmentStatus) (continueUnknown : Bool) : Option (Bool × Result) :=
  if imeiCheck status continueUnknown = .success then none else some (true, .illegalEquipment)

@[req "REQ-29273-5.1.2.1.2-008" "REQ-29273-5.1.2.1.2-009"
  "REQ-29273-5.1.2.1.2-010" "REQ-29273-5.1.2.1.2-014"]
theorem imei_prohibited (c : Bool) :
    imeiStops (some .blacklisted) c = some (true, .illegalEquipment) := rfl

/-- For emergency services the operator may skip the check, or continue when the IMEI(SV) is
not available. -/
def emergencyImei (skip : Bool) (status : Option EquipmentStatus) (continueUnknown : Bool) :
    Result :=
  if skip then .success else imeiCheck status continueUnknown

@[req "REQ-29273-5.1.2.1.2-011" "REQ-29273-5.1.2.1.2-015" "REQ-29273-5.1.2.1.2-016"]
theorem emergency_imei_policy (s : Option EquipmentStatus) (c : Bool) :
    emergencyImei true s c = .success ∧ emergencyImei false (some .blacklisted) c =
      .illegalEquipment ∧ emergencyImei false none true = .success := ⟨rfl, rfl, rfl⟩

/-- A new request with AAA-Failure-Indication forwards it on SWx. -/
def swxFailureIndication (newSession indication : Bool) : Bool := newSession && indication

@[req "REQ-29273-5.1.2.1.2-017"]
theorem failure_forwarded : swxFailureIndication true true = true := rfl

/-! ## Errors of the HSS -/

/-- The HSS answer as seen by the AAA Server. -/
inductive HssOutcome where
  | userUnknown
  | noNon3gpp
  | roamingNotAllowed
  | otherServer (name : String)
  | ratNotAllowed
  | otherError
  | data
  deriving DecidableEq, Repr

/-- The answer of the AAA Server for an HSS error; `none` to continue. -/
def hssError : HssOutcome → Option RedirectAnswer
  | .userUnknown => some ⟨.userUnknown, []⟩
  | .noNon3gpp => some ⟨.noNon3gppSubscription, []⟩
  | .roamingNotAllowed => some ⟨.roamingNotAllowed, []⟩
  | .otherServer s => some (redirectAnswer s)
  | .ratNotAllowed => some ⟨.ratTypeNotAllowed, []⟩
  | .otherError => some ⟨.unableToComply, []⟩
  | .data => none

@[req "REQ-29273-5.1.2.1.2-018" "REQ-29273-5.1.2.1.2-019"
  "REQ-29273-5.1.2.1.2-020" "REQ-29273-5.1.2.1.2-022"]
theorem hss_errors_relayed :
    (hssError .userUnknown).map (·.result) = some .userUnknown ∧
      (hssError .noNon3gpp).map (·.result) = some .noNon3gppSubscription ∧
      (hssError .roamingNotAllowed).map (·.result) = some .roamingNotAllowed ∧
      (hssError .ratNotAllowed).map (·.result) = some .ratTypeNotAllowed := ⟨rfl, rfl, rfl, rfl⟩

/-- Another server's registration yields a redirect to its Diameter URI, any other error
DIAMETER_UNABLE_TO_COMPLY, and data let the procedure go on. -/
@[req "REQ-29273-5.1.2.1.2-021" "REQ-29273-5.1.2.1.2-023"]
theorem hss_redirect (s : String) :
    (hssError (.otherServer s)).map (·.redirectHosts) = some ["aaa://" ++ s] ∧
      (hssError (.otherServer s)).map (·.result) = some .redirect ∧
      (hssError .otherError).map (·.result) = some .unableToComply ∧ hssError .data = none :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## Trust decision -/

/-- The inputs of the trusted or untrusted decision. -/
structure TrustInputs where
  anid : String
  visited : String
  vplmnIndication : Option Bool
  vplmnTrustRelationship : Bool
  deriving DecidableEq, Repr

/-- The decision: the local policy on ANID and visited network, possibly overridden by a VPLMN
indication when the HPLMN trusts the VPLMN. -/
def trustDecision (policy : String → String → Bool) (i : TrustInputs) : Bool :=
  match i.vplmnIndication with
  | some v => if i.vplmnTrustRelationship then v else policy i.anid i.visited
  | none => policy i.anid i.visited

/-- The decision is taken on the ANID and visited network identity by local policy. -/
@[req "REQ-29273-5.1.2.1.2-026" "REQ-29273-5.1.2.1.2-027" "REQ-29273-5.1.2.1.2-028"]
theorem trust_local (p : String → String → Bool) (i : TrustInputs)
    (h : i.vplmnIndication = none) : trustDecision p i = p i.anid i.visited := by
  simp [trustDecision, h]

/-- A VPLMN indication is only used with the appropriate trust relationship. -/
@[req "REQ-29273-5.1.2.1.2-029" "REQ-29273-5.1.2.1.2-030"]
theorem trust_vplmn (p : String → String → Bool) (i : TrustInputs)
    (h : i.vplmnTrustRelationship = false) : trustDecision p i = p i.anid i.visited := by
  unfold trustDecision
  cases i.vplmnIndication <;> simp [h]

/-- The assessment sent to the UE in AT_TRUST_IND and to the access network in AN-Trusted. -/
def trustSignals (decision sendToUe : Bool) : Option Bool × Bool :=
  (if sendToUe then some decision else none, decision)

@[req "REQ-29273-5.1.2.1.2-031" "REQ-29273-5.1.2.1.2-032" "REQ-29273-5.1.2.1.2-033"]
theorem trust_signalled (d : Bool) : trustSignals d true = (some d, d) := rfl

/-- An S6b session authenticated for DSMIPv6 gets the trust relationship too. -/
def trustToPgw (s6bSession forDsmip : Bool) : Bool := s6bSession && forDsmip

@[req "REQ-29273-5.1.2.1.2-034"]
theorem trust_to_pgw : trustToPgw true true = true := rfl

/-! ## Authentication -/

/-- EAP-AKA' result: an exception gives DIAMETER_UNABLE_TO_COMPLY. -/
def akaResult (ok exception : Bool) : Result :=
  if exception then .unableToComply else if ok then .success else .authorizationRejected

@[req "REQ-29273-5.1.2.1.2-035" "REQ-29273-5.1.2.1.2-036"]
theorem aka_exception (ok : Bool) : akaResult ok true = .unableToComply := rfl

/-! ## Authorization checks -/

/-- The TWAN-Access-Info entry for a WLAN, identified by SSID and HESSID. -/
def twanEntry (l : List TwanAccessInfo) (w : Option (Option String × Option String)) :
    Option TwanAccessInfo :=
  l.find? (·.wlan == w)

/-- The entry which applies to the WLAN the TWAN selected: an entry with the same SSID and
HESSID, then the HESSID alone, then the SSID alone, then the wildcard entry. -/
def selectedEntry (l : List TwanAccessInfo) (selected : Option (String × Option String)) :
    Option TwanAccessInfo :=
  match selected with
  | some (s, some h) =>
    (twanEntry l (some (some s, some h))).or <|
      (twanEntry l (some (none, some h))).or <|
        (twanEntry l (some (some s, none))).or (twanEntry l none)
  | some (s, none) => (twanEntry l (some (some s, none))).or (twanEntry l none)
  | none => twanEntry l none

/-- The EPC access and NSWO allowed for the selected WLAN: both when the subscription has no
TWAN-Access-Info, none when no entry applies. -/
def wlanAccess (l : List TwanAccessInfo) (selected : Option (String × Option String)) :
    Bool × Bool :=
  if l.isEmpty then (true, true)
  else match selectedEntry l selected with
    | some e => accessAllowed e.flags
    | none => (false, false)

@[req "REQ-29273-5.1.2.1.2-043" "REQ-29273-5.1.2.1.2-049"]
theorem wlanAccess_absent (s : Option (String × Option String)) :
    wlanAccess [] s = (true, true) ∧
      ∀ l, l ≠ [] → selectedEntry l s = none → wlanAccess l s = (false, false) := by
  refine ⟨rfl, fun l hl h => ?_⟩
  cases l with
  | nil => exact absurd rfl hl
  | cons x xs => simp [wlanAccess, h]

/-- An entry matching the SSID and HESSID of the selected WLAN is preferred. -/
@[req "REQ-29273-5.1.2.1.2-044" "REQ-29273-5.1.2.1.2-045"]
theorem selected_exact (l : List TwanAccessInfo) (s h : String) (e : TwanAccessInfo)
    (he : twanEntry l (some (some s, some h)) = some e) :
    selectedEntry l (some (s, some h)) = some e := by
  simp [selectedEntry, he]

/-- Then the HESSID alone, then the SSID alone. -/
@[req "REQ-29273-5.1.2.1.2-046" "REQ-29273-5.1.2.1.2-047"]
theorem selected_partial (l : List TwanAccessInfo) (s h : String) (e : TwanAccessInfo)
    (hn : twanEntry l (some (some s, some h)) = none) :
    (twanEntry l (some (none, some h)) = some e → selectedEntry l (some (s, some h)) = some e) ∧
      (twanEntry l (some (none, some h)) = none → twanEntry l (some (some s, none)) = some e →
        selectedEntry l (some (s, some h)) = some e) := by
  refine ⟨fun h1 => ?_, fun h1 h2 => ?_⟩ <;> simp [selectedEntry, *]

/-- Without an explicit match, or without a selected WLAN, the wildcard entry applies. -/
@[req "REQ-29273-5.1.2.1.2-048"]
theorem selected_wildcard (l : List TwanAccessInfo) :
    selectedEntry l none = twanEntry l none := rfl

/-- The order of the checks after authentication. -/
structure Authorization where
  barred : Bool
  ratAllowed : Bool
  apnSubscribed : Bool
  nswoAllowed : Bool
  apnBarred : Bool
  deriving DecidableEq, Repr

def authorizeSta (a : Authorization) : Result :=
  if a.barred then .authorizationRejected
  else if !a.ratAllowed then .ratTypeNotAllowed
  else if !a.apnSubscribed then .noApnSubscription
  else if !a.nswoAllowed && a.apnBarred then .authorizationRejected
  else .success

/-- A barred user is rejected, a forbidden access type gives RAT_TYPE_NOT_ALLOWED, a missing APN
subscription NO_APN_SUBSCRIPTION. -/
@[req "REQ-29273-5.1.2.1.2-037" "REQ-29273-5.1.2.1.2-038"
  "REQ-29273-5.1.2.1.2-039" "REQ-29273-5.1.2.1.2-040"]
theorem authorize_barred (a : Authorization) (h : a.barred = true) :
    authorizeSta a = .authorizationRejected := by
  simp [authorizeSta, h]

@[req "REQ-29273-5.1.2.1.2-041" "REQ-29273-5.1.2.1.2-042"]
theorem authorize_rat_apn (a : Authorization) (h : a.barred = false) :
    (a.ratAllowed = false → authorizeSta a = .ratTypeNotAllowed) ∧
      (a.ratAllowed = true → a.apnSubscribed = false → authorizeSta a = .noApnSubscription) := by
  refine ⟨fun h1 => ?_, fun h1 h2 => ?_⟩ <;> simp [authorizeSta, *]

/-- Neither offload nor the subscribed APNs leaves nothing to authorize. -/
@[req "REQ-29273-5.1.2.1.2-050"]
theorem authorize_nothing (a : Authorization) (h1 : a.barred = false) (h2 : a.ratAllowed = true)
    (h3 : a.apnSubscribed = true) (h4 : a.nswoAllowed = false) (h5 : a.apnBarred = true) :
    authorizeSta a = .authorizationRejected := by
  simp [authorizeSta, h1, h2, h3, h4, h5]

/-! ## Mobility mode and TWAN connection mode -/

/-- The Home Agent part of the answer when DHCP based Home Agent discovery is authorized. -/
def homeAgentPart (mip6Integrated dhcpAuthorised : Bool) (agents : List String) :
    List String × Bool :=
  if mip6Integrated && dhcpAuthorised then (agents, true) else ([], false)

/-- The Home Agent addresses go with MIP6_INTEGRATED, otherwise the flag is not set. -/
@[req "REQ-29273-5.1.2.1.2-051" "REQ-29273-5.1.2.1.2-052"]
theorem homeAgent_flag (i d : Bool) (l : List String) :
    ((homeAgentPart i d l).2 = true ↔ i = true ∧ d = true) ∧
      ((homeAgentPart i d l).2 = false → (homeAgentPart i d l).1 = []) := by
  cases i <;> cases d <;> simp [homeAgentPart]

/-- The services authorized on a Trusted WLAN: both EPC and NSWO only in MCM, or in TSCM without
roaming. When both are asked for and not allowed, `preferEpc` picks one. -/
def restrictServices (epc nswo : Bool) (mode : TwanMode) (roaming preferEpc : Bool) :
    Bool × Bool :=
  if epc && nswo && !(mode == .mc || (mode == .tsc && !roaming)) then (preferEpc, !preferEpc)
  else (epc, nswo)

/-- Both services are never authorized in SCM, nor in TSCM when roaming; in MCM, or in TSCM
without roaming, both may be. -/
@[req "REQ-29273-5.1.2.1.2-054" "REQ-29273-5.1.2.1.2-055"]
theorem services_restriction (e n : Bool) (m : TwanMode) (r p : Bool) :
    (restrictServices e n m r p = (true, true) →
      m = .mc ∨ (m = .tsc ∧ r = false)) ∧ restrictServices true true .mc r p = (true, true) := by
  refine ⟨?_, rfl⟩
  cases e <;> cases n <;> cases m <;> cases r <;> cases p <;> simp [restrictServices]

/-- The mobility flags: the decision of the server. -/
@[req "REQ-29273-5.1.2.1.2-053" "REQ-29273-5.1.2.1.2-056"
  "REQ-29273-5.1.2.1.2-060" "REQ-29273-5.1.2.1.2-063"]
theorem mobility_flags (d : MobilityDecision) :
    (d = .nbm → answerFlags d = some { pmip6 := true, gtpv2 := true }) ∧
      (d = .localIp → answerFlags d = some { assignLocalIp := true }) ∧
      (d = .mip4 → answerFlags d = some { mip4 := true }) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> subst h <;> rfl

/-- The network based flags are never set together with ASSIGN_LOCAL_IP, and either of them
authorizes NBM. -/
@[req "REQ-29273-5.1.2.1.2-057" "REQ-29273-5.1.2.1.2-061" "REQ-29273-5.1.2.1.2-062"]
theorem mobility_consistent (d : MobilityDecision) (f : Mip6Flags) (h : answerFlags d = some f) :
    ¬ ((f.pmip6 = true ∨ f.gtpv2 = true) ∧ f.assignLocalIp = true) ∧
      nbmAllowed { pmip6 := true } = true ∧ nbmAllowed { gtpv2 := true } = true :=
  ⟨not_both d f h, rfl, rfl⟩

/-- The DEA-Flags of a Trusted WLAN answer: NSWO authorization bit, and no mobility flags when
only offload is authorized. -/
def nswoBit (nswo : Bool) : Nat := if nswo then 1 else 0

@[req "REQ-29273-5.1.2.1.2-058" "REQ-29273-5.1.2.1.2-059"]
theorem nswo_only : nswoBit true = 1 ∧ answerFlags .nswoOnly = none := ⟨rfl, rfl⟩

/-- The mode chosen: the first one of the operator's preference which the TWAN and the UE both
support, else TSCM. -/
def selectMode (preference twan ue : List TwanMode) : TwanMode :=
  (preference.find? (fun m => twan.contains m && ue.contains m)).getD .tsc

/-- The selected mode is supported by both, or it is TSCM. -/
@[req "REQ-29273-5.1.2.1.2-064" "REQ-29273-5.1.2.1.2-065"]
theorem selectMode_supported (p t u : List TwanMode) :
    (selectMode p t u ∈ t ∧ selectMode p t u ∈ u) ∨ selectMode p t u = .tsc := by
  unfold selectMode
  cases h : p.find? (fun m => t.contains m && u.contains m) with
  | none => exact Or.inr rfl
  | some m =>
    have := List.find?_some h
    simp only [Bool.and_eq_true, List.contains_iff_mem] at this
    exact Or.inl this

/-- The first answer for an authenticated UE when SCM is authorized for EPC access. -/
def scmReply : Result × Option (List UInt8) × Bool := (.multiRoundAuth, none, true)

/-- A subsequent DER with TWAN-S2a-Connectivity-Indicator: the EAP payload is disregarded. -/
def eapToCheck (indicator : Bool) (eap : List UInt8) : Option (List UInt8) :=
  if indicator then none else some eap

@[req "REQ-29273-5.1.2.1.2-066" "REQ-29273-5.1.2.1.2-067"]
theorem scm_two_steps (e : List UInt8) :
    scmReply = (.multiRoundAuth, none, true) ∧ eapToCheck true e = none ∧
      eapToCheck false e = some e := ⟨rfl, rfl, rfl⟩

/-- A back-off timer of the TWAN makes the server tell the UE not to ask again for the APN. -/
def backoffInstruction (apn : String) (r : Refused) : Option (String × Nat) :=
  r.backoff.map (fun t => (apn, t))

@[req "REQ-29273-5.1.2.1.2-068"]
theorem backoff_told (apn : String) (c : Option Nat) (t : Nat) :
    backoffInstruction apn ⟨c, some t⟩ = some (apn, t) := rfl

/-- What the server downloads from the HSS on success: the APN list only without an emergency
attach. -/
structure Download where
  vectors : Bool
  apns : Bool
  protocols : Bool
  deriving DecidableEq, Repr

def downloadFor (emergency : Bool) : Download := ⟨true, !emergency, true⟩

@[req "REQ-29273-5.1.2.1.2-069" "REQ-29273-5.1.2.1.2-070"]
theorem download_apns (e : Bool) : (downloadFor e).vectors = true ∧
    ((downloadFor e).apns = true ↔ e = false) := by
  cases e <;> simp [downloadFor]

/-- The equipment identity is sent when EPC access or offload is authorized and it is known. -/
def meiToSend (epc nswo : Bool) (mei : Option String) : Option String :=
  if epc || nswo then mei else none

@[req "REQ-29273-5.1.2.1.2-071" "REQ-29273-5.1.2.1.2-072"]
theorem mei_sent (m : Option String) : meiToSend true false m = m ∧
    meiToSend false true m = m ∧ meiToSend false false m = none := ⟨rfl, rfl, rfl⟩

/-- Any other exception: DIAMETER_UNABLE_TO_COMPLY and no authorization information. -/
@[req "REQ-29273-5.1.2.1.2-073"]
theorem exception_no_data (d : Decision) (a : AnswerData) (h : d.result = .unableToComply) :
    (buildDea d a).msk = none ∧ (buildDea d a).apnData = none ∧
      (buildDea d a).mobility = none ∧ (buildDea d a).wlcpKey = none := by
  simp [buildDea, successOrS2a, h]

/-- A UE on a BBF defined WLAN gets reflective QoS enabled. -/
def reflectiveQos (transportType : Option Nat) : Bool := transportType == some 0

@[req "REQ-29273-5.1.2.1.2-074" "REQ-29273-5.1.2.1.2-075"]
theorem reflective_qos : reflectiveQos (some 0) = true ∧ reflectiveQos none = false := ⟨rfl, rfl⟩

/-! ## Emergency attach -/

/-- A TWAN which does not indicate emergency support has an emergency attach rejected. -/
def emergencyEntry (serverSupports attach twanSupports : Bool) : Option Result :=
  if serverSupports && attach && !twanSupports then some .unableToComply else none

@[req "REQ-29273-5.1.2.1.2-076" "REQ-29273-5.1.2.1.2-077"]
theorem emergency_unsupported_twan :
    emergencyEntry true true false = some .unableToComply := rfl

/-- The ladder of the local policies: all UEs skip SWx and the checks; UEs with an IMSI that is
not authenticated are asked for the IMEI; authenticated UEs are admitted; otherwise rejected. -/
@[req "REQ-29273-5.1.2.1.2-078" "REQ-29273-5.1.2.1.2-080"
  "REQ-29273-5.1.2.1.2-081" "REQ-29273-5.1.2.1.2-083"]
theorem emergency_policies (u : EmergencyUe) :
    emergencyAdmission .allUes u = .admit ∧
      (u.hasImsi = true → u.imeiProvided = false →
        emergencyAdmission .unauthenticatedImsi u = .askImei) ∧
      (u.hasImsi = false → emergencyAdmission .unauthenticatedImsi u = .reject .userUnknown) := by
  refine ⟨rfl, fun h h' => ?_, fun h => ?_⟩ <;> simp [emergencyAdmission, *]

@[req "REQ-29273-5.1.2.1.2-084" "REQ-29273-5.1.2.1.2-085"]
theorem emergency_authenticated (u : EmergencyUe) :
    (u.authenticated = true → emergencyAdmission .authenticatedOnly u = .admit) ∧
      (u.authorized = false → emergencyAdmission .none u = .reject .authorizationRejected) := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> simp [emergencyAdmission, h]

/-- The permanent identity of an emergency attach: the IMEI as Emergency NAI when the UE has no
IMSI or is not authenticated. -/
@[req "REQ-29273-5.1.2.1.2-079" "REQ-29273-5.1.2.1.2-082"]
theorem emergency_identity (imei : String) (i : String) :
    permanentIdentity true false (some i) imei = .emergencyImeiNai imei ∧
      permanentIdentity true false none imei = .emergencyImeiNai imei := ⟨rfl, rfl⟩

/-- The services of an emergency attach: indication set, no offload. -/
def emergencyServices (nswoWanted : Bool) : Bool × Bool := (true, nswoWanted && false)

@[req "REQ-29273-5.1.2.1.2-086" "REQ-29273-5.1.2.1.2-087"]
theorem emergency_no_nswo (n : Bool) : emergencyServices n = (true, false) := by
  simp [emergencyServices]

/-- The Emergency Info of the answer, for emergency and non-emergency attach. -/
@[req "REQ-29273-5.1.2.1.2-088" "REQ-29273-5.1.2.1.2-089" "REQ-29273-5.1.2.1.2-090"]
theorem emergency_info (d : Decision) (a : AnswerData) (h : a.roaming = false)
    (h2 : a.authenticated = true) (h3 : a.twanSupportsEmergency = true)
    (h4 : successOrS2a d = true) : (buildDea d a).emergencyPgw = a.emergencyPgw := by
  simp [buildDea, h, h2, h3, h4]

/-! ## ERP and priority -/

/-- The ERP keys for a requested, authorized domain. -/
@[req "REQ-29273-5.1.2.1.2-091"]
theorem erp_derived (d : Decision) (a : AnswerData) (h1 : a.erpSupported = true)
    (h2 : d.result = .success) (h3 : a.erpRequested = true) (h4 : a.erpAuthorised = true) :
    (buildDea d a).erpKeys = a.erpKeys := by
  simp [buildDea, h1, h2, h3, h4]

/-- Priority treatment lasts while the request carries HPA or the profile has MPS; it is
discontinued when neither does. -/
@[req "REQ-29273-5.1.2.1.2-092" "REQ-29273-5.1.2.1.2-093" "REQ-29273-5.1.2.1.2-094"]
theorem priority_while_either (i : PriorityInputs) :
    (i.accessHpa = true → prioritised i = true) ∧ (i.hssMps = true → prioritised i = true) ∧
      mpsAvp true true = some 1 := by
  refine ⟨fun h => ?_, fun h => ?_, rfl⟩ <;> simp [prioritised, h]

@[req "REQ-29273-5.1.2.1.2-095"]
theorem priority_ends (i : PriorityInputs) :
    prioritised (runPriority i [.accessRequest false, .profile false]) = false :=
  (priority_stops i).1

end FiveGLean.TS29273.Sta
