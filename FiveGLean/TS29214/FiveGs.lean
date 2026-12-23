/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29214.PcscfServices

/-!
# TS 29.214 annexes D and E: Rx with the 5G system

How the SCEF uses Rx for monitoring events, and how a PCF of the 5G system serves an AF over
Rx: the reading of the EPC terms, EPS fallback, multi access PDU sessions, the serving network
identity and the encoding of 3GPP, trusted, untrusted and wireline access information received
over N7.
-/

namespace FiveGLean.TS29214

open FiveGLean.Spec

/-! ## Monitoring events over Rx (annex D) -/

/-- The SCEF uses the Rx procedures, as an AF, when the SCS/AS asked for events and the policy
says to monitor through the PCRF. -/
@[req "REQ-29214-D.1-001"]
def scefUsesRx (monitoringRequested viaPcrf : Bool) : Bool := monitoringRequested && viaPcrf

theorem scef_needs_policy (m : Bool) : scefUsesRx m false = false := by
  cases m <;> rfl

/-! ## Reading of the terms (clause E.1) -/

/-- The EPC terms of this specification and their 5GS reading. -/
@[req "REQ-29214-E.1-001" "REQ-29214-E.1-002"]
def fiveGsTerm : String → String
  | "IP-CAN bearer" => "5GS QoS flow"
  | "IP-CAN session" => "5GS PDU session of type IP"
  | t => t

theorem fiveGsTerm_others : fiveGsTerm "Rx session" = "Rx session" := by
  decide

/-- The serving network information: the PLMN identity and, for an SNPN, optionally the
NID. -/
structure ServingNetwork where
  plmn : String
  nid : Option String := none
  deriving DecidableEq, Repr

@[req "REQ-29214-E.1-003"]
def servingNetworkAvps (n : ServingNetwork) : List String :=
  "3GPP-SGSN-MCC-MNC" :: (if n.nid.isSome then ["NID"] else [])

/-! ## EPS fallback (clause E.3) -/

/-- The subscription to the EPS fallback report: with the feature, together with the session
information. -/
@[req "REQ-29214-E.3-001" "REQ-29214-E.3-002"]
def epsFallbackRequest (features : FeatureSet) (media : List MediaComponent) : AaRequest :=
  { components := media
    specificActions := if "EPSFallbackReport" ∈ features then [.epsFallback] else [] }

/-- The report applies to voice media along the lifetime of the session. -/
def epsFallbackApplies (s : Subscriptions) (media : Option MediaType) : Bool :=
  s.wants .epsFallback && media == some .audio

theorem epsFallback_lifetime (f : FeatureSet) (m : List MediaComponent) (s : Subscriptions)
    (h : "EPSFallbackReport" ∈ f) :
    epsFallbackApplies (s.receive true (epsFallbackRequest f m).specificActions) (some .audio)
      = true := by
  have hw : (s.receive true (epsFallbackRequest f m).specificActions).wants .epsFallback = true :=
    wants_after_initial _ _ _ (by simp [epsFallbackRequest, h])
  simp [epsFallbackApplies, hw]

/-- When the SMF reports the fallback the PCF sends a RAR with `EPS_FALLBACK`, which the AF
acknowledges. -/
@[req "REQ-29214-E.3-003" "REQ-29214-E.3-004"]
def epsFallbackReport (s : Subscriptions) (media : Option MediaType) : Option SpecificAction :=
  if epsFallbackApplies s media then some .epsFallback else none

@[req "REQ-29214-E.3-005"]
theorem epsFallback_acknowledged (now : Nat) (s : AfSession) (h : s.phase = .established) :
    (s.step now .reauthorization).2 = [.raa] := AfSession.rar_acknowledged now s h

/-! ## Access type changes of an MA PDU session (clause E.4) -/

/-- One access of an MA PDU session. -/
structure MaAccess where
  ipCanType : Nat
  ratType : Option Nat := none
  deriving DecidableEq, Repr

/-- If the PCF already asked the SMF for access changes the answer carries them, otherwise it
subscribes and reports later in a RAR. -/
@[req "REQ-29214-E.4-001" "REQ-29214-E.4-002"]
def maReporting (alreadyRequested : Bool) : String :=
  if alreadyRequested then "AA-Answer" else "Re-Auth-Request"

/-- Accesses which became available and accesses which were released. -/
@[req "REQ-29214-E.4-003" "REQ-29214-E.4-004"]
def maChanges (old new : List MaAccess) : List MaAccess × List MaAccess :=
  (new.filter (fun a => !old.contains a), old.filter (fun a => !new.contains a))

theorem maChanges_same (l : List MaAccess) : maChanges l l = ([], []) := by
  simp [maChanges]

theorem maChanges_added_new (o n : List MaAccess) (a : MaAccess) (h : a ∈ (maChanges o n).1) :
    a ∈ n ∧ a ∉ o := by
  simpa [maChanges] using h

/-- The RAR carries the action and, for each changed access, its IP-CAN type and RAT type. -/
@[req "REQ-29214-E.4-005" "REQ-29214-E.4-006" "REQ-29214-E.4-007"]
def maRarAvps (access : MaAccess) : List String :=
  ["Specific-Action", "IP-CAN-Type"] ++ (if access.ratType.isSome then ["RAT-Type"] else [])

theorem maRarAvps_has_type (a : MaAccess) : "IP-CAN-Type" ∈ maRarAvps a := by
  simp [maRarAvps]

/-! ## Serving network identity (clause E.5) -/

/-- The answer of a new or modified session, the STA and a traffic plane RAR carry the serving
network when the PCF asked the SMF to be updated with it. -/
@[req "REQ-29214-E.5-001" "REQ-29214-E.5-002" "REQ-29214-E.5-003"]
def withServingNetwork (requested : Bool) (network : Option ServingNetwork)
    (avps : List String) : List String :=
  match requested, network with
  | true, some n => avps ++ servingNetworkAvps n
  | _, _ => avps

theorem withServingNetwork_present (n : ServingNetwork) (a : List String) :
    "3GPP-SGSN-MCC-MNC" ∈ withServingNetwork true (some n) a := by
  simp [withServingNetwork, servingNetworkAvps]

/-! ## Non-3GPP access information (clauses E.6 to E.8) -/

/-- The `ratType` values of N7 which matter here. -/
inductive N7Rat where
  | wlan | trustedWlan | trustedN3ga | wireline | wirelineCable | wirelineBbf
  deriving DecidableEq, Repr

/-- The values of `RAT-Type` and `AN-Trusted`. -/
structure RxRat where
  ratType : String
  trusted : Option Bool := none
  deriving DecidableEq, Repr

/-- The mapping of the access type; `trustedN3gaSupported` is the `Netloc-Trusted-N3GA`
feature. -/
@[req "REQ-29214-E.6-001" "REQ-29214-E.6-002" "REQ-29214-E.6-003" "REQ-29214-E.6-004"]
def rxRat (trustedN3gaSupported : Bool) : N7Rat → RxRat
  | .trustedWlan => { ratType := "WLAN", trusted := some true }
  | .trustedN3ga =>
    if trustedN3gaSupported then { ratType := "TRUSTED-N3GA" }
    else { ratType := "WLAN", trusted := some true }
  | .wlan => { ratType := "WLAN", trusted := some false }
  | .wireline => { ratType := "WIRELINE" }
  | .wirelineCable => { ratType := "WIRELINE_CABLE" }
  | .wirelineBbf => { ratType := "WIRELINE_BBF" }

theorem rxRat_fallback : rxRat false .trustedN3ga = rxRat false .trustedWlan := rfl

@[req "REQ-29214-E.7-001"]
theorem rxRat_untrusted (s : Bool) : rxRat s .wlan = { ratType := "WLAN", trusted := some false } :=
  rfl

@[req "REQ-29214-E.8-001"]
theorem rxRat_wireline (s : Bool) :
    (rxRat s .wireline).ratType = "WIRELINE" ∧ (rxRat s .wirelineCable).ratType
      = "WIRELINE_CABLE" ∧ (rxRat s .wirelineBbf).ratType = "WIRELINE_BBF" := ⟨rfl, rfl, rfl⟩

/-- The protocol of the source port of the UE. -/
inductive PortProtocol where
  | udp | tcp
  deriving DecidableEq, Repr

/-- The attributes of `n3gaLocation`. -/
structure N3gaLocation where
  tnapId : Option String := none
  twapId : Option String := none
  ueAddress : Option String := none
  port : Option (Nat × PortProtocol) := none
  hfcNodeId : Option String := none
  gli : Option String := none
  lineType : Option LineType := none
  deriving DecidableEq, Repr

def present {α : Type} (a : Option α) (name : String) : List String :=
  if a.isSome then [name] else []

/-- Trusted access (with `NetLoc-Trusted-WLAN`): TNAP or TWAP identifier, local address and
UDP source port. -/
@[req "REQ-29214-E.6-005" "REQ-29214-E.6-006" "REQ-29214-E.6-007" "REQ-29214-E.6-008"]
def trustedAvps (supported : Bool) (l : N3gaLocation) : List String :=
  if !supported then []
  else
    present (l.tnapId.orElse fun _ => l.twapId) "TWAN-Identifier" ++
    present l.ueAddress "UE-Local-IP-Address" ++
    present l.port "UDP-Source-Port"

theorem trustedAvps_without_feature (l : N3gaLocation) : trustedAvps false l = [] := rfl

/-- The source port goes into the AVP of its protocol. -/
def portAvps : Option (Nat × PortProtocol) → List String
  | some (_, .tcp) => ["TCP-Source-Port"]
  | some (_, .udp) => ["UDP-Source-Port"]
  | none => []

/-- Untrusted access (with `NetLoc-Untrusted-WLAN`): local address, source port, WLAN
location and time zone. -/
@[req "REQ-29214-E.7-002" "REQ-29214-E.7-003" "REQ-29214-E.7-004" "REQ-29214-E.7-006"]
def untrustedAvps (supported : Bool) (l : N3gaLocation) (timeZone : Option Nat) : List String :=
  if !supported then []
  else
    present l.ueAddress "UE-Local-IP-Address" ++ portAvps l.port ++
    present l.twapId "TWAN-Identifier" ++ present timeZone "3GPP-MS-TimeZone"

@[req "REQ-29214-E.7-007"]
theorem untrusted_timezone (l : N3gaLocation) (z : Nat) :
    "3GPP-MS-TimeZone" ∈ untrustedAvps true l (some z) := by
  simp [untrustedAvps, present]

theorem tcp_port_avp (l : N3gaLocation) (p : Nat) (h : l.port = some (p, .tcp)) :
    "TCP-Source-Port" ∈ untrustedAvps true l none := by
  simp [untrustedAvps, portAvps, h]

/-- An `IP-CAN_CHANGE` report over untrusted access also says that it is untrusted. -/
@[req "REQ-29214-E.7-005"]
def ipCanChangeAvps (untrusted : Bool) : List String :=
  ["IP-CAN-Type", "RAT-Type"] ++ (if untrusted then ["AN-Trusted"] else [])

/-- Wireline access (with `NetLoc-Wireline`): node, line identifier and line type. -/
@[req "REQ-29214-E.8-002" "REQ-29214-E.8-003" "REQ-29214-E.8-004" "REQ-29214-E.8-005"]
def wirelineAvps (supported : Bool) (l : N3gaLocation) : List String :=
  if !supported then []
  else
    present l.hfcNodeId "HFC-Node-Identifier" ++ present l.gli "GLI-Identifier" ++
    present l.lineType "Line-Type"

/-! ## Reporting access information, charging and 3GPP location (clauses E.10 to E.14) -/

/-- The information is given as in clause 4.4.6.7: all received locations, 3GPP and non-3GPP,
when the AF asked for the UE location. -/
@[req "REQ-29214-E.10-001" "REQ-29214-E.10-002"]
def forwardedLocations (threeGpp nonThreeGpp : Option (List String)) : List String :=
  threeGpp.getD [] ++ nonThreeGpp.getD []

theorem forwardedLocations_both (a b : List String) (x : String) (h : x ∈ a ∨ x ∈ b) :
    x ∈ forwardedLocations (some a) (some b) := List.mem_append.2 h

/-- One of the received charging addresses is reported, chosen by configuration. -/
@[req "REQ-29214-E.11-001" "REQ-29214-E.11-002"]
def chargingAddress (preferIpv6 : Bool) (ipv4 ipv6 : Option String) : Option String :=
  if preferIpv6 then ipv6.orElse (fun _ => ipv4) else ipv4.orElse (fun _ => ipv6)

theorem chargingAddress_received (p : Bool) (a b : Option String) (x : String)
    (h : chargingAddress p a b = some x) : a = some x ∨ b = some x := by
  cases p <;> cases a <;> cases b <;> simp_all [chargingAddress]

/-- The location of a 3GPP access as received from the SMF. -/
inductive ThreeGppLocation where
  | nr (tai ncgi : String)
  | eutra (tai ecgi : String)
  deriving DecidableEq, Repr

/-- The TAI and cell identity make up `3GPP-User-Location-Info`. -/
@[req "REQ-29214-E.12-001" "REQ-29214-E.12-002" "REQ-29214-E.12-003"]
def userLocationOf : ThreeGppLocation → String × String × String
  | .nr tai ncgi => ("NR", tai, ncgi)
  | .eutra tai ecgi => ("E-UTRA", tai, ecgi)

theorem userLocation_injective : Function.Injective userLocationOf := by
  intro a b h
  cases a <;> cases b <;> simp_all [userLocationOf]

/-- The serving satellite: the AF subscribes to access information and asks for
`UE_SAT_INFO`; the PCF reports it as `Serving-Satellite-Identity`. -/
@[req "REQ-29214-E.13-001" "REQ-29214-E.13-002"]
def satelliteRequest (features : FeatureSet) : Option (SpecificAction × List RequiredAccessInfo) :=
  if "UeSatUeComm" ∈ features then netlocRequest [.ueSatInfo] else none

theorem satelliteRequest_action :
    satelliteRequest ["UeSatUeComm"]
      = some (.accessNetworkInfoReport, [.ueSatInfo]) := by
  decide

@[req "REQ-29214-E.13-003"]
theorem satellite_reported (d : AccessData) (h : d.satelliteId.isSome = true) :
    requiredInfoAvps d .ueSatInfo = ["Serving-Satellite-Identity"] := satellite_report d h

/-- Health information from the SMF is reported as in clause 4.4.6.10. -/
@[req "REQ-29214-E.14-001"]
theorem fiveGc_health (u : Bool) : healthReport false u .restoring = .rar .restorationTriggered :=
  rfl

end FiveGLean.TS29214
