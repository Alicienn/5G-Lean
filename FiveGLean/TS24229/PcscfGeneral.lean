/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS24229.Sip

/-!
# TS 24.229 clause 5.2.1: general P-CSCF procedures

Screening and priority, sanitising of header fields received from and sent to the UE,
insertion of the network-provided P-Access-Network-Info, and static mode TLS.
-/

namespace FiveGLean.TS24229

open FiveGLean.Spec

/-! ## Screening and priority -/

/-- Which procedures a request goes to: the emergency ones of clause 5.2.10 are applied
first. -/
inductive Screening where
  | emergency | normal
  deriving DecidableEq, Repr

@[req "REQ-24229-5.2.1-001"]
def screen (emergencySupport relatesToEmergency : Bool) : Screening :=
  if emergencySupport && relatesToEmergency then .emergency else .normal

/-- Emergency transactions, and with priority support those with an authorised or temporarily
authorised Resource-Priority (or in a dialog that had one), go first. -/
@[req "REQ-24229-5.2.1-002"]
def hasPriority (emergency prioritySupport authorised temporary dialogHadOne : Bool) : Bool :=
  emergency || (prioritySupport && (authorised || temporary || dialogHadOne))

/-- The P-CSCF may insert or replace Resource-Priority from what it stored at registration. -/
@[req "REQ-24229-5.2.1-003"]
def overridePriority (stored : Option String) (m : Msg) : Msg :=
  match stored with
  | some v => (m.remove "Resource-Priority").add [hdr "Resource-Priority" v]
  | none => m

/-! ## Header fields exchanged with the UE -/

/-- Charging header fields are network internal. -/
def chargingHeaders : List String := ["P-Charging-Function-Addresses", "P-Charging-Vector"]

/-- Remove every header field whose name satisfies `p`. -/
def dropWhere (p : Header → Bool) (m : Msg) : Msg :=
  { m with headers := m.headers.filter fun h => !p h }

/-- What the P-CSCF does to a message before sending it to the UE. -/
@[req "REQ-24229-5.2.1-005" "REQ-24229-5.2.1-006"]
def toUe (m : Msg) : Msg := dropWhere (fun h => chargingHeaders.contains h.name) m

/-- Geolocation from the UE loses its "loc-src" parameter. -/
@[req "REQ-24229-5.2.1-027"]
def stripLocSrc (h : Header) : Header :=
  if h.name = "Geolocation" then
    { h with params := h.params.filter (·.name != "loc-src") }
  else h

/-- A header field the UE must not be able to set. -/
def forbiddenFromUe (privileged : Bool) (h : Header) : Bool :=
  chargingHeaders.contains h.name ||
    (h.name == "P-Access-Network-Info" && h.hasParam "network-provided") ||
    (h.name == "Feature-Caps" && !privileged) ||
    h.name == "P-Media-Authorization"

/-- What the P-CSCF does to a message received from the UE: the data of the charging header
fields is ignored (they are removed), a claimed network-provided access information is
removed, as are Feature-Caps of a non privileged sender and P-Media-Authorization. -/
@[req "REQ-24229-5.2.1-007" "REQ-24229-5.2.1-008" "REQ-24229-5.2.1-010"
  "REQ-24229-5.2.1-024"]
def fromUe (privileged : Bool) (m : Msg) : Msg :=
  let m := dropWhere (forbiddenFromUe privileged) m
  { m with headers := m.headers.map stripLocSrc }

/-- Previously saved charging function addresses may be added before forwarding. -/
@[req "REQ-24229-5.2.1-009"]
def addSavedChargingAddresses (saved : List String) (m : Msg) : Msg :=
  m.add (saved.map (hdr "P-Charging-Function-Addresses"))

/-- P-Media-Authorization is removed from every request or response. -/
@[req "REQ-24229-5.2.1-030"]
def removeMediaAuthorization (m : Msg) : Msg := m.remove "P-Media-Authorization"

theorem dropWhere_all (p : Header → Bool) (m : Msg) :
    (dropWhere p m).headers.all (fun h => !p h) = true := by
  simp [dropWhere, List.all_eq_true]

/-- Nothing from the charging header fields reaches the UE. -/
theorem toUe_no_charging (m : Msg) (n : String) (h : n ∈ chargingHeaders) :
    (toUe m).has n = false := by
  simp only [toUe, dropWhere, Msg.has, List.any_eq_false, List.mem_filter]
  intro x hx heq
  have hn : x.name = n := eq_of_beq heq
  have hc := hx.2
  rw [hn, List.contains_iff_mem.mpr h] at hc
  exact Bool.noConfusion hc

/-! ## Network-provided access information -/

/-- What the P-CSCF knows about the access of the UE. -/
inductive AccessSource where
  /-- No mechanism for this access technology: a preconfigured access type. -/
  | none_ (preconfigured : String)
  /-- TISPAN NASS: access type and location from the Location-Information. -/
  | nass (accessType location : String)
  /-- PCRF without user location: values of IP-CAN-Type, RAT-Type, AN-Trusted. -/
  | pcrfNoLocation (ipCan : String) (rat : Option String) (trusted : Option Bool)
  /-- PCRF with 3GPP-User-Location-Info. -/
  | pcrfLocation (accessType accessInfo : String)
  | docsis
  /-- Not the packet switched domain of the PLMN and none of the above. -/
  | otherIpCan (knownWlan : Option Bool)
  deriving DecidableEq, Repr

/-- The access type or class parameter of the network-provided header field. -/
@[req "REQ-24229-5.2.1-013" "REQ-24229-5.2.1-014"]
def accessClass : AccessSource → String
  | .none_ a => a
  | .nass a _ => a
  | .pcrfNoLocation ipCan rat trusted =>
    if ipCan = "Non-3GPP-EPS" ∧ rat = some "VIRTUAL" ∧ trusted = some false then
      "untrusted-non-3GPP-VIRTUAL-EPC"
    else ipCan
  | .pcrfLocation a _ => a
  | .docsis => "DOCSIS"
  | .otherIpCan (some true) => "WLAN-no-PS"
  | .otherIpCan _ => "VIRTUAL-no-PS"

/-- The optional facts the PCRF may report. -/
structure PcrfExtras where
  timeZone : Option (String × String) := none
  twanCircuitGi : Option String := none
  wlanGi : Option String := none
  cgiGi : Option String := none
  ueLocalIp : Option String := none
  udpSourcePort : Option String := none
  tcpSourcePort : Option String := none
  epdgAddress : Option String := none
  epsFallback : Option String := none
  dvbNode : Option String := none
  deriving DecidableEq, Repr

private def opt (name : String) (v : Option String) : List Param := v.toList.map (pv name)

/-- The time zone and daylight saving parameters. -/
@[req "REQ-24229-5.2.1-015" "REQ-24229-5.2.1-022"]
def timeZoneParams (t : Option (String × String)) : List Param :=
  opt "local-time-zone" (t.map (·.1)) ++ opt "daylight-saving-time" (t.map (·.2))

/-- The operator specific geographical identifier, when local policy asks for it and it can
be deduced from the TWAN identifier, the WLAN location or the cell identity. -/
@[req "REQ-24229-5.2.1-016" "REQ-24229-5.2.1-017" "REQ-24229-5.2.1-023"]
def geoIdentifier (policy : Bool) (x : PcrfExtras) : List Param :=
  if policy then
    opt "operator-specific-GI" (x.twanCircuitGi.or (x.wlanGi.or x.cgiGi))
  else []

/-- Parameters of an untrusted non-3GPP access: the UE local address, source ports and ePDG
address, when required by local policy. -/
@[req "REQ-24229-5.2.1-018" "REQ-24229-5.2.1-019" "REQ-24229-5.2.1-020"
  "REQ-24229-5.2.1-021"]
def untrustedParams (policy untrusted : Bool) (x : PcrfExtras) : List Param :=
  if policy && untrusted then
    opt "UE-local-IP-address" x.ueLocalIp ++ opt "UDP-source-port" x.udpSourcePort ++
      opt "TCP-source-port" x.tcpSourcePort ++ opt "ePDG-IP-address" x.epdgAddress
  else []

/-- The network-provided P-Access-Network-Info header field. -/
def networkAccessInfo (src : AccessSource) (x : PcrfExtras) (gi local_ untrusted : Bool) :
    Header :=
  { name := "P-Access-Network-Info", value := accessClass src,
    params :=
      (match src with
        | .nass _ l => [pv "location" l]
        | .pcrfLocation _ i => [pv "access-info" i]
        | _ => []) ++
      timeZoneParams x.timeZone ++ geoIdentifier gi x ++
      untrustedParams local_ untrusted x ++ opt "eps-fallback" x.epsFallback ++
      opt "dvb-rcs2-node-id" x.dvbNode ++ [flag "network-provided"] }

/-- A header field the P-CSCF builds always says it is network-provided. -/
theorem networkAccessInfo_provided (src : AccessSource) (x : PcrfExtras) (g l u : Bool) :
    (networkAccessInfo src x g l u).hasParam "network-provided" = true := by
  simp [networkAccessInfo, Header.hasParam, Header.param?, flag]

/-- An emergency INVITE from a ProSe layer 3 UE-to-network relay: the EPC level identities are
retrieved from the PCRF and an IMSI becomes "U2N-relay-ID". -/
@[req "REQ-24229-5.2.1-011" "REQ-24229-5.2.1-012"]
def relayAccessInfo (emergencyInvite : Bool) (accessType : String) (imsi : Option String)
    (base : Header) : Header :=
  if emergencyInvite && accessType == "3GPP-NR-ProSe-L3UNR" then
    { base with params := base.params ++ opt "U2N-relay-ID" imsi }
  else base

/-! ## Other general rules -/

/-- P-Visited-Network-ID may be added except in these requests. -/
def noVisitedNetworkId : List String :=
  ["ACK", "BYE", "CANCEL", "NOTIFY", "PRACK", "INFO", "UPDATE"]

/-- The string identifying the visited network. -/
@[req "REQ-24229-5.2.1-025" "REQ-24229-5.2.1-026"]
def visitedNetworkId (method : String) (roamingNoInterface : Bool)
    (homeString visitedString : String) : Option Header :=
  if noVisitedNetworkId.contains method then none
  else some (hdr "P-Visited-Network-ID"
    (if roamingNoInterface then visitedString else homeString))

/-- With priority and MPS for Messaging enabled, a MESSAGE or a messaging session INVITE gets
the stored Resource-Priority. -/
@[req "REQ-24229-5.2.1-028" "REQ-24229-5.2.1-029"]
def mpsMessagingPriority (prioritySupport enabled : Bool) (method : String) (msrp : Bool)
    (value : String) : Option Header :=
  if prioritySupport && enabled && (method == "MESSAGE" || (method == "INVITE" && msrp)) then
    some (hdr "Resource-Priority" value)
  else none

/-- A 305 is the only 3xx the P-CSCF recurses on. -/
@[req "REQ-24229-5.2.1-031"]
def mayRecurse (code : Nat) : Bool := code == 305

/-- P-Early-Media may be added, removed or modified (RFC 5009). -/
@[req "REQ-24229-5.2.1-032"]
def rewriteEarlyMedia (value : Option String) (m : Msg) : Msg :=
  (m.remove "P-Early-Media").add (value.toList.map (hdr "P-Early-Media"))

/-- With SIP digest without TLS, a message outside registration and authentication that maps
to no IP association is discarded. -/
@[req "REQ-24229-5.2.1-033"]
def discardUnassociated (digestNoTls inRegistration mapped : Bool) : Bool :=
  digestNoTls && !inRegistration && !mapped

/-- NAT traversal rewrites apply to a NAT controlled by the P-CSCF (annex F), or to an
uncontrolled one (annex K) when the Contact has "reg-id" and "+sip.instance". -/
@[req "REQ-24229-5.2.1-034" "REQ-24229-5.2.1-035"]
def mayRewriteForNat (controlled : Bool) (contact : Header) : Bool :=
  controlled || (contact.hasParam "reg-id" && contact.hasParam "+sip.instance")

/-- A user related policy: from the S-CSCF at registration or configured locally; local
policy says which one wins. -/
@[req "REQ-24229-5.2.1-036" "REQ-24229-5.2.1-037" "REQ-24229-5.2.1-038"
  "REQ-24229-5.2.1-039"]
def userPolicy (localWins : Bool) (registration local_ : Option Bool) : Bool :=
  (if localWins then local_.or registration else registration.or local_).getD false

/-- Static mode: TLS sessions without the registration procedures are accepted, but used
without a REGISTER only if the P-CSCF is configured for that UE; a REGISTER is processed
normally. -/
@[req "REQ-24229-5.2.1-040" "REQ-24229-5.2.1-041"]
def mayUseStaticSession (configured registered : Bool) : Bool := configured || registered

/-- A failure response may be marked with Response-Source, fe-id "p-cscf". -/
@[req "REQ-24229-5.2.1-042"]
def pcscfResponseSource (policy originating : Bool) (resp : Msg) : Msg :=
  if policy then
    resp.add [{ name := "Response-Source", value := "urn:3gpp:fe",
                params := [pv "fe" "p-cscf", pv "side" (if originating then "orig" else "term")] }]
  else resp

/-- The P-CSCF supports Path and Service-Route. -/
@[req "REQ-24229-5.2.1-004"]
def supportedRoutingHeaders : List String := ["Path", "Service-Route"]

#guard (fromUe false { start := .request "INVITE" "x", headers := [hdr "P-Charging-Vector" "a",
  hdr "Feature-Caps" "b", hdr "From" "c"] }).headers = [hdr "From" "c"]
#guard accessClass (.pcrfNoLocation "Non-3GPP-EPS" (some "VIRTUAL") (some false))
  = "untrusted-non-3GPP-VIRTUAL-EPC"

/-! ## Access type from the PCRF and visited network identifier -/

/-- With a PCRF the access type follows the reported IP-CAN type, radio access type and
trust. -/
@[req "REQ-24229-5.2.1-043"]
theorem accessClass_from_pcrf (ipCan a i : String) (rat : Option String) (t : Option Bool)
    (h : ipCan ≠ "Non-3GPP-EPS") :
    accessClass (.pcrfNoLocation ipCan rat t) = ipCan ∧
      accessClass (.pcrfLocation a i) = a := by
  simp [accessClass, h]

/-- At home the "P-Visited-Network-ID" header field carries the pre-provisioned string that
identifies the network of the P-CSCF. -/
@[req "REQ-24229-5.2.1-044"]
theorem visitedNetworkId_home (h v : String) :
    visitedNetworkId "INVITE" false h v = some (hdr "P-Visited-Network-ID" h) := by
  simp [visitedNetworkId, noVisitedNetworkId]

end FiveGLean.TS24229
