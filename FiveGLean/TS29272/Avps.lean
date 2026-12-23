/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29272.AvpTable

/-!
# TS 29.272 clause 7.3: contents of the individual AVPs
-/

namespace FiveGLean.TS29272

open FiveGLean.Spec FiveGLean.TS29212 FiveGLean.TS23003

/-! ## The header -/

/-- Every AVP defined in this specification has the Vendor-Id 3GPP (10415), the one the codec
of TS 29.212 writes. AVPs of the base protocol are not in the table but may be re-used. -/
@[req "REQ-29272-7.3.1-002" "REQ-29272-7.3.1-005"]
def s6aAvp (code : Nat) (mandatory : Bool) (data : List UInt8) : Avp :=
  { code, mandatory, protected_ := false, data }

/-- The AVPs of this specification survive the wire. -/
theorem s6aAvp_roundTrip (c : Nat) (m : Bool) (d rest : List UInt8) (h : (s6aAvp c m d).wellFormed) :
    Avp.decode ((s6aAvp c m d).encode ++ rest) = some (s6aAvp c m d, rest) :=
  Avp.decode_encode _ rest h

/-- A flags AVP (Unsigned32, ULR-Flags to UVA-Flags) as data: four octets, big endian. -/
def flagsData (v : Nat) : List UInt8 := beBytes 4 v

theorem flagsData_value (v : Nat) (h : v < 256 ^ 4) : beValue (flagsData v) = v :=
  beValue_beBytes 4 v h

/-! ## MCC/MNC encodings -/

/-- Three octets of MCC and MNC (TS 24.008 10.5.1.13): MCC digit 2 and 1, then MNC digit 3 (or
1111 for a two digit MNC) and MCC digit 3, then MNC digits 2 and 1. -/
def plmnOctets (mcc1 mcc2 mcc3 mnc1 mnc2 : Nat) (mnc3 : Option Nat) : List Nat :=
  [mcc2 * 16 + mcc1, mnc3.getD 15 * 16 + mcc3, mnc2 * 16 + mnc1]

/-- The digits read back from the three octets. -/
def plmnDigits (o1 o2 o3 : Nat) : Nat × Nat × Nat × Nat × Nat × Option Nat :=
  (o1 % 16, o1 / 16, o2 % 16, o3 % 16, o3 / 16, if o2 / 16 = 15 then none else some (o2 / 16))

/-- Decoding the encoding gives the digits back, for decimal digits. -/
theorem plmn_roundTrip (a b c d e : Nat) (f : Option Nat) (ha : a < 10) (_hb : b < 10)
    (hc : c < 10) (hd : d < 10) (_he : e < 10) (hf : ∀ x, f = some x → x < 10) :
    plmnDigits (b * 16 + a) (f.getD 15 * 16 + c) (e * 16 + d) = (a, b, c, d, e, f) := by
  cases f with
  | none =>
    simp only [plmnDigits, Option.getD_none, Prod.mk.injEq]
    refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
    rw [ite_eq_left (by omega)]
  | some x =>
    have := hf x rfl
    simp only [plmnDigits, Option.getD_some, Prod.mk.injEq]
    refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
    rw [ite_eq_right (by omega)]
    congr 1; omega

/-- Visited-PLMN-Id: the concatenation of MCC and MNC in that encoding. The same format is used
for MDT-Allowed-PLMN-Id and Group-PLMN-Id. -/
@[req "REQ-29272-7.3.9-001" "REQ-29272-7.3.9-002" "REQ-29272-7.3.185-001" "REQ-29272-7.3.185-002"]
def visitedPlmnId (p : PlmnId) : List Nat :=
  plmnOctets p.mcc.d1.val p.mcc.d2.val p.mcc.d3.val
    (match p.mnc.digits with | a :: _ => a.val | [] => 0)
    (match p.mnc.digits with | _ :: b :: _ => b.val | _ => 0)
    (match p.mnc.digits with | _ :: _ :: c :: _ => some c.val | _ => none)

theorem visitedPlmnId_length (p : PlmnId) : (visitedPlmnId p).length = 3 := rfl

/-- MDT data collection happens in the PLMN of MDT-Allowed-PLMN-Id; Group-PLMN-Id uses the same
octets. -/
@[req "REQ-29272-7.3.185-003" "REQ-29272-7.3.191-001" "REQ-29272-7.3.191-002"]
def groupPlmnId (p : PlmnId) : List Nat := visitedPlmnId p

/-- Trace-Reference: MCC and MNC followed by a 3 octet Trace ID. -/
@[req "REQ-29272-7.3.64-001" "REQ-29272-7.3.64-002"]
def traceReference (p : PlmnId) (traceId : Nat) : List Nat :=
  visitedPlmnId p ++ [traceId / 65536 % 256, traceId / 256 % 256, traceId % 256]

theorem traceReference_length (p : PlmnId) (t : Nat) : (traceReference p t).length = 6 := rfl

/-- The Trace ID is recovered. -/
theorem traceReference_id (p : PlmnId) (t : Nat) (h : t < 2 ^ 24) :
    ((traceReference p t).drop 3).foldl (fun a b => a * 256 + b) 0 = t := by
  simp only [traceReference, visitedPlmnId, plmnOctets, List.cons_append, List.nil_append,
    List.drop_succ_cons, List.drop_zero, List.foldl_cons, List.foldl_nil]
  omega

/-- The Visited-Network-Identifier of a dynamically allocated PDN GW:
"mnc<MNC>.mcc<MCC>.3gppnetwork.org". -/
@[req "REQ-29272-7.3.105-001"]
def visitedNetworkIdentifier (mnc mcc : String) : String :=
  "mnc" ++ mnc ++ ".mcc" ++ mcc ++ ".3gppnetwork.org"

/-! ## Time -/

/-- Time-Zone: the offset from UTC in units of 15 minutes, with "+" when ahead of or equal to
UTC and "-" when behind; daylight saving time is part of the value. -/
@[req "REQ-29272-7.3.163-001" "REQ-29272-7.3.163-002" "REQ-29272-7.3.163-003"
  "REQ-29272-7.3.163-004"]
def timeZoneString (quarters : Int) : String :=
  if quarters < 0 then "-" ++ toString quarters.natAbs else "+" ++ toString quarters.natAbs

theorem timeZone_plusTwoHours : timeZoneString 8 = "+8" := by decide

/-- Daylight-Saving-Time: no adjustment, one hour or two hours. -/
@[req "REQ-29272-7.3.164-001"]
def daylightSavingValue (hours : Fin 3) : Nat := hours.val

/-- Local-Time-Zone groups the time zone and the DST adjustment of the UE location. -/
@[req "REQ-29272-7.3.156-001" "REQ-29272-7.3.156-002"]
def localTimeZone (quarters : Int) (dst : Fin 3) : String × Nat :=
  (timeZoneString quarters, daylightSavingValue dst)

/-- Age-Of-Location-Information: minutes since the last network contact. -/
@[req "REQ-29272-7.3.126-001"]
def ageOfLocation (now lastContact : Nat) : Nat := now - lastContact

/-- Subscribed-Periodic-RAU-TAU-Timer in seconds, Service-Gap-Time the minimum seconds in
ECM-IDLE before a new connection request. -/
@[req "REQ-29272-7.3.134-001" "REQ-29272-7.3.223-001"]
def connectionAllowed (now released gap : Nat) : Bool := released + gap ≤ now

theorem serviceGap_blocks (r g : Nat) (h : 0 < g) : connectionAllowed r r g = false := by
  simp [connectionAllowed]; omega

/-- Downlink buffering suggested packet count: whether extended buffering is requested and how
many packets. -/
@[req "REQ-29272-7.3.188-001" "REQ-29272-7.3.188-002"]
def bufferingRequest (count : Option Nat) : Bool × Nat :=
  match count with | some n => (true, n) | none => (false, 0)

/-! ## Numbers in TBCD -/

/-- TBCD: two digits per octet, the first in the low nibble, padded with 1111. -/
def tbcd : List Nat → List Nat
  | [] => []
  | [a] => [15 * 16 + a]
  | a :: b :: r => (b * 16 + a) :: tbcd r

theorem tbcd_length (l : List Nat) : (tbcd l).length = (l.length + 1) / 2 := by
  induction l using tbcd.induct with
  | case1 => simp [tbcd]
  | case2 => simp [tbcd]
  | case3 a b r ih => simp only [tbcd, List.length_cons, ih]; omega

/-- STN-SR: the TBCD digits of the number, without the leading indicators of nature of address
and numbering plan. -/
@[req "REQ-29272-7.3.39-001" "REQ-29272-7.3.39-002"]
def stnSrOctets (digits : List Nat) : List Nat := tbcd digits

/-- SGSN-Number, MME-Number-for-MT-SMS and GMLC-Number: international ISDN numbers of E.164,
TBCD encoded in the same way. -/
@[req "REQ-29272-7.3.102-001" "REQ-29272-7.3.102-002" "REQ-29272-7.3.102-003"
  "REQ-29272-7.3.85-001"]
def sgsnNumberOctets (digits : List Nat) : List Nat := stnSrOctets digits

/-- MME-Number-for-MT-SMS. -/
@[req "REQ-29272-7.3.159-001" "REQ-29272-7.3.159-002" "REQ-29272-7.3.159-003"]
def mmeNumberOctets (digits : List Nat) : List Nat := stnSrOctets digits

/-- The GMLC number and the client identity of an external client. -/
@[req "REQ-29272-7.3.85-002" "REQ-29272-7.3.91-001" "REQ-29272-7.3.91-002"]
def clientIdentityOctets (digits : List Nat) : List Nat := stnSrOctets digits

/-- A-MSISDN uses the same encoding; in ULA it may be present, in IDR when its value changes. -/
@[req "REQ-29272-7.3.157-001" "REQ-29272-7.3.157-002" "REQ-29272-7.3.157-003"]
def aMsisdnIn (inUla changed : Bool) (digits : List Nat) : Option (List Nat) :=
  if inUla || changed then some (stnSrOctets digits) else none

/-! ## Grouped AVPs of the subscription data -/

/-- Terminal-Information and the equipment type: the information about the user's terminal. -/
@[req "REQ-29272-7.3.3-001"]
def terminalInformation (imei svn : Option String) : List (String × String) :=
  (imei.map ("IMEI", ·)).toList ++ (svn.map ("Software-Version", ·)).toList

/-- RAT-Type values of TS 29.212, distinct for WB-E-UTRAN, NB-IoT, LTE-M and their satellite
variants, decide the access restrictions of the UE. -/
@[req "REQ-29272-7.3.13-001"]
def ratRestriction : String → Option Restriction
  | "WB-EUTRAN" => some .wbEutran
  | "NB-IoT" => some .nbIot
  | "LTE-M" => some .lteM
  | "WB-EUTRAN-LEO" => some .wbLeo
  | "NB-IoT-LEO" => some .nbLeo
  | "LTE-M-LEO" => some .mLeo
  | _ => none

/-- Authentication vectors: each AVP holds one vector of its type. -/
inductive VectorKind where | eutran | utran | geran
  deriving DecidableEq, Repr

/-- The octet strings a vector of each kind is made of: RAND, XRES, AUTN and K_ASME for
E-UTRAN; RAND, XRES, AUTN, CK and IK for UTRAN; RAND, SRES and Kc for GERAN. -/
@[req "REQ-29272-7.3.18-001" "REQ-29272-7.3.19-001" "REQ-29272-7.3.20-001"]
def vectorFields : VectorKind → List String
  | .eutran => ["Item-Number", "RAND", "XRES", "AUTN", "KASME"]
  | .utran => ["Item-Number", "RAND", "XRES", "AUTN", "Confidentiality-Key", "Integrity-Key"]
  | .geran => ["Item-Number", "RAND", "SRES", "Kc"]

/-- RAND, XRES, AUTN and K_ASME in their AVPs. -/
@[req "REQ-29272-7.3.53-001" "REQ-29272-7.3.54-001" "REQ-29272-7.3.55-001" "REQ-29272-7.3.56-001"]
def eutranVectorComplete (fields : List String) : Bool :=
  ["RAND", "XRES", "AUTN", "KASME"].all (· ∈ fields)

theorem eutranVector_complete : eutranVectorComplete (vectorFields .eutran) = true := by decide

/-- The keys of the other vectors: CK, IK, Kc and SRES in their AVPs. -/
@[req "REQ-29272-7.3.57-001" "REQ-29272-7.3.58-001" "REQ-29272-7.3.59-001" "REQ-29272-7.3.60-001"]
def legacyVectorKeys : VectorKind → List String
  | .utran => ["Confidentiality-Key", "Integrity-Key"]
  | .geran => ["SRES", "Kc"]
  | .eutran => []

/-- APN-OI-Replacement replaces the APN Operator Identifier for non-roaming and home routed
traffic; it is a dot separated label string. -/
@[req "REQ-29272-7.3.32-001" "REQ-29272-7.3.32-002"]
def apnFqdn (ni : String) (operatorIdentifier : String) (replacement : Option String)
    (localBreakout : Bool) : String :=
  ni ++ "." ++ (if localBreakout then operatorIdentifier
    else replacement.getD operatorIdentifier)

theorem apnFqdn_replaced (n o r : String) : apnFqdn n o (some r) false = n ++ "." ++ r := rfl

/-- The APN-Configuration AVP format: the Context-Identifier is followed by the other AVPs of
the subscribed APN. -/
@[req "REQ-29272-7.3.35-005"]
def apnConfigurationFormat : List String :=
  ["Context-Identifier", "PDN-Type", "Service-Selection", "EPS-Subscribed-QoS-Profile", "AMBR"]

/-- VPLMN-Dynamic-Address-Allowed: whether the UE may use a PDN GW in the VPLMN too. -/
@[req "REQ-29272-7.3.38-001"]
def pdnGwDomains (vplmnAllowed : Bool) : List String :=
  if vplmnAllowed then ["HPLMN", "VPLMN"] else ["HPLMN"]

/-- MIP-Home-Agent-Address is the PDN GW address to use. -/
@[req "REQ-29272-7.3.42-001"]
def pgwAddress (homeAgentAddress : String) : String := homeAgentAddress

/-- MIP-Home-Agent-Host holds an FQDN of the PDN GW to resolve by DNS: Destination-Host is the
PGW host name (TS 29.303 4.3.2) and Destination-Realm its realm. -/
@[req "REQ-29272-7.3.43-001" "REQ-29272-7.3.43-002" "REQ-29272-7.3.43-003"]
structure HomeAgentHost where
  destinationHost : String
  destinationRealm : String
  deriving DecidableEq, Repr

/-- Zone code of the regional subscription (TS 23.003 4.4). -/
@[req "REQ-29272-7.3.52-001"]
def zoneAllowed (zones : List Nat) (zc : Nat) : Bool := zc ∈ zones

/-- Trace-Data holds the trace function information, GPRS-Subscription-Data the GPRS profile. -/
@[req "REQ-29272-7.3.63-001" "REQ-29272-7.3.72-001"]
def gprsProfile (d : SubscriptionData) : Option (List PdpContext) := d.gprs

/-- CSG-Subscription-Data: CSG-Id with optional Visited-PLMN-Id, expiration date and APNs
allowed through Local IP Access. -/
@[req "REQ-29272-7.3.78-001"]
def csgAllows (c : CsgSubscription) (apn : String) (now : Nat) : Bool :=
  (c.expiry.map (decide <| now < ·)).getD true && apn ∈ c.lipaApns

theorem csg_expired (c : CsgSubscription) (a : String) (n e : Nat) (h : c.expiry = some e)
    (he : e ≤ n) : csgAllows c a n = false := by
  have : ¬ n < e := by omega
  simp [csgAllows, h, this]

/-- CSG-Id is padded with zero bits at the least significant end. -/
@[req "REQ-29272-7.3.79-001"]
def csgIdPadded (csgId bits : Nat) : Nat := csgId * 2 ^ (32 - bits)

theorem csgIdPadded_low (c b : Nat) : csgIdPadded c b % 2 ^ (32 - b) = 0 := by
  simp [csgIdPadded, Nat.mul_mod_left]

/-- LCS-Info: GMLCs of the HPLMN permitted to request the location, the privacy exception list
(S6d only) and the MO-LR list. -/
@[req "REQ-29272-7.3.84-001" "REQ-29272-7.3.84-002" "REQ-29272-7.3.84-003" "REQ-29272-7.3.84-004"]
structure LcsInfo where
  gmlcList : List (List Nat) := []
  privacyExceptions : List Nat := []
  moLr : List Nat := []
  deriving Repr

/-- The LCS data sent on an interface: the privacy list is for S6d only. -/
def LcsInfo.sentOn (l : LcsInfo) (i : Interface) : LcsInfo :=
  match i with | .s6d => l | .s6a => { l with privacyExceptions := [] }

theorem lcs_privacy_s6d_only (l : LcsInfo) : (l.sentOn .s6a).privacyExceptions = [] := rfl

/-- LCS-PrivacyException, External-Client, Service-Type and MO-LR name the clients, service
types and MO-LR classes allowed. -/
@[req "REQ-29272-7.3.86-001" "REQ-29272-7.3.90-001" "REQ-29272-7.3.94-001" "REQ-29272-7.3.96-001"]
def lcsClientAllowed (allowed : List Nat) (client : Nat) : Bool := client ∈ allowed

/-- Teleservice-List and Call-Barring-Info: service codes of the SMS related teleservices and
barring services. -/
@[req "REQ-29272-7.3.99-001" "REQ-29272-7.3.101-001"]
def smsServiceSubscribed (codes : List Nat) (code : Nat) : Bool := code ∈ codes

/-! ## State and location -/

/-- User-State values. -/
inductive UserState where
  | detached | attachedNotReachableForPaging | attachedReachableForPaging
  | connectedNotReachableForPaging | connectedReachableForPaging | reserved
  deriving DecidableEq, Repr

/-- Value on the wire. -/
def UserState.value : UserState → Nat
  | .detached => 0 | .attachedNotReachableForPaging => 1 | .attachedReachableForPaging => 2
  | .connectedNotReachableForPaging => 3 | .connectedReachableForPaging => 4 | .reserved => 5

/-- What the HSS reports for a user state. An HSS receiving the reserved value 5 (from a pre
Rel-12 node) considers the UE not reachable and reports "Network determined not reachable";
"attached, not reachable for paging" (1) is a normal SGSN state. -/
@[req "REQ-29272-7.3.114-001" "REQ-29272-7.3.114-002"]
def reportedState (s : UserState) : String :=
  match s with
  | .reserved => "Network determined not reachable"
  | .attachedNotReachableForPaging => "Attached not reachable"
  | .detached => "Detached"
  | .attachedReachableForPaging => "Attached reachable"
  | _ => "Connected"

/-- MME and SGSN do not send the reserved value over S6a/S6d. -/
def userStateSendable (s : UserState) : Bool := s != .reserved

theorem reported_not_reachable_iff (s : UserState) :
    reportedState s = "Network determined not reachable" ↔ s = .reserved := by
  cases s <;> simp [reportedState]

/-- EPS-User-State and EPS-Location-Information group the MME and SGSN parts. -/
@[req "REQ-29272-7.3.110-001" "REQ-29272-7.3.111-001" "REQ-29272-7.3.112-001"
  "REQ-29272-7.3.113-001"]
structure EpsUserState where
  mme : Option UserState := none
  sgsn : Option UserState := none
  deriving DecidableEq, Repr

/-- MME-Location-Information and SGSN-Location-Information: cell, tracking or routing area, and
for monitoring the eNodeB-ID. -/
@[req "REQ-29272-7.3.115-001" "REQ-29272-7.3.115-002" "REQ-29272-7.3.116-001"]
structure EpsLocation where
  cellGlobalId : Option String := none
  areaIdentity : Option String := none
  enodebId : Option String := none
  deriving DecidableEq, Repr

/-- The octet string identities of the location: E-UTRAN cell, tracking area, cell, routing
area. -/
@[req "REQ-29272-7.3.117-001" "REQ-29272-7.3.118-001" "REQ-29272-7.3.119-001"
  "REQ-29272-7.3.120-001"]
def locationIdentityKinds1 : List String :=
  ["E-UTRAN-Cell-Global-Identity", "Tracking-Area-Identity", "Cell-Global-Identity",
    "Routing-Area-Identity"]

/-- Location area, service area, geographical and geodetic information, and the NR cell. -/
@[req "REQ-29272-7.3.121-001" "REQ-29272-7.3.122-001" "REQ-29272-7.3.123-001"
  "REQ-29272-7.3.124-001"]
def locationIdentityKinds2 : List String :=
  ["Location-Area-Identity", "Service-Area-Identity", "Geographical-Information",
    "Geodetic-Information"]

/-- The NR cell global identity (TS 23.003). -/
@[req "REQ-29272-7.3.251-001"]
def nrCellIdentity (ncgi : String) : String := ncgi

/-- Active-APN: a dynamically established APN, so that the HSS can restore it. -/
@[req "REQ-29272-7.3.127-001" "REQ-29272-7.3.127-002"]
structure ActiveApn where
  contextId : Nat
  serviceSelection : Option String := none
  pgw : Mip6AgentInfo := {}
  visitedNetwork : Option String := none
  deriving Repr

/-! ## Indicators and permissions -/

/-- UE-SRVCC-Capability: whether the UE supports SRVCC. -/
@[req "REQ-29272-7.3.130-001" "REQ-29272-7.3.132-001"]
def srvccAndLipa (ueSrvcc vplmnLipa : Bool) : Bool × Bool := (ueSrvcc, vplmnLipa)

/-- MDT-Configuration (TS 32.422) and Area-Scope. -/
@[req "REQ-29272-7.3.136-001" "REQ-29272-7.3.136-002" "REQ-29272-7.3.138-001"]
def mdtActive (userConsent : Bool) (configured : Bool) : Bool := userConsent && configured

/-- MDT-User-Consent: whether the user consented; absent in an IDR it is unchanged, and it is
sent whether or not the node supports the Trace feature. -/
@[req "REQ-29272-7.3.148-001" "REQ-29272-7.3.148-002" "REQ-29272-7.3.148-003"]
def consentAfterIdr (previous received : Option Bool) : Option Bool := received.or previous

theorem consent_unchanged (p : Option Bool) : consentAfterIdr p none = p := rfl

/-- Subscribed-VSRVCC: absent in an IDR unchanged, absent in a ULA means not subscribed. -/
@[req "REQ-29272-7.3.150-001" "REQ-29272-7.3.150-002" "REQ-29272-7.3.150-003"]
def vsrvccAfter (previous : Bool) (received : Option Bool) (isUla : Bool) : Bool :=
  received.getD (if isUla then false else previous)

theorem vsrvcc_ula_absent (p : Bool) : vsrvccAfter p none true = false := rfl

/-- Equivalent-PLMN-List: the equivalent PLMNs of the registered PLMN. -/
@[req "REQ-29272-7.3.151-001"]
def equivalentPlmns (registered : String) (list : List String) : List String :=
  list.filter (· != registered)

/-- SMS-Register-Request: the node requires, prefers not to, or has no preference. -/
inductive SmsRegisterRequest where | required | notPreferred | noPreference
  deriving DecidableEq, Repr

/-- A ULR changing the SMS registration may not set "Skip Subscriber Data"; without the AVP no
change is requested. -/
@[req "REQ-29272-7.3.162-001" "REQ-29272-7.3.162-002" "REQ-29272-7.3.162-003"]
def smsRequestCompatible (request : Option SmsRegisterRequest) (skipFlag : Bool) : Bool :=
  request.isNone || !skipFlag

theorem smsRequest_absent (s : Bool) : smsRequestCompatible none s = true := rfl

/-- Restoration-Priority: the relative priority of a PDN connection among those to the same APN
when restoring after an SGW or PGW failure. -/
@[req "REQ-29272-7.3.174-001"]
def restoreFirst (a b : Nat) : Bool := a ≤ b

/-- SGs-MME-Identity is in 7.3.175 (`sgsMmeIdentity`); Coupled-Node-Diameter-ID the S6a or S6d
identity of the other part of a combined node. -/
@[req "REQ-29272-7.3.177-001"]
def coupledIdentity (i : Interface) (mme sgsn : String) : String :=
  match i with | .s6a => sgsn | .s6d => mme

/-- ProSe subscription data. -/
@[req "REQ-29272-7.3.180-001"]
def proseSubscribed (d : SubscriptionData) : Bool := d.prose.isSome

/-- A Reset-ID names, uniquely within the HSS realm, a resource that may fail or restart. -/
@[req "REQ-29272-7.3.184-001"]
def resetIdKey (hssRealm resetId : String) : String × String := (hssRealm, resetId)

theorem resetId_unique_in_realm (r a b : String) (h : a ≠ b) : resetIdKey r a ≠ resetIdKey r b :=
  fun e => h (Prod.mk.inj e).2

/-- Adjacent-PLMNs and Adjacent-Access-Restriction-Data: the PLMNs a UE is likely to be handed
over to, with their access restrictions. -/
@[req "REQ-29272-7.3.186-001" "REQ-29272-7.3.187-001"]
def adjacentRestrictionAllows (table : List (String × Nat)) (plmn : String) (r : Restriction) :
    Bool := ((table.lookup plmn).map fun m => !restricts m r).getD true

/-- IMSI-Group-Id: a grouped AVP naming the group (Group-Service-Id, Group-PLMN-Id and
Local-Group-Id, operator defined). -/
@[req "REQ-29272-7.3.189-001" "REQ-29272-7.3.189-002" "REQ-29272-7.3.192-001"]
structure ImsiGroupId where
  service : Nat
  plmn : List Nat
  localGroup : List UInt8
  deriving Repr

/-- Group-Service-Id identifies the service using the group; values above 1000 are for home
operator use and are not sent outside the HPLMN unless agreements allow it. -/
@[req "REQ-29272-7.3.190-001" "REQ-29272-7.3.190-002"]
def groupSendable (serviceId : Nat) (outsideHplmn agreement : Bool) : Bool :=
  !(decide (1000 < serviceId) && outsideHplmn) || agreement

/-- A home specific group leaves the HPLMN only under a roaming agreement. -/
theorem home_group_stays (s : Nat) (h : 1000 < s) : groupSendable s true false = false := by
  simp [groupSendable, h]

/-! ## Monitoring and communication patterns -/

/-- AESE-Communication-Pattern: a reference ID, or a reference ID for deletion, is present, and
with "Extended Reference IDs" the 64 bit variants are used instead of the 32 bit ones. -/
@[req "REQ-29272-7.3.193-001" "REQ-29272-7.3.193-002"]
def patternValid (ref refExt del delExt : Option Nat) (extended : Bool) : Bool :=
  (ref.isSome || refExt.isSome || del.isSome || delExt.isSome) &&
    (!extended || (ref.isNone && del.isNone))

/-- A Monitoring-Event-Configuration as sent over S6a/S6d. -/
structure MonitoringConfig where
  scefRealm : Option String
  monitoringType : Nat
  maximumReports : Option Nat := none
  locationType : Option Nat := none
  forDeletion : Bool := false
  externalId : Option String := none
  deriving DecidableEq, Repr

/-- Over S6a/S6d the SCEF-Realm is present (from the Origin-Realm of the SCEF request), the
report limit is absent for availability after DDN failure (6) and at most one for last known
location reporting (2, type 1). -/
@[req "REQ-29272-7.3.195-001" "REQ-29272-7.3.195-002" "REQ-29272-7.3.195-004"
  "REQ-29272-7.3.195-005"]
def MonitoringConfig.valid (c : MonitoringConfig) : Bool :=
  c.scefRealm.isSome && (c.monitoringType != 6 || c.maximumReports.isNone) &&
    (c.monitoringType != 2 || c.locationType != some 1 || c.maximumReports.all (· ≤ 1))

/-- The Monitoring-Type only counts together with the reference ID; for a deletion it is
ignored. -/
@[req "REQ-29272-7.3.195-003"]
def MonitoringConfig.effectiveType (c : MonitoringConfig) : Option Nat :=
  if c.forDeletion then none else some c.monitoringType

/-- The external identifier of the event is the specific one, else the default of the
subscription. -/
@[req "REQ-29272-7.3.195-006" "REQ-29272-7.3.195-007"]
def MonitoringConfig.externalIdentifier (c : MonitoringConfig) (default_ : String) : String :=
  c.externalId.getD default_

/-- Monitoring-Event-Report: for UE reachability the information is REACHABLE_FOR_DATA; for PDN
connectivity status the report lists the active PDNs with status CREATED; with extended
references the 32 bit identifier is sent but discarded. -/
structure MonitoringReport where
  monitoringType : Nat
  reachability : Option Nat := none
  pdnStatuses : List Nat := []
  scefRefId : Nat := 0
  scefRefIdExt : Option Nat := none
  deriving DecidableEq, Repr

/-- The S6a/S6d constraints on a report. -/
@[req "REQ-29272-7.3.196-001" "REQ-29272-7.3.196-002" "REQ-29272-7.3.196-003"]
def MonitoringReport.valid (r : MonitoringReport) : Bool :=
  (r.monitoringType != 1 || r.reachability == some 1) &&
    (r.monitoringType != 10 || r.pdnStatuses.all (· == 0))

/-- The reference used by the receiver. -/
@[req "REQ-29272-7.3.196-004"]
def MonitoringReport.reference (r : MonitoringReport) : Nat := r.scefRefIdExt.getD r.scefRefId

theorem extended_reference_wins (r : MonitoringReport) (x : Nat) (h : r.scefRefIdExt = some x) :
    r.reference = x := by simp [MonitoringReport.reference, h]

/-- UE-Reachability-Configuration: over S6a/S6d the Reachability-Type has bit 0 (SMS) cleared
and bit 1 (data) set. -/
@[req "REQ-29272-7.3.197-001" "REQ-29272-7.3.197-002"]
def reachabilityTypeValid (mask : Nat) : Bool := !mask.testBit 0 && mask.testBit 1

theorem reachabilityType_data : reachabilityTypeValid 2 = true := by decide

/-- Supported-Services groups the bit masks of the services the node supports. -/
@[req "REQ-29272-7.3.199-001"]
structure SupportedServices where
  monitoringEvents : Nat := 0
  deriving DecidableEq, Repr

/-- Bits of Supported-Monitoring-Events (table 7.3.200-1). -/
inductive MonitoringBit where
  | ueAndUiccAssociation | ueReachability | location | lossOfConnectivity | communicationFailure
  | roamingStatus | availabilityAfterDdn | idleStatus | pdnConnectivity | satSf
  deriving DecidableEq, Repr

/-- Bit number of each monitoring event. -/
@[req "REQ-29272-7.3.200-001" "REQ-29272-7.3.200-002"]
def MonitoringBit.bit : MonitoringBit → Nat
  | .ueAndUiccAssociation => 0 | .ueReachability => 1 | .location => 2 | .lossOfConnectivity => 3
  | .communicationFailure => 4 | .roamingStatus => 5 | .availabilityAfterDdn => 6
  | .idleStatus => 7 | .pdnConnectivity => 8 | .satSf => 9

/-- A service is supported when its bit is set. -/
def SupportedServices.supports (s : SupportedServices) (b : MonitoringBit) : Bool :=
  s.monitoringEvents.testBit b.bit

/-- The bits for reachability, location, loss of connectivity and communication failure. -/
@[req "REQ-29272-7.3.200-003" "REQ-29272-7.3.200-004" "REQ-29272-7.3.200-005"
  "REQ-29272-7.3.200-006"]
def supportedCoreEvents (s : SupportedServices) : List Bool :=
  [s.supports .ueReachability, s.supports .location, s.supports .lossOfConnectivity,
    s.supports .communicationFailure]

/-- The bits for DDN failure availability, idle status, PDN connectivity and satellite store
and forward. -/
@[req "REQ-29272-7.3.200-007" "REQ-29272-7.3.200-008" "REQ-29272-7.3.200-009"
  "REQ-29272-7.3.200-010"]
def supportedOtherEvents (s : SupportedServices) : List Bool :=
  [s.supports .availabilityAfterDdn, s.supports .idleStatus, s.supports .pdnConnectivity,
    s.supports .satSf]

/-- DRMP may set the DSCP marking of the message. -/
@[req "REQ-29272-7.3.203-001"]
def dscpFromPriority (priority : Option Nat) (marking : Nat → Nat) : Option Nat :=
  priority.map marking

/-- SCEF-Realm and the Emergency-Info: the SCEF's realm, and the PDN GW for emergency
connections. -/
@[req "REQ-29272-7.3.207-001" "REQ-29272-7.3.210-001" "REQ-29272-7.3.210-002"]
def scefAndEmergency (realm pgw : String) : String × String := (realm, pgw)

/-- V2X-Subscription-Data for LTE sidelink, MBSFN-Area and ProSe parameters. -/
@[req "REQ-29272-7.3.212-001" "REQ-29272-7.3.219-001"]
def v2xSubscribed (d : SubscriptionData) : Bool := d.v2x.isSome

/-- Subscribed-ARPI is the Additional RRM Policy Index; IAB-Operation-Permission says whether
IAB operation is allowed; V2X-Subscription-Data-Nr is for NR sidelink. -/
@[req "REQ-29272-7.3.233-001" "REQ-29272-7.3.234-001" "REQ-29272-7.3.235-001"]
structure RadioSubscription where
  arpi : Option Nat := none
  iabAllowed : Bool := false
  v2xNr : Bool := false
  deriving DecidableEq, Repr

/-- UE-PC5-QoS and its flows: the 5QI (a PQI for PC5) and, for GBR flows only, the bit
rates. -/
structure Pc5Flow where
  fiveQi : Nat
  gbr : Bool := false
  bitrates : Option (Nat × Nat) := none
  deriving DecidableEq, Repr

/-- The PC5 QoS flows of a user. -/
@[req "REQ-29272-7.3.236-001" "REQ-29272-7.3.237-001" "REQ-29272-7.3.238-001"
  "REQ-29272-7.3.238-002"]
structure Pc5Qos where
  flows : List Pc5Flow
  deriving Repr

/-- Flow bit rates are for GBR flows only. -/
@[req "REQ-29272-7.3.239-001"]
def Pc5Flow.valid (f : Pc5Flow) : Bool := f.gbr || f.bitrates.isNone

/-- MDT configuration of NR, the sensor measurements of TS 32.422, and the priority of the trace
reporting consumer URI over the collection entity. -/
@[req "REQ-29272-7.3.245-001" "REQ-29272-7.3.245-002" "REQ-29272-7.3.250-001"]
def mdtNrActive (consent configured : Bool) : Bool := consent && configured

/-- With both a collection entity and a consumer URI, the URI is used. -/
@[req "REQ-29272-7.3.252-001"]
def traceDestination (entity uri : Option String) : Option String := uri.or entity

theorem trace_uri_priority (e : Option String) (u : String) :
    traceDestination e (some u) = some u := rfl

/-- SF-ULR-Timestamp: the UTC time the satellite on board MME got the NAS request. -/
@[req "REQ-29272-7.3.254-001"]
def sfTimestampElement (nasReceived : Option Nat) : Option Nat := nasReceived

end FiveGLean.TS29272
