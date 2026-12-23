/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24229.HeaderFields

/-!
# TS 24.229 clause 7.2A: extensions to header fields and URI parameters

Authentication "integrity-protected" values, P-Access-Network-Info and P-Charging-Vector
coding, the media security mechanisms, ICSI and IARI, phone-context and related URI
parameters.
-/

namespace FiveGLean.TS24229

open FiveGLean.Spec

/-! ## "integrity-protected" (clause 7.2A.2) -/

inductive IntegrityProtected where
  | yes
  | no
  | tlsYes
  | tlsPending
  | tlsConnected
  | ipAssocYes
  | ipAssocPending
  | authDone
  deriving DecidableEq, Repr

/-- Whether the S-CSCF challenges a REGISTER: it skips authentication for "auth-done" and
challenges "tls-pending" without a valid challenge response. -/
@[req "REQ-24229-7.2A.2.3-001" "REQ-24229-7.2A.2.3-002"]
def mustChallenge (p : IntegrityProtected) (validResponse policy : Bool) : Bool :=
  match p with
  | .authDone => false
  | .tlsPending => !validResponse
  | .tlsYes => policy
  | .yes | .ipAssocYes => false
  | _ => !validResponse

theorem authDone_skips (v pol : Bool) : mustChallenge .authDone v pol = false := rfl

/-! ## P-Access-Network-Info (clause 7.2A.4) -/

/-- The parameters a UE shall not insert. -/
def forbiddenUeParameters : List String :=
  ["local-time-zone", "daylight-saving-time", "gstn-location", "GSTN",
    "untrusted-non-3GPP-VIRTUAL-EPC"]

@[req "REQ-24229-7.2A.4.2-001"]
def uePaniParameters (params : List String) : List String :=
  params.filter (!forbiddenUeParameters.contains ·)

theorem ue_never_sends_forbidden (ps : List String) :
    ∀ p ∈ uePaniParameters ps, p ∉ forbiddenUeParameters := by
  intro p hp
  simpa [uePaniParameters] using (List.mem_filter.mp hp).2

/-- The access family of the access type, which decides the location parameter. -/
inductive AccessFamily where
  | cdma1x
  | hrpd
  | umb
  | xdsl
  | eUtran
  | eUtranClass
  | proSeRelay
  | ethernet
  | fiber
  | gstn
  | dvbRcs2
  deriving DecidableEq, Repr

/-- The location parameter of the access family. -/
@[req "REQ-24229-7.2A.4.3-009" "REQ-24229-7.2A.4.3-013"
  "REQ-24229-7.2A.4.3-014" "REQ-24229-7.2A.4.3-015"]
def locationParameter : AccessFamily → String
  | .cdma1x | .hrpd | .umb => "ci-3gpp2"
  | .xdsl => "dsl-location"
  | .eUtran | .eUtranClass | .proSeRelay => "utran-cell-id-3gpp"
  | .ethernet => "eth-location"
  | .fiber => "fiber-location"
  | .gstn => "gstn-location"
  | .dvbRcs2 => "dvb-rcs2-node-id"

theorem locationParameter_examples :
    locationParameter .eUtran = "utran-cell-id-3gpp" ∧
    locationParameter .dvbRcs2 = "dvb-rcs2-node-id" := ⟨rfl, rfl⟩

/-- The "ci-3gpp2" coding is that of the Cellular-Network-Info header field. -/
@[req "REQ-24229-7.2A.4.3-001" "REQ-24229-7.2A.4.3-002"
  "REQ-24229-7.2A.4.3-003" "REQ-24229-7.2A.4.3-004"]
def paniCi3gpp2 (sid nid pzid baseId : Option Nat) : List Char :=
  ci3gpp2OneX sid nid pzid baseId

@[req "REQ-24229-7.2A.4.3-005" "REQ-24229-7.2A.4.3-006"
  "REQ-24229-7.2A.4.3-007" "REQ-24229-7.2A.4.3-008"]
def paniCiValid (accessType : String) (v : List Char) : Bool :=
  validCi3gpp2 (ci3gpp2Lengths accessType) v

#guard paniCiValid "3GPP2-1X" (paniCi3gpp2 (some 1) none none none)

/-- The "dvb-rcs2-node-id" fields: NCC, satellite and beam identifiers and SVN-MAC in
hexadecimal, comma separated. -/
@[req "REQ-24229-7.2A.4.3-016"]
def dvbNodeId (ncc satellite beam mac : Nat) : String :=
  String.intercalate "," [String.ofList (hexField 2 (some ncc)),
    String.ofList (hexField 2 (some satellite)), String.ofList (hexField 4 (some beam)),
    String.ofList (hexField 6 (some mac))]

#guard dvbNodeId 0x3A 0xF5 0xEA23 0xE40AB9 == "3A,F5,EA23,E40AB9"

/-! ## P-Charging-Vector (clause 7.2A.5) -/

/-- The kinds of inter operator identifier. -/
inductive IoiType where
  | type1
  | type2
  | type3
  deriving DecidableEq, Repr

/-- Type 1 and type 3 IOIs are quoted strings with a prefix; type 2 is the value. -/
@[req "REQ-24229-7.2A.5.2.1-002"]
def encodeIoi : IoiType → String → String
  | .type1, v => "\"Type 1" ++ v ++ "\""
  | .type2, v => v
  | .type3, v => "\"Type 3" ++ v ++ "\""

#guard encodeIoi .type1 "home1.net" == "\"Type 1home1.net\""
#guard encodeIoi .type2 "visited2.net" == "visited2.net"

/-- A charging identifier received in binary is sent in hexadecimal. -/
@[req "REQ-24229-7.2A.5.2.2-001" "REQ-24229-7.2A.5.2.10-001" "REQ-24229-7.2A.5.2.7-001"]
def encodeChargingId (v : Nat) : List Char := Nat.toDigits 16 v

/-- And decoded back on reception. -/
@[req "REQ-24229-7.2A.5.2.2-002" "REQ-24229-7.2A.5.2.4-001" "REQ-24229-7.2A.5.2.10-002"
  "REQ-24229-7.2A.5.2.7-002"]
def decodeChargingId (cs : List Char) : Nat :=
  cs.foldl (fun acc c =>
    16 * acc + (if c.isDigit then c.toNat - '0'.toNat
      else if 'a' ≤ c && c ≤ 'f' then c.toNat - 'a'.toNat + 10
      else c.toNat - 'A'.toNat + 10)) 0

def gcidRoundTrip (v : Nat) : Bool := decodeChargingId (encodeChargingId v) == v

#guard gcidRoundTrip 0 && gcidRoundTrip 255 && gcidRoundTrip 123456789

def ecidRoundTrip (v : Nat) : Bool := gcidRoundTrip v

/-- The access network charging information can be absent. -/
def accessChargingInfo (multimediaSession : Bool) (info : Option String) : Option String :=
  if multimediaSession then info else none

/-- A DOCSIS bcid is hexadecimal with leading zeroes possibly suppressed. -/
@[req "REQ-24229-7.2A.5.2.5-001" "REQ-24229-7.2A.5.2.5-002"]
def bcid (v : Nat) : List Char := encodeChargingId v

#guard bcid 0x1F == "1f".toList

/-! ## "orig", security mechanisms, ICSI and IARI (clauses 7.2A.6 to 7.2A.9) -/

/-- An IBCF keeps the "orig" parameter of the topmost Route, or may append it. -/
def ibcfOrig (received appends : Bool) : Bool := received || appends

/-- A media plane mechanism, labelled "mediasec", is optional for a media stream. -/
structure SecurityMechanism where
  name : String
  mediasec : Bool := false
  deriving DecidableEq, Repr

/-- The media plane mechanism names are distinct from the signalling ones. -/
def mediaMechanisms : List String :=
  ["sdes-srtp", "msrp-tls", "bfcp-tls", "udptl-dtls", "dtls-srtp"]

def signallingMechanisms : List String := ["digest", "tls", "ipsec-ike", "ipsec-man",
  "ipsec-3gpp"]

@[req "REQ-24229-7.2A.7.2.1-001"]
theorem media_names_distinct :
    ∀ n ∈ mediaMechanisms, n ∉ signallingMechanisms := by
  simp [mediaMechanisms, signallingMechanisms]

/-- Any mechanism supported by both ends may protect a stream, or none. -/
@[req "REQ-24229-7.2A.7.2.2-001" "REQ-24229-7.2A.7.2.2-002"]
def chooseMediaSecurity (client server : List SecurityMechanism) : List String :=
  (client.filter fun c => c.mediasec && server.any fun s => s.mediasec && s.name == c.name).map
    (·.name)

/-- An ICSI is refined by subclass identifiers; the specialisation "is a" the general
one. -/
@[req "REQ-24229-7.2A.8.1-001" "REQ-24229-7.2A.8.1-002"]
def isA (specialised general : List String) : Bool := general.isPrefixOf specialised

theorem isA_specialise (g s : List String) : isA (g ++ s) g = true := by
  simp [isA]

#guard isA ["mmtel", "hd-video"] ["mmtel"]

/-- Where an ICSI URN may be carried. -/
inductive UrnCarrier where
  | featureTag
  | featureCapability
  | serviceHeader
  deriving DecidableEq, Repr

/-- In a feature tag or capability the characters outside the value syntax are percent
encoded; the P-Asserted-Service header field carries the URN itself. -/
@[req "REQ-24229-7.2A.8.2-001" "REQ-24229-7.2A.8.2-004"]
def needsPercentEncoding : UrnCarrier → Bool
  | .featureTag | .featureCapability => true
  | .serviceHeader => false

def iariNeedsPercentEncoding : Bool := needsPercentEncoding .featureTag

/-! ## "phone-context" and other URI parameters (clauses 7.2A.10 to 7.2A.23) -/

/-- The IP-CAN information a "phone-context" is built from. -/
inductive PhoneContextSource where
  | plmn (mcc mnc kind : String)
  | snpn (mcc mnc nid : String)
  | wlan (ssid mac : String)
  | location (value kind : String)
  | unknown
  deriving DecidableEq, Repr

/-- The "domainlabel" syntax of RFC 3966. -/
def isDomainLabel (s : String) : Bool :=
  !s.isEmpty && s.all (fun c => c.isAlphanum || c == '-') && !s.startsWith "-" && !s.endsWith "-"

/-- The domain name is built from the access information, prefixed to the home domain; an
SSID that is not a domain label is left out. -/
def phoneContextDomain (home : String) : PhoneContextSource → String
  | .plmn mcc mnc kind => String.intercalate "." [mcc, mnc, kind, home]
  | .snpn mcc mnc nid => String.intercalate "." [mcc, mnc, nid, "5gs-snpn", home]
  | .wlan ssid mac =>
      String.intercalate "." ((if isDomainLabel ssid then [ssid] else []) ++ [mac, "i-wlan", home])
  | .location v kind => String.intercalate "." [v, kind, home]
  | .unknown => "geo-local." ++ home

#guard phoneContextDomain "home1.net" (.plmn "216" "01" "gprs") == "216.01.gprs.home1.net"
#guard phoneContextDomain "home1.net" (.wlan "" "000cf1126028") == "000cf1126028.i-wlan.home1.net"
#guard phoneContextDomain "home1.net" (.wlan "BU Airport" "000cf1126028") ==
  "000cf1126028.i-wlan.home1.net"
#guard phoneContextDomain "home1.net" (.wlan "BU-Airport" "000cf1126028") ==
  "BU-Airport.000cf1126028.i-wlan.home1.net"

/-- The originating UE does not populate "cpc" and "oli"; the operator language is in
Accept-Language. -/
@[req "REQ-24229-7.2A.12.3-002"]
def originatingUeParameters (params : List String) : List String :=
  params.filter fun p => p != "cpc" && p != "oli"

theorem originating_no_cpc (ps : List String) :
    "cpc" ∉ originatingUeParameters ps ∧ "oli" ∉ originatingUeParameters ps := by
  simp [originatingUeParameters]

/-- Registrations with the "sos" parameter never overwrite a previous contact. -/
@[req "REQ-24229-7.2A.13.3-001"]
def addContact (sos : Bool) (contacts : List (String × Bool)) (uri : String) :
    List (String × Bool) :=
  if sos then contacts ++ [(uri, true)]
  else contacts.filter (·.1 != uri) ++ [(uri, false)]

theorem sos_keeps (cs : List (String × Bool)) (u : String) :
    ∀ c ∈ cs, c ∈ addContact true cs u := by
  intro c hc
  simp [addContact, hc]

/-- Which roles may support a URI parameter. -/
inductive Role where
  | ua
  | proxy
  | applicationServer
  | ibcfExit
  deriving DecidableEq, Repr

@[req "REQ-24229-7.2A.17.3-001" "REQ-24229-7.2A.20.3-001"
  "REQ-24229-7.2A.23.3-001"]
def parameterRoles (name : String) : List Role :=
  if name = "rcd-np" then [.applicationServer, .ibcfExit]
  else [.applicationServer, .proxy]

/-- Where the thig-path URI may be carried. -/
inductive ThigPathCarrier where
  | featureCapability
  | assertedIdentity
  deriving DecidableEq, Repr

/-- The thig-path URI is a "g.3gpp.thig-path" feature capability value or a
P-Asserted-Identity value. -/
@[req "REQ-24229-7.2A.19.2-001" "REQ-24229-7.2A.19.2-002" "REQ-24229-7.2A.19.2-003"]
def thigPathCarriers : List ThigPathCarrier := [.featureCapability, .assertedIdentity]

end FiveGLean.TS24229
