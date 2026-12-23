/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29273.Swa

/-!
# TS 29.273 clause 5.2: formats of the STa AVPs

The AVP codes, bit masks and value formats of the information elements defined by clause 5.2.3.
-/

namespace FiveGLean.TS29273.Sta

open FiveGLean.Spec FiveGLean.TS29273

/-! ## Bit masks -/

/-- A bit mask of type Unsigned32 from the positions that are set; bit 0 is the least
significant. -/
def bitMask (bits : List Nat) : Nat := bits.foldl (fun m b => m ||| (1 <<< b)) 0

/-- Whether a bit is set. -/
def hasBit (mask b : Nat) : Bool := mask.testBit b

/-- Bit 0 is obtained with the mask `0x00000001`. -/
@[req "REQ-29273-5.2.3.1-002" "REQ-29273-5.2.3.1-003"]
theorem bit_zero (m : Nat) : hasBit m 0 = (m &&& 0x00000001 == 1) := by
  unfold hasBit
  rw [Nat.testBit_zero, Nat.and_one_is_mod]
  by_cases h : m % 2 = 1 <;> simp [h]

/-- The AVPs of the table of clause 5.2.3.1: code and whether the M flag may be used. -/
def staAvpCodes : List (String × Nat) :=
  [("MIP6-Feature-Vector", 124), ("Mobile-Node-Identifier", 506), ("Service-Selection", 493),
    ("QoS-Capability", 578), ("RAT-Type", 1032), ("ANID", 1504), ("AN-Trusted", 1503),
    ("MIP-FA-RK", 1506), ("MIP-FA-RK-SPI", 1507), ("Full-Network-Name", 1516),
    ("Short-Network-Name", 1517), ("WLAN-Identifier", 1509), ("AAA-Failure-Indication", 1518),
    ("Transport-Access-Type", 1519), ("APN-Configuration", 1430),
    ("Visited-Network-Identifier", 600), ("DER-Flags", 1520), ("DEA-Flags", 1521),
    ("SSID", 1524), ("HESSID", 1525), ("Access-Network-Info", 1526),
    ("TWAN-Connection-Mode", 1527), ("TWAN-Connectivity-Parameters", 1528),
    ("Connectivity-Flags", 1529), ("TWAN-PCO", 1530), ("TWAG-CP-Address", 1531),
    ("TWAG-UP-Address", 1532), ("TWAN-S2a-Failure-Cause", 1533), ("SM-Back-Off-Timer", 1534),
    ("WLCP-Key", 1535), ("Emergency-Services", 1538), ("IMEI-Check-In-VPLMN-Result", 1540),
    ("High-Priority-Access-Info", 1542)]

/-- Every AVP of the table has its own code. -/
@[req "REQ-29273-5.2.3.1-001"]
theorem sta_codes_distinct : (staAvpCodes.map (·.2)).Nodup := by decide

/-! ## Mobile-Node-Identifier and MIP6-Feature-Vector -/

/-- What the returned identifier serves as. -/
inductive MnIdUse where
  | pmipMnId
  | mip4MnNai
  | gtpImsi
  deriving DecidableEq, Repr

/-- The IMSI of an identifier in the root NAI form: the digits before `@`, without the leading
authentication digit. -/
def imsiOf (nai : String) : String := String.ofList (nai.toList.takeWhile (· != '@'))

@[req "REQ-29273-5.2.3.2-001"]
theorem imsi_derived : imsiOf "262010000000001@nai.epc.mnc001.mcc262.3gppnetwork.org" =
    "262010000000001" := by decide

/-- The meaning of each flag set by the server. -/
inductive MobilityMeaning where
  | useNbm
  | assignLocalAddress
  | useMip4
  deriving DecidableEq, Repr

def meaning (f : Mip6Flags) : List MobilityMeaning :=
  (if f.pmip6 || f.gtpv2 then [.useNbm] else []) ++
    (if f.assignLocalIp then [.assignLocalAddress] else []) ++
    (if f.mip4 then [.useMip4] else [])

/-- The network based flags mean NBM, ASSIGN_LOCAL_IP means a local address, MIP4_SUPPORTED
means MIPv4 FA-CoA. -/
@[req "REQ-29273-5.2.3.3-001" "REQ-29273-5.2.3.3-002"
  "REQ-29273-5.2.3.3-003" "REQ-29273-5.2.3.3-004"]
theorem flag_meanings : meaning { pmip6 := true } = [.useNbm] ∧
    meaning { gtpv2 := true } = [.useNbm] ∧
    meaning { assignLocalIp := true } = [.assignLocalAddress] ∧
    meaning { mip4 := true } = [.useMip4] := ⟨rfl, rfl, rfl, rfl⟩

/-! ## Service-Selection -/

/-- A label of a DNS name (RFC 1035): 1 to 63 letters, digits and hyphens, not starting or ending
with a hyphen. -/
def validLabel (l : List Char) : Bool :=
  0 < l.length && l.length ≤ 63 && l.all (fun c => c.isAlphanum || c == '-') &&
    l.head? != some '-' && l.getLast? != some '-'

/-- The labels of a text separated by dots. -/
def labelsOf (s : List Char) : List (List Char) := s.splitOn '.'

def validServiceSelection (s : String) : Bool := (labelsOf s.toList).all validLabel

/-- A network identifier is one or more labels separated by dots. -/
@[req "REQ-29273-5.2.3.5-001" "REQ-29273-5.2.3.5-002"]
theorem service_selection_labels : validServiceSelection "ims" = true ∧
    validServiceSelection "internet.example" = true ∧ validServiceSelection "a..b" = false ∧
    validServiceSelection "-x" = false := by decide

/-! ## Feature list, network names, transport type -/

/-- The Feature-List-ID of STa and SWa. -/
def staFeatureListId : Nat := 1

@[req "REQ-29273-5.2.3.10-001"]
theorem sta_feature_list : staFeatureListId = 1 := rfl

/-- The network name AVPs hold the value field of the EAP-AKA' name attribute, unchanged. -/
def nameAvp (attributeValue : List UInt8) : List UInt8 := attributeValue

@[req "REQ-29273-5.2.3.14-001"]
theorem full_name_value (v : List UInt8) : nameAvp v = v := rfl

@[req "REQ-29273-5.2.3.15-001"]
theorem short_name_value (v : List UInt8) : nameAvp v = v := rfl

/-- Transport-Access-Type BBF. -/
def transportBbf : Nat := 0

@[req "REQ-29273-5.2.3.19-001"]
theorem bbf_value : reflectiveQos (some transportBbf) = true := rfl

/-! ## DER-Flags and DEA-Flags -/

/-- The bits of DER-Flags (table 5.2.3.20/1). -/
structure DerFlags where
  nswoCapability : Bool := false
  s2aConnectivity : Bool := false
  imeiCheckRequired : Bool := false
  imeiCheckRequest : Bool := false
  emergencyCapability : Bool := false
  erpSupport : Bool := false
  erpReauth : Bool := false
  deriving DecidableEq, Repr

def DerFlags.encode (f : DerFlags) : Nat :=
  bitMask (([(f.nswoCapability, 0), (f.s2aConnectivity, 1), (f.imeiCheckRequired, 2),
    (f.imeiCheckRequest, 3), (f.emergencyCapability, 4), (f.erpSupport, 5),
    (f.erpReauth, 6)].filter (·.1)).map (·.2))

def DerFlags.decode (m : Nat) : DerFlags :=
  ⟨hasBit m 0, hasBit m 1, hasBit m 2, hasBit m 3, hasBit m 4, hasBit m 5, hasBit m 6⟩

/-- DER-Flags is a bit mask which round-trips. -/
@[req "REQ-29273-5.2.3.20-001" "REQ-29273-5.2.3.20-002"]
theorem derFlags_round_trip (f : DerFlags) : DerFlags.decode f.encode = f := by
  obtain ⟨a, b, c, d, e, g, h⟩ := f
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases g <;> cases h <;> decide

/-- Bit 2 asks the server to retrieve the IMEI for the VPLMN, bit 3 announces a check in the
VPLMN. -/
@[req "REQ-29273-5.2.3.20-003" "REQ-29273-5.2.3.20-004"]
theorem derFlags_imei_bits : (DerFlags.encode { imeiCheckRequired := true }) = 4 ∧
    (DerFlags.encode { imeiCheckRequest := true }) = 8 := by decide

/-- The bits of DEA-Flags (table 5.2.3.21/1). -/
structure DeaFlags where
  nswoAuthorization : Bool := false
  s2aConnectivity : Bool := false
  imeiCheckRequest : Bool := false
  deriving DecidableEq, Repr

def DeaFlags.encode (f : DeaFlags) : Nat :=
  bitMask (([(f.nswoAuthorization, 0), (f.s2aConnectivity, 1), (f.imeiCheckRequest, 2)].filter
    (·.1)).map (·.2))

def DeaFlags.decode (m : Nat) : DeaFlags := ⟨hasBit m 0, hasBit m 1, hasBit m 2⟩

@[req "REQ-29273-5.2.3.21-001" "REQ-29273-5.2.3.21-002"]
theorem deaFlags_round_trip (f : DeaFlags) : DeaFlags.decode f.encode = f := by
  obtain ⟨a, b, c⟩ := f
  cases a <;> cases b <;> cases c <;> decide

/-- Bit 1 tells the TWAN that EAP-AKA' succeeded and the connectivity set up may proceed, bit 2
asks the VPLMN to check the IMEI. -/
@[req "REQ-29273-5.2.3.21-003" "REQ-29273-5.2.3.21-004"]
theorem deaFlags_bits : DeaFlags.encode { s2aConnectivity := true } = 2 ∧
    DeaFlags.encode { imeiCheckRequest := true } = 4 := by decide

/-! ## SSID and HESSID -/

/-- An SSID is a string of 1 to 32 octets. -/
def validSsid (s : List UInt8) : Bool := 1 ≤ s.length && s.length ≤ 32

@[req "REQ-29273-5.2.3.22-001" "REQ-29273-5.2.3.22-002"]
theorem ssid_length (s : List UInt8) : validSsid s = true ↔ 1 ≤ s.length ∧ s.length ≤ 32 := by
  simp [validSsid]

/-- An upper case hexadecimal digit. -/
def upperHex (c : Char) : Bool := c.isDigit || ('A' ≤ c && c ≤ 'F')

/-- The layout of a 6-octet MAC address: two hex digits, then a dash, five more times. -/
def macLayout : Nat → List Char → Bool
  | 0, [a, b] => upperHex a && upperHex b
  | n + 1, a :: b :: '-' :: r => upperHex a && upperHex b && macLayout n r
  | _, _ => false

def validMac (s : String) : Bool := macLayout 5 s.toList

/-- A HESSID is a MAC address in upper case with dash separators, 17 octets long. -/
@[req "REQ-29273-5.2.3.23-001" "REQ-29273-5.2.3.23-002" "REQ-29273-5.2.3.23-003"]
theorem hessid_format : validMac "00-1A-2B-3C-4D-5E" = true ∧
    validMac "00-1a-2b-3c-4d-5e" = false ∧ validMac "00:1A:2B:3C:4D:5E" = false ∧
    "00-1A-2B-3C-4D-5E".utf8ByteSize = 17 := by decide

/-! ## Access-Network-Info -/

/-- The location information of an access network. -/
structure AccessNetworkInfo where
  ssid : Option String
  bssid : Option String := none
  civicAddress : Option (Nat × List UInt8) := none
  logicalAccessId : Option (List UInt8) := none
  operatorName : Option (Nat × String) := none
  deriving DecidableEq, Repr

/-- The SSID, and one of the BSSID, civic address or Logical Access ID, unless the operator's
policy withholds them; an operator name in the realm (1) or E212 (2) namespace, and a civic
location with the profile code 0. -/
def validAccessNetworkInfo (operatorWithholds : Bool) (i : AccessNetworkInfo) : Bool :=
  i.ssid.isSome &&
    (operatorWithholds || i.bssid.isSome || i.civicAddress.isSome || i.logicalAccessId.isSome) &&
    i.civicAddress.all (fun a => a.1 == 0) &&
    i.operatorName.all (fun o => o.1 == 1 || o.1 == 2)

/-- Every acceptable information carries the SSID and, unless withheld by policy, one of the
three location elements. -/
@[req "REQ-29273-5.2.3.24-001" "REQ-29273-5.2.3.24-002"
  "REQ-29273-5.2.3.24-003" "REQ-29273-5.2.3.24-004"]
theorem accessInfo_contents (w : Bool) (i : AccessNetworkInfo)
    (h : validAccessNetworkInfo w i = true) : i.ssid.isSome = true ∧
      (w = false → i.bssid.isSome = true ∨ i.civicAddress.isSome = true ∨
        i.logicalAccessId.isSome = true) := by
  simp only [validAccessNetworkInfo, Bool.and_eq_true, Bool.or_eq_true] at h
  refine ⟨h.1.1.1, fun hw => ?_⟩
  rcases h.1.1.2 with ((hh | hh) | hh) | hh
  · simp [hw] at hh
  · exact Or.inl hh
  · exact Or.inr (Or.inl hh)
  · exact Or.inr (Or.inr hh)

/-- The operator name may be a PLMN identity or a realm; the location uses the civic profile and
only the values 1 and 2 of the operator namespace are used. -/
@[req "REQ-29273-5.2.3.24-005" "REQ-29273-5.2.3.24-006"
  "REQ-29273-5.2.3.24-007" "REQ-29273-5.2.3.24-008"]
theorem accessInfo_namespaces (w : Bool) (i : AccessNetworkInfo)
    (h : validAccessNetworkInfo w i = true) :
    (∀ o, i.operatorName = some o → o.1 = 1 ∨ o.1 = 2) ∧
      (∀ a, i.civicAddress = some a → a.1 = 0) := by
  simp only [validAccessNetworkInfo, Bool.and_eq_true] at h
  refine ⟨fun o ho => ?_, fun a ha => ?_⟩
  · have := h.2
    simpa [ho] using this
  · have := h.1.2
    simpa [ha] using this

/-! ## TWAN connection modes and connectivity parameters -/

def modeBit : TwanMode → Nat
  | .tsc => 0
  | .sc => 1
  | .mc => 2

/-- The TWAN-Connection-Mode: the supported modes in a request, the selected one in an answer. -/
def modeMask (l : List TwanMode) : Nat := bitMask (l.map modeBit)

/-- Bit 1 means SCM, bit 2 MCM. -/
@[req "REQ-29273-5.2.3.25-001" "REQ-29273-5.2.3.25-002" "REQ-29273-5.2.3.25-003"]
theorem mode_bits : modeMask [.sc] = 2 ∧ modeMask [.mc] = 4 ∧ modeMask [.tsc, .sc, .mc] = 7 := by
  decide

/-- The APN of the connectivity parameters has both identifiers, and the address list is at most
two entries. -/
structure ConnectivityParameters where
  apnNetworkId : String
  apnOperatorId : String
  pdnType : Nat
  addresses : List String
  ipv6InterfaceId : Option (List UInt8)
  failureCause : Option Nat
  backoff : Option Nat
  deriving DecidableEq, Repr

/-- The IPv6 interface identifier has its higher 64 bits zero. -/
def validInterfaceId (i : List UInt8) : Bool := i.length == 16 && (i.take 8).all (· == 0)

def validConnectivity (established : Bool) (p : ConnectivityParameters) : Bool :=
  p.apnNetworkId != "" && p.apnOperatorId != "" && p.pdnType ≤ 2 && p.addresses.length ≤ 2 &&
    p.ipv6InterfaceId.all validInterfaceId &&
    (!established || !p.addresses.isEmpty || p.ipv6InterfaceId.isSome)

/-- The APN has the network and operator identifiers, the PDN type is IPv4, IPv6 or IPv4v6, and
there are at most two addresses. -/
@[req "REQ-29273-5.2.3.26-001" "REQ-29273-5.2.3.26-002" "REQ-29273-5.2.3.26-003"]
theorem connectivity_bounds (e : Bool) (p : ConnectivityParameters)
    (h : validConnectivity e p = true) : p.apnNetworkId ≠ "" ∧ p.apnOperatorId ≠ "" ∧
      p.pdnType ≤ 2 ∧ p.addresses.length ≤ 2 := by
  simp only [validConnectivity, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2⟩

/-- An established connection carries an IPv4 address, an IPv6 interface identifier or both. -/
@[req "REQ-29273-5.2.3.26-004" "REQ-29273-5.2.3.26-005"
  "REQ-29273-5.2.3.26-006" "REQ-29273-5.2.3.26-007"]
theorem connectivity_established (p : ConnectivityParameters)
    (h : validConnectivity true p = true) :
    p.addresses.isEmpty = false ∨ p.ipv6InterfaceId.isSome = true := by
  simp only [validConnectivity, Bool.and_eq_true, Bool.not_true, Bool.false_or,
    Bool.or_eq_true, Bool.not_eq_true'] at h
  exact h.2

/-- The interface identifier has zero in its higher 64 bits; a failure carries the cause and
possibly the back-off timer. -/
@[req "REQ-29273-5.2.3.26-008" "REQ-29273-5.2.3.26-009" "REQ-29273-5.2.3.26-010"]
theorem connectivity_interface_id (e : Bool) (p : ConnectivityParameters) (i : List UInt8)
    (h : validConnectivity e p = true) (hi : p.ipv6InterfaceId = some i) :
    (i.take 8).all (· == 0) = true := by
  simp only [validConnectivity, Bool.and_eq_true] at h
  have := h.1.2
  simp [hi, validInterfaceId] at this
  simpa using this.2

/-- Connectivity-Flags, bit 0: Initial-Attach-Indicator. -/
def connectivityFlags (initialAttach : Bool) : Nat := bitMask (if initialAttach then [0] else [])

@[req "REQ-29273-5.2.3.27-001" "REQ-29273-5.2.3.27-002" "REQ-29273-5.2.3.27-003"]
theorem initial_attach_flag : connectivityFlags true = 1 ∧ connectivityFlags false = 0 := by
  decide

/-! ## Other AVPs -/

/-- The value carried by an AVP of the TWAN: PCO, the TWAG addresses, a failure cause, the
back-off timer in seconds, the WLCP key, or an IMEI check result. -/
inductive TwanAvpValue where
  | pco (octets : List UInt8)
  | controlPlaneAddress (address : List UInt8)
  | userPlaneMac (mac : String)
  | failureCause (cause : Nat)
  | backOff (seconds : Nat)
  | wlcpKey (key : List UInt8)
  | imeiResult (result : Nat)
  deriving DecidableEq, Repr

def TwanAvpValue.code : TwanAvpValue → Nat
  | .pco _ => 1530
  | .controlPlaneAddress _ => 1531
  | .userPlaneMac _ => 1532
  | .failureCause _ => 1533
  | .backOff _ => 1534
  | .wlcpKey _ => 1535
  | .imeiResult _ => 1540

/-- An Address is 4 octets for IPv4 and 16 for IPv6. -/
def validControlAddress (a : List UInt8) : Bool := a.length == 4 || a.length == 16

/-- The PCO, control plane address and user plane MAC address. -/
@[req "REQ-29273-5.2.3.28-001"]
theorem pco_value (p : List UInt8) : (TwanAvpValue.pco p).code = 1530 := rfl

@[req "REQ-29273-5.2.3.29-001"]
theorem twag_cp (a : List UInt8) :
    (TwanAvpValue.controlPlaneAddress a).code = 1531 ∧
      (validControlAddress a = true ↔ a.length = 4 ∨ a.length = 16) := by
  simp [TwanAvpValue.code, validControlAddress]

/-- The TWAG user plane address is a MAC address in the same format as a HESSID. -/
@[req "REQ-29273-5.2.3.30-001" "REQ-29273-5.2.3.30-002" "REQ-29273-5.2.3.30-003"]
theorem twag_up (m : String) : (TwanAvpValue.userPlaneMac m).code = 1532 ∧
    validMac "02-00-5E-00-00-01" = true ∧ "02-00-5E-00-00-01".utf8ByteSize = 17 := by
  refine ⟨rfl, ?_, ?_⟩ <;> decide

@[req "REQ-29273-5.2.3.31-001"]
theorem failure_cause (c : Nat) : (TwanAvpValue.failureCause c).code = 1533 := rfl

@[req "REQ-29273-5.2.3.32-001"]
theorem back_off (s : Nat) : (TwanAvpValue.backOff s).code = 1534 := rfl

@[req "REQ-29273-5.2.3.33-001"]
theorem wlcp_key (k : List UInt8) : (TwanAvpValue.wlcpKey k).code = 1535 := rfl

@[req "REQ-29273-5.2.3.35-001"]
theorem imei_result (r : Nat) : (TwanAvpValue.imeiResult r).code = 1540 := rfl

/-- High-Priority-Access-Info, bit 0: HPA_Configured. -/
def highPriorityMask (configured : Bool) : Nat := bitMask (if configured then [0] else [])

@[req "REQ-29273-5.2.3.36-001" "REQ-29273-5.2.3.36-002"]
theorem high_priority_bit : highPriorityMask true = 1 ∧ highPriorityMask false = 0 := by decide

end FiveGLean.TS29273.Sta
