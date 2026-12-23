/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29212.Avp

/-!
# TS 29.214 clauses 5.1, 5.2, 5.3.0 and 5.4.0: the Rx application and its AVPs

The AVP code table of the Rx interface (table 5.3.0.1), the application identity and the flag
rules of the AVPs re-used from other applications. The AVP header codec is the one of
`FiveGLean.TS29212.Avp` (3GPP vendor specific AVPs, IETF RFC 6733).
-/

namespace FiveGLean.TS29214

open FiveGLean.Spec

/-- Application identifier of the Rx application (IANA registration, see
`docs/FROM_MEMORY.md`). -/
def rxApplicationId : Nat := 16777236

/-- The application identity carried by a command or announced in the capabilities exchange. -/
structure ApplicationIdentity where
  authApplicationId : Nat
  vendorId : Nat
  deriving DecidableEq, Repr

/-- Value of `Auth-Application-Id` in a command, and of the `Vendor-Specific-Application-Id`
grouped AVP in the Capabilities-Exchange commands of the PCRF and the AF. -/
@[req "REQ-29214-5.1-001" "REQ-29214-5.2-001"]
def rxIdentity : ApplicationIdentity := ⟨rxApplicationId, FiveGLean.TS29212.vendor3gpp⟩

theorem rxIdentity_vendor : rxIdentity.vendorId = 10415 := rfl

/-- Value types of the AVPs (IETF RFC 6733). -/
inductive AvpType where
  | address | grouped | octetString | utf8String | enumerated | unsigned32 | unsigned64
  | float32 | ipFilterRule
  deriving DecidableEq, Repr

/-- One row of table 5.3.0.1. `mandatory` is the `M` flag of the "Must" column (`false` when
`M` is in the "Must not" column). `feature` is the applicability column, empty for base AVPs. -/
structure AvpDef where
  name : String
  code : Nat
  ty : AvpType
  mandatory : Bool
  feature : String := ""
  deriving DecidableEq, Repr

private def m (name : String) (code : Nat) (ty : AvpType) (feature : String := "") : AvpDef :=
  ⟨name, code, ty, true, feature⟩

private def o (name : String) (code : Nat) (ty : AvpType) (feature : String := "") : AvpDef :=
  ⟨name, code, ty, false, feature⟩

/-- The AVPs defined for the Rx reference point (table 5.3.0.1). -/
-- see AMB-2921404
@[req "REQ-29214-5.3.0-001"]
def rxAvps : List AvpDef :=
  [o "5GMM-Cause" 573 .unsigned32 "RAN-NAS-Cause",
   o "5GS-RAN-NAS-Release-Cause" 572 .grouped "RAN-NAS-Cause",
   o "5GSM-Cause" 574 .unsigned32 "RAN-NAS-Cause",
   m "Abort-Cause" 500 .enumerated,
   m "Access-Network-Charging-Address" 501 .address,
   m "Access-Network-Charging-Identifier" 502 .grouped,
   m "Access-Network-Charging-Identifier-Value" 503 .octetString,
   m "Acceptable-Service-Info" 526 .grouped,
   m "AF-Application-Identifier" 504 .octetString,
   m "AF-Charging-Identifier" 505 .octetString,
   o "AF-Requested-Data" 551 .unsigned32,
   o "AF-Signalling-Protocol" 529 .enumerated "ProvAFsignalFlow",
   o "Application-Service-Provider-Identity" 532 .utf8String "SponsoredConnectivity",
   o "Callee-Information" 565 .grouped "VBCLTE",
   m "Codec-Data" 524 .octetString,
   o "Content-Version" 552 .unsigned64 "MediaComponentVersioning",
   o "Desired-Max-Latency" 567 .float32 "FLUS QoSHint",
   o "Desired-Max-Loss" 568 .float32 "FLUS QoSHint",
   o "Extended-Max-Requested-BW-DL" 554 .unsigned32 "Extended-Max-Requested-BW-NR",
   o "Extended-Max-Requested-BW-UL" 555 .unsigned32 "Extended-Max-Requested-BW-NR",
   o "Extended-Max-Supported-BW-DL" 556 .unsigned32 "Extended-BW-E2EQOSMTSI-NR",
   o "Extended-Max-Supported-BW-UL" 557 .unsigned32 "Extended-BW-E2EQOSMTSI-NR",
   o "Extended-Min-Desired-BW-DL" 558 .unsigned32 "Extended-BW-E2EQOSMTSI-NR",
   o "Extended-Min-Desired-BW-UL" 559 .unsigned32 "Extended-BW-E2EQOSMTSI-NR",
   o "Extended-Min-Requested-BW-DL" 560 .unsigned32 "Extended-Min-Requested-BW-NR",
   o "Extended-Min-Requested-BW-UL" 561 .unsigned32 "Extended-Min-Requested-BW-NR",
   m "Flow-Description" 507 .ipFilterRule,
   m "Flow-Number" 509 .unsigned32,
   m "Flows" 510 .grouped,
   m "Flow-Status" 511 .enumerated,
   m "Flow-Usage" 512 .enumerated,
   o "FLUS-Identifier" 566 .octetString "FLUS",
   o "GCS-Identifier" 538 .octetString "GroupComService",
   o "GLI-Identifier" 580 .octetString "NetLoc-Wireline",
   o "HFC-Node-Identifier" 579 .octetString "NetLoc-Wireline",
   o "IMS-Content-Identifier" 563 .octetString "VBC",
   o "IMS-Content-Type" 564 .enumerated "VBC",
   o "IP-Domain-Id" 537 .octetString,
   o "Line-Type" 581 .unsigned32 "NetLoc-Wireline",
   o "MA-Information" 570 .grouped "ATSSS",
   o "MA-Information-Action" 571 .unsigned32 "ATSSS",
   m "Max-Requested-Bandwidth-DL" 515 .unsigned32,
   m "Max-Requested-Bandwidth-UL" 516 .unsigned32,
   o "Max-Supported-Bandwidth-DL" 543 .unsigned32 "E2EQOSMTSI",
   o "Max-Supported-Bandwidth-UL" 544 .unsigned32 "E2EQOSMTSI",
   o "MCPTT-Identifier" 547 .octetString "MCPTT",
   o "MCVideo-Identifier" 562 .octetString "MCVideo",
   m "Media-Component-Description" 517 .grouped,
   m "Media-Component-Number" 518 .unsigned32,
   o "Media-Component-Status" 549 .unsigned32,
   m "Media-Sub-Component" 519 .grouped,
   m "Media-Type" 520 .enumerated,
   o "Min-Desired-Bandwidth-DL" 545 .unsigned32 "E2EQOSMTSI",
   o "Min-Desired-Bandwidth-UL" 546 .unsigned32 "E2EQOSMTSI",
   o "Min-Requested-Bandwidth-DL" 534 .unsigned32 "Rel10",
   o "Min-Requested-Bandwidth-UL" 535 .unsigned32 "Rel10",
   o "MPS-Action" 582 .enumerated "MPSforDTS MPSforMessaging",
   o "MPS-Identifier" 528 .octetString "Rel10",
   o "NGAP-Cause" 575 .grouped "RAN-NAS-Cause",
   o "NGAP-Group" 576 .unsigned32 "RAN-NAS-Cause",
   o "NGAP-Value" 577 .unsigned32 "RAN-NAS-Cause",
   o "PC-Session-Recovery-Status" 584 .enumerated "CnHealthMonitor",
   o "NID" 569 .octetString,
   o "Priority-Sharing-Indicator" 550 .enumerated "PrioritySharing",
   o "Pre-emption-Control-Info" 553 .unsigned32 "MCPTT-Preemption",
   o "Required-Access-Info" 536 .enumerated "NetLoc",
   o "Retry-Interval" 541 .unsigned32 "DeferredService",
   o "Rx-Request-Type" 533 .enumerated,
   m "RR-Bandwidth" 521 .unsigned32,
   m "RS-Bandwidth" 522 .unsigned32,
   o "Service-Authorization-Info" 548 .unsigned32,
   m "Service-URN" 525 .octetString,
   m "Service-Info-Status" 527 .enumerated,
   o "Serving-Satellite-Identity" 583 .octetString "UeSatUeComm",
   o "Sharing-Key-DL" 539 .unsigned32 "ResShare",
   o "Sharing-Key-UL" 540 .unsigned32 "ResShare",
   m "Specific-Action" 513 .enumerated,
   m "SIP-Forking-Indication" 523 .enumerated,
   o "Sponsor-Identity" 531 .utf8String "SponsoredConnectivity",
   o "Sponsored-Connectivity-Data" 530 .grouped "SponsoredConnectivity SCTimeBasedUM",
   o "Sponsoring-Action" 542 .enumerated "SponsorChange",
   o "Wireline-User-Location-Info" 578 .grouped "NetLoc-Wireline"]

/-- The row with a given AVP code. -/
def avpByCode (code : Nat) : Option AvpDef := rxAvps.find? (·.code == code)

/-- AVP codes identify AVPs: the table has no duplicate code. -/
theorem rxAvps_codes_nodup : (rxAvps.map (·.code)).Nodup := by decide

theorem rxAvps_names_nodup : (rxAvps.map (·.name)).Nodup := by decide +kernel

/-- The wire form of an Rx AVP: 3GPP Vendor-Id, `V` flag set, `M` as in the table. -/
@[req "REQ-29214-5.3.0-002"]
def AvpDef.toAvp (d : AvpDef) (data : List UInt8) : FiveGLean.TS29212.Avp :=
  ⟨d.code, d.mandatory, false, data⟩

/-- Encoding then decoding an Rx AVP gives back its code, `M` flag and value. -/
theorem AvpDef.decode_toAvp (d : AvpDef) (data rest : List UInt8)
    (h : (d.toAvp data).wellFormed) :
    FiveGLean.TS29212.Avp.decode ((d.toAvp data).encode ++ rest) =
      some (d.toAvp data, rest) :=
  FiveGLean.TS29212.Avp.decode_encode _ _ h

/-! ## AVPs re-used from other applications (clause 5.4.0) -/

/-- The flag bits which a re-used AVP keeps unless this specification says otherwise. -/
structure Flags where
  mandatory : Bool
  protect : Bool
  vendor : Bool
  deriving DecidableEq, Repr

/-- The rows of table 5.4.0.1 whose `M` bit is cleared by this specification. -/
def reusedMCleared : List String :=
  ["3GPP-MS-TimeZone", "3GPP-SGSN-MCC-MNC", "3GPP-User-Location-Info", "AN-GW-Address",
   "AN-Trusted", "Granted-Service-Unit", "Load", "TCP-Source-Port", "TWAN-Identifier",
   "UDP-Source-Port", "UE-Local-IP-Address", "Used-Service-Unit"]

/-- The flags of a re-used AVP: those of the source application, except for the rows above. -/
@[req "REQ-29214-5.4.0-001" "REQ-29214-5.4.0-003" "REQ-29214-5.4.0-004" "REQ-29214-5.4.0-008"]
def reusedFlags (name : String) (source : Flags) : Flags :=
  if reusedMCleared.contains name then { source with mandatory := false } else source

/-- The rows which clear `M` are cleared whatever the source says. -/
@[req "REQ-29214-5.4.0-009" "REQ-29214-5.4.0-010" "REQ-29214-5.4.0-019" "REQ-29214-5.4.0-020"]
theorem reusedFlags_cleared (name : String) (source : Flags) (h : name ∈ reusedMCleared) :
    (reusedFlags name source).mandatory = false := by
  simp [reusedFlags, h]

/-- Re-used AVPs keep the `P` and `V` bits of their source. -/
theorem reusedFlags_protect_vendor (name : String) (source : Flags) :
    (reusedFlags name source).protect = source.protect ∧
      (reusedFlags name source).vendor = source.vendor := by
  unfold reusedFlags; split <;> exact ⟨rfl, rfl⟩

@[req "REQ-29214-5.4.0-024" "REQ-29214-5.4.0-025" "REQ-29214-5.4.0-026" "REQ-29214-5.4.0-027"]
theorem reused_port_avps (source : Flags) :
    (reusedFlags "TCP-Source-Port" source).mandatory = false ∧
    (reusedFlags "TWAN-Identifier" source).mandatory = false ∧
    (reusedFlags "UDP-Source-Port" source).mandatory = false ∧
    (reusedFlags "UE-Local-IP-Address" source).mandatory = false :=
  ⟨reusedFlags_cleared _ _ (by decide), reusedFlags_cleared _ _ (by decide),
    reusedFlags_cleared _ _ (by decide), reusedFlags_cleared _ _ (by decide)⟩

/-- 3GPP RADIUS VSAs translated to Diameter AVPs have `M` set and may have `P` set. -/
@[req "REQ-29214-5.4.0-002"]
def radiusVsaFlags (protect : Bool) : Flags := ⟨true, protect, true⟩

theorem radiusVsaFlags_mandatory (p : Bool) : (radiusVsaFlags p).mandatory = true := rfl

/-! ### 3GPP-User-Location-Info type values -/

/-- Which specification defines the coding of a location type value. -/
inductive LocationCoding where
  | ts29274 | ts29061
  deriving DecidableEq, Repr

/-- Type values up to 134 are coded as in TS 29.274, the values 135 (NCGI) and 137 (TAI and
NCGI) as in TS 29.061; other values are not used. -/
@[req "REQ-29214-5.4.0-005" "REQ-29214-5.4.0-006" "REQ-29214-5.4.0-007"]
def locationCoding (typeValue : Nat) : Option LocationCoding :=
  if typeValue ≤ 134 then some .ts29274
  else if typeValue = 135 ∨ typeValue = 137 then some .ts29061
  else none

theorem locationCoding_ncgi : locationCoding 135 = some .ts29061 := rfl

theorem locationCoding_tai_ncgi : locationCoding 137 = some .ts29061 := rfl

/-! ### Addresses used for session binding -/

/-- `Framed-IP-Address` values which RFC 4005 reserves and Rx does not use. -/
def ipv4Reserved (address : Nat) : Bool := address == 0xFFFFFFFF || address == 0xFFFFFFFE

/-- The IPv4 address for session binding, possibly that of a NAT device, never one of the
reserved values. -/
@[req "REQ-29214-5.4.0-012" "REQ-29214-5.4.0-013"]
def framedIpAddress (address : Nat) : Option Nat :=
  if ipv4Reserved address || 2 ^ 32 ≤ address then none else some address

theorem framedIpAddress_not_reserved {a b : Nat} (h : framedIpAddress a = some b) :
    ipv4Reserved b = false := by
  unfold framedIpAddress at h
  split at h
  · cases h
  · rename_i hc
    cases h
    simp_all

/-- `Framed-Ipv6-Prefix` (RFC 3162 clause 2.3): a reserved octet, the prefix length, then the
prefix. The AF encodes the full UE address with prefix length 128. -/
@[req "REQ-29214-5.4.0-016" "REQ-29214-5.4.0-017" "REQ-29214-5.4.0-018"]
def framedIpv6Prefix (address : List UInt8) : Option (List UInt8) :=
  if address.length = 16 then some (0 :: 128 :: address) else none

/-- Reading back the prefix length and the address. -/
def parseIpv6Prefix : List UInt8 → Option (Nat × List UInt8)
  | _ :: len :: rest => some (len.toNat, rest)
  | _ => none

theorem parse_framedIpv6Prefix (a v : List UInt8) (h : framedIpv6Prefix a = some v) :
    parseIpv6Prefix v = some (128, a) := by
  unfold framedIpv6Prefix at h
  split at h
  · cases h; rfl
  · cases h

/-- The PCRF identifies the IP-CAN session with the address given by the AF. -/
@[req "REQ-29214-5.4.0-014" "REQ-29214-5.4.0-015"]
def bindByAddress (sessions : List (Nat × Nat)) (address : Nat) : Option Nat :=
  (sessions.find? (fun p => p.2 == address)).map (·.1)

theorem bindByAddress_sound (ss : List (Nat × Nat)) (a i : Nat) (h : bindByAddress ss a = some i) :
    (i, a) ∈ ss := by
  unfold bindByAddress at h
  cases hf : ss.find? (fun p => p.2 == a) with
  | none => simp [hf] at h
  | some p =>
    simp [hf] at h
    have h1 := List.mem_of_find?_eq_some hf
    have h2 := List.find?_some hf
    simp at h2
    rcases p with ⟨x, y⟩
    simp at h h2
    subst h; subst h2; exact h1

/-! ### Other re-used AVPs -/

/-- The optional information which the PCRF may use in the PCC rule decision. -/
@[req "REQ-29214-5.4.0-011"]
def callerForCharging (callingParty : Option String) (volumeCharging : Bool) : Option String :=
  if volumeCharging then callingParty else none

/-- The `Reservation-Priority` AVP keeps the ETSI vendor id, and its support is advertised in
the capabilities exchange with `Supported-Vendor-Id`. -/
@[req "REQ-29214-5.4.0-021"]
def etsiVendorId : Nat := 13019

/-- The vendors listed in the `Supported-Vendor-Id` AVPs of CER and CEA. -/
@[req "REQ-29214-5.4.0-022"]
def supportedVendorIds (reservationPriority : Bool) : List Nat :=
  FiveGLean.TS29212.vendor3gpp :: (if reservationPriority then [etsiVendorId] else [])

theorem etsi_advertised : etsiVendorId ∈ supportedVendorIds true := by decide

/-- TCP source port carried when NAT and firewall are detected with the firewall traversal
tunnel. -/
@[req "REQ-29214-5.4.0-023"]
def tcpSourcePortPresent (natFirewall : Bool) (port : Option Nat) : Option Nat :=
  if natFirewall then port else none

/-- `User-Equipment-Info`: IMEISV (type 0) and IMEI are UTF-8 encoded decimal digits. -/
@[req "REQ-29214-5.4.0-028" "REQ-29214-5.4.0-029"]
def equipmentIdentity (digits : List Nat) : Option String :=
  if digits.all (· < 10) then some (String.ofList (digits.map Nat.digitChar)) else none

theorem equipmentIdentity_length (d : List Nat) (s : String) (h : equipmentIdentity d = some s) :
    s.toList.length = d.length := by
  unfold equipmentIdentity at h
  split at h
  · cases h; simp
  · cases h

end FiveGLean.TS29214
