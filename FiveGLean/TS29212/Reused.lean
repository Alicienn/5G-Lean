/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29212.Avp

/-!
# TS 29.212 clause 5.4: re-used Diameter AVPs

Flag overrides, vendor identifiers and value encodings of AVPs that Gx takes from other
specifications. The layout of `Framed-IPv6-Prefix` comes from IETF RFC 3162, which is outside
the 3GPP set; see `docs/FROM_MEMORY.md`.
-/

namespace FiveGLean.TS29212

open FiveGLean.Spec

/-- The re-used AVPs for which clause 5.4 states something more than "as defined elsewhere". -/
inductive ReusedAvp where
  | chargingCharacteristics | ggsnAddress | ggsnIpv6Address | selectionMode | bsid3gpp2
  | anTrusted | dynamicAddressFlag | dynamicAddressFlagExtension | grantedServiceUnit | load
  | logicalAccessId | pdnConnectionChargingId | physicalAccessId | quotaConsumptionTime
  | traceData | traceReference | usedServiceUnit
  deriving DecidableEq, Repr

/-- The 'M' bit of these AVPs is cleared on Gx, whatever their defining specification says. -/
@[req "REQ-29212-5.4.0-003" "REQ-29212-5.4.0-004" "REQ-29212-5.4.0-005" "REQ-29212-5.4.0-006"]
def ReusedAvp.mBit (_ : ReusedAvp) : Bool := false

/-- Each row clearing the 'M' bit. -/
@[req "REQ-29212-5.4.0-009" "REQ-29212-5.4.0-012" "REQ-29212-5.4.0-019" "REQ-29212-5.4.0-020"]
theorem mBit_cleared_1 :
    ReusedAvp.bsid3gpp2.mBit = false ∧ ReusedAvp.anTrusted.mBit = false ∧
    ReusedAvp.dynamicAddressFlag.mBit = false ∧
    ReusedAvp.dynamicAddressFlagExtension.mBit = false := ⟨rfl, rfl, rfl, rfl⟩

@[req "REQ-29212-5.4.0-025" "REQ-29212-5.4.0-026" "REQ-29212-5.4.0-030" "REQ-29212-5.4.0-031"]
theorem mBit_cleared_2 :
    ReusedAvp.grantedServiceUnit.mBit = false ∧ ReusedAvp.load.mBit = false ∧
    ReusedAvp.logicalAccessId.mBit = false ∧
    ReusedAvp.pdnConnectionChargingId.mBit = false := ⟨rfl, rfl, rfl, rfl⟩

@[req "REQ-29212-5.4.0-034" "REQ-29212-5.4.0-036" "REQ-29212-5.4.0-039" "REQ-29212-5.4.0-040"]
theorem mBit_cleared_3 :
    ReusedAvp.physicalAccessId.mBit = false ∧ ReusedAvp.quotaConsumptionTime.mBit = false ∧
    ReusedAvp.traceData.mBit = false ∧ ReusedAvp.traceReference.mBit = false := ⟨rfl, rfl, rfl, rfl⟩

/-- The same holds for the AVPs inside `Used-Service-Unit`. -/
@[req "REQ-29212-5.4.0-044"]
theorem usedServiceUnit_mBit : ReusedAvp.usedServiceUnit.mBit = false := rfl

/-- Flags of a re-used AVP: those of its own specification unless clause 5.4 overrides them. -/
structure Flags where
  vendorSpecific : Bool
  mandatory : Bool
  protected_ : Bool
  deriving DecidableEq, Repr

@[req "REQ-29212-5.4.0-001"]
def reusedFlags (own : Flags) (override : Option Flags) : Flags := override.getD own

/-- A 3GPP RADIUS vendor attribute translated to Diameter has 'M' set; 'P' is free. -/
@[req "REQ-29212-5.4.0-002"]
def radiusVsaFlags (p : Bool) : Flags := ⟨true, true, p⟩

/-- Vendor identifiers of the AVPs that are not from 3GPP. -/
@[req "REQ-29212-5.4.0-007" "REQ-29212-5.4.0-028" "REQ-29212-5.4.0-032"]
def reusedVendorId : ReusedAvp → Nat
  | .bsid3gpp2 => 5535
  | .logicalAccessId | .physicalAccessId => 13019
  | _ => vendor3gpp

/-- Vendors a peer using these AVPs advertises in `Supported-Vendor-Id` of CER and CEA. -/
@[req "REQ-29212-5.4.0-008" "REQ-29212-5.4.0-029" "REQ-29212-5.4.0-033"]
def supportedVendorIds (used : List ReusedAvp) : List Nat :=
  (used.map reusedVendorId).filter (· != vendor3gpp)

theorem supportedVendorIds_mem (a : ReusedAvp) (used : List ReusedAvp) (h : a ∈ used)
    (hv : reusedVendorId a ≠ vendor3gpp) : reusedVendorId a ∈ supportedVendorIds used := by
  simp only [supportedVendorIds, List.mem_filter, List.mem_map]
  exact ⟨⟨a, h, rfl⟩, by simpa using hv⟩

/-- Charging identifier of the AF, with the reporting level under which it may appear in a rule
definition. -/
@[req "REQ-29212-5.4.0-010" "REQ-29212-5.4.0-011"]
def afChargingIdentifierAllowed (serviceIdentifierLevel : Bool) (id : Option (List UInt8)) :
    Bool :=
  id.isNone || serviceIdentifierLevel

/-- Offline charging protocol towards the charging system. -/
inductive ChargingProtocol where
  | gtpPrime | diameter
  deriving DecidableEq, Repr

/-- The protocol part of a DiameterURI of `Charging-Information`: omitted, or "Diameter"; with
GTP' it is omitted. -/
@[req "REQ-29212-5.4.0-013" "REQ-29212-5.4.0-014" "REQ-29212-5.4.0-015" "REQ-29212-5.4.0-016"]
def diameterUriProtocolValid (applied : ChargingProtocol) (protocol : Option String) : Bool :=
  match applied with
  | .gtpPrime => protocol.isNone
  | .diameter => protocol.isNone || protocol == some "Diameter"

/-- The same rule holds for both addresses of each pair of `Charging-Information`. -/
@[req "REQ-29212-5.4.0-017" "REQ-29212-5.4.0-018"]
def diameterUrisValid (applied : ChargingProtocol) (uris : List (Option String)) : Bool :=
  uris.all (diameterUriProtocolValid applied)

theorem diameterUriProtocol_omitted (a : ChargingProtocol) :
    diameterUriProtocolValid a none = true := by
  cases a <;> rfl

/-- `Framed-IPv6-Prefix`: reserved octet, prefix length in bits, prefix. -/
structure Ipv6Prefix where
  length : Nat
  prefix_ : List UInt8
  deriving DecidableEq, Repr

/-- Octets of the value, the fields in the order Reserved, Prefix-Length, Prefix. -/
@[req "REQ-29212-5.4.0-021" "REQ-29212-5.4.0-022"]
def Ipv6Prefix.encode (p : Ipv6Prefix) : List UInt8 := 0 :: UInt8.ofNat p.length :: p.prefix_

/-- Decoder: a length of at most 128 bits and at most 16 prefix octets. -/
def Ipv6Prefix.decode : List UInt8 → Option Ipv6Prefix
  | _ :: l :: rest =>
    if l.toNat ≤ 128 ∧ rest.length ≤ 16 then some ⟨l.toNat, rest⟩ else none
  | _ => none

theorem Ipv6Prefix.decode_encode (p : Ipv6Prefix) (h : p.length ≤ 128)
    (hp : p.prefix_.length ≤ 16) : Ipv6Prefix.decode p.encode = some p := by
  have hl : (UInt8.ofNat p.length).toNat = p.length := by
    simp [UInt8.toNat_ofNat']
    omega
  simp only [Ipv6Prefix.encode, Ipv6Prefix.decode, hl]
  exact ite_eq_left ⟨h, hp⟩

/-- A fixed broadband device address: a whole IPv6 address, prefix length 128. -/
@[req "REQ-29212-5.4.0-023"]
def fbaDeviceAddress (address : List UInt8) : Ipv6Prefix := ⟨128, address⟩

/-- A monitoring time may be added to the granted and used units when UMCH is negotiated. -/
structure ServiceUnit where
  umch : Bool
  monitoringTime : Option Nat
  deriving DecidableEq, Repr

@[req "REQ-29212-5.4.0-024" "REQ-29212-5.4.0-043"]
def ServiceUnit.valid (u : ServiceUnit) : Bool := u.monitoringTime.isNone || u.umch

/-- Sharing key: two rules of the same value in a direction may share the resource there. -/
@[req "REQ-29212-5.4.0-037" "REQ-29212-5.4.0-038"]
def mayShare (a b : Option Nat) : Bool := a.isSome && a == b

/-- The reported equipment identity, encoded as UTF-8 decimal digits (IMEISV type value 0). -/
@[req "REQ-29212-5.4.0-041" "REQ-29212-5.4.0-042"]
def equipmentValue (digits : String) : Option (List UInt8) :=
  if digits.toList.all Char.isDigit then some digits.toUTF8.toList else none

/-- `Quota-Consumption-Time`: seconds without packets after which time measurement stops. -/
@[req "REQ-29212-5.4.0-035"]
def measuredTime (quota : Nat) (gaps : List Nat) : Nat :=
  gaps.foldl (fun acc gap => acc + min gap quota) 0

/-- The identity of a logical access may name the virtual path and channel. -/
structure LogicalAccess where
  virtualPath : Option Nat
  virtualChannel : Option Nat
  deriving DecidableEq, Repr

@[req "REQ-29212-5.4.0-027"]
def LogicalAccess.namesCircuit (l : LogicalAccess) : Bool :=
  l.virtualPath.isSome && l.virtualChannel.isSome

end FiveGLean.TS29212
