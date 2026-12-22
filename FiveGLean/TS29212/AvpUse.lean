/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29212.Features
import FiveGLean.TS29212.Reused
import FiveGLean.TS29212.Errors

/-!
# TS 29.212 clause 5.6: re-used AVPs and protocol rules of Gxx (5a), Sd (5b) and St (5c)

The three interfaces take their AVPs from other specifications and state, row by row, the flag,
vendor and encoding rules that differ. Rules common to the three are modelled once, indexed by
the interface.
-/

namespace FiveGLean.TS29212

open FiveGLean.Spec

/-- The Diameter applications of clauses 5a, 5b and 5c. -/
inductive Reference where
  | gxx | sd | st
  deriving DecidableEq, Repr

/-- The application identifiers stated by the clause; Gxx has its own registered value, which
the clause text does not give. -/
@[req "REQ-29212-5.6.5-060" "REQ-29212-5.6.5-150"]
def Reference.applicationId : Reference → Option Nat
  | .gxx => none
  | .sd => some 16777303
  | .st => some 16777349

/-- What a capabilities exchange advertises for an application. -/
structure Advertisement where
  authApplicationId : Nat
  vendorIdInVsa : Nat
  vsaAuthApplicationId : Nat
  deriving DecidableEq, Repr

/-- The same identifier appears alone and inside `Vendor-Specific-Application-Id`, with the
vendor of 3GPP. -/
@[req "REQ-29212-5.6.5-001" "REQ-29212-5.6.5-002" "REQ-29212-5.6.5-061" "REQ-29212-5.6.5-151"]
def advertise (appId : Nat) : Advertisement := ⟨appId, 10415, appId⟩

theorem advertise_consistent (a : Nat) :
    (advertise a).authApplicationId = (advertise a).vsaAuthApplicationId := rfl

/-- The application identifier of the commands, and of the grouped AVP of TSR and TSA. -/
@[req "REQ-29212-5.6.5-059" "REQ-29212-5.6.5-147" "REQ-29212-5.6.5-148" "REQ-29212-5.6.5-184"]
def commandAppIds (appId : Nat) (isTdfSessionCommand : Bool) : Nat × Option Nat :=
  (appId, if isTdfSessionCommand then some appId else none)

@[req "REQ-29212-5.6.5-183" "REQ-29212-5.6.5-182"]
theorem commandAppIds_st : (commandAppIds 16777349 false).1 = 16777349 := rfl

/-- The Vendor-Id of the AVPs defined by this specification. -/
@[req "REQ-29212-5.6.5-004" "REQ-29212-5.6.5-064" "REQ-29212-5.6.5-156" "REQ-29212-5.6.5-143"]
def definedAvpVendor : Nat := 10415

@[req "REQ-29212-5.6.5-178"]
theorem definedAvpVendor_eq : definedAvpVendor = 10415 := rfl

/-- Vendors of the re-used AVPs that are not from 3GPP. -/
inductive ForeignVendor where
  | threeGpp2 | etsi
  deriving DecidableEq, Repr

@[req "REQ-29212-5.6.5-026" "REQ-29212-5.6.5-121" "REQ-29212-5.6.5-097" "REQ-29212-5.6.5-106"]
def ForeignVendor.id : ForeignVendor → Nat
  | .threeGpp2 => 5535
  | .etsi => 13019

/-- A node using such an AVP advertises the vendor in the capabilities exchange. -/
@[req "REQ-29212-5.6.5-027" "REQ-29212-5.6.5-122" "REQ-29212-5.6.5-098" "REQ-29212-5.6.5-107"]
def foreignVendorIds (used : List ForeignVendor) : List Nat := used.map ForeignVendor.id

theorem foreignVendorIds_mem (v : ForeignVendor) (l : List ForeignVendor) (h : v ∈ l) :
    v.id ∈ foreignVendorIds l := List.mem_map_of_mem h

/-- Flags of a re-used AVP are those of its own specification, except RADIUS VSAs translated to
Diameter, whose 'M' bit is set and whose 'P' bit may be set. -/
@[req "REQ-29212-5.6.5-024" "REQ-29212-5.6.5-074" "REQ-29212-5.6.5-157" "REQ-29212-5.6.5-025"]
def reusedFlagsOn (own : Flags) (radiusVsa : Bool) (setP : Bool) : Flags :=
  if radiusVsa then { own with mandatory := true, protected_ := setP } else own

theorem reusedFlagsOn_plain (f : Flags) (p : Bool) : reusedFlagsOn f false p = f := rfl

@[req "REQ-29212-5.6.5-075"]
theorem reusedFlagsOn_radius (f : Flags) (p : Bool) : (reusedFlagsOn f true p).mandatory = true :=
  rfl

/-- The re-used AVPs whose rows clear the 'M' bit, on Gxx (5a.4), Sd (5b.4) and St (5c.4). -/
inductive ClearedAvp where
  | loadGxx | userCsgGxx | anTrustedSd | dynamicAddressFlagSd | dynamicAddressFlagExtSd
  | grantedServiceUnitSd | loadSd | logicalAccessIdSd | monitoringFlagsSd
  | pdnChargingIdSd | physicalAccessIdSd | quotaConsumptionTimeSd | usedServiceUnitSd
  | chargingCharacteristicsSd | ggsnAddressSd | ggsnIpv6AddressSd | selectionModeSd
  | bsidSd | loadSt
  deriving DecidableEq, Repr

/-- The 'M' bit of these AVPs, and of the AVPs inside the grouped ones, is cleared. -/
def ClearedAvp.mBit (_ : ClearedAvp) : Bool := false

@[req "REQ-29212-5.6.5-031" "REQ-29212-5.6.5-036" "REQ-29212-5.6.5-076" "REQ-29212-5.6.5-083"]
theorem cleared_1 : ClearedAvp.loadGxx.mBit = false ∧ ClearedAvp.userCsgGxx.mBit = false ∧
    ClearedAvp.anTrustedSd.mBit = false ∧ ClearedAvp.dynamicAddressFlagSd.mBit = false :=
  ⟨rfl, rfl, rfl, rfl⟩

@[req "REQ-29212-5.6.5-084" "REQ-29212-5.6.5-094" "REQ-29212-5.6.5-095" "REQ-29212-5.6.5-099"]
theorem cleared_2 : ClearedAvp.dynamicAddressFlagExtSd.mBit = false ∧
    ClearedAvp.grantedServiceUnitSd.mBit = false ∧ ClearedAvp.loadSd.mBit = false ∧
    ClearedAvp.logicalAccessIdSd.mBit = false := ⟨rfl, rfl, rfl, rfl⟩

@[req "REQ-29212-5.6.5-101" "REQ-29212-5.6.5-105" "REQ-29212-5.6.5-108" "REQ-29212-5.6.5-111"]
theorem cleared_3 : ClearedAvp.monitoringFlagsSd.mBit = false ∧
    ClearedAvp.pdnChargingIdSd.mBit = false ∧ ClearedAvp.physicalAccessIdSd.mBit = false ∧
    ClearedAvp.quotaConsumptionTimeSd.mBit = false := ⟨rfl, rfl, rfl, rfl⟩

@[req "REQ-29212-5.6.5-114" "REQ-29212-5.6.5-117" "REQ-29212-5.6.5-118" "REQ-29212-5.6.5-119"]
theorem cleared_4 : ClearedAvp.usedServiceUnitSd.mBit = false ∧
    ClearedAvp.chargingCharacteristicsSd.mBit = false ∧
    ClearedAvp.ggsnAddressSd.mBit = false ∧ ClearedAvp.ggsnIpv6AddressSd.mBit = false :=
  ⟨rfl, rfl, rfl, rfl⟩

@[req "REQ-29212-5.6.5-120" "REQ-29212-5.6.5-123" "REQ-29212-5.6.5-161"]
theorem cleared_5 : ClearedAvp.selectionModeSd.mBit = false ∧ ClearedAvp.bsidSd.mBit = false ∧
    ClearedAvp.loadSt.mBit = false := ⟨rfl, rfl, rfl⟩

/-- `Framed-IPv6-Prefix` on the three interfaces: the layout of RFC 3162, see `Ipv6Prefix`. -/
@[req "REQ-29212-5.6.5-029" "REQ-29212-5.6.5-030" "REQ-29212-5.6.5-089" "REQ-29212-5.6.5-090"]
def prefixValue (p : Ipv6Prefix) : List UInt8 := p.encode

@[req "REQ-29212-5.6.5-159" "REQ-29212-5.6.5-160"]
theorem prefixValue_roundTrip (p : Ipv6Prefix) (h : p.length ≤ 128) (hp : p.prefix_.length ≤ 16) :
    Ipv6Prefix.decode (prefixValue p) = some p := Ipv6Prefix.decode_encode p h hp

/-- A TDF reporting an unsolicited application sends the whole UE address: prefix length 128. -/
@[req "REQ-29212-5.6.5-091" "REQ-29212-5.6.5-092"]
def unsolicitedUeAddress (address : List UInt8) : Ipv6Prefix := fbaDeviceAddress address

theorem unsolicitedUeAddress_length (a : List UInt8) : (unsolicitedUeAddress a).length = 128 := rfl

/-- A `User-Equipment-Info` IMEI or IMEISV value is a decimal string in UTF-8. -/
@[req "REQ-29212-5.6.5-037" "REQ-29212-5.6.5-038" "REQ-29212-5.6.5-115" "REQ-29212-5.6.5-116"]
def equipmentValueValid (value : String) : Bool :=
  !value.isEmpty && value.toList.all Char.isDigit

/-- The protocol of a `DiameterURI` of `Charging-Information`, on Gzn under GTP' or Diameter. -/
@[req "REQ-29212-5.6.5-077" "REQ-29212-5.6.5-078" "REQ-29212-5.6.5-079" "REQ-29212-5.6.5-080"]
def chargingUriProtocolOk (gtpPrime : Bool) (protocol : Option String) : Bool :=
  match protocol with
  | none => true
  | some p => !gtpPrime && p == "Diameter"

@[req "REQ-29212-5.6.5-081" "REQ-29212-5.6.5-082"]
theorem chargingUri_omitted (g : Bool) : chargingUriProtocolOk g none = true := rfl

/-- Errors of the three applications follow RFC 6733: permanent failures are not retried,
transient ones may be. -/
@[req "REQ-29212-5.6.5-144" "REQ-29212-5.6.5-145" "REQ-29212-5.6.5-146" "REQ-29212-5.5.4-001"]
def retryAllowed (resultCode : Nat) : Bool := mayRetry resultCode

@[req "REQ-29212-5.6.5-179" "REQ-29212-5.6.5-180" "REQ-29212-5.6.5-181" "REQ-29212-5.5.2-001"]
theorem retryAllowed_classes :
    retryAllowed 2001 = false ∧ retryAllowed 4001 = true ∧ retryAllowed 5001 = false :=
  ⟨rfl, rfl, rfl⟩

/-- On Gxx the two PCC experimental codes are replaced by the QoS rule ones. -/
@[req "REQ-29212-5.6.5-055" "REQ-29212-5.6.5-056" "REQ-29212-5.6.5-057" "REQ-29212-5.6.5-058"]
def qosRuleCode : Nat → Nat
  | 5142 => 5145
  | 4141 => 4142
  | c => c

theorem qosRuleCode_other (c : Nat) (h1 : c ≠ 5142) (h2 : c ≠ 4141) : qosRuleCode c = c := by
  unfold qosRuleCode
  split <;> simp_all

end FiveGLean.TS29212
