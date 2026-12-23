/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.InformationElements

/-!
# TS 24.301 clause 9.9.4: coding rules of the other ESM information elements

Causes, spare bits, reserved values, PDN type and address, traffic flow aggregate, remote UE
identities, header compression and indications. Octets are natural numbers; bit 1 of the
specification is `Nat.testBit 0`. Every `@[req]` declaration cites at most four requirements,
all of which it encodes.
-/

namespace FiveGLean.TS24301.EsmIe

open FiveGLean.Spec
open FiveGLean.TS24301.IeRules (type1 identityTail Direction)

/-! ## ESM cause (9.9.4.4) -/

/-- ESM cause values defined by table 9.9.4.4.1. -/
def definedCauses : List Nat :=
  [8, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 41, 42, 43, 44, 45, 46, 47, 49,
    50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 65, 66, 81, 95, 96, 97, 98, 99, 100, 101,
    111, 112, 113]

/-- An unknown cause read by the UE is "service option temporarily out of order" (0x22). -/
@[req "REQ-24301-9.9.4.4-001"]
def causeAtUe (v : Nat) : Nat := if definedCauses.contains v then v else 0x22

/-- An unknown cause read by the network is "protocol error, unspecified" (0x6F). -/
@[req "REQ-24301-9.9.4.4-002"]
def causeAtNetwork (v : Nat) : Nat := if definedCauses.contains v then v else 0x6F

/-! ## Spare bits -/

/-- ESM information transfer flag (9.9.4.5): EIT in bit 1. -/
def informationTransferFlag (iei : Fin 16) (required : Bool) : Nat := type1 iei required.toNat

/-- Control plane only indication (9.9.4.23): CPOI in bit 1. -/
def controlPlaneOnly (iei : Fin 16) (cpoi : Bool) : Nat := type1 iei cpoi.toNat

/-- Release assistance indication (9.9.4.25): DDX in bits 2 and 1. -/
def releaseAssistance (iei : Fin 16) (ddx : Fin 4) : Nat := type1 iei ddx.val

/-- PDN type (9.9.4.10): value in bits 3 to 1. -/
def pdnTypeOctet (iei : Fin 16) (v : Fin 8) : Nat := type1 iei v.val

@[req "REQ-24301-9.9.4.5-001", req "REQ-24301-9.9.4.23-002", req "REQ-24301-9.9.4.25-002",
  req "REQ-24301-9.9.4.10-002"]
theorem type1_spare (iei : Fin 16) :
    (∀ r, informationTransferFlag iei r / 2 % 8 = 0) ∧
      (∀ c, controlPlaneOnly iei c / 2 % 8 = 0) ∧
      (∀ d, releaseAssistance iei d / 4 % 4 = 0) ∧ (∀ v, pdnTypeOctet iei v / 8 % 2 = 0) := by
  revert iei; decide

/-- Re-attempt indicator (9.9.4.13A) octet 3: RATC in bit 1 and EPLMNC in bit 2. -/
def reattemptOctet (ratc eplmnc : Bool) : Nat := ratc.toNat + 2 * eplmnc.toNat

/-- PDN address (9.9.4.9) octet 3: PDN type in bits 3 to 1. -/
def pdnAddressTypeOctet (v : Fin 8) : Nat := v.val

/-- PKMF address (9.9.4.21) address type octet: bits 3 to 1. -/
def pkmfAddressTypeOctet (v : Fin 8) : Nat := v.val

/-- Remote UE context address type octet (9.9.4.20): address type in bits 3 to 1, TPRI4I in bit
4 and UPRI4 in bit 5. -/
def remoteAddressTypeOctet (addressType : Fin 8) (tpri upri : Bool) : Nat :=
  addressType.val + 8 * tpri.toNat + 16 * upri.toNat

@[req "REQ-24301-9.9.4.13A-001", req "REQ-24301-9.9.4.9-001", req "REQ-24301-9.9.4.21-001",
  req "REQ-24301-9.9.4.20-004"]
theorem octet_spare :
    (∀ r e, reattemptOctet r e / 4 = 0) ∧ (∀ v, pdnAddressTypeOctet v / 8 = 0) ∧
      (∀ v, pkmfAddressTypeOctet v / 8 = 0) ∧ (∀ a t u, remoteAddressTypeOctet a t u / 32 = 0) := by
  decide

/-- Header compression configuration (9.9.4.22) octet 3: seven ROHC profile indicators. -/
def rohcProfilesOctet (bits : Fin 128) : Nat := bits.val

@[req "REQ-24301-9.9.4.22-003"]
theorem rohc_spare (b : Fin 128) : rohcProfilesOctet b / 128 = 0 := by
  have := b.isLt
  simp only [rohcProfilesOctet]; omega

/-- ROHC profile identifiers in the order of bits 1 to 7 of octet 3. -/
def rohcProfileIds : List Nat := [0x0002, 0x0003, 0x0004, 0x0006, 0x0102, 0x0103, 0x0104]

/-- The supported profiles that the octet indicates: the set bits, and always the No
Compression profile 0x0000. -/
@[req "REQ-24301-9.9.4.22-001", req "REQ-24301-9.9.4.22-002"]
def supportedProfiles (octet : Nat) : List Nat :=
  0 :: (List.range 7).filterMap (fun i => if octet.testBit i then rohcProfileIds[i]? else none)

/-- Header compression configuration status (9.9.4.27) octet 3: EBI(0) spare in bit 1; a bit
is 1 when the configuration of the bearer is not used. -/
@[req "REQ-24301-9.9.4.27-002"]
def statusOctet3 (notUsed : Fin 7 → Bool) : Nat :=
  2 * ((List.finRange 7).map (fun i => (notUsed i).toNat * 2 ^ i.val)).sum

theorem statusOctet3_ebi0 (notUsed : Fin 7 → Bool) : statusOctet3 notUsed % 2 = 0 := by
  unfold statusOctet3; omega

/-! ## Reserved and unused values -/

/-- A notification indicator value from 2 to 127 is ignored by the UE. -/
@[req "REQ-24301-9.9.4.7A-001"]
def notificationAtUe (v : Nat) : Option Nat := if 2 ≤ v ∧ v ≤ 127 then none else some v

/-- PDN types (9.9.4.10). -/
inductive PdnType where
  | ipv4
  | ipv6
  | ipv4v6
  | nonIp
  | ethernet
  deriving DecidableEq, Repr

/-- Reading by the network: 100 is unused and read as "IPv6"; `none` is reserved. -/
@[req "REQ-24301-9.9.4.10-001"]
def pdnTypeAtNetwork : Fin 8 → Option PdnType
  | 1 => some .ipv4
  | 2 => some .ipv6
  | 3 => some .ipv4v6
  | 4 => some .ipv6
  | 5 => some .nonIp
  | 6 => some .ethernet
  | _ => none

/-- A reserved CPOI value 0 is read as if the Control plane only indication IE were absent. -/
@[req "REQ-24301-9.9.4.23-001"]
def controlPlaneOnlyRead (cpoi : Bool) : Option Unit := if cpoi then some () else none

/-- Downlink data expected (9.9.4.25). -/
inductive Ddx where
  /-- Neither "01" nor "10" applies. -/
  | neither
  | noFurther
  | singleDownlink
  | reserved
  deriving DecidableEq, Repr

@[req "REQ-24301-9.9.4.25-001"]
def ddx : Fin 4 → Ddx
  | 0 => .neither
  | 1 => .noFurther
  | 2 => .singleDownlink
  | 3 => .reserved

/-! ## PDN address (9.9.4.9) -/

/-- Octets 4 to 7 of a PDN address for an IPv4 address allocated later by DHCPv4, non IP or
Ethernet. -/
def ipv4Octets (dhcpv4 : Bool) (address : List Nat) : List Nat :=
  if dhcpv4 then [0, 0, 0, 0] else address

@[req "REQ-24301-9.9.4.9-002"]
theorem dhcp_address_zero (a : List Nat) : ipv4Octets true a = [0, 0, 0, 0] := rfl

/-- The address information octets 4 to 7 for a PDN type without address. -/
def spareAddressOctets : PdnType → Option (List Nat)
  | .nonIp | .ethernet => some [0, 0, 0, 0]
  | _ => none

@[req "REQ-24301-9.9.4.9-003", req "REQ-24301-9.9.4.9-004"]
theorem nonIp_ethernet_zero :
    spareAddressOctets .nonIp = some [0, 0, 0, 0] ∧
      spareAddressOctets .ethernet = some [0, 0, 0, 0] := ⟨rfl, rfl⟩

/-! ## Traffic flow aggregate description (9.9.4.15) -/

/-- Direction for which a packet filter applies. -/
inductive FilterDirection where
  | downlink
  | uplink
  | both
  deriving DecidableEq, Repr

/-- A packet filter with its identifier. -/
structure PacketFilter where
  identifier : Nat
  direction : FilterDirection
  deriving DecidableEq, Repr

/-- The aggregate may mix filters of any direction. -/
@[req "REQ-24301-9.9.4.15-001"]
structure Aggregate where
  filters : List PacketFilter
  deriving DecidableEq, Repr

/-- Where a filter is applied: the network applies downlink filters, and bidirectional ones as
downlink; the UE applies uplink filters, and bidirectional ones as uplink. -/
def appliedAsDownlinkByNetwork (f : PacketFilter) : Bool := f.direction != .uplink

def appliedAsUplinkByUe (f : PacketFilter) : Bool := f.direction != .downlink

@[req "REQ-24301-9.9.4.15-002", req "REQ-24301-9.9.4.15-003"]
theorem filter_application (i : Nat) :
    appliedAsDownlinkByNetwork ⟨i, .downlink⟩ = true ∧
      appliedAsUplinkByUe ⟨i, .uplink⟩ = true ∧
      appliedAsDownlinkByNetwork ⟨i, .both⟩ = true ∧ appliedAsUplinkByUe ⟨i, .both⟩ = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The aggregate belongs to one procedure transaction and is released when it completes. -/
@[req "REQ-24301-9.9.4.15-004"]
def releaseOnCompletion (ongoing : List (Nat × Aggregate)) (completedPti : Nat) :
    List (Nat × Aggregate) :=
  ongoing.filter (fun e => e.1 != completedPti)

/-- A new aggregate takes no filter of the aggregates of the other ongoing procedures. -/
@[req "REQ-24301-9.9.4.15-005"]
def mayInclude (ongoing : List (Nat × Aggregate)) (new : Aggregate) : Bool :=
  new.filters.all (fun f => ongoing.all (fun e => !e.2.filters.contains f))

/-- TFT operations of the aggregate that introduce new filters. -/
inductive Operation where
  | createNewTft
  | addFilters
  | other
  deriving DecidableEq, Repr

/-- Packet filter identifiers of a request: all 0 when creating or adding; otherwise identifiers
already assigned on the EPS bearer, each used once. -/
@[req "REQ-24301-9.9.4.15-006"]
def validIdentifiers (op : Operation) (assigned requested : List Nat) : Bool :=
  match op with
  | .createNewTft | .addFilters => requested.all (· == 0)
  | .other => requested.all (assigned.contains ·) && decide requested.Nodup

/-! ## Remote UE identities (9.9.4.20) -/

/-- Octet 4 of an encrypted IMSI: the type in bits 3 to 1, bits 5 to 8 zero. -/
def encryptedImsiOctet4 (odd : Bool) : Nat := 1 + 8 * odd.toNat

@[req "REQ-24301-9.9.4.20-001"]
theorem encryptedImsi_spare (odd : Bool) : encryptedImsiOctet4 odd / 16 = 0 := by
  cases odd <;> decide

/-- With an even number of identity digits, hence an odd number after the first one, the last
octet carries the last digit and the end mark "1111" in bits 5 to 8. -/
@[req "REQ-24301-9.9.4.20-002", req "REQ-24301-9.9.4.20-003"]
theorem endMark : ∀ l : List (Fin 10), l.length % 2 = 1 →
    (identityTail l).getLast? = l.getLast?.map (fun d => 15 * 16 + d.val)
  | [], h => by simp at h
  | [_], _ => rfl
  | a :: b :: rest, h => by
    have hr : rest.length % 2 = 1 := by simp only [List.length_cons] at h; omega
    have ih := endMark rest hr
    match rest, hr, ih with
    | [], hr, _ => simp at hr
    | [c], _, _ => rfl
    | c :: d :: t, _, ih =>
      rw [List.getLast?_cons_cons, List.getLast?_cons_cons, ← ih]
      exact List.getLast?_cons_cons ..

end FiveGLean.TS24301.EsmIe
