/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29510.DataProfile

/-!
# TS 29.510 clause 6.1.6.2: the NF type specific data types (UDM to PCF, BSF, SMF, UPF, AMF)
-/

namespace FiveGLean.TS29510.Data.Info

open FiveGLean.Spec FiveGLean.TS29502.Data FiveGLean.TS29510.Data

/-! ## Common shapes -/

/-- A list of tracking areas may hold TAIs of non-3GPP accesses: any access type is accepted. -/
def taiListAccepts {T : Type} [BEq T] (list : List (T × String)) (tai : T) : Bool :=
  list.any fun e => e.1 == tai

/-- Presence and content of a DNN of an information item: a Network Identifier, possibly followed by
an Operator Identifier. -/
def dnnOk (d : Dnn) : Bool := !d.networkId.isEmpty

/-- An optional support indication: `true` means supported, absent means not. -/
def supports (v : Option Bool) : Bool := flag v

theorem supports_absent : supports none = false := rfl

/-! ## `UdmInfo`, `AusfInfo`, ranges -/

/-- A SUCI matches an entry when it matches all of its attributes. -/
def matchesAll {K V : Type} [BEq V] (entry : List (K × V)) (value : K → Option V) : Bool :=
  entry.all fun a => value a.1 == some a.2

@[req "REQ-29510-6.1.6.2.7-001"]
def suciMatches {K V : Type} [BEq V] (entries : List (List (K × V))) (suci : K → Option V) : Bool :=
  entries.any fun e => matchesAll e suci

theorem suciMatches_nil {K V : Type} [BEq V] (s : K → Option V) : suciMatches [] s = false := rfl

/-- With `anyUeUdmSingleInstance` one instance of one group serves a request for any UE; by default
every group is contacted. -/
@[req "REQ-29510-6.1.6.2.7-002" "REQ-29510-6.1.6.2.7-003" "REQ-29510-6.1.6.2.7-004"]
def anyUeGroups (singleInstance : Option Bool) (groups : List String) : List String :=
  if flag singleInstance then groups.take 1 else groups

theorem anyUeGroups_default (g : List String) : anyUeGroups none g = g := rfl

/-- The attribute, if present, is the same on every UDM of the PLMN. -/
@[req "REQ-29510-6.1.6.2.7-005"]
def consistentlyProvisioned (values : List (Option Bool)) : Bool := values.eraseDups.length ≤ 1

@[req "REQ-29510-6.1.6.2.8-001"]
def ausfSuciMatches {K V : Type} [BEq V] := @suciMatches K V _

@[req "REQ-29510-6.1.6.2.9-001" "REQ-29510-6.1.6.2.9-002"]
def supiRangeOk (start finish : String) : Bool := digitsOnly start && digitsOnly finish

#guard supiRangeOk "208930000000000" "208930000000999"
#guard !supiRangeOk "imsi-1" "2"

@[req "REQ-29510-6.1.6.2.10-001" "REQ-29510-6.1.6.2.10-002"]
def identityRangeOk := supiRangeOk

/-! ## `TacRange`, `PlmnRange`, `TmgiRange` -/

/-- A tracking area code of 3 octets: 6 characters `0`-`9` or `A`-`F`, most significant first. -/
@[req "REQ-29510-6.1.6.2.28-001" "REQ-29510-6.1.6.2.28-003"]
def tacOk (s : String) : Bool :=
  s.length == 6 && s.toList.all fun c => c.isDigit || ('A' ≤ c && c ≤ 'F')

/-- The value of a TAC: each character is 4 bits, the first one the most significant. -/
@[req "REQ-29510-6.1.6.2.28-002" "REQ-29510-6.1.6.2.28-004"]
def tacValue (s : String) : Nat :=
  s.toList.foldl (fun v c =>
    v * 16 + (if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'A'.toNat + 10)) 0

#guard tacOk "00A1FF" && !tacOk "00a1ff"
#guard tacValue "00A1FF" == 0x00A1FF
#guard tacValue "100000" == 0x100000

/-- A PLMN identity in a range: the MCC followed by the MNC, decimal digits. -/
@[req "REQ-29510-6.1.6.2.34-001" "REQ-29510-6.1.6.2.34-002"]
def plmnRangeBound (mcc mnc : String) : Option String :=
  if digitsOnly mcc && mcc.length == 3 && digitsOnly mnc && (mnc.length == 2 || mnc.length == 3)
  then some (mcc ++ mnc) else none

#guard plmnRangeBound "208" "93" == some "20893"

/-- The MBS Service ID of a TMGI (TS 29.571): 6 hexadecimal characters. -/
@[req "REQ-29510-6.1.6.2.86-001" "REQ-29510-6.1.6.2.86-002"]
def mbsServiceIdOk (s : String) : Bool := s.length == 6 && s.toList.all isHex

/-! ## `AmfInfo` -/

@[req "REQ-29510-6.1.6.2.11-001" "REQ-29510-6.1.6.2.11-002"]
def amfTaiAccepts {T : Type} [BEq T] := @taiListAccepts T _

/-- The NRF may use the N2 interface information to update the DNS used by the access network. -/
@[req "REQ-29510-6.1.6.2.11-003"]
def n2InterfaceInfo : R := permitted "n2InterfaceAmfInfo" .always ["N2 interface for DNS update"]

/-- An absent event list does not mean that no event is supported; a present one lets consumers
avoid unsupported events. -/
@[req "REQ-29510-6.1.6.2.11-004" "REQ-29510-6.1.6.2.11-005"]
def eventMaybeSupported (events : Option (List String)) (event : String) : Bool :=
  (events.map (·.contains event)).getD true

theorem eventMaybeSupported_unknown (e : String) : eventMaybeSupported none e = true := rfl

@[req "REQ-29510-6.1.6.2.11-006"]
def praIdList : R := permitted "praIdList" .always ["Core Network predefined PRAs"]

/-- A Core Network predefined PRA identifier is a string of digits (ranges of TS 23.003
clause 28.10). -/
@[req "REQ-29510-6.1.6.2.11-007"]
def praIdOk (inRange : Nat → Bool) (s : String) : Bool :=
  digitsOnly s && (s.toNat?.map inRange).getD false

@[req "REQ-29510-6.1.6.2.11-008"]
def mobileIabInd : R := holds "mobileIabInd" ["true"]

#guard !valid [mobileIabInd] (ctx []) (msg [("mobileIabInd", "false")])

/-- After a failure of an AMF the NRF returns the backup AMF; after a planned removal
(de-registration) it returns the designated one. -/
@[req "REQ-29510-6.1.6.2.11-009" "REQ-29510-6.1.6.2.11-010"]
def backupAmf {A : Type} (failureBackup removalBackup : Option A) (deregistered : Bool) :
    Option A :=
  if deregistered then removalBackup else failureBackup

/-! ## `SmfInfo` -/

@[req "REQ-29510-6.1.6.2.12-001" "REQ-29510-6.1.6.2.12-002"]
def smfTaiAccepts {T : Type} [BEq T] := @taiListAccepts T _

@[req "REQ-29510-6.1.6.2.12-003" "REQ-29510-6.1.6.2.12-004"
  "REQ-29510-6.1.6.2.12-005" "REQ-29510-6.1.6.2.12-006"]
def lomTaiRules : List R :=
  [permitted "lomTaiList" (.is "I-SMF local offloading management") ["TAIs served as I-SMF"],
   permitted "lomTaiRangeList" (.is "I-SMF local offloading management")
     ["TAI ranges served as I-SMF"]]

/-- PGW addresses are IPv4 or IPv6 addresses, never IPv6 prefixes. -/
@[req "REQ-29510-6.1.6.2.12-007" "REQ-29510-6.1.6.2.12-008"]
def pgwIpOk (address : String) : Bool := !address.contains '/'

#guard pgwIpOk "192.0.2.1" && pgwIpOk "2001:db8::1" && !pgwIpOk "2001:db8::/64"

@[req "REQ-29510-6.1.6.2.12-009" "REQ-29510-6.1.6.2.12-010"]
def smfAccessTypes (v : Option (List String)) : List String :=
  orAll v ["3GPP_ACCESS", "NON_3GPP_ACCESS"]

theorem smfAccessTypes_absent : smfAccessTypes none = ["3GPP_ACCESS", "NON_3GPP_ACCESS"] := rfl

@[req "REQ-29510-6.1.6.2.12-011"]
def smfExposedPriority := Profile.exposedPriority

@[req "REQ-29510-6.1.6.2.12-012" "REQ-29510-6.1.6.2.12-013"]
def vsmfSupport := supports
@[req "REQ-29510-6.1.6.2.12-014" "REQ-29510-6.1.6.2.12-015"]
def ismfSupport := supports

@[req "REQ-29510-6.1.6.2.12-016"]
def pgwFqdnList : R := permitted "pgwFqdnList" (.has "pgwFqdn")

/-! ## `UpfInfo` and its items -/

/-- The discovery response may carry the interfaces used for UPF selection. -/
@[req "REQ-29510-6.1.6.2.13-001"]
def interfaceUpfInfoForSelection : R := permitted "interfaceUpfInfoList" (.is "discovery response")

@[req "REQ-29510-6.1.6.2.13-002" "REQ-29510-6.1.6.2.13-003"]
def n6TunnelInfo : R :=
  permitted "n6TunnelInfoList" (.is "UPF may serve as V-UPF for HR-SBO") ["UPInterfaceType N6"]

@[req "REQ-29510-6.1.6.2.13-004"]
def n6TunnelKeys : List String → Bool := validKeys

/-- An absent ATSSS capability means that the UPF has none. -/
@[req "REQ-29510-6.1.6.2.13-005" "REQ-29510-6.1.6.2.13-006"]
def atsssCapability (v : Option (List String)) : List String := v.getD []

@[req "REQ-29510-6.1.6.2.13-007" "REQ-29510-6.1.6.2.13-008"]
def upfTaiAccepts {T : Type} [BEq T] := @taiListAccepts T _

/-- Presence of the collocation information means that the UPF is collocated with the function. -/
@[req "REQ-29510-6.1.6.2.13-009" "REQ-29510-6.1.6.2.13-010" "REQ-29510-6.1.6.2.13-011"]
def collocatedWith {I : Type} (info : Option I) : Bool := info.isSome

/-- The preferred ePDG, W-AGF, TNGF and TWIF lists name gateways the UPF serves best. -/
@[req "REQ-29510-6.1.6.2.13-012" "REQ-29510-6.1.6.2.13-013"
  "REQ-29510-6.1.6.2.13-014" "REQ-29510-6.1.6.2.13-015"]
def preferredGateway (preferred : Option (List String)) (gateway : String) : Bool :=
  (preferred.map (·.contains gateway)).getD false

@[req "REQ-29510-6.1.6.2.13-016"]
def upfExposedPriority := Profile.exposedPriority

/-- A UPF configured for data forwarding supports an interface of type `DATA_FORWARDING`. -/
@[req "REQ-29510-6.1.6.2.13-017" "REQ-29510-6.1.6.2.13-018"]
def dataForwardingOk (dataForwarding : Bool) (interfaces : List String) : Bool :=
  !dataForwarding || interfaces.contains "DATA_FORWARDING"

/-- The octets of the PFCP "UP Function Features" from octet 5: two hexadecimal characters each. -/
@[req "REQ-29510-6.1.6.2.13-019"]
def pfcpFeatureOctets : List Char → Option (List UInt8)
  | [] => some []
  | a :: b :: rest =>
    if isHex a && isHex b then
      let v (c : Char) : Nat :=
        if c.isDigit then c.toNat - '0'.toNat else c.toLower.toNat - 'a'.toNat + 10
      (pfcpFeatureOctets rest).map (UInt8.ofNat (v a * 16 + v b) :: ·)
    else none
  | [_] => none

#guard pfcpFeatureOctets "0aFf".toList == some [0x0a, 0xff]
#guard pfcpFeatureOctets "0".toList == none

theorem pfcpFeatureOctets_length :
    ∀ (s : List Char) (o : List UInt8), pfcpFeatureOctets s = some o → 2 * o.length = s.length
  | [], o, h => by
    simp [pfcpFeatureOctets] at h
    subst h
    rfl
  | [_], o, h => by simp [pfcpFeatureOctets] at h
  | a :: b :: rest, o, h => by
    simp only [pfcpFeatureOctets] at h
    split at h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨t, ht, rfl⟩ := h
      have := pfcpFeatureOctets_length rest t ht
      simp only [List.length_cons]
      omega
    · simp at h

/-- GERAN and UTRAN support, and the location areas that come with it. -/
@[req "REQ-29510-6.1.6.2.13-020"]
def geranUtran := supports

@[req "REQ-29510-6.1.6.2.13-021" "REQ-29510-6.1.6.2.13-022"
  "REQ-29510-6.1.6.2.13-023" "REQ-29510-6.1.6.2.13-024"]
def locationAreaRules : List R :=
  [permitted "2g3gLocationAreaList" (.is "geranUtranInd true") ["2G/3G location areas served"],
   permitted "2g3gLocationAreaRangeList" (.is "geranUtranInd true") ["2G/3G area ranges served"]]

@[req "REQ-29510-6.1.6.2.14-001"]
def sliceInterfaces : R := permitted "interfaceUpfInfoList" .always ["interfaces for the slice"]

/-- With DNN-List-Optimization a repeated DNN list is given once, with an identifier, and the other
occurrences point to it. -/
@[req "REQ-29510-6.1.6.2.14-002"]
def resolveDnnList {D : Type} (table : List (String × D)) (own : Option D) (listId : Option String) :
    Option D :=
  own.orElse fun _ => listId.bind fun i => List.lookup i table

#guard resolveDnnList [("a", 1)] none (some "a") == some 1

@[req "REQ-29510-6.1.6.2.15-001"]
def upfDnnOk := dnnOk
@[req "REQ-29510-6.1.6.2.15-002"]
def dnaiNwInstance (m : List (String × String)) (dnai : String) : Option String := m.lookup dnai
@[req "REQ-29510-6.1.6.2.15-003"]
def dnnInterfaces : R := permitted "interfaceUpfInfoList" .always ["interfaces for slice and DNN"]

@[req "REQ-29510-6.1.6.2.24-001"]
def portRangeList : R := permitted "portRangeList" .always ["ports for N6 tunnels"]

/-! ## `UriList` -/

/-- The `item` links hold the URIs of the instances; an empty answer only has `self`. -/
@[req "REQ-29510-6.1.6.2.25-001" "REQ-29510-6.1.6.2.25-002"]
def uriListLinks (self : String) (instances : List String) :
    List (String × List String) × Option Nat :=
  if instances.isEmpty then ([("self", [self])], some 0) else
    ([("item", instances), ("self", [self])], none)

theorem uriListLinks_empty_total (s : String) : (uriListLinks s []).2 = some 0 := rfl

/-- `totalItemCount` should give the number of items matching the filter. -/
@[req "REQ-29510-6.1.6.2.25-003"]
def totalItemCount {α : Type} (p : α → Bool) (l : List α) : Nat := l.countP p

/-! ## `PcfInfo` and `BsfInfo` -/

@[req "REQ-29510-6.1.6.2.20-001"]
def pcfDnnOk := dnnOk

@[req "REQ-29510-6.1.6.2.20-002" "REQ-29510-6.1.6.2.20-003"
  "REQ-29510-6.1.6.2.20-004" "REQ-29510-6.1.6.2.20-005"]
def rxRules : List R :=
  [shall "rxDiamHost" (.is "supports Rx") ["Diameter host of Rx"],
   shall "rxDiamRealm" (.is "supports Rx") ["Diameter realm of Rx"]]

#guard !valid rxRules (ctx ["supports Rx"]) (msg [("rxDiamHost", "Diameter host of Rx")])

@[req "REQ-29510-6.1.6.2.20-006" "REQ-29510-6.1.6.2.20-007"
  "REQ-29510-6.1.6.2.20-008" "REQ-29510-6.1.6.2.20-009"]
def proseV2xRules : List R :=
  [shall "proseCapability" (.is "supports ProSe") ["ProSe capability"],
   shall "v2xCapability" (.is "supports V2X") ["V2X capability"]]

@[req "REQ-29510-6.1.6.2.20-010" "REQ-29510-6.1.6.2.20-011"]
def a2xRule : R := shall "a2xCapability" (.is "supports A2X") ["A2X capability"]

@[req "REQ-29510-6.1.6.2.21-001"]
def bsfDnnOk := dnnOk

@[req "REQ-29510-6.1.6.2.21-002" "REQ-29510-6.1.6.2.21-003"
  "REQ-29510-6.1.6.2.21-004" "REQ-29510-6.1.6.2.21-005"]
def bsfRxRules : List R := rxRules

@[req "REQ-29510-6.1.6.2.21-006"]
def serviceScenarioInds : R :=
  permitted "serviceScenarioInds" .always ["targeted service scenario"]

@[req "REQ-29510-6.1.6.2.21-007"]
def macAddrPatterns : R := permitted "macAddrPatterns" .always ["ECMA-262 patterns of UE MACs"]

/-! ## `ChfInfo` -/

/-- A secondary CHF names its primary, a primary names its secondary, never both. -/
structure ChfPair where
  /-- `primaryChfInstance`. -/
  primary : Option String := none
  /-- `secondaryChfInstance`. -/
  secondary : Option String := none

@[req "REQ-29510-6.1.6.2.32-001" "REQ-29510-6.1.6.2.32-002" "REQ-29510-6.1.6.2.32-003"]
def secondaryChf (primaryId : String) : ChfPair := { primary := some primaryId }

@[req "REQ-29510-6.1.6.2.32-004" "REQ-29510-6.1.6.2.32-005" "REQ-29510-6.1.6.2.32-006"]
def primaryChf (secondaryId : String) : ChfPair := { secondary := some secondaryId }

/-- Exactly the two shapes above, or neither. -/
def ChfPair.ok (p : ChfPair) : Bool := p.primary.isNone || p.secondary.isNone

theorem secondaryChf_ok (s : String) : (secondaryChf s).ok = true := rfl
theorem primaryChf_ok (s : String) : (primaryChf s).ok = true := rfl

end FiveGLean.TS29510.Data.Info
