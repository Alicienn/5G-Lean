/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29274.Ie.Part3

/-!
# Coding and usage rules of clause 8 that are not byte layouts

The layouts are in `Ie/Part1.lean` to `Ie/Part3.lean`. This module holds the
rules around them: ordering and repetition, how fields that depend on flags or
lengths are laid out, which Diameter identities a Node Identifier carries, and
the handling rules of single elements.
-/

namespace FiveGLean.TS29274.IeRules

open FiveGLean.Spec FiveGLean.TS29274

/-! ## General rules (clauses 8.1 and 8.2) -/

/-- A sender should order elements as the message table does; a receiver takes
them in any order. -/
@[req "REQ-29274-8.1-006"]
def pick (type : Nat) (ies : List (Nat × List UInt8)) : List (List UInt8) :=
  (ies.filter (·.1 == type)).map (·.2)

theorem pick_length_perm (t : Nat) (a b : List (Nat × List UInt8)) (h : a.Perm b) :
    (pick t a).length = (pick t b).length := by
  simp only [pick, List.length_map]
  exact (h.filter _).length_eq

/-- Elements shared with GTPv1-C are converted to its format before being sent
to a pre-Release 8 GSN. -/
def mustConvert (hasGtpv1Equivalent peerIsPreRel8 : Bool) : Bool :=
  hasGtpv1Equivalent && peerIsPreRel8

/-- Elements that may repeat with one type and instance to form a list. -/
@[req "REQ-29274-8.28-001" "REQ-29274-8.54-002" "REQ-29274-8.111-001"
  "REQ-29274-8.112-001"]
def repeatable (type : Nat) : Bool := type == 93 || type == 124 || type == 180 || type == 181

/-- Grouped PDN connection elements and Remote UE Contexts repeat in the same
way. -/
@[req "REQ-29274-8.39-002" "REQ-29274-8.122-001" "REQ-29274-8.126-002"]
def repeatableGrouped (type : Nat) : Bool := type == 109 || type == 191 || type == 195

/-- Instances of a list element share the instance value. -/
@[req "REQ-29274-8.39-003" "REQ-29274-8.126-003"]
def sameInstance (ies : List (Nat × Nat)) : Bool := ies.all (fun a => ies.all (·.2 == a.2))

/-! ## Indication, RAB context and CSG reporting -/

/-- The octets of the Indication element carry one flag per bit, bit 8 first. -/
def flagAt (octet bit : Nat) : Bool := (octet / 2 ^ (bit - 1)) % 2 == 1

/-- The same coding for octets 10 to 14; spare bits are sent as 0. -/
def octetOfFlags (flags : List Bool) : Nat :=
  (flags.foldl (fun n f => 2 * n + if f then 1 else 0) 0) % 256

/-- Octet 14, bits 7 and 8 spare. -/
@[req "REQ-29274-8.12-097"]
def octet14 (flags : Nat) : Nat := flags % 64

/-- A sequence number of the RAB Context is absent, and flagged so, when the
source RNC did not send it. -/
@[req "REQ-29274-8.54-004" "REQ-29274-8.54-005" "REQ-29274-8.54-006" "REQ-29274-8.54-007"]
def rabSequence (received : Option Nat) : Bool × Nat :=
  match received with
  | some n => (false, n % 65536)
  | none => (true, 0)

theorem rabSequence_flag (r : Option Nat) : (rabSequence r).1 = r.isNone := by
  cases r <;> rfl

/-- CSG Information Reporting Action bits: CSG cells, subscribed and
unsubscribed hybrid cells; all zero stops the reporting. -/
@[req "REQ-29274-8.76-001" "REQ-29274-8.76-002" "REQ-29274-8.76-003"
  "REQ-29274-8.76-004"]
def csgReportingBits (csg subscribed unsubscribed : Bool) : Nat :=
  (if csg then 1 else 0) + (if subscribed then 2 else 0) + (if unsubscribed then 4 else 0)

@[req "REQ-29274-8.76-005"]
theorem csgReporting_stop (a b c : Bool) :
    csgReportingBits a b c = 0 ↔ a = false ∧ b = false ∧ c = false := by
  cases a <;> cases b <;> cases c <;> simp [csgReportingBits]

/-- Leaving a CSG cell makes the receiver ignore the rest of User CSG
Information; a CMI is only meaningful in hybrid mode. -/
@[req "REQ-29274-8.75-002" "REQ-29274-8.75-003" "REQ-29274-8.75-004"]
def csgMembership (leaving hybrid : Bool) (cmi : Bool) : Option Bool :=
  if leaving then none else some (hybrid && cmi)

/-! ## Full hexadecimal coding and Target Identification (clause 8.51) -/

/-- Identifiers are coded as binary numbers, big endian, not as ASCII. -/
def binaryOctets : Nat → Nat → List UInt8
  | 0, _ => []
  | k + 1, n => binaryOctets k (n / 256) ++ [UInt8.ofNat (n % 256)]

theorem binaryOctets_length (k n : Nat) : (binaryOctets k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [binaryOctets, ih]

/-- A two digit MNC has `1111` as third digit. -/
@[req "REQ-29274-8.51.2-002"]
def mncDigit3 (third : Option Nat) : Nat := third.getD 15

/-- With an Extended RNC-ID the RNC-ID is ignored. -/
@[req "REQ-29274-8.51.2-008"]
def rncId (rnc : Nat) (extended : Option Nat) : Nat := extended.getD rnc

theorem rncId_extended (r e : Nat) : rncId r (some e) = e := rfl

/-- The Target Type selects the layout of the Target ID. -/
inductive TargetForm where
  | rncId | macroEnb | cellId | homeEnb | extendedMacroEnb | gNb | macroNgEnb
  | extendedNgEnb | enGnb
  deriving DecidableEq, Repr

/-- The octets 6 to 11 of the extended forms are those of the macro forms. -/
@[req "REQ-29274-8.51.8-002" "REQ-29274-8.51.9-002"]
def baseForm : TargetForm → TargetForm
  | .macroNgEnb => .macroEnb
  | .extendedNgEnb => .extendedMacroEnb
  | f => f

/-- Length of a gNB ID in bits lies in 22 to 32; unused high bits of octet 10
and octet 11 are zero. -/
@[req "REQ-29274-8.51.7-003" "REQ-29274-8.51.7-004"]
def gnbIdValue (bits n : Nat) : Nat := n % 2 ^ bits

theorem gnbIdValue_lt (b n : Nat) : gnbIdValue b n < 2 ^ b := Nat.mod_lt _ (Nat.two_pow_pos b)

/-- The en-gNB form: the TAC and 5GS TAC fields are present exactly when the
ETAC and 5TAC bits say so. -/
@[req "REQ-29274-8.51.10-002" "REQ-29274-8.51.10-003" "REQ-29274-8.51.10-004"]
def enGnbTail (tac tac5 : Option Nat) : Bool × Bool × List UInt8 :=
  (tac.isSome, tac5.isSome,
    (tac.map (binaryOctets 2)).getD [] ++ (tac5.map (binaryOctets 3)).getD [])

@[req "REQ-29274-8.51.10-006" "REQ-29274-8.51.10-007"]
theorem enGnbTail_length (a b : Option Nat) :
    (enGnbTail a b).2.2.length = (if a.isSome then 2 else 0) + (if b.isSome then 3 else 0) := by
  cases a <;> cases b <;> simp [enGnbTail, binaryOctets_length]

/-! ## Source and target cell identifiers, MM context -/

/-- Cell identifiers are copied from the Cell Identifier of TS 48.018, octets 3
to 10; the source RNC identity is copied transparently. -/
@[req "REQ-29274-8.59-001" "REQ-29274-8.59-002"]
def cellIdentifier (octets3to10 : List UInt8) : List UInt8 := octets3to10.take 8

/-- A field with a zero length is absent. -/
@[req "REQ-29274-8.38-037" "REQ-29274-8.38-060" "REQ-29274-8.38-061"
  "REQ-29274-8.38-062"]
def lengthPrefixed (field : Option (List UInt8)) : List UInt8 :=
  match field with
  | none => [0]
  | some f => UInt8.ofNat f.length :: f

theorem lengthPrefixed_absent : lengthPrefixed none = [0] := rfl

/-- The number of quintuplets is 0 when none is included, and the higher bitrate
flag says whether such rates are allowed. -/
@[req "REQ-29274-8.38-071"]
def countField {α : Type} (l : List α) : Nat := l.length

/-- The MM context carries the APN rate control status of released connections
until they are established again. -/
@[req "REQ-29274-8.38-054"]
def rateControlStatus (stored : List String) (reestablished : String) : List String :=
  stored.filter (· != reestablished)

theorem rateControlStatus_removes (s : List String) (a : String) :
    a ∉ rateControlStatus s a := by
  simp [rateControlStatus]

/-- With RACS the PLMN assigned radio capability identifier is preferred. -/
@[req "REQ-29274-8.38-064"]
def radioCapabilityId (plmn manufacturer : Option (List UInt8)) : Option (List UInt8) :=
  plmn.or manufacturer

/-! ## Single elements -/

/-- "PDU delivery order" is sent only with acknowledged LLC operation or when
delivery order is set in the bearer. -/
@[req "REQ-29274-8.40-001"]
def sendPduNumbers (acknowledgedLlc deliveryOrder : Bool) : Bool :=
  acknowledgedLlc || deliveryOrder

/-- The hop counter limit is operator specific and at least 1. -/
@[req "REQ-29274-8.43-002"]
def hopLimit (configured : Nat) : Nat := max 1 configured

theorem hopLimit_pos (c : Nat) : 1 ≤ hopLimit c := Nat.le_max_left _ _

/-- An SGW that serves an MME (SGSN) does not release the user plane on a
request from an SGSN (MME), and answers with an error. -/
@[req "REQ-29274-8.65-001" "REQ-29274-8.65-002"]
def releaseUserPlane (servingIsMme originatorIsMme : Bool) : Bool :=
  servingIsMme == originatorIsMme

/-- An FQDN is coded as in a DNS message without the trailing zero; a PGW node
name is the PGW host name of TS 29.303. -/
@[req "REQ-29274-8.66-001" "REQ-29274-8.146-003"]
def fqdnOctets (labels : List (List UInt8)) : List UInt8 :=
  (labels.map (fun l => UInt8.ofNat l.length :: l)).flatten

/-- The MBMS elements carry the value of the Diameter AVP of TS 29.061, without
its header. -/
@[req "REQ-29274-8.69-001" "REQ-29274-8.70-001" "REQ-29274-8.72-001"]
def avpPayload (avp : List UInt8) (headerLength : Nat) : List UInt8 := avp.drop headerLength

/-- MBMS IP Multicast Distribution addresses: type 0 with length 4 for IPv4,
type 1 with length 16 for IPv6. -/
@[req "REQ-29274-8.73-001" "REQ-29274-8.73-002" "REQ-29274-8.73-004" "REQ-29274-8.73-006"]
def multicastAddress (a : List UInt8) : Option (Nat × List UInt8) :=
  if a.length = 4 then some (4, a) else if a.length = 16 then some (64 + 16, a) else none

/-- The first octet holds the address type above the six bits of the address
length. -/
@[req "REQ-29274-8.73-003"]
theorem multicastAddress_header (a : List UInt8) (h : Nat) (b : List UInt8)
    (e : multicastAddress a = some (h, b)) : h % 64 = a.length ∧ b = a := by
  unfold multicastAddress at e
  split at e
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    rename_i h4
    exact ⟨by rw [h4], rfl⟩
  · split at e
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
      rename_i h16
      exact ⟨by rw [h16], rfl⟩
    · cases e

@[req "REQ-29274-8.73-005"]
theorem multicastAddress_ipv4 (a : List UInt8) (h : a.length = 4) :
    multicastAddress a = some (4, a) := by
  simp [multicastAddress, h]

/-- The MBMS Distribution Acknowledge tells the MBMS GW which user planes to
establish. -/
@[req "REQ-29274-8.74-001"]
def userPlanes (all some_ : Bool) : Bool × Bool := (all || some_, !all)

/-! ## TWAN Identifier (clause 8.100) -/

/-- Contents of a TWAN Identifier. -/
structure Twan where
  ssid : List UInt8
  bssid : Option (List UInt8) := none
  civicAddress : Option (List UInt8) := none
  plmnId : Option (List UInt8) := none
  operatorName : Option (List UInt8) := none
  circuitId : Option (List UInt8) := none
  deriving DecidableEq, Repr

/-- It contains the SSID and, unless policy says otherwise, a BSSID, a civic
address or the Circuit-ID of the relay; the operator is named by PLMN identity
or by name. -/
@[req "REQ-29274-8.100-003" "REQ-29274-8.100-004"]
def Twan.ok (t : Twan) (policyOmitsLocation : Bool) : Bool :=
  !t.ssid.isEmpty &&
    (policyOmitsLocation || t.bssid.isSome || t.civicAddress.isSome || t.circuitId.isSome) &&
    !(t.plmnId.isSome && t.operatorName.isSome)

/-- The PLMNI and OPNAI flags say whether the PLMN identity and operator name
are present. -/
@[req "REQ-29274-8.100-013" "REQ-29274-8.100-017"]
def Twan.flags (t : Twan) : Bool × Bool := (t.plmnId.isSome, t.operatorName.isSome)

/-- Coding of the three optional fields: civic address as in RFC 4776, the PLMN
identity as in Serving Network, the operator name as in clause 19. -/
def Twan.optionalOctets (t : Twan) : List UInt8 :=
  t.civicAddress.getD [] ++ t.plmnId.getD [] ++ t.operatorName.getD []

theorem Twan.operatorName_in_optional (t : Twan) (o : List UInt8) (h : t.operatorName = some o) :
    o <:+: t.optionalOctets := by
  refine ⟨t.civicAddress.getD [] ++ t.plmnId.getD [], [], ?_⟩
  simp [Twan.optionalOctets, h]

/-! ## Node Number, Node Identifier, lists and timestamps -/

/-- A Node Number is never empty; an MSC number uses the ISDN-AddressString of
TS 29.002. -/
@[req "REQ-29274-8.106-008" "REQ-29274-8.106-011"]
def nodeNumberOk (number : List UInt8) : Bool := !number.isEmpty

/-- The nodes a Node Identifier names. -/
inductive NodeKind where
  | sgsn | mme | aaaServer | scef
  deriving DecidableEq, Repr

/-- The Diameter identity and realm carried for each kind of node. -/
def identitySpec : NodeKind → String
  | .sgsn => "TS 29.173"
  | .mme => "TS 29.173"
  | .aaaServer => "TS 29.273"
  | .scef => "TS 29.336"

/-- Lists of identities in Presence Reporting Area Action are absent when their
count is zero. -/
def countedList (items : List (List UInt8)) : Nat × List UInt8 := (items.length, items.flatten)

theorem countedList_empty : countedList [] = (0, []) := rfl

/-- Timestamps use the first four octets of the NTP 64 bit format, and the
Secondary RAT usage report container is copied transparently. -/
@[req "REQ-29274-8.132-013"]
def ntpSeconds (timestamp : Nat) : List UInt8 := binaryOctets 4 (timestamp / 2 ^ 32)

/-- Support of dual connectivity and the restriction of NR as secondary RAT come
from the UE network capability and the subscription. -/
def dcnrUsable (ueSupports subscriptionRestricted : Bool) : Bool :=
  ueSupports && !subscriptionRestricted

end FiveGLean.TS29274.IeRules
