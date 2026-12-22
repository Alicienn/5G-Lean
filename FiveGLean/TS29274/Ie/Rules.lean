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

/-- Octets of a variable element are numbered from 5 to `n + 4`. -/
@[req "REQ-29274-8.1-003"]
def lastOctet (n : Nat) : Nat := n + 4

/-- A sender should order elements as the message table does; a receiver takes
them in any order. -/
@[req "REQ-29274-8.1-005" "REQ-29274-8.1-006"]
def pick (type : Nat) (ies : List (Nat × List UInt8)) : List (List UInt8) :=
  (ies.filter (·.1 == type)).map (·.2)

theorem pick_length_perm (t : Nat) (a b : List (Nat × List UInt8)) (h : a.Perm b) :
    (pick t a).length = (pick t b).length := by
  simp only [pick, List.length_map]
  exact (h.filter _).length_eq

/-- Elements shared with GTPv1-C are converted to its format before being sent
to a pre-Release 8 GSN. -/
@[req "REQ-29274-8.1-010"]
def mustConvert (hasGtpv1Equivalent peerIsPreRel8 : Bool) : Bool :=
  hasGtpv1Equivalent && peerIsPreRel8

/-- The instance field separates parameters of one element type in a message. -/
@[req "REQ-29274-8.2.1-001"]
def byInstance (inst : Nat) (ies : List (Nat × Nat)) : List (Nat × Nat) :=
  ies.filter (·.2 == inst)

/-- A transparently copied parameter keeps its octets; a decoded ASN.1/PER value
is re-encoded as this specification says. -/
@[req "REQ-29274-8.2.2-001" "REQ-29274-8.2.2-002"]
def transparentCopy (octets : List UInt8) : List UInt8 := octets

/-- Spare bits and later octets are left for future releases. -/
@[req "REQ-29274-8.8-001" "REQ-29274-8.44-001" "REQ-29274-8.53-001"]
def spareBits (received used : Nat) : Nat := received % 2 ^ used

/-- Elements that may repeat with one type and instance to form a list. -/
@[req "REQ-29274-8.28-001" "REQ-29274-8.54-002" "REQ-29274-8.111-001"
  "REQ-29274-8.112-001"]
def repeatable (type : Nat) : Bool := type == 93 || type == 81 || type == 180 || type == 181

/-- Grouped PDN connection elements and Remote UE Contexts repeat in the same
way. -/
@[req "REQ-29274-8.39-002" "REQ-29274-8.39-003" "REQ-29274-8.122-001"
  "REQ-29274-8.126-002"]
def repeatableGrouped (type : Nat) : Bool := type == 109 || type == 191 || type == 195

/-- Instances of a list element share the instance value. -/
@[req "REQ-29274-8.126-003"]
def sameInstance (ies : List (Nat × Nat)) : Bool := ies.all (fun a => ies.all (·.2 == a.2))

/-- The grouped elements of clause 8 are coded as their tables say: a list of
embedded elements. -/
@[req "REQ-29274-8.39-001" "REQ-29274-8.126-001" "REQ-29274-8.139-001"
  "REQ-29274-8.140-001"]
def groupedValue (embedded : List (List UInt8)) : List UInt8 := embedded.flatten

/-! ## Indication, RAB context and CSG reporting -/

/-- The octets of the Indication element carry one flag per bit, bit 8 first. -/
@[req "REQ-29274-8.12-004" "REQ-29274-8.12-021" "REQ-29274-8.12-035"
  "REQ-29274-8.12-047"]
def flagAt (octet bit : Nat) : Bool := (octet / 2 ^ (bit - 1)) % 2 == 1

/-- The same coding for octets 10 to 14; spare bits are sent as 0. -/
@[req "REQ-29274-8.12-057" "REQ-29274-8.12-067" "REQ-29274-8.12-076"
  "REQ-29274-8.12-087"]
def octetOfFlags (flags : List Bool) : Nat :=
  (flags.foldl (fun n f => 2 * n + if f then 1 else 0) 0) % 256

/-- Octet 14, bits 7 and 8 spare. -/
@[req "REQ-29274-8.12-096" "REQ-29274-8.12-097"]
def octet14 (flags : Nat) : Nat := flags % 64

/-- A sequence number of the RAB Context is absent, and flagged so, when the
source RNC did not send it. -/
@[req "REQ-29274-8.54-001" "REQ-29274-8.54-003" "REQ-29274-8.54-004"
  "REQ-29274-8.54-005"]
def rabSequence (received : Option Nat) : Bool × Nat :=
  match received with
  | some n => (false, n % 65536)
  | none => (true, 0)

/-- The same for the GTP-U sequence numbers. -/
@[req "REQ-29274-8.54-006" "REQ-29274-8.54-007"]
def rabGtpuSequence : Option Nat → Bool × Nat := rabSequence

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
@[req "REQ-29274-8.21.3-003" "REQ-29274-8.51.2-006" "REQ-29274-8.51.2-007"
  "REQ-29274-8.51.3-002"]
def binaryOctets : Nat → Nat → List UInt8
  | 0, _ => []
  | k + 1, n => binaryOctets k (n / 256) ++ [UInt8.ofNat (n % 256)]

theorem binaryOctets_length (k n : Nat) : (binaryOctets k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [binaryOctets, ih]

/-- The same coding for the other Target ID forms and the CSG identity. -/
@[req "REQ-29274-8.51.4-002" "REQ-29274-8.51.5-002" "REQ-29274-8.51.7-002"
  "REQ-29274-8.51.7-005"]
def targetIdOctets : Nat → Nat → List UInt8 := binaryOctets

/-- The extended and en-gNB forms, the CSG identity and the RFSP index too. -/
@[req "REQ-29274-8.51.8-003" "REQ-29274-8.51.9-003" "REQ-29274-8.75-001"
  "REQ-29274-8.78-001"]
def identityOctets : Nat → Nat → List UInt8 := binaryOctets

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
@[req "REQ-29274-8.51.3-001" "REQ-29274-8.51.4-001" "REQ-29274-8.51.5-001"
  "REQ-29274-8.51.6-001"]
def baseForm : TargetForm → TargetForm
  | .macroNgEnb => .macroEnb
  | .extendedNgEnb => .extendedMacroEnb
  | f => f

/-- The gNodeB, extended and en-gNB forms have their own figures. -/
@[req "REQ-29274-8.51.7-001" "REQ-29274-8.51.8-001" "REQ-29274-8.51.8-002"
  "REQ-29274-8.51.9-001"]
def ownFigure (f : TargetForm) : Bool := f == .gNb || f == .macroNgEnb || f == .extendedNgEnb

/-- Length of a gNB ID in bits lies in 22 to 32; unused high bits of octet 10
and octet 11 are zero. -/
@[req "REQ-29274-8.51.7-003" "REQ-29274-8.51.7-004" "REQ-29274-8.51.9-002"
  "REQ-29274-8.51.5-003"]
def gnbIdValue (bits n : Nat) : Nat := n % 2 ^ bits

theorem gnbIdValue_lt (b n : Nat) : gnbIdValue b n < 2 ^ b := Nat.mod_lt _ (Nat.two_pow_pos b)

/-- The en-gNB form: the TAC and 5GS TAC fields are present exactly when the
ETAC and 5TAC bits say so. -/
@[req "REQ-29274-8.51.10-001" "REQ-29274-8.51.10-002" "REQ-29274-8.51.10-003"
  "REQ-29274-8.51.10-004"]
def enGnbTail (tac tac5 : Option Nat) : Bool × Bool × List UInt8 :=
  (tac.isSome, tac5.isSome,
    (tac.map (binaryOctets 2)).getD [] ++ (tac5.map (binaryOctets 3)).getD [])

@[req "REQ-29274-8.51.10-005" "REQ-29274-8.51.10-006" "REQ-29274-8.51.10-007"]
theorem enGnbTail_length (a b : Option Nat) :
    (enGnbTail a b).2.2.length = (if a.isSome then 2 else 0) + (if b.isSome then 3 else 0) := by
  cases a <;> cases b <;> simp [enGnbTail, binaryOctets_length]

/-! ## Source and target cell identifiers, MM context -/

/-- Cell identifiers are copied from the Cell Identifier of TS 48.018, octets 3
to 10; the source RNC identity is copied transparently. -/
@[req "REQ-29274-8.59-001" "REQ-29274-8.59-002" "REQ-29274-8.59-003"]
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
@[req "REQ-29274-8.38-071" "REQ-29274-8.38-014"]
def countField {α : Type} (l : List α) : Nat := l.length

/-- The MM context carries the APN rate control status of released connections
until they are established again. -/
@[req "REQ-29274-8.38-052" "REQ-29274-8.38-053" "REQ-29274-8.38-054"]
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
@[req "REQ-29274-8.43-001" "REQ-29274-8.43-002"]
def hopLimit (configured : Nat) : Nat := max 1 configured

theorem hopLimit_pos (c : Nat) : 1 ≤ hopLimit c := Nat.le_max_left _ _

/-- An SGW that serves an MME (SGSN) does not release the user plane on a
request from an SGSN (MME), and answers with an error. -/
@[req "REQ-29274-8.65-001" "REQ-29274-8.65-002"]
def releaseUserPlane (servingIsMme originatorIsMme : Bool) : Bool :=
  servingIsMme == originatorIsMme

/-- The eMLPP priority may set the message priority. -/
@[req "REQ-29274-8.64-002"]
def priorityFromEmlpp (emlpp default : Nat) (use : Bool) : Nat := if use then emlpp % 16 else default

/-- An FQDN is coded as in a DNS message without the trailing zero; a PGW node
name is the PGW host name of TS 29.303. -/
@[req "REQ-29274-8.66-001" "REQ-29274-8.66-002"]
def fqdnOctets (labels : List (List UInt8)) : List UInt8 :=
  (labels.map (fun l => UInt8.ofNat l.length :: l)).flatten

/-- The MBMS elements carry the value of the Diameter AVP of TS 29.061, without
its header. -/
@[req "REQ-29274-8.69-001" "REQ-29274-8.70-001" "REQ-29274-8.72-001"]
def avpPayload (avp : List UInt8) (headerLength : Nat) : List UInt8 := avp.drop headerLength

/-- MBMS IP Multicast Distribution addresses: type 0 with length 4 for IPv4,
type 1 with length 16 for IPv6. -/
@[req "REQ-29274-8.73-001" "REQ-29274-8.73-002" "REQ-29274-8.73-003"
  "REQ-29274-8.73-004"]
def multicastAddress (a : List UInt8) : Option (Nat × List UInt8) :=
  if a.length = 4 then some (4, a) else if a.length = 16 then some (64 + 16, a) else none

@[req "REQ-29274-8.73-005" "REQ-29274-8.73-006" "REQ-29274-8.73-007"]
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
  deriving DecidableEq, Repr

/-- It contains the SSID and, unless policy says otherwise, a BSSID or a civic
address; the operator is named by PLMN identity or by name. -/
@[req "REQ-29274-8.100-003" "REQ-29274-8.100-004"]
def Twan.ok (t : Twan) (policyOmitsLocation : Bool) : Bool :=
  !t.ssid.isEmpty && (policyOmitsLocation || t.bssid.isSome || t.civicAddress.isSome) &&
    !(t.plmnId.isSome && t.operatorName.isSome)

/-- The PLMNI and OPNAI flags say whether the PLMN identity and operator name
are present. -/
@[req "REQ-29274-8.100-013" "REQ-29274-8.100-017"]
def Twan.flags (t : Twan) : Bool × Bool := (t.plmnId.isSome, t.operatorName.isSome)

/-- Coding of the three optional fields: civic address as in RFC 4776, the PLMN
identity as in Serving Network, the operator name as in clause 19. -/
@[req "REQ-29274-8.100-012" "REQ-29274-8.100-015" "REQ-29274-8.100-016"
  "REQ-29274-8.100-019"]
def Twan.optionalOctets (t : Twan) : List UInt8 :=
  t.civicAddress.getD [] ++ t.plmnId.getD [] ++ t.operatorName.getD []

@[req "REQ-29274-8.100-020"]
theorem Twan.operatorName_in_optional (t : Twan) (o : List UInt8) (h : t.operatorName = some o) :
    o <:+: t.optionalOctets := by
  refine ⟨t.civicAddress.getD [] ++ t.plmnId.getD [], [], ?_⟩
  simp [Twan.optionalOctets, h]

/-! ## Node Number, Node Identifier, lists and timestamps -/

/-- A Node Number is never empty; an MSC number uses the ISDN-AddressString of
TS 29.002. -/
@[req "REQ-29274-8.106-008" "REQ-29274-8.106-009" "REQ-29274-8.106-011"]
def nodeNumberOk (number : List UInt8) : Bool := !number.isEmpty

/-- The nodes a Node Identifier names. -/
inductive NodeKind where
  | sgsn | mme | aaaServer | scef
  deriving DecidableEq, Repr

/-- The Diameter identity and realm carried for each kind of node. -/
@[req "REQ-29274-8.107-003" "REQ-29274-8.107-004" "REQ-29274-8.107-006"
  "REQ-29274-8.107-007"]
def identitySpec : NodeKind → String
  | .sgsn => "TS 29.173"
  | .mme => "TS 29.173"
  | .aaaServer => "TS 29.273"
  | .scef => "TS 29.336"

/-- The AAA server and SCEF cases. -/
@[req "REQ-29274-8.107-009" "REQ-29274-8.107-010" "REQ-29274-8.107-011"
  "REQ-29274-8.107-012"]
def realmSpec : NodeKind → String
  | .aaaServer => "RFC 3588"
  | .scef => "TS 29.272"
  | k => identitySpec k

/-- Lists of identities in Presence Reporting Area Action are absent when their
count is zero. -/
@[req "REQ-29274-8.108-018" "REQ-29274-8.108-020" "REQ-29274-8.108-022"
  "REQ-29274-8.108-024"]
def countedList (items : List (List UInt8)) : Nat × List UInt8 := (items.length, items.flatten)

theorem countedList_empty : countedList [] = (0, []) := rfl

/-- Their entries are coded as the RAI, SAI, CGI and Target ID fields. -/
@[req "REQ-29274-8.108-017" "REQ-29274-8.108-019" "REQ-29274-8.108-021"
  "REQ-29274-8.108-023"]
def entryLength : Nat → Nat
  | 0 => 7
  | 1 => 7
  | 2 => 7
  | _ => 6

/-- Timestamps use the first four octets of the NTP 64 bit format, and the
Secondary RAT usage report container is copied transparently. -/
@[req "REQ-29274-8.132-013" "REQ-29274-8.132-014"]
def ntpSeconds (timestamp : Nat) : List UInt8 := binaryOctets 4 (timestamp / 2 ^ 32)

/-- Support of dual connectivity and the restriction of NR as secondary RAT come
from the UE network capability and the subscription. -/
@[req "REQ-29274-8.133-008" "REQ-29274-8.133-009"]
def dcnrUsable (ueSupports subscriptionRestricted : Bool) : Bool :=
  ueSupports && !subscriptionRestricted

/-- The SON and status transfer containers that F-Container may carry. -/
@[req "REQ-29274-8.48-003" "REQ-29274-8.48-004" "REQ-29274-8.48-005"]
def containerKind : Nat → Bool := fun t => t == 3 || t == 4 || t == 5 || t == 6

end FiveGLean.TS29274.IeRules
