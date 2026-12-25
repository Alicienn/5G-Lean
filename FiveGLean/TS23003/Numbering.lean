/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23003.Basic
import FiveGLean.TS23003.Plmn

/-!
# TS 23.003 clause 3: numbering plan for mobile stations

* 3.1 MSISDN assignment, 3.2 numbering principles, 3.3 MSISDN structure
  (country code, national destination code, subscriber number, sub-address,
  dummy MSISDN), 3.4 MSRN, 3.5 X.121 data numbers, 3.6 handover number,
  3.7 and 3.8 IP address allocation.
* The "should" principles of clause 3.2 are modelled as predicates over a
  numbering configuration or as structural properties of the data types.

Status: formalized. Level target: N3 + N4.
-/

namespace FiveGLean.TS23003.Numbering

open FiveGLean.Spec

/-! ## E.164 numbers, MSISDN (clause 3.3) -/

/-- An international E.164 number split as in figure 2 of clause 3.3:
country code (1 to 3 digits), national destination code, subscriber number.
The whole number has at most 15 digits (ITU-T E.164). -/
structure E164 where
  cc : List Digit
  ndc : List Digit
  sn : List Digit
  ccLen : 1 ≤ cc.length ∧ cc.length ≤ 3
  total : cc.length + ndc.length + sn.length ≤ 15
  nonEmpty : 1 ≤ sn.length
  deriving DecidableEq

namespace E164

/-- All digits of the number, in order. -/
def digits (n : E164) : List Digit := n.cc ++ n.ndc ++ n.sn

/-- The number printed as digits only (international format without prefix). -/
def toChars (n : E164) : List Char := digitsToChars n.digits

/-- Reads a number of known country code and NDC length. -/
def parse? (ccLen ndcLen : Nat) (cs : List Char) : Option E164 :=
  match parseDigits cs with
  | none => none
  | some ds =>
    if h : 1 ≤ ccLen ∧ ccLen ≤ 3 ∧ ccLen + ndcLen + 1 ≤ ds.length ∧ ds.length ≤ 15 then
      some ⟨ds.take ccLen, (ds.drop ccLen).take ndcLen, (ds.drop ccLen).drop ndcLen,
        by simp; omega, by simp; omega, by simp; omega⟩
    else none

theorem parse?_toChars (n : E164) :
    parse? n.cc.length n.ndc.length n.toChars = some n := by
  obtain ⟨cc, ndc, sn, h1, h2, h3⟩ := n
  have hd : parseDigits (toChars ⟨cc, ndc, sn, h1, h2, h3⟩) = some (cc ++ ndc ++ sn) :=
    parseDigits_digitsToChars _
  have hh : 1 ≤ cc.length ∧ cc.length ≤ 3 ∧ cc.length + ndc.length + 1 ≤ (cc ++ ndc ++ sn).length ∧
      (cc ++ ndc ++ sn).length ≤ 15 := by
    simp only [List.length_append] at *; omega
  simp only [parse?, hd, hh]
  have e1 : (cc ++ ndc ++ sn).take cc.length = cc := by
    rw [List.append_assoc, List.take_left' rfl]
  have e2 : (cc ++ ndc ++ sn).drop cc.length = ndc ++ sn := by
    rw [List.append_assoc, List.drop_left' rfl]
  have e3 : (ndc ++ sn).take ndc.length = ndc := List.take_left' rfl
  have e4 : (ndc ++ sn).drop ndc.length = sn := List.drop_left' rfl
  simp only [e1, e2, e3, e4, and_self, dite_true]

theorem toChars_length (n : E164) : n.toChars.length = n.cc.length + n.ndc.length + n.sn.length := by
  simp [toChars, digits, digitsToChars_length]; omega

theorem length_le (n : E164) : n.toChars.length ≤ 15 := by
  rw [toChars_length]; exact n.total

/-- Injectivity of the printed number once the split is fixed. -/
theorem digits_eq_iff (a b : E164) (h1 : a.cc.length = b.cc.length)
    (h2 : a.ndc.length = b.ndc.length) (h : a.digits = b.digits) : a = b := by
  obtain ⟨c, n, s, _⟩ := a
  obtain ⟨c', n', s', _⟩ := b
  simp only [digits, List.append_assoc] at h h1 h2
  obtain ⟨hc, h'⟩ := List.append_inj h h1
  obtain ⟨hn, hs⟩ := List.append_inj h' h2
  subst hc hn hs
  rfl

end E164

/-- The MSISDN is an international E.164 number (clause 3.3). -/
abbrev Msisdn := E164

namespace Msisdn

/-- The routeing information of the MSISDN: country code and national
destination code. -/
def routeingPrefix (m : Msisdn) : List Digit := m.cc ++ m.ndc

/-- Clause 3.3: the MSISDN can be used as a global title address in SCCP for
routeing to the HLR. The global title digits are the digits of the MSISDN and
the country code and national destination code are their leading digits,
so that translation on this prefix gives the routeing information. Further
routeing information, if required, is contained in the first digits of the
subscriber number. -/
def globalTitle (m : Msisdn) : List Digit := m.digits

theorem routeingPrefix_isPrefix (m : Msisdn) : m.routeingPrefix <+: m.globalTitle := by
  simp [routeingPrefix, globalTitle, E164.digits]

/-- Clause 3.3: MSISDNs should be composed so that SCCP can route on them as global
titles to the home location register: the country code and national destination
code, followed if need be by the first `snDigits` digits of the subscriber number,
determine the HLR. `homes` pairs each allocated MSISDN with its HLR. A
recommendation, hence a predicate. -/
@[req "REQ-23003-3.3-002"]
def GlobalTitleRoutesToHlr {H : Type} (snDigits : Nat) (homes : List (Msisdn × H)) : Prop :=
  ∀ a ∈ homes, ∀ b ∈ homes,
    a.1.globalTitle.take (a.1.routeingPrefix.length + snDigits) =
      b.1.globalTitle.take (b.1.routeingPrefix.length + snDigits) → a.2 = b.2

/-- Clause 3.3 and clause 3.2: the standard ISDN/PSTN charging analyses only
the routeing prefix, which is a prefix of the number itself. -/
theorem charging_prefix (m : Msisdn) : m.routeingPrefix <+: m.digits := routeingPrefix_isPrefix m

/-- Dummy MSISDN: 15 digits set to 0, used when the MSISDN is not available in
a message where the parameter is required for backward compatibility. -/
def dummy : Msisdn where
  cc := [0, 0, 0]
  ndc := []
  sn := List.replicate 12 0
  ccLen := by decide
  total := by decide
  nonEmpty := by decide

@[req "REQ-23003-3.3-005"]
theorem dummy_digits : dummy.digits = List.replicate 15 0 := by decide

/-- The MSISDN carried in a message where its presence is required: the real
one if available, the dummy otherwise. -/
@[req "REQ-23003-3.3-005"]
def forRequiredField (m : Option Msisdn) : Msisdn := m.getD dummy

theorem forRequiredField_none : forRequiredField none = dummy := rfl

theorem forRequiredField_some (m : Msisdn) : forRequiredField (some m) = m := rfl

end Msisdn

/-- A sub-address appended to an E.164 number: one octet that identifies the
coding scheme and at most 19 octets of address (20 octets in total). -/
structure SubAddress where
  coding : Fin 256
  address : List (Fin 256)
  maxLen : address.length ≤ 19

namespace SubAddress

/-- Total length in octets, including the coding scheme octet. -/
def octets (s : SubAddress) : Nat := 1 + s.address.length

theorem octets_le (s : SubAddress) : s.octets ≤ 20 := by
  have := s.maxLen; simp [octets]; omega

end SubAddress

/-- An E.164 number with an optional sub-address, for call setup and
supplementary service operations. -/
@[req "REQ-23003-3.3-004"]
structure E164WithSub where
  number : E164
  subAddress : Option SubAddress

/-- Clause 3.3: more than one NDC may be allocated to a PLMN; a PLMN owns a
non-empty set of NDCs under its country code. -/
@[req "REQ-23003-3.3-001"]
structure PlmnNumbering where
  plmn : PlmnId
  cc : List Digit
  ndcs : List (List Digit)
  hasNdc : ndcs ≠ []

/-- A number belongs to the numbering of a PLMN. -/
def PlmnNumbering.Owns (p : PlmnNumbering) (m : Msisdn) : Prop :=
  m.cc = p.cc ∧ m.ndc ∈ p.ndcs

/-! ## Assignment to a mobile station (clauses 3.1 and 3.2) -/

/-- An X.121 data number: Data Network Identification Code (data country code
of three digits and one network digit) and a network terminal number, 14 digits
at most. -/
structure X121 where
  dcc : Digit × Digit × Digit
  netDigit : Digit
  ntn : List Digit
  total : 4 + ntn.length ≤ 14

/-- Clause 3.5: the MS data number follows the X.121 plan as applied in the home
country: the data country code is the one of the home country. -/
@[req "REQ-23003-3.5-001"]
def X121.CompliesWithHome (x : X121) (homeDcc : Digit × Digit × Digit) : Prop := x.dcc = homeDcc

/-- Clause 3.5: when X.121 numbers are used, the PLMN may provide a numbering
interworking function (specified in TS 23.070). Its presence is an operator
choice, modelled as a parameter: the function, if any, maps an X.121 number to
an MSISDN. -/
structure X121Interworking where
  /-- The optional interworking function provided by the PLMN. -/
  iwf : Option (X121 → Option Msisdn)

/-- Without X.121 numbers, no interworking function is needed. -/
def X121Interworking.Needed (usesX121 : Bool) (_cfg : X121Interworking) : Prop :=
  usesX121 = true

/-- Numbers of a mobile station (clauses 3.1 and 3.2): at least one MSISDN is
mandatory, except for GPRS/EPS operation without an MSISDN in the subscription
data (`packetOnly`); an X.121 number is optional. The IMSI is not a field of this
record: numbers and IMSI are independent. -/
@[req "REQ-23003-3.1-001" "REQ-23003-3.2-008"]
structure MsNumbers where
  msisdns : List Msisdn
  packetOnly : Bool
  atLeastOne : packetOnly = false → msisdns ≠ []
  x121 : Option X121

/-- A subscriber record linking an IMSI-like identity type `I` to the numbers. -/
structure SubscriberRecord (I : Type) where
  imsi : I
  numbers : MsNumbers

/-- Clause 3.2: the IMSI can be changed without changing the E.164 number, and
vice versa. -/
@[req "REQ-23003-3.2-006"]
def SubscriberRecord.changeImsi {I : Type} (r : SubscriberRecord I) (i : I) : SubscriberRecord I :=
  { r with imsi := i }

@[req "REQ-23003-3.2-006"]
def SubscriberRecord.changeNumbers {I : Type} (r : SubscriberRecord I) (n : MsNumbers) :
    SubscriberRecord I :=
  { r with numbers := n }

@[req "REQ-23003-3.2-006"]
theorem changeImsi_numbers {I : Type} (r : SubscriberRecord I) (i : I) :
    (r.changeImsi i).numbers = r.numbers := rfl

@[req "REQ-23003-3.2-006"]
theorem changeNumbers_imsi {I : Type} (r : SubscriberRecord I) (n : MsNumbers) :
    (r.changeNumbers n).imsi = r.imsi := rfl

/-- Clause 3.2: each national numbering plan administrator develops its own
plan. A national plan is a set of MSISDNs under a country code; plans of
different countries are disjoint, hence independent. -/
structure NationalPlan where
  cc : List Digit
  allocated : Msisdn → Prop
  inCountry : ∀ m, allocated m → m.cc = cc

/-- Clause 3.2: the E.164 numbers of an MS should comply with the numbering plan of
the home country of the MS: each of them is one that this plan allocates. A
recommendation, hence a predicate. -/
@[req "REQ-23003-3.2-002"]
def MsNumbers.CompliesWithHome (n : MsNumbers) (home : NationalPlan) : Prop :=
  ∀ m ∈ n.msisdns, home.allocated m

@[req "REQ-23003-3.2-004"]
theorem NationalPlan.disjoint (p q : NationalPlan) (h : p.cc ≠ q.cc) (m : Msisdn)
    (hp : p.allocated m) : ¬ q.allocated m := fun hq =>
  h ((p.inCountry m hp).symm.trans (q.inCountry m hq))

/-! ## MSRN and handover number (clauses 3.4 and 3.6) -/

/-- The Mobile Station Roaming Number has the structure of an international
E.164 number. -/
abbrev Msrn := E164

/-- The VLR area: its country code and the NDCs of the visited PLMN or
numbering area. -/
structure VlrNumberingArea where
  cc : List Digit
  ndcs : List (List Digit)

/-- Clause 3.4: the MSRN has the structure of an international E.164 number in
the area in which it is allocated: country code of the VLR country, NDC of the
visited PLMN or numbering area, and a subscriber number. -/
@[req "REQ-23003-3.4-002" "REQ-23003-3.4-003" "REQ-23003-3.4-004"]
def Msrn.ValidFor (r : Msrn) (a : VlrNumberingArea) : Prop :=
  r.cc = a.cc ∧ r.ndc ∈ a.ndcs ∧ 1 ≤ r.sn.length

/-- The subscriber number of an MSRN has the structure appropriate for the numbering
area that allocates it (`appropriate` is the numbering plan of that area). -/
@[req "REQ-23003-3.4-005"]
def Msrn.SubscriberNumberOk (appropriate : VlrNumberingArea → List Digit → Prop) (r : Msrn)
    (a : VlrNumberingArea) : Prop :=
  appropriate a r.sn

/-- More than one MSRN may be assigned simultaneously to an MS. -/
@[req "REQ-23003-3.4-001"]
structure MsrnAssignment where
  roamingNumbers : List Msrn

/-- How a number is used. -/
inductive NumberUse where
  | subscriberDialling
  | networkRouting
  deriving DecidableEq

/-- Clause 3.4: the MSRN shall not be used for subscriber dialling. -/
@[req "REQ-23003-3.4-006"]
def Msrn.usePermitted : NumberUse → Bool
  | .subscriberDialling => false
  | .networkRouting => true

/-- Clause 3.4: re-routeing or redirection indicators discriminate network
re-routeing from subscriber generated access. -/
@[req "REQ-23003-3.4-008"]
def classifyAccess (reroutingIndicator : Bool) : NumberUse :=
  if reroutingIndicator then .networkRouting else .subscriberDialling

@[req "REQ-23003-3.4-008"]
theorem classify_permitted (i : Bool) : Msrn.usePermitted (classifyAccess i) = i := by
  cases i <;> rfl

/-- The handover number is reused in the same way as the MSRN. -/
abbrev HandoverNumber := Msrn

/-! ## IP addresses (clauses 3.7 and 3.8) -/

/-- An IPv4 address. -/
abbrev Ipv4 := Fin (2 ^ 32)

/-- An IPv6 address. -/
abbrev Ipv6 := Fin (2 ^ 128)

/-- How long an address is held. -/
inductive IpLifetime where
  | permanent
  | temporary
  deriving DecidableEq

/-- An address prefix: base address and prefix length. -/
structure IpDomain (n : Nat) where
  base : Fin (2 ^ n)
  prefixLen : Fin (n + 1)

/-- Clause 3.7: one or more IP address domains may be allocated to a PLMN. -/
structure PlmnIpDomains where
  ipv4 : List (IpDomain 32)
  ipv6 : List (IpDomain 128)

/-- Clause 3.7: the address plan gives each PLMN its IP address domains, one or more
of which may be allocated to it. -/
def IpDomainPlan : Type := PlmnId → PlmnIpDomains

/-- Allocates one more IP address domain to a PLMN, which keeps those it already has. -/
@[req "REQ-23003-3.7-001"]
def IpDomainPlan.allocate (plan : IpDomainPlan) (p : PlmnId) (d : IpDomain 32) : IpDomainPlan :=
  fun q => if q = p then { plan q with ipv4 := d :: (plan q).ipv4 } else plan q

/-- Clause 3.7: an IPv4 address is allocated to an MS permanently or
temporarily during a connection. -/
@[req "REQ-23003-3.7-002"]
structure Ipv4Allocation where
  address : Ipv4
  lifetime : IpLifetime

/-- Clause 3.8: an IPv6 address is allocated permanently or temporarily. -/
@[req "REQ-23003-3.8-001"]
structure Ipv6Allocation where
  address : Ipv6
  lifetime : IpLifetime

/-- Clause 3.2: a fixed or mobile terminal communicates with an MS through an
IP address. -/
def ipReachable (a : Option Ipv4Allocation) (b : Option Ipv6Allocation) : Prop :=
  a.isSome ∨ b.isSome

/-! ## Examples and tests -/

/-- A national number `+44 7700 900123` with CC 44 and NDC 7700. -/
def example44 : Msisdn where
  cc := [4, 4]
  ndc := [7, 7, 0, 0]
  sn := [9, 0, 0, 1, 2, 3]
  ccLen := by decide
  total := by decide
  nonEmpty := by decide

example : String.ofList example44.toChars = "447700900123" := by decide

example : E164.parse? 2 4 "447700900123".toList = some example44 := by decide

example : Msisdn.dummy.toChars = "000000000000000".toList := by decide

example : example44.routeingPrefix = [4, 4, 7, 7, 0, 0] := by decide

#guard (Msisdn.forRequiredField none).toChars.length == 15

end FiveGLean.TS23003.Numbering
