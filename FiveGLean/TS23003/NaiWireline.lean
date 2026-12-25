/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23003.Nai

/-!
# TS 23.003 clauses 28.15, 28.16 and 28.19: wireline identities

* GCI (Global Cable Identifier, clause 28.15): the opaque line identifier of a
  5G-CRG or FN-CRG, its SUPI NAI (28.15.2), its SUCI NAI (28.15.5) and the HFC
  Node ID user location (28.15.3).
* GLI (Global Line Identifier, clause 28.16): the line identifier of a 5G-BRG
  or FN-BRG as up to 200 base64 characters, its SUPI NAI (28.16.2), its SUCI
  NAI (28.16.5) and the user location (28.16.3).
* User location of a UE behind a 5G-RG using trusted N3GPP access: a TNAP ID
  with civic address information (clause 28.19).

The NAI machinery (`Username`, `UserRealm`, `SuciUsername`) comes from
`FiveGLean.TS23003.Nai`.

Status: formalized. Level target: N3 + N4.
-/

namespace FiveGLean.TS23003.Nai

open FiveGLean.Spec

/-! ## Shared: SUPI and SUCI of a wireline identity -/

/-- The SUCI of a SUPI in NAI format under the null scheme with Routing
Indicator 0: `type<t>.rid0.schid0.userid<username>@<realm of the SUPI>`. -/
def suciOfSupiNull (supiType : Digit) (s : SupiNai) : SuciNai :=
  ⟨⟨supiType, digs 1 4 "0", digs 1 2 "0", .null s.user⟩, s.realm⟩

/-- Recovers the SUPI from a null-scheme SUCI: its username and realm. -/
def SuciNai.nullSupi? (n : SuciNai) : Option SupiNai :=
  match n.user.output with
  | .null u => some ⟨u, n.realm⟩
  | _ => none

theorem nullSupi?_suciOfSupiNull (t : Digit) (s : SupiNai) :
    (suciOfSupiNull t s).nullSupi? = some s := by
  obtain ⟨u, r⟩ := s
  rfl

/-- The realm of the SUCI is identical to the realm of the SUPI. -/
theorem suciOfSupiNull_realm (t : Digit) (s : SupiNai) :
    (suciOfSupiNull t s).realm = s.realm := rfl

/-- The SUCI of a wireline SUPI is valid in the sense of clause 2.2B. -/
theorem suciOfSupiNull_valid (t : Digit) (h : t.val ≤ 7) (s : SupiNai) :
    (suciOfSupiNull t s).user.Valid := by
  simp [suciOfSupiNull, SuciUsername.Valid, SchemeOutput.SchemeIdOk, SchemeOutput.HnkeyOk,
    dsValue, digs, DigitString.ofString?, DigitString.parse?, parseDigits, ofDigitsBE, h]
  decide

/-- The realm part of the NAI of a SUPI of an operator owning a PLMN-Id:
`5gc.mnc<MNC>.mcc<MCC>.3gppnetwork.org`. -/
def plmnSupiRealm (p : PlmnId) : List Char := homeNetworkDomain p

/-! ## GCI (clause 28.15) -/

/-- The RFC 7542 `dot-string` condition: no leading, trailing or consecutive dots. -/
def isDotString (s : List Char) : Bool :=
  s.head? != some '.' && s.getLast? != some '.' &&
    (s.zip s.tail).all (fun p => !(p.1 == '.' && p.2 == '.'))

/-- The Global Cable Identifier: a variable length opaque identifier that
complies with the syntax of the username part of a NAI (RFC 7542 clause 2.2,
a non-empty `dot-string`). -/
@[req "REQ-23003-28.15.4-001"]
def Gci := { u : Username // u.val ≠ [] ∧ isDotString u.val = true }

instance : DecidableEq Gci := inferInstanceAs (DecidableEq (Subtype _))

/-- A GCI from a string literal, checked by `decide`. -/
def Gci.ofString (s : String)
    (h : s.toList.all isAtext = true ∧ s.toList ≠ [] ∧ isDotString s.toList = true := by
      decide) : Gci :=
  ⟨⟨s.toList, h.1⟩, h.2⟩

/-- The SUPI containing a GCI in NAI format: `<GCI>@<realm>`, where the realm
identifies the operator owning the subscription. -/
@[req "REQ-23003-28.15.2-003"]
def Gci.supi (g : Gci) (realm : List Char) : SupiNai := ⟨g.val, realm⟩

/-- If the operator owns a PLMN-Id, the realm of the GCI SUPI should be
`5gc.mnc<MNC>.mcc<MCC>.3gppnetwork.org`. -/
def Gci.supiOfPlmn (g : Gci) (p : PlmnId) : SupiNai := g.supi (plmnSupiRealm p)

/-- The operator owning a subscription: one with a PLMN ID, or one identified by
its own domain name. -/
inductive SubscriptionOwner where
  | plmn (p : PlmnId)
  | domain (realm : List Char)

/-- The realm identifying the owner of the subscription. -/
def SubscriptionOwner.realm : SubscriptionOwner → List Char
  | .plmn p => plmnSupiRealm p
  | .domain r => r

/-- The GCI SUPI of a subscription: its realm identifies the owning operator, in
the form `5gc.mnc<MNC>.mcc<MCC>.3gppnetwork.org` when the owner has a PLMN ID. -/
def Gci.supiFor (g : Gci) (owner : SubscriptionOwner) : SupiNai := g.supi owner.realm

/-- The SUCI containing a GCI (SUPI type 3): `type3.rid0.schid0.userid<GCI>@<realm>`. -/
def Gci.suci (g : Gci) (realm : List Char) : SuciNai := suciOfSupiNull 3 (g.supi realm)

theorem Gci.suci_realm (g : Gci) (r : List Char) : (g.suci r).realm = r := rfl

/-- The username of the GCI SUCI is the username of the GCI SUPI under the null
scheme, and the SUPI is recovered from the SUCI. -/
theorem Gci.suci_nullSupi (g : Gci) (r : List Char) : (g.suci r).nullSupi? = some (g.supi r) :=
  nullSupi?_suciOfSupiNull 3 _

theorem Gci.suci_injective (r : List Char) : Function.Injective (fun g : Gci => g.suci r) := by
  intro a b h
  have := congrArg SuciNai.nullSupi? h
  simp only [Gci.suci_nullSupi, Option.some.injEq] at this
  have h2 := congrArg (fun s : SupiNai => s.user) this
  exact Subtype.ext (by simpa [Gci.supi] using h2)

/-- Cable Labs HFC Node ID: a string of up to six characters. -/
structure HfcNodeId where
  chars : List Char
  len_le : chars.length ≤ 6

/-- The user location of a 5G-CRG or FN-CRG accessing the 5GC via a W-5GCAN:
the HFC Node ID. -/
@[req "REQ-23003-28.15.3-001"]
structure CrgLocation where
  hfcNodeId : HfcNodeId

/-- The user location of an AUN3 device behind a 5G-CRG: it includes the GCI
and the HFC Node ID. -/
@[req "REQ-23003-28.15.3-002"]
structure Aun3CrgLocation where
  gci : Gci
  hfcNodeId : HfcNodeId

/-- The HFC Node ID of an AUN3 location is part of a CRG location. -/
def Aun3CrgLocation.toCrg (l : Aun3CrgLocation) : CrgLocation := ⟨l.hfcNodeId⟩

/-! ## GLI (clause 28.16) -/

/-- A character of the base64 alphabet (with padding). -/
def isBase64Char (c : Char) : Bool :=
  c.isAlphanum || c == '+' || c == '/' || c == '='

theorem isAtext_of_base64 {c : Char} (h : isBase64Char c = true) : isAtext c = true := by
  simp only [isBase64Char, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ((h | h) | h) | h
  · exact atext_of_alnum h
  · subst h; decide
  · subst h; decide
  · subst h; decide

/-- The Global Line Identifier: a string of up to 200 base64-encoded characters
(up to 150 bytes, encoded as specified in BBF WT-470). -/
structure Gli where
  chars : List Char
  base64 : chars.all isBase64Char = true
  /-- Whole base64 groups. -/
  groups : chars.length % 4 = 0
  len_le : chars.length ≤ 200

namespace Gli

/-- A GLI is a valid NAI username: base64 characters are username characters. -/
def toUsername (g : Gli) : Username :=
  ⟨g.chars, by
    have hb := List.all_eq_true.1 g.base64
    exact List.all_eq_true.2 fun c hc => isAtext_of_base64 (hb c hc)⟩

/-- The GLI as a GCI-like non-empty username when it is not empty. -/
theorem toUsername_val (g : Gli) : g.toUsername.val = g.chars := rfl

/-- The byte length of the decoded GLI is at most 150. -/
theorem bytes_le (g : Gli) : g.chars.length / 4 * 3 ≤ 150 := by
  have := g.len_le
  omega

/-- A GLI from a string literal, checked by `decide`. -/
def ofString (s : String)
    (h : (s.toList.all isBase64Char && s.toList.length % 4 == 0 && decide (s.toList.length ≤ 200)) = true :=
      by decide) : Gli :=
  ⟨s.toList, by simp only [Bool.and_eq_true] at h; exact h.1.1,
    by simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.2,
    by simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2⟩

theorem toUsername_injective : Function.Injective toUsername := by
  intro a b h
  have : a.chars = b.chars := congrArg Subtype.val h
  obtain ⟨c, _, _, _⟩ := a
  obtain ⟨d, _, _, _⟩ := b
  cases this
  rfl

end Gli

/-- The SUPI containing a GLI in NAI format: `<GLI>@<realm>`. -/
@[req "REQ-23003-28.16.2-003"]
def Gli.supi (g : Gli) (realm : List Char) : SupiNai := ⟨g.toUsername, realm⟩

/-- If the operator owns a PLMN-Id, the realm of the GLI SUPI should be
`5gc.mnc<MNC>.mcc<MCC>.3gppnetwork.org`. -/
def Gli.supiOfPlmn (g : Gli) (p : PlmnId) : SupiNai := g.supi (plmnSupiRealm p)

/-- The GLI SUPI of a subscription: its realm identifies the owning operator, in
the form `5gc.mnc<MNC>.mcc<MCC>.3gppnetwork.org` when the owner has a PLMN ID. -/
def Gli.supiFor (g : Gli) (owner : SubscriptionOwner) : SupiNai := g.supi owner.realm

/-- The SUCI containing a GLI (SUPI type 2): `type2.rid0.schid0.userid<GLI>@<realm>`. -/
def Gli.suci (g : Gli) (realm : List Char) : SuciNai := suciOfSupiNull 2 (g.supi realm)

theorem Gli.suci_realm (g : Gli) (r : List Char) : (g.suci r).realm = r := rfl

theorem Gli.suci_nullSupi (g : Gli) (r : List Char) : (g.suci r).nullSupi? = some (g.supi r) :=
  nullSupi?_suciOfSupiNull 2 _

/-- The user location of a 5G-BRG or FN-BRG accessing the 5GC via a W-5GBAN, and
of an AUN3 device behind a 5G-BRG, takes the form of a GLI. -/
@[req "REQ-23003-28.16.3-001"]
structure BrgLocation where
  gli : Gli

/-! ## User location for a 5G-RG as TNAP (clause 28.19) -/

/-- A TNAP identifier (TS 23.316). -/
structure TnapId where
  id : List Char

/-- A civic address (RFC 4119) of the 5G-RG, kept as an opaque string. -/
structure CivicAddress where
  text : List Char

/-- The user location of a UE behind the 5G-RG using trusted N3GPP access: a
TNAP ID with the civic address information of the 5G-RG. -/
@[req "REQ-23003-28.19-001"]
structure RgTnapLocation where
  tnapId : TnapId
  civicAddress : CivicAddress

/-! ## Examples of the specification -/

/-! ## Written-out wireline NAI forms (clauses 28.15 and 28.16) -/

/-- The realm of a GCI SUPI identifies the owner of the subscription; for an owner of a PLMN ID
the NAI is `<GCI>@5gc.mnc<MNC>.mcc<MCC>.3gppnetwork.org`. -/
@[req "REQ-23003-28.15.2-004"]
theorem Gci.supiFor_realm (g : Gci) (p : PlmnId) (r : List Char) :
    (g.supiFor (.domain r)).realm = r ∧
    (g.supiFor (.plmn p)).realm =
      "5gc.".toList ++ p.labels ++ ".3gppnetwork.org".toList := by
  refine ⟨rfl, ?_⟩
  show homeNetworkDomain p = _
  rw [← NetId.realm_homeNetworkDomain p]
  simp [NetId.realm, NetId.core, Plmn3.labels_ofPlmnId, realmSuffix]

/-- The SUCI containing a GCI is `type3.rid0.schid0.userid<username>@<realm>`, the username and
the realm being those of the SUPI. -/
@[req "REQ-23003-28.15.5-003" "REQ-23003-28.15.5-004"]
theorem Gci.suci_toChars (g : Gci) (realm : List Char) :
    UserRealm.toChars (g.suci realm) =
      "type3.rid0.schid0.userid".toList ++ (g.supi realm).user.val ++ "@".toList ++
      (g.supi realm).realm := by
  have h : UserRealm.toChars (g.suci realm) = SuciUsername.toChars
      ⟨3, digs 1 4 "0", digs 1 2 "0", .null (g.supi realm).user⟩ ++ '@' :: realm := rfl
  have h4 : (digs 1 4 "0").toChars = ['0'] := by decide
  have h2 : (digs 1 2 "0").toChars = ['0'] := by decide
  have ht : Digit.toChar 3 = '3' := by decide
  have hr : (g.supi realm).realm = realm := rfl
  rw [h, hr]
  simp [SuciUsername.toChars, SchemeOutput.toChars, h4, h2, ht, kType, kRid, kSchid, kUserid]

/-- The realm of a GLI SUPI identifies the owner of the subscription; for an owner of a PLMN ID
the NAI is `<GLI>@5gc.mnc<MNC>.mcc<MCC>.3gppnetwork.org`. -/
@[req "REQ-23003-28.16.2-004"]
theorem Gli.supiFor_realm (g : Gli) (p : PlmnId) (r : List Char) :
    (g.supiFor (.domain r)).realm = r ∧
    (g.supiFor (.plmn p)).realm =
      "5gc.".toList ++ p.labels ++ ".3gppnetwork.org".toList := by
  refine ⟨rfl, ?_⟩
  show homeNetworkDomain p = _
  rw [← NetId.realm_homeNetworkDomain p]
  simp [NetId.realm, NetId.core, Plmn3.labels_ofPlmnId, realmSuffix]

/-- The SUCI containing a GLI is `type2.rid0.schid0.userid<username>@<realm>`, the username and
the realm being those of the SUPI. -/
@[req "REQ-23003-28.16.5-003" "REQ-23003-28.16.5-004"]
theorem Gli.suci_toChars (g : Gli) (realm : List Char) :
    UserRealm.toChars (g.suci realm) =
      "type2.rid0.schid0.userid".toList ++ (g.supi realm).user.val ++ "@".toList ++
      (g.supi realm).realm := by
  have h : UserRealm.toChars (g.suci realm) = SuciUsername.toChars
      ⟨2, digs 1 4 "0", digs 1 2 "0", .null (g.supi realm).user⟩ ++ '@' :: realm := rfl
  have h4 : (digs 1 4 "0").toChars = ['0'] := by decide
  have h2 : (digs 1 2 "0").toChars = ['0'] := by decide
  have ht : Digit.toChar 2 = '2' := by decide
  have hr : (g.supi realm).realm = realm := rfl
  rw [h, hr]
  simp [SuciUsername.toChars, SchemeOutput.toChars, h4, h2, ht, kType, kRid, kSchid, kUserid]

section Examples

private def plmn345 : PlmnId := ⟨⟨3, 4, 5⟩, .two 1 2⟩

/-- Clause 28.15.2, example 1. -/
example : String.ofList (UserRealm.toChars
    ((Gci.ofString "00-00-5E-00-53-00").supiOfPlmn plmn345)) =
    "00-00-5E-00-53-00@5gc.mnc012.mcc345.3gppnetwork.org" := by decide

/-- Clause 28.15.2, example 2. -/
example : String.ofList (UserRealm.toChars
    ((Gci.ofString "00-00-5E-00-53-00").supi "operator.com".toList)) =
    "00-00-5E-00-53-00@operator.com" := by decide

/-- Clause 28.15.5, example 1. -/
example : String.ofList (UserRealm.toChars
    ((Gci.ofString "00-00-5E-00-53-00").suci (plmnSupiRealm plmn345))) =
    "type3.rid0.schid0.userid00-00-5E-00-53-00@5gc.mnc012.mcc345.3gppnetwork.org" := by decide

/-- Clause 28.15.5, example 2. -/
example : String.ofList (UserRealm.toChars
    ((Gci.ofString "00-00-5E-00-53-00").suci "operator.com".toList)) =
    "type3.rid0.schid0.userid00-00-5E-00-53-00@operator.com" := by decide

example : UserRealm.parse?
    "type3.rid0.schid0.userid00-00-5E-00-53-00@operator.com".toList =
    some ((Gci.ofString "00-00-5E-00-53-00").suci "operator.com".toList) := by decide

/-- A GLI (base64 of a Line ID source and a Line ID value) in a SUPI and SUCI. -/
example : String.ofList (UserRealm.toChars
    ((Gli.ofString "QUJDREVGR0g=").supiOfPlmn plmn345)) =
    "QUJDREVGR0g=@5gc.mnc012.mcc345.3gppnetwork.org" := by decide

example : String.ofList (UserRealm.toChars
    ((Gli.ofString "QUJDREVGR0g=").suci (plmnSupiRealm plmn345))) =
    "type2.rid0.schid0.useridQUJDREVGR0g=@5gc.mnc012.mcc345.3gppnetwork.org" := by decide

end Examples

end FiveGLean.TS23003.Nai
