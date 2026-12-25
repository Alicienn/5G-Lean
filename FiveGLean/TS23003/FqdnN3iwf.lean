/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23003.Basic
import FiveGLean.TS23003.Plmn
import FiveGLean.TS23003.Fqdn

/-!
# TS 23.003 clause 28.3.2.2: N3IWF FQDNs

* clause 28.3.2.2.1: the formats of the N3IWF FQDN;
* clause 28.3.2.2.2: Operator Identifier based N3IWF FQDN
  `n3iwf.5gc.mnc<MNC>.mcc<MCC>.pub.3gppnetwork.org`;
* clause 28.3.2.2.3: Tracking Area Identity based N3IWF FQDN with a 2 octet TAC and a
  3 octet (5GS) TAC;
* clause 28.3.2.2.4: Visited Country FQDN for N3IWF, with the emergency (`sos`) and
  onboarding variants;
* clause 28.3.2.2.5: NAPTR replacement fields of the Visited Country FQDNs;
* clause 28.3.2.2.6 and 28.3.2.2.7: SNPN Identifier based N3IWF FQDN, Visited Country
  FQDN for SNPN N3IWF, onboarding and emergency variants and their replacement fields;
* clause 28.3.2.2.8 and 28.3.2.2.9: Prefixed (slice specific) variants.

All formats are `Fmt` values of `Fqdn.lean`, so each one has a printer, a reader, the
round trip theorem, injectivity and domain name validity. The optional prefix labels
(`sos`, `onboarding`, the slice specific `<Prefix>`) are the prefix argument of
`Fmt.print`.

Status: formalized. Level target: N3 + N4.
-/

namespace FiveGLean.TS23003.Fqdn5Gc

open FiveGLean.Spec

namespace N3iwf


/-! ## The formats as `Fmt` values -/

/-- The country MCC and the SNPN of an SNPN Identifier based N3IWF FQDN. The MCC of
the SNPN identifier is not necessarily the country MCC (NOTE 1 of clause 28.3.2.2.6.1,
for instance 999 reserved for internal use). -/
structure SnpnCountry where
  snpn : SnpnId
  country : Mcc
  deriving DecidableEq, Repr

/-- `n3iwf.5gc.mnc<MNC>.mcc<MCC>.pub.3gppnetwork.org`. -/
def operatorId : Fmt PlmnId where
  tailLen := 7
  maxLen := 43
  tail p := [lit "n3iwf", lit "5gc", mncLabel p.mnc, mccLabel p.mcc, lit "pub",
    lit "3gppnetwork", lit "org"]
  two p := decide (p.mnc.length = 2)
  parseTail two ls := match ls with
    | [n, g, m, c, u, d, o] => do
      expect n (lit "n3iwf")
      expect g (lit "5gc")
      let mnc ← parseMncLabel? two m
      let mcc ← parseMccLabel? c
      expect u (lit "pub")
      expect d (lit "3gppnetwork")
      expect o (lit "org")
      pure ⟨mcc, mnc⟩
    | _ => none
  tail_length _ := rfl
  tail_pos := by decide
  tail_label p := by
    simp +decide [mncLabel_valid, mccLabel_valid, lit]
  tail_len_le p := by simp [joinDots, lit]
  roundtrip p := by
    obtain ⟨mcc, mnc⟩ := p
    simp [parseMncLabel?_mncLabel, parseMccLabel?_mccLabel]

/-- `tac-lb<..>.tac-hb<..>.tac.n3iwf.5gc.mnc<MNC>.mcc<MCC>.pub.3gppnetwork.org`
(2 octet TAC). -/
def tai16 : Fmt (PlmnTac 16) where
  tailLen := 10
  maxLen := 65
  tail t := [hexLabel "tac-lb" 2 (t.tac.val % 256), hexLabel "tac-hb" 2 (t.tac.val / 256),
    lit "tac", lit "n3iwf", lit "5gc", mncLabel t.plmn.mnc, mccLabel t.plmn.mcc, lit "pub",
    lit "3gppnetwork", lit "org"]
  two t := decide (t.plmn.mnc.length = 2)
  parseTail two ls := match ls with
    | [lb, hb, tc, n, g, m, c, u, d, o] => do
      let lo ← parseHexLabel? "tac-lb" 2 8 lb
      let hi ← parseHexLabel? "tac-hb" 2 8 hb
      expect tc (lit "tac")
      expect n (lit "n3iwf")
      expect g (lit "5gc")
      let mnc ← parseMncLabel? two m
      let mcc ← parseMccLabel? c
      expect u (lit "pub")
      expect d (lit "3gppnetwork")
      expect o (lit "org")
      have h1 := lo.isLt
      have h2 := hi.isLt
      pure ⟨⟨mcc, mnc⟩, ⟨hi.val * 256 + lo.val, by omega⟩⟩
    | _ => none
  tail_length _ := rfl
  tail_pos := by decide
  tail_label t := by
    simp +decide [mncLabel_valid, mccLabel_valid, hexLabel_valid_lb, hexLabel_valid_hb, lit]
  tail_len_le t := by simp [joinDots, lit]
  roundtrip t := by
    obtain ⟨⟨mcc, mnc⟩, ⟨v, hv⟩⟩ := t
    have hv' : v < 2 ^ 16 := hv
    have e1 := parseHexLabel?_hexLabel "tac-lb" 2 8 (v % 256) (by omega) (by decide)
    have e2 := parseHexLabel?_hexLabel "tac-hb" 2 8 (v / 256) (by omega) (by decide)
    simp [e1, e2, parseMncLabel?_mncLabel, parseMccLabel?_mccLabel, PlmnTac.mk.injEq,
      Fin.ext_iff]
    omega

/-- `tac-lb<..>.tac-mb<..>.tac-hb<..>.5gstac.n3iwf.5gc.mnc<MNC>.mcc<MCC>.pub.3gppnetwork.org`
(3 octet TAC). -/
def tai24 : Fmt (PlmnTac 24) where
  tailLen := 11
  maxLen := 77
  tail t := [hexLabel "tac-lb" 2 (t.tac.val % 256), hexLabel "tac-mb" 2 (t.tac.val / 256 % 256),
    hexLabel "tac-hb" 2 (t.tac.val / 65536), lit "5gstac", lit "n3iwf", lit "5gc",
    mncLabel t.plmn.mnc, mccLabel t.plmn.mcc, lit "pub", lit "3gppnetwork", lit "org"]
  two t := decide (t.plmn.mnc.length = 2)
  parseTail two ls := match ls with
    | [lb, mb, hb, tc, n, g, m, c, u, d, o] => do
      let lo ← parseHexLabel? "tac-lb" 2 8 lb
      let mi ← parseHexLabel? "tac-mb" 2 8 mb
      let hi ← parseHexLabel? "tac-hb" 2 8 hb
      expect tc (lit "5gstac")
      expect n (lit "n3iwf")
      expect g (lit "5gc")
      let mnc ← parseMncLabel? two m
      let mcc ← parseMccLabel? c
      expect u (lit "pub")
      expect d (lit "3gppnetwork")
      expect o (lit "org")
      have h1 := lo.isLt
      have h2 := mi.isLt
      have h3 := hi.isLt
      pure ⟨⟨mcc, mnc⟩, ⟨hi.val * 65536 + mi.val * 256 + lo.val, by omega⟩⟩
    | _ => none
  tail_length _ := rfl
  tail_pos := by decide
  tail_label t := by
    simp +decide [mncLabel_valid, mccLabel_valid, hexLabel_valid_lb, hexLabel_valid_mb,
      hexLabel_valid_hb, lit]
  tail_len_le t := by simp [joinDots, lit]
  roundtrip t := by
    obtain ⟨⟨mcc, mnc⟩, ⟨v, hv⟩⟩ := t
    have hv' : v < 2 ^ 24 := hv
    have e1 := parseHexLabel?_hexLabel "tac-lb" 2 8 (v % 256) (by omega) (by decide)
    have e2 := parseHexLabel?_hexLabel "tac-mb" 2 8 (v / 256 % 256) (by omega) (by decide)
    have e3 := parseHexLabel?_hexLabel "tac-hb" 2 8 (v / 65536) (by omega) (by decide)
    simp [e1, e2, e3, parseMncLabel?_mncLabel, parseMccLabel?_mccLabel, PlmnTac.mk.injEq,
      Fin.ext_iff]
    omega

/-- `n3iwf.5gc.mcc<MCC>.visited-country.pub.3gppnetwork.org`. -/
def visited : Fmt Mcc where
  tailLen := 7
  maxLen := 52
  tail c := [lit "n3iwf", lit "5gc", mccLabel c, lit "visited-country", lit "pub",
    lit "3gppnetwork", lit "org"]
  two _ := false
  parseTail _ ls := match ls with
    | [n, g, c, v, u, d, o] => do
      expect n (lit "n3iwf")
      expect g (lit "5gc")
      let mcc ← parseMccLabel? c
      expect v (lit "visited-country")
      expect u (lit "pub")
      expect d (lit "3gppnetwork")
      expect o (lit "org")
      pure mcc
    | _ => none
  tail_length _ := rfl
  tail_pos := by decide
  tail_label c := by
    simp +decide [mccLabel_valid, lit]
  tail_len_le c := by simp [joinDots, lit]
  roundtrip c := by
    simp [parseMccLabel?_mccLabel]

/-- `n3iwf.5gc.snpnid<SNPNID>.mcc<MCC>.pub.3gppnetwork.org`. -/
def snpnId : Fmt SnpnCountry where
  tailLen := 7
  maxLen := 60
  tail x := [lit "n3iwf", lit "5gc", snpnIdLabel x.snpn, mccLabel x.country, lit "pub",
    lit "3gppnetwork", lit "org"]
  two x := decide (x.snpn.plmn.mnc.length = 2)
  parseTail two ls := match ls with
    | [n, g, s, c, u, d, o] => do
      expect n (lit "n3iwf")
      expect g (lit "5gc")
      let snpn ← parseSnpnIdLabel? two s
      let country ← parseMccLabel? c
      expect u (lit "pub")
      expect d (lit "3gppnetwork")
      expect o (lit "org")
      pure ⟨snpn, country⟩
    | _ => none
  tail_length _ := rfl
  tail_pos := by decide
  tail_label x := by
    simp +decide [mccLabel_valid, snpnIdLabel_valid, lit]
  tail_len_le x := by simp [joinDots, lit]
  roundtrip x := by
    obtain ⟨s, c⟩ := x
    simp [parseSnpnIdLabel?_snpnIdLabel, parseMccLabel?_mccLabel]

/-- `n3iwf.5gc.snpnid<SNPNID>.mcc<MCC>.visited-country.pub.3gppnetwork.org`. -/
def visitedSnpn : Fmt SnpnCountry where
  tailLen := 8
  maxLen := 76
  tail x := [lit "n3iwf", lit "5gc", snpnIdLabel x.snpn, mccLabel x.country,
    lit "visited-country", lit "pub", lit "3gppnetwork", lit "org"]
  two x := decide (x.snpn.plmn.mnc.length = 2)
  parseTail two ls := match ls with
    | [n, g, s, c, v, u, d, o] => do
      expect n (lit "n3iwf")
      expect g (lit "5gc")
      let snpn ← parseSnpnIdLabel? two s
      let country ← parseMccLabel? c
      expect v (lit "visited-country")
      expect u (lit "pub")
      expect d (lit "3gppnetwork")
      expect o (lit "org")
      pure ⟨snpn, country⟩
    | _ => none
  tail_length _ := rfl
  tail_pos := by decide
  tail_label x := by
    simp +decide [mccLabel_valid, snpnIdLabel_valid, lit]
  tail_len_le x := by simp [joinDots, lit]
  roundtrip x := by
    obtain ⟨s, c⟩ := x
    simp [parseSnpnIdLabel?_snpnIdLabel, parseMccLabel?_mccLabel]

/-- `n3iwf.snpn-5gc.mcc<MCC>.visited-country.pub.3gppnetwork.org`: the Visited Country
FQDN for SNPN N3IWF with the label `onboarding` or `sos` in front. -/
def visitedSnpnLabelled : Fmt Mcc where
  tailLen := 7
  maxLen := 57
  tail c := [lit "n3iwf", lit "snpn-5gc", mccLabel c, lit "visited-country", lit "pub",
    lit "3gppnetwork", lit "org"]
  two _ := false
  parseTail _ ls := match ls with
    | [n, g, c, v, u, d, o] => do
      expect n (lit "n3iwf")
      expect g (lit "snpn-5gc")
      let mcc ← parseMccLabel? c
      expect v (lit "visited-country")
      expect u (lit "pub")
      expect d (lit "3gppnetwork")
      expect o (lit "org")
      pure mcc
    | _ => none
  tail_length _ := rfl
  tail_pos := by decide
  tail_label c := by
    simp +decide [mccLabel_valid, lit]
  tail_len_le c := by simp [joinDots, lit]
  roundtrip c := by
    simp [parseMccLabel?_mccLabel]


/-! ## Prefix labels -/

/-- The label `sos` of the emergency variants. -/
def sosPre : List (List Char) := [lit "sos"]

/-- The label `onboarding` of the onboarding variants. -/
def onboardingPre : List (List Char) := [lit "onboarding"]

theorem sosPre_valid : ∀ l ∈ sosPre, isDnsLabel l = true := by decide
theorem onboardingPre_valid : ∀ l ∈ onboardingPre, isDnsLabel l = true := by decide

/-! ## Operator Identifier based N3IWF FQDN (clause 28.3.2.2.2) -/

/-- `n3iwf.5gc.mnc<MNC>.mcc<MCC>.pub.3gppnetwork.org`, with the MNC and MCC of the
PLMN where the N3IWF is located. -/
def operatorIdFqdn (p : PlmnId) : List Char := operatorId.print [] p

/-- The N3IWF FQDN is composed of seven labels: the first two are `n3iwf.5gc`, the third
and fourth identify the PLMN, the last three are `pub.3gppnetwork.org`. -/
@[req "REQ-23003-28.3.2.2.2-002" "REQ-23003-28.3.2.2.2-004"]
theorem operatorIdFqdn_labels (p : PlmnId) :
    (operatorIdFqdn p).splitOn '.' =
      [lit "n3iwf", lit "5gc", mncLabel p.mnc, mccLabel p.mcc, lit "pub", lit "3gppnetwork",
        lit "org"] := by
  have := operatorId.print_splitOn [] p (by simp)
  simpa [operatorIdFqdn, operatorId] using this

/-- In the roaming case the UE can use the services of the VPLMN or the HPLMN: the FQDN
is built as above with the MNC and MCC of the selected PLMN. -/
@[req "REQ-23003-28.3.2.2.2-006"]
def operatorIdFqdnRoaming (vplmn hplmn : PlmnId) (useVplmn : Bool) : List Char :=
  operatorIdFqdn (if useVplmn then vplmn else hplmn)

/-- For inter-PLMN DNS translation the MNC and the MCC are coded with 3 digits; a two
digit MNC gets one `0` digit inserted at the left side. -/
theorem operatorIdFqdn_three_digits (p : PlmnId) :
    p.mnc.toChars3.length = 3 ∧ p.mcc.toChars.length = 3 ∧
    (∀ a b : Digit, mncLabel (.two a b) = lit "mnc" ++ digitsToChars [0, a, b]) :=
  ⟨mnc_toChars3_length _, mcc_toChars_length _, mncLabel_two⟩

theorem parseOperatorIdFqdn (p : PlmnId) :
    operatorId.parseExact? [] (decide (p.mnc.length = 2)) (operatorIdFqdn p) = some p :=
  operatorId.parseExact?_print [] p (by simp)

/-- The Operator Identifier uniquely identifies the PLMN. -/
theorem operatorIdFqdn_injective {p q : PlmnId} (hl : p.mnc.length = q.mnc.length)
    (h : operatorIdFqdn p = operatorIdFqdn q) : p = q :=
  (operatorId.print_injective (by simp) (by simp) (by simp [operatorId, hl]) h).2

/-- A two digit MNC gives the same name as its three digit padded form. -/
theorem operatorIdFqdn_widen (p : PlmnId) : operatorIdFqdn p = operatorIdFqdn p.widen := by
  obtain ⟨c, m⟩ := p
  cases m <;> rfl

/-- The Operator Identifier uniquely identifies the PLMN, when the MNCs of one MCC do not
overlap (clause 2.2). -/
@[req "REQ-23003-28.3.2.2.2-001"]
theorem operatorIdFqdn_identifies {p q : PlmnId}
    (hn : p.mcc = q.mcc → ¬ Mnc.Overlaps p.mnc q.mnc)
    (h : operatorIdFqdn p = operatorIdFqdn q) : p = q := by
  have hlen : p.widen.mnc.length = q.widen.mnc.length := by
    obtain ⟨_, m⟩ := p
    obtain ⟨_, n⟩ := q
    cases m <;> cases n <;> rfl
  rw [operatorIdFqdn_widen p, operatorIdFqdn_widen q] at h
  exact PlmnId.eq_of_widen_eq hn (operatorIdFqdn_injective hlen h)

/-- The third and fourth labels of the N3IWF FQDN together uniquely identify the PLMN,
when the MNCs of one MCC do not overlap (clause 2.2). -/
@[req "REQ-23003-28.3.2.2.2-003"]
theorem operatorIdFqdn_thirdFourth_identify {p q : PlmnId}
    (hn : p.mcc = q.mcc → ¬ Mnc.Overlaps p.mnc q.mnc)
    (third : ((operatorIdFqdn p).splitOn '.')[2]? = ((operatorIdFqdn q).splitOn '.')[2]?)
    (fourth : ((operatorIdFqdn p).splitOn '.')[3]? = ((operatorIdFqdn q).splitOn '.')[3]?) :
    p = q := by
  rw [operatorIdFqdn_labels, operatorIdFqdn_labels] at third fourth
  have hm : p.mnc.toChars3 = q.mnc.toChars3 := by
    simpa [Fqdn5Gc.mncLabel] using third
  have hc : p.mcc.toChars = q.mcc.toChars := by
    simpa [Fqdn5Gc.mccLabel] using fourth
  have hmcc : p.mcc = q.mcc := by
    have := congrArg Mcc.parse? hc
    simpa [Mcc.parse?_toChars] using this
  apply PlmnId.eq_of_widen_eq hn
  simp only [PlmnId.widen, PlmnId.mk.injEq]
  exact ⟨hmcc, Mnc.widen_eq_of_toChars3_eq hm⟩

theorem operatorIdFqdn_isDomainName (p : PlmnId) : isDomainName (operatorIdFqdn p) = true :=
  operatorId.tail_isDomainName p (by decide)

/-! ## Tracking Area Identity based N3IWF FQDN (clause 28.3.2.2.3) -/

/-- Tracking Area Identity based N3IWF FQDN with a 2 octet TAC. -/
def taiFqdn16 (t : PlmnTac 16) : List Char := tai16.print [] t

/-- 5GS Tracking Area Identity based N3IWF FQDN with a 3 octet TAC. -/
def taiFqdn24 (t : PlmnTac 24) : List Char := tai24.print [] t

theorem taiFqdn16_labels (t : PlmnTac 16) :
    (taiFqdn16 t).splitOn '.' =
      [hexLabel "tac-lb" 2 (t.tac.val % 256), hexLabel "tac-hb" 2 (t.tac.val / 256),
        lit "tac", lit "n3iwf", lit "5gc", mncLabel t.plmn.mnc, mccLabel t.plmn.mcc,
        lit "pub", lit "3gppnetwork", lit "org"] := by
  have := tai16.print_splitOn [] t (by simp)
  simpa [taiFqdn16, tai16] using this

theorem taiFqdn24_labels (t : PlmnTac 24) :
    (taiFqdn24 t).splitOn '.' =
      [hexLabel "tac-lb" 2 (t.tac.val % 256), hexLabel "tac-mb" 2 (t.tac.val / 256 % 256),
        hexLabel "tac-hb" 2 (t.tac.val / 65536), lit "5gstac", lit "n3iwf", lit "5gc",
        mncLabel t.plmn.mnc, mccLabel t.plmn.mcc, lit "pub", lit "3gppnetwork", lit "org"] := by
  have := tai24.print_splitOn [] t (by simp)
  simpa [taiFqdn24, tai24] using this

theorem parseTaiFqdn16 (t : PlmnTac 16) :
    tai16.parseExact? [] (decide (t.plmn.mnc.length = 2)) (taiFqdn16 t) = some t :=
  tai16.parseExact?_print [] t (by simp)

theorem parseTaiFqdn24 (t : PlmnTac 24) :
    tai24.parseExact? [] (decide (t.plmn.mnc.length = 2)) (taiFqdn24 t) = some t :=
  tai24.parseExact?_print [] t (by simp)

/-- The TAC, together with the MCC and MNC, identifies the Tracking Area Identity. -/
theorem taiFqdn16_injective {t u : PlmnTac 16} (hl : t.plmn.mnc.length = u.plmn.mnc.length)
    (h : taiFqdn16 t = taiFqdn16 u) : t = u :=
  (tai16.print_injective (by simp) (by simp) (by simp [tai16, hl]) h).2

theorem taiFqdn24_injective {t u : PlmnTac 24} (hl : t.plmn.mnc.length = u.plmn.mnc.length)
    (h : taiFqdn24 t = taiFqdn24 u) : t = u :=
  (tai24.print_injective (by simp) (by simp) (by simp [tai24, hl]) h).2

theorem taiFqdn16_isDomainName (t : PlmnTac 16) : isDomainName (taiFqdn16 t) = true :=
  tai16.tail_isDomainName t (by decide)

theorem taiFqdn24_isDomainName (t : PlmnTac 24) : isDomainName (taiFqdn24 t) = true :=
  tai24.tail_isDomainName t (by decide)

/-! ## Visited Country FQDN for N3IWF (clause 28.3.2.2.4) -/

/-- `n3iwf.5gc.mcc<MCC>.visited-country.pub.3gppnetwork.org`: it contains the MCC of the
country in which the UE is located. -/
def visitedCountryFqdn (c : Mcc) : List Char := visited.print [] c

/-- The Visited Country FQDN has seven labels: `n3iwf.5gc` first, the MCC third,
`visited-country` fourth and `pub.3gppnetwork.org` last. -/
@[req "REQ-23003-28.3.2.2.4.1-003" "REQ-23003-28.3.2.2.4.1-004"
  "REQ-23003-28.3.2.2.4.1-006" "REQ-23003-28.3.2.2.4.1-008" "REQ-23003-28.3.2.2.4.1-009"]
theorem visitedCountryFqdn_labels (c : Mcc) :
    (visitedCountryFqdn c).splitOn '.' =
      [lit "n3iwf", lit "5gc", mccLabel c, lit "visited-country", lit "pub",
        lit "3gppnetwork", lit "org"] ∧ c.toChars.length = 3 := by
  refine ⟨?_, mcc_toChars_length c⟩
  have := visited.print_splitOn [] c (by simp)
  simpa [visitedCountryFqdn, visited] using this

/-- Visited Country Emergency N3IWF FQDN: the label `sos` before `n3iwf.5gc`. -/
def visitedCountryEmergencyFqdn (c : Mcc) : List Char := visited.print sosPre c

/-- Visited Country FQDN for N3IWF supporting Onboarding: the label `onboarding` is
added to the Visited Country FQDN. -/
def visitedCountryOnboardingFqdn (c : Mcc) : List Char := visited.print onboardingPre c

theorem visitedCountryEmergencyFqdn_eq (c : Mcc) :
    visitedCountryEmergencyFqdn c = "sos.".toList ++ visitedCountryFqdn c := by
  rw [visitedCountryEmergencyFqdn, visitedCountryFqdn, visited.print_prefix _ c (by simp [sosPre])]
  simp [sosPre, joinDots, lit]

theorem visitedCountryOnboardingFqdn_eq (c : Mcc) :
    visitedCountryOnboardingFqdn c = "onboarding.".toList ++ visitedCountryFqdn c := by
  rw [visitedCountryOnboardingFqdn, visitedCountryFqdn,
    visited.print_prefix _ c (by simp [onboardingPre])]
  simp [onboardingPre, joinDots, lit]

theorem parseVisitedCountryFqdn (c : Mcc) :
    visited.parseExact? [] false (visitedCountryFqdn c) = some c :=
  visited.parseExact?_print [] c (by simp)

theorem parseVisitedCountryEmergencyFqdn (c : Mcc) :
    visited.parseExact? sosPre false (visitedCountryEmergencyFqdn c) = some c :=
  visited.parseExact?_print sosPre c sosPre_valid

theorem parseVisitedCountryOnboardingFqdn (c : Mcc) :
    visited.parseExact? onboardingPre false (visitedCountryOnboardingFqdn c) = some c :=
  visited.parseExact?_print onboardingPre c onboardingPre_valid

/-- The MCC uniquely identifies the country of the Visited Country FQDN. -/
theorem visitedCountryFqdn_injective {c d : Mcc} (h : visitedCountryFqdn c = visitedCountryFqdn d) :
    c = d :=
  (visited.print_injective (pre := []) (pre' := []) (a := c) (a' := d) (by simp) (by simp) rfl h).2

theorem visitedCountryFqdn_isDomainName (c : Mcc) :
    isDomainName (visitedCountryFqdn c) = true :=
  visited.tail_isDomainName c (by decide)

theorem visitedCountryEmergencyFqdn_isDomainName (c : Mcc) :
    isDomainName (visitedCountryEmergencyFqdn c) = true :=
  visited.print_isDomainName sosPre c (by simp [sosPre]) sosPre_valid (by decide)

theorem visitedCountryOnboardingFqdn_isDomainName (c : Mcc) :
    isDomainName (visitedCountryOnboardingFqdn c) = true :=
  visited.print_isDomainName onboardingPre c (by simp [onboardingPre]) onboardingPre_valid
    (by decide)


/-! ## SNPN Identifier based N3IWF FQDN (clauses 28.3.2.2.6.1 to 28.3.2.2.6.4) -/

/-- `SNPNID = PLMN ID || NID` where `PLMN ID = MCC || MNC` (three digit MNC) and the NID
has 11 hexadecimal digits. -/
@[req "REQ-23003-28.3.2.2.6.1-007" "REQ-23003-28.3.2.2.6.1-008"
  "REQ-23003-28.3.2.2.6.1-020"]
theorem snpnIdLabel_eq (s : SnpnId) :
    snpnIdLabel s =
      lit "snpnid" ++ (s.plmn.mcc.toChars ++ s.plmn.mnc.toChars3 ++ s.nid.toChars) := rfl

/-- `n3iwf.5gc.snpnid<SNPNID>.mcc<MCC>.pub.3gppnetwork.org`. -/
def snpnIdFqdn (x : SnpnCountry) : List Char := snpnId.print [] x

/-- The SNPN Identifier based N3IWF FQDN has seven labels: `n3iwf.5gc`, the SNPN
identifier, the country MCC and `pub.3gppnetwork.org`. -/
@[req "REQ-23003-28.3.2.2.6.1-001" "REQ-23003-28.3.2.2.6.1-003"
  "REQ-23003-28.3.2.2.6.1-005" "REQ-23003-28.3.2.2.6.1-006"]
theorem snpnIdFqdn_labels (x : SnpnCountry) :
    (snpnIdFqdn x).splitOn '.' =
      [lit "n3iwf", lit "5gc", snpnIdLabel x.snpn, mccLabel x.country, lit "pub",
        lit "3gppnetwork", lit "org"] ∧ x.country.toChars.length = 3 := by
  refine ⟨?_, mcc_toChars_length _⟩
  have := snpnId.print_splitOn [] x (by simp)
  simpa [snpnIdFqdn, snpnId] using this

/-- `n3iwf.5gc.snpnid<SNPNID>.mcc<MCC>.visited-country.pub.3gppnetwork.org`, with
`SNPNID = MCC || MNC || NID`. -/
def visitedSnpnFqdn (x : SnpnCountry) : List Char := visitedSnpn.print [] x

/-- The Visited Country FQDN for SNPN N3IWF is composed of eight labels. -/
@[req "REQ-23003-28.3.2.2.6.1-011" "REQ-23003-28.3.2.2.6.1-012"
  "REQ-23003-28.3.2.2.6.1-014" "REQ-23003-28.3.2.2.6.1-015" "REQ-23003-28.3.2.2.6.1-017"
  "REQ-23003-28.3.2.2.6.1-018"]
theorem visitedSnpnFqdn_labels (x : SnpnCountry) :
    (visitedSnpnFqdn x).splitOn '.' =
      [lit "n3iwf", lit "5gc", snpnIdLabel x.snpn, mccLabel x.country, lit "visited-country",
        lit "pub", lit "3gppnetwork", lit "org"] ∧ x.country.toChars.length = 3 := by
  refine ⟨?_, mcc_toChars_length _⟩
  have := visitedSnpn.print_splitOn [] x (by simp)
  simpa [visitedSnpnFqdn, visitedSnpn] using this

/-- `onboarding.n3iwf.snpn-5gc.mcc<MCC>.visited-country.pub.3gppnetwork.org`: the
SNPN identified by the DNS response shall support onboarding. -/
def visitedSnpnOnboardingFqdn (c : Mcc) : List Char := visitedSnpnLabelled.print onboardingPre c

/-- Visited Country FQDN for SNPN N3IWF supporting Onboarding has eight labels: the first is
`onboarding`, the second and third are `n3iwf.snpn-5gc`, the fourth is the MCC, the last four
are `visited-country.pub.3gppnetwork.org`. -/
@[req "REQ-23003-28.3.2.2.6.2-002" "REQ-23003-28.3.2.2.6.2-004"
  "REQ-23003-28.3.2.2.6.2-005"]
theorem visitedSnpnOnboardingFqdn_labels (c : Mcc) :
    (visitedSnpnOnboardingFqdn c).splitOn '.' =
      [lit "onboarding", lit "n3iwf", lit "snpn-5gc", mccLabel c, lit "visited-country",
        lit "pub", lit "3gppnetwork", lit "org"] := by
  have := visitedSnpnLabelled.print_splitOn onboardingPre c onboardingPre_valid
  simpa [visitedSnpnOnboardingFqdn, visitedSnpnLabelled, onboardingPre] using this

/-- `sos.n3iwf.snpn-5gc.mcc<MCC>.visited-country.pub.3gppnetwork.org`. -/
def visitedSnpnEmergencyFqdn (c : Mcc) : List Char := visitedSnpnLabelled.print sosPre c

/-- Visited Country Emergency SNPN FQDN: eight labels, the first one is `sos`. -/
@[req "REQ-23003-28.3.2.2.6.3-003" "REQ-23003-28.3.2.2.6.3-004"
  "REQ-23003-28.3.2.2.6.3-006" "REQ-23003-28.3.2.2.6.3-007"]
theorem visitedSnpnEmergencyFqdn_labels (c : Mcc) :
    (visitedSnpnEmergencyFqdn c).splitOn '.' =
      [lit "sos", lit "n3iwf", lit "snpn-5gc", mccLabel c, lit "visited-country",
        lit "pub", lit "3gppnetwork", lit "org"] := by
  have := visitedSnpnLabelled.print_splitOn sosPre c sosPre_valid
  simpa [visitedSnpnEmergencyFqdn, visitedSnpnLabelled, sosPre] using this

/-- Replacement field of the emergency SNPN case: the SNPN Identifier based N3IWF FQDN
with the label `sos` before `n3iwf.5gc`. -/
def snpnIdEmergencyFqdn (x : SnpnCountry) : List Char := snpnId.print sosPre x

/-- Replacement field of the onboarding SNPN case: Operator Identifier based Onboarding
FQDN for SNPN N3IWF `onboarding.n3iwf.5gc.snpnid<SNPNID>.mcc<MCC>.pub.3gppnetwork.org`. -/
def snpnIdOnboardingFqdn (x : SnpnCountry) : List Char := snpnId.print onboardingPre x

theorem parseSnpnIdFqdn (x : SnpnCountry) :
    snpnId.parseExact? [] (decide (x.snpn.plmn.mnc.length = 2)) (snpnIdFqdn x) = some x :=
  snpnId.parseExact?_print [] x (by simp)

theorem parseVisitedSnpnFqdn (x : SnpnCountry) :
    visitedSnpn.parseExact? [] (decide (x.snpn.plmn.mnc.length = 2)) (visitedSnpnFqdn x) =
      some x :=
  visitedSnpn.parseExact?_print [] x (by simp)

theorem parseVisitedSnpnOnboardingFqdn (c : Mcc) :
    visitedSnpnLabelled.parseExact? onboardingPre false (visitedSnpnOnboardingFqdn c) = some c :=
  visitedSnpnLabelled.parseExact?_print onboardingPre c onboardingPre_valid

theorem parseVisitedSnpnEmergencyFqdn (c : Mcc) :
    visitedSnpnLabelled.parseExact? sosPre false (visitedSnpnEmergencyFqdn c) = some c :=
  visitedSnpnLabelled.parseExact?_print sosPre c sosPre_valid

theorem parseSnpnIdEmergencyFqdn (x : SnpnCountry) :
    snpnId.parseExact? sosPre (decide (x.snpn.plmn.mnc.length = 2)) (snpnIdEmergencyFqdn x) =
      some x :=
  snpnId.parseExact?_print sosPre x sosPre_valid

theorem parseSnpnIdOnboardingFqdn (x : SnpnCountry) :
    snpnId.parseExact? onboardingPre (decide (x.snpn.plmn.mnc.length = 2))
      (snpnIdOnboardingFqdn x) = some x :=
  snpnId.parseExact?_print onboardingPre x onboardingPre_valid

/-- The SNPN Identifier based N3IWF FQDN identifies the SNPN and the country. -/
theorem snpnIdFqdn_injective {x y : SnpnCountry}
    (hl : x.snpn.plmn.mnc.length = y.snpn.plmn.mnc.length) (h : snpnIdFqdn x = snpnIdFqdn y) :
    x = y :=
  (snpnId.print_injective (pre := []) (pre' := []) (by simp) (by simp) (by simp [snpnId, hl]) h).2

theorem visitedSnpnFqdn_injective {x y : SnpnCountry}
    (hl : x.snpn.plmn.mnc.length = y.snpn.plmn.mnc.length)
    (h : visitedSnpnFqdn x = visitedSnpnFqdn y) : x = y :=
  (visitedSnpn.print_injective (pre := []) (pre' := []) (by simp) (by simp)
    (by simp [visitedSnpn, hl]) h).2

theorem snpnIdFqdn_isDomainName (x : SnpnCountry) : isDomainName (snpnIdFqdn x) = true :=
  snpnId.tail_isDomainName x (by decide)

theorem visitedSnpnFqdn_isDomainName (x : SnpnCountry) :
    isDomainName (visitedSnpnFqdn x) = true :=
  visitedSnpn.tail_isDomainName x (by decide)

theorem visitedSnpnOnboardingFqdn_isDomainName (c : Mcc) :
    isDomainName (visitedSnpnOnboardingFqdn c) = true :=
  visitedSnpnLabelled.print_isDomainName onboardingPre c (by simp [onboardingPre])
    onboardingPre_valid (by decide)

theorem visitedSnpnEmergencyFqdn_isDomainName (c : Mcc) :
    isDomainName (visitedSnpnEmergencyFqdn c) = true :=
  visitedSnpnLabelled.print_isDomainName sosPre c (by simp [sosPre]) sosPre_valid (by decide)

/-- Locally assigned (self-assigned) NIDs are not supported in the DNS, since a DNS
cannot be properly configured for multiple SNPNs using the same locally assigned NID
(NOTE 2 of clause 28.3.2.2.6.1 and the NOTE of clause 28.3.2.2.6.4). -/
def DnsProvisionable (s : SnpnId) : Prop := s.nid.assignmentMode ≠ .selfAssigned

/-! ## Operator Identifier based Onboarding and Emergency FQDN -/

/-- `sos.n3iwf.5gc.mnc<MNC>.mcc<MCC>.pub.3gppnetwork.org`. -/
def operatorIdEmergencyFqdn (p : PlmnId) : List Char := operatorId.print sosPre p

/-- `onboarding.n3iwf.5gc.mnc<MNC>.mcc<MCC>.pub.3gppnetwork.org`. -/
def operatorIdOnboardingFqdn (p : PlmnId) : List Char := operatorId.print onboardingPre p

theorem operatorIdEmergencyFqdn_eq (p : PlmnId) :
    operatorIdEmergencyFqdn p = "sos.".toList ++ operatorIdFqdn p := by
  rw [operatorIdEmergencyFqdn, operatorIdFqdn, operatorId.print_prefix _ p (by simp [sosPre])]
  simp [sosPre, joinDots, lit]

theorem operatorIdOnboardingFqdn_eq (p : PlmnId) :
    operatorIdOnboardingFqdn p = "onboarding.".toList ++ operatorIdFqdn p := by
  rw [operatorIdOnboardingFqdn, operatorIdFqdn,
    operatorId.print_prefix _ p (by simp [onboardingPre])]
  simp [onboardingPre, joinDots, lit]

theorem parseOperatorIdEmergencyFqdn (p : PlmnId) :
    operatorId.parseExact? sosPre (decide (p.mnc.length = 2)) (operatorIdEmergencyFqdn p) =
      some p :=
  operatorId.parseExact?_print sosPre p sosPre_valid

theorem parseOperatorIdOnboardingFqdn (p : PlmnId) :
    operatorId.parseExact? onboardingPre (decide (p.mnc.length = 2))
      (operatorIdOnboardingFqdn p) = some p :=
  operatorId.parseExact?_print onboardingPre p onboardingPre_valid

theorem operatorIdEmergencyFqdn_isDomainName (p : PlmnId) :
    isDomainName (operatorIdEmergencyFqdn p) = true :=
  operatorId.print_isDomainName sosPre p (by simp [sosPre]) sosPre_valid (by decide)

theorem operatorIdOnboardingFqdn_isDomainName (p : PlmnId) :
    isDomainName (operatorIdOnboardingFqdn p) = true :=
  operatorId.print_isDomainName onboardingPre p (by simp [onboardingPre]) onboardingPre_valid
    (by decide)


/-! ## Prefixed variants for Slice-specific N3IWF prefix configuration (clauses 28.3.2.2.8 and 28.3.2.2.9) -/

/-- `<Prefix>.n3iwf.5gc.mnc<MNC>.mcc<MCC>.pub.3gppnetwork.org`. -/
def prefixedOperatorIdFqdn (pfx : SlicePrefix) (p : PlmnId) : List Char :=
  operatorId.print [pfx.label] p

/-- `<Prefix>.tac-lb<..>.tac-hb<..>.tac.n3iwf.5gc.mnc<MNC>.mcc<MCC>.pub.3gppnetwork.org`
(2 octet TAC), the prefix is added before the TAC. -/
def prefixedTaiFqdn16 (pfx : SlicePrefix) (t : PlmnTac 16) : List Char :=
  tai16.print [pfx.label] t

/-- `<Prefix>.tac-lb<..>.tac-mb<..>.tac-hb<..>.5gstac.n3iwf.5gc.mnc<MNC>.mcc<MCC>.pub.3gppnetwork.org`
(3 octet TAC). -/
def prefixedTaiFqdn24 (pfx : SlicePrefix) (t : PlmnTac 24) : List Char :=
  tai24.print [pfx.label] t

theorem prefixedOperatorIdFqdn_eq (pfx : SlicePrefix) (p : PlmnId) :
    prefixedOperatorIdFqdn pfx p = pfx.label ++ '.' :: operatorIdFqdn p := by
  rw [prefixedOperatorIdFqdn, operatorIdFqdn, operatorId.print_prefix _ p (by simp)]
  simp [joinDots]

theorem prefixedTaiFqdn16_eq (pfx : SlicePrefix) (t : PlmnTac 16) :
    prefixedTaiFqdn16 pfx t = pfx.label ++ '.' :: taiFqdn16 t := by
  rw [prefixedTaiFqdn16, taiFqdn16, tai16.print_prefix _ t (by simp)]
  simp [joinDots]

theorem prefixedTaiFqdn24_eq (pfx : SlicePrefix) (t : PlmnTac 24) :
    prefixedTaiFqdn24 pfx t = pfx.label ++ '.' :: taiFqdn24 t := by
  rw [prefixedTaiFqdn24, taiFqdn24, tai24.print_prefix _ t (by simp)]
  simp [joinDots]

theorem parsePrefixedOperatorIdFqdn (pfx : SlicePrefix) (p : PlmnId) :
    operatorId.parsePrefixed? (decide (p.mnc.length = 2)) (prefixedOperatorIdFqdn pfx p) =
      some (pfx, p) :=
  operatorId.parsePrefixed?_print pfx p

theorem parsePrefixedTaiFqdn16 (pfx : SlicePrefix) (t : PlmnTac 16) :
    tai16.parsePrefixed? (decide (t.plmn.mnc.length = 2)) (prefixedTaiFqdn16 pfx t) =
      some (pfx, t) :=
  tai16.parsePrefixed?_print pfx t

theorem parsePrefixedTaiFqdn24 (pfx : SlicePrefix) (t : PlmnTac 24) :
    tai24.parsePrefixed? (decide (t.plmn.mnc.length = 2)) (prefixedTaiFqdn24 pfx t) =
      some (pfx, t) :=
  tai24.parsePrefixed?_print pfx t

theorem prefixedOperatorIdFqdn_isDomainName (pfx : SlicePrefix) (p : PlmnId) :
    isDomainName (prefixedOperatorIdFqdn pfx p) = true := by
  have := isDnsLabel_length_le pfx.valid
  exact operatorId.print_isDomainName [pfx.label] p (by simp) (by simpa using pfx.valid)
    (by simp [joinDots, operatorId]; omega)

theorem prefixedTaiFqdn16_isDomainName (pfx : SlicePrefix) (t : PlmnTac 16) :
    isDomainName (prefixedTaiFqdn16 pfx t) = true := by
  have := isDnsLabel_length_le pfx.valid
  exact tai16.print_isDomainName [pfx.label] t (by simp) (by simpa using pfx.valid)
    (by simp [joinDots, tai16]; omega)

theorem prefixedTaiFqdn24_isDomainName (pfx : SlicePrefix) (t : PlmnTac 24) :
    isDomainName (prefixedTaiFqdn24 pfx t) = true := by
  have := isDnsLabel_length_le pfx.valid
  exact tai24.print_isDomainName [pfx.label] t (by simp) (by simpa using pfx.valid)
    (by simp [joinDots, tai24]; omega)

/-! ## The formats of the N3IWF FQDN (clause 28.3.2.2.1) -/

/-- The formats of the N3IWF FQDN as specified in clause 6.3.6 of TS 23.501: Operator
Identifier based, Tracking Area Identity based (2 or 3 octet TAC), configured in the UE
by the HPLMN (any domain name, the actual format is out of 3GPP scope) and SNPN
Identifier based. -/
@[req "REQ-23003-28.3.2.2.1-002" "REQ-23003-28.3.2.2.1-003"
  "REQ-23003-28.3.2.2.1-004" "REQ-23003-28.3.2.2.1-005"]
inductive Kind where
  | operatorId (p : PlmnId)
  | tai16 (t : PlmnTac 16)
  | tai24 (t : PlmnTac 24)
  | configured (name : Labels)
  | snpnId (x : SnpnCountry)

/-- The N3IWF FQDN of each format. -/
def Kind.fqdn : Kind → List Char
  | .operatorId p => operatorIdFqdn p
  | .tai16 t => taiFqdn16 t
  | .tai24 t => taiFqdn24 t
  | .configured name => name.toChars
  | .snpnId x => snpnIdFqdn x

/-- The N3IWF FQDN is constructed using one of the formats: Operator Identifier based, Tracking
Area Identity based, configured in the UE by the HPLMN, or SNPN Identifier based. -/
@[req "REQ-23003-28.3.2.2.1-001"]
theorem Kind.fqdn_one_of_formats (k : Kind) :
    (∃ p, k.fqdn = operatorIdFqdn p) ∨ (∃ t, k.fqdn = taiFqdn16 t) ∨
    (∃ t, k.fqdn = taiFqdn24 t) ∨ (∃ name : Labels, k.fqdn = name.toChars) ∨
    (∃ x, k.fqdn = snpnIdFqdn x) := by
  cases k with
  | operatorId p => exact Or.inl ⟨p, rfl⟩
  | tai16 t => exact Or.inr (Or.inl ⟨t, rfl⟩)
  | tai24 t => exact Or.inr (Or.inr (Or.inl ⟨t, rfl⟩))
  | configured n => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨n, rfl⟩)))
  | snpnId x => exact Or.inr (Or.inr (Or.inr (Or.inr ⟨x, rfl⟩)))

/-- Every N3IWF FQDN of a standard format is a domain name. -/
theorem Kind.fqdn_isDomainName (k : Kind) (h : ∀ n, k = .configured n → n.toChars.length ≤ 255) :
    isDomainName k.fqdn = true := by
  cases k with
  | operatorId p => exact operatorIdFqdn_isDomainName p
  | tai16 t => exact taiFqdn16_isDomainName t
  | tai24 t => exact taiFqdn24_isDomainName t
  | configured name => exact name.isDomainName (h name rfl)
  | snpnId x => exact snpnIdFqdn_isDomainName x

/-! ## The MCC label identifies the visited country -/

theorem mccLabel_injective {c d : Mcc} (h : mccLabel c = mccLabel d) : c = d := by
  have := congrArg parseMccLabel? h
  simpa [parseMccLabel?_mccLabel] using this

/-- The MCC carried by the Visited Country FQDN identifies the country. -/
@[req "REQ-23003-28.3.2.2.4.1-002"]
theorem visitedCountryFqdn_identifies {c d : Mcc}
    (h : visitedCountryFqdn c = visitedCountryFqdn d) : c = d := by
  have e := congrArg (·.splitOn '.') h
  simp only [(visitedCountryFqdn_labels _).1, List.cons.injEq] at e
  exact mccLabel_injective e.2.2.1

/-- The third label of the Visited Country FQDN uniquely identifies the MCC. -/
@[req "REQ-23003-28.3.2.2.4.1-005"]
theorem visitedCountryFqdn_thirdLabel_identifies {c d : Mcc}
    (h : ((visitedCountryFqdn c).splitOn '.')[2]? =
      ((visitedCountryFqdn d).splitOn '.')[2]?) : c = d := by
  rw [(visitedCountryFqdn_labels c).1, (visitedCountryFqdn_labels d).1] at h
  exact mccLabel_injective (Option.some.inj h)

/-- The MCC carried by the Visited Country FQDN for SNPN N3IWF identifies the country. -/
@[req "REQ-23003-28.3.2.2.6.1-010"]
theorem visitedSnpnFqdn_identifies_country {x y : SnpnCountry}
    (h : visitedSnpnFqdn x = visitedSnpnFqdn y) : x.country = y.country := by
  have e := congrArg (·.splitOn '.') h
  simp only [(visitedSnpnFqdn_labels _).1, List.cons.injEq] at e
  exact mccLabel_injective e.2.2.2.1

/-- The fourth label of the Visited Country FQDN for SNPN N3IWF uniquely identifies the
MCC. -/
@[req "REQ-23003-28.3.2.2.6.1-013"]
theorem visitedSnpnFqdn_fourthLabel_identifies {x y : SnpnCountry}
    (h : ((visitedSnpnFqdn x).splitOn '.')[3]? = ((visitedSnpnFqdn y).splitOn '.')[3]?) :
    x.country = y.country := by
  rw [(visitedSnpnFqdn_labels x).1, (visitedSnpnFqdn_labels y).1] at h
  exact mccLabel_injective (Option.some.inj h)

/-- Onboarding: the fourth label uniquely identifies the MCC of the visited country. -/
@[req "REQ-23003-28.3.2.2.6.2-003"]
theorem visitedSnpnOnboardingFqdn_fourthLabel_identifies {c d : Mcc}
    (h : ((visitedSnpnOnboardingFqdn c).splitOn '.')[3]? =
      ((visitedSnpnOnboardingFqdn d).splitOn '.')[3]?) : c = d := by
  rw [visitedSnpnOnboardingFqdn_labels, visitedSnpnOnboardingFqdn_labels] at h
  exact mccLabel_injective (Option.some.inj h)

/-- The MCC carried by the Visited Country Emergency SNPN FQDN identifies the country. -/
@[req "REQ-23003-28.3.2.2.6.3-002"]
theorem visitedSnpnEmergencyFqdn_identifies {c d : Mcc}
    (h : visitedSnpnEmergencyFqdn c = visitedSnpnEmergencyFqdn d) : c = d := by
  have e := congrArg (·.splitOn '.') h
  simp only [visitedSnpnEmergencyFqdn_labels, List.cons.injEq] at e
  exact mccLabel_injective e.2.2.2.1

/-- Emergency: the fourth label uniquely identifies the MCC of the visited country. -/
@[req "REQ-23003-28.3.2.2.6.3-005"]
theorem visitedSnpnEmergencyFqdn_fourthLabel_identifies {c d : Mcc}
    (h : ((visitedSnpnEmergencyFqdn c).splitOn '.')[3]? =
      ((visitedSnpnEmergencyFqdn d).splitOn '.')[3]?) : c = d := by
  rw [visitedSnpnEmergencyFqdn_labels, visitedSnpnEmergencyFqdn_labels] at h
  exact mccLabel_injective (Option.some.inj h)

/-! ## The SNPN Identifier and MCC labels identify the SNPN -/

theorem snpnIdLabel_identifies {s t : SnpnId}
    (hn : s.plmn.mcc = t.plmn.mcc → ¬ Mnc.Overlaps s.plmn.mnc t.plmn.mnc)
    (h : snpnIdLabel s = snpnIdLabel t) : s = t := by
  have key : ∀ u : SnpnId,
      parseSnpnIdLabel? false (snpnIdLabel u) = some ⟨u.plmn.widen, u.nid⟩ := by
    intro u
    have hw : snpnIdLabel u = snpnIdLabel ⟨u.plmn.widen, u.nid⟩ := by
      obtain ⟨⟨c, m⟩, n⟩ := u
      cases m <;> rfl
    have e : decide (u.plmn.widen.mnc.length = 2) = false := by
      obtain ⟨⟨c, m⟩, n⟩ := u
      cases m <;> rfl
    have := parseSnpnIdLabel?_snpnIdLabel ⟨u.plmn.widen, u.nid⟩
    rw [e] at this
    rw [hw]
    exact this
  have := (key s).symm.trans ((congrArg _ h).trans (key t))
  simp only [Option.some.injEq, SnpnId.mk.injEq] at this
  obtain ⟨p, n⟩ := s
  obtain ⟨q, n'⟩ := t
  simp only [SnpnId.mk.injEq]
  exact ⟨PlmnId.eq_of_widen_eq hn this.1, this.2⟩

/-- The third and fourth labels of the SNPN Identifier based N3IWF FQDN together identify the
SNPN and the country where it is located, when the MNCs of one MCC do not overlap
(clause 2.2). -/
@[req "REQ-23003-28.3.2.2.6.1-002"]
theorem snpnIdFqdn_thirdFourth_identify {x y : SnpnCountry}
    (hn : x.snpn.plmn.mcc = y.snpn.plmn.mcc → ¬ Mnc.Overlaps x.snpn.plmn.mnc y.snpn.plmn.mnc)
    (third : ((snpnIdFqdn x).splitOn '.')[2]? = ((snpnIdFqdn y).splitOn '.')[2]?)
    (fourth : ((snpnIdFqdn x).splitOn '.')[3]? = ((snpnIdFqdn y).splitOn '.')[3]?) :
    x.snpn = y.snpn ∧ x.country = y.country := by
  rw [(snpnIdFqdn_labels x).1, (snpnIdFqdn_labels y).1] at third fourth
  exact ⟨snpnIdLabel_identifies hn (Option.some.inj third),
    mccLabel_injective (Option.some.inj fourth)⟩

/-! ## DNS-based discovery of regulatory requirements: NAPTR records -/

/-- A NAPTR resource record: order, preference, flags, service, regular expression and
replacement field. -/
structure NaptrRecord where
  order : Nat
  pref : Nat
  flags : List Char
  service : List Char
  regexp : List Char
  replacement : List Char
  deriving DecidableEq, Repr

/-- The records of the specification examples: order 100, preference 999, empty flags,
service and regular expression. -/
def naptrRecord (replacement : List Char) : NaptrRecord :=
  ⟨100, 999, [], [], [], replacement⟩

/-- The NAPTR records associated to an owner name. -/
structure NaptrSet where
  owner : List Char
  records : List NaptrRecord
  deriving DecidableEq, Repr

/-- The replacement fields of the records. -/
def NaptrSet.replacements (n : NaptrSet) : List (List Char) := n.records.map (·.replacement)

/-- Provisions the NAPTR records of `owner` with the given replacement fields. -/
def provision (owner : List Char) (repls : List (List Char)) : NaptrSet :=
  ⟨owner, repls.map naptrRecord⟩

@[simp] theorem provision_replacements (owner : List Char) (repls : List (List Char)) :
    (provision owner repls).replacements = repls := by
  simp [provision, NaptrSet.replacements, naptrRecord, List.map_map, Function.comp_def]

/-- All replacement fields are domain names. -/
def NaptrSet.ValidReplacements (n : NaptrSet) : Prop :=
  ∀ r ∈ n.replacements, isDomainName r = true

/-- Visited country with mandatory N3IWF selection: the NAPTR records of the Visited
Country FQDN have as replacement field the Operator Identifier based N3IWF FQDN of each
PLMN of the visited country that may be used. -/
@[req "REQ-23003-28.3.2.2.5.1-002" "REQ-23003-28.3.2.2.1-007" "REQ-23003-28.3.2.2.1-006"
  "REQ-23003-28.3.2.2.5.1-003"]
def visitedCountryNaptr (c : Mcc) (plmns : List PlmnId) : NaptrSet :=
  provision (visitedCountryFqdn c) (plmns.map operatorIdFqdn)

/-- For countries with multiple MCC the records may contain a different MCC than the
one of the Visited Country FQDN: nothing relates the MCC of a provisioned PLMN to `c`. -/
theorem visitedCountryNaptr_other_mcc (c : Mcc) (p : PlmnId) :
    (visitedCountryNaptr c [p]).replacements = [operatorIdFqdn p] := by
  simp [visitedCountryNaptr]

theorem visitedCountryNaptr_validReplacements (c : Mcc) (plmns : List PlmnId) :
    (visitedCountryNaptr c plmns).ValidReplacements := by
  intro r hr
  simp only [visitedCountryNaptr, provision_replacements, List.mem_map] at hr
  obtain ⟨p, _, rfl⟩ := hr
  exact operatorIdFqdn_isDomainName p

/-- The replacement field takes the form of an Operator Identifier based N3IWF FQDN. -/
theorem visitedCountryNaptr_operatorId (c : Mcc) (plmns : List PlmnId) :
    ∀ r ∈ (visitedCountryNaptr c plmns).replacements, ∃ p ∈ plmns, r = operatorIdFqdn p := by
  intro r hr
  simp only [visitedCountryNaptr, provision_replacements, List.mem_map] at hr
  obtain ⟨p, hp, rfl⟩ := hr
  exact ⟨p, hp, rfl⟩

/-- Emergency: the replacement fields are the Operator Identifier based N3IWF FQDNs with
the label `sos` before `n3iwf.5gc`, of the PLMNs supporting emergency services in
non-3GPP access via N3IWF. -/
def visitedCountryEmergencyNaptr (c : Mcc) (plmns : List PlmnId) : NaptrSet :=
  provision (visitedCountryEmergencyFqdn c) (plmns.map operatorIdEmergencyFqdn)

/-- Onboarding: the replacement fields are the Operator Identifier based Onboarding FQDNs
for N3IWF located in the visited country. -/
@[req "REQ-23003-28.3.2.2.1-010" "REQ-23003-28.3.2.2.1-011" "REQ-23003-28.3.2.2.5.3-005"]
def visitedCountryOnboardingNaptr (c : Mcc) (plmns : List PlmnId) : NaptrSet :=
  provision (visitedCountryOnboardingFqdn c) (plmns.map operatorIdOnboardingFqdn)

/-- For countries with multiple MCC the NAPTR records may contain a different MCC. -/
theorem visitedCountryOnboardingNaptr_other_mcc (c : Mcc) (p : PlmnId) :
    (visitedCountryOnboardingNaptr c [p]).replacements = [operatorIdOnboardingFqdn p] := by
  simp [visitedCountryOnboardingNaptr]

/-- SNPN case, emergency: the replacement fields are SNPN Identifier based N3IWF FQDNs
with the label `sos`, with the visited country as the MCC label. -/
def visitedSnpnEmergencyNaptr (c : Mcc) (snpns : List SnpnId) : NaptrSet :=
  provision (visitedSnpnEmergencyFqdn c) (snpns.map fun s => snpnIdEmergencyFqdn ⟨s, c⟩)

/-- SNPN case, onboarding: the replacement fields are Operator Identifier based
Onboarding FQDNs for SNPN N3IWF located in the visited country. -/
@[req "REQ-23003-28.3.2.2.1-009" "REQ-23003-28.3.2.2.1-012" "REQ-23003-28.3.2.2.1-013"]
def visitedSnpnOnboardingNaptr (c : Mcc) (snpns : List SnpnId) : NaptrSet :=
  provision (visitedSnpnOnboardingFqdn c) (snpns.map fun s => snpnIdOnboardingFqdn ⟨s, c⟩)

/-- SNPN case without onboarding: the NAPTR records associated to the Visited Country FQDN
contain the FQDNs of SNPN N3IWFs located in the visited country. If the SNPN has no N3IWF
in the country the FQDN cannot be resolved to an IP address (NOTE), which is why the
replacement is an arbitrary domain name here. -/
def visitedSnpnNaptr (x : SnpnCountry) (n3iwfFqdns : List Labels) : NaptrSet :=
  provision (visitedSnpnFqdn x) (n3iwfFqdns.map Labels.toChars)

theorem visitedSnpnNaptr_replacements (x : SnpnCountry) (ns : List Labels) :
    (visitedSnpnNaptr x ns).replacements = ns.map Labels.toChars := by
  simp [visitedSnpnNaptr]

/-! ### Provisioning when the visited country mandates the selection -/

/-- If the visited country mandates the selection (`mandates`), the NAPTR records of the
owner name of `records` in the DNS zone are `records`. -/
def MandatedProvisioning (mandates : Bool) (zone : List Char → Option NaptrSet)
    (records : NaptrSet) : Prop :=
  mandates = true → zone records.owner = some records

/-- Mandatory N3IWF selection: the records of the Visited Country FQDN identify the PLMNs
of the visited country that may be used. -/
@[req "REQ-23003-28.3.2.2.5.1-001"]
def VisitedCountryProvisioned (mandates : Bool) (zone : List Char → Option NaptrSet) (c : Mcc)
    (plmns : List PlmnId) : Prop :=
  MandatedProvisioning mandates zone (visitedCountryNaptr c plmns)

/-- Emergency: the records of the Visited Country Emergency N3IWF FQDN are provisioned in
the DNS zone and name PLMNs supporting emergency services in non-3GPP access via
N3IWF (`supportsEmergency`). -/
@[req "REQ-23003-28.3.2.2.5.2-001"]
def VisitedCountryEmergencyProvisioned (supportsEmergency : PlmnId → Prop)
    (zone : List Char → Option NaptrSet) (c : Mcc) (plmns : List PlmnId) : Prop :=
  (∀ p ∈ plmns, supportsEmergency p) ∧
    zone (visitedCountryEmergencyFqdn c) = some (visitedCountryEmergencyNaptr c plmns)

/-- Mandatory selection of an N3IWF supporting onboarding. -/
@[req "REQ-23003-28.3.2.2.5.3-001"]
def VisitedCountryOnboardingProvisioned (mandates : Bool) (zone : List Char → Option NaptrSet)
    (c : Mcc) (plmns : List PlmnId) : Prop :=
  MandatedProvisioning mandates zone (visitedCountryOnboardingNaptr c plmns)

/-- Mandatory selection of an SNPN N3IWF for emergency services. -/
@[req "REQ-23003-28.3.2.2.6.4-001"]
def VisitedSnpnEmergencyProvisioned (mandates : Bool) (zone : List Char → Option NaptrSet)
    (c : Mcc) (snpns : List SnpnId) : Prop :=
  MandatedProvisioning mandates zone (visitedSnpnEmergencyNaptr c snpns)

/-- Mandatory selection of an SNPN N3IWF supporting onboarding. -/
@[req "REQ-23003-28.3.2.2.7.2-001"]
def VisitedSnpnOnboardingProvisioned (mandates : Bool) (zone : List Char → Option NaptrSet)
    (c : Mcc) (snpns : List SnpnId) : Prop :=
  MandatedProvisioning mandates zone (visitedSnpnOnboardingNaptr c snpns)

/-- Mandatory N3IWF selection for SNPN: the records of the Visited Country FQDN contain the
FQDNs of the SNPN N3IWFs located in the visited country. -/
@[req "REQ-23003-28.3.2.2.7.1-001"]
def VisitedSnpnProvisioned (mandates : Bool) (zone : List Char → Option NaptrSet)
    (x : SnpnCountry) (n3iwfFqdns : List Labels) : Prop :=
  MandatedProvisioning mandates zone (visitedSnpnNaptr x n3iwfFqdns)

/-- A DNS zone: the answers (replacement fields or N3IWF identifiers) of a query name. -/
abbrev Zone := List Char → List (List Char)

/-- When the UE queries the Visited Country Onboarding FQDN for N3IWF, the response
contains the Operator Identifier based Onboarding FQDN of the PLMNs of the visited country
that can be used for onboarding via N3IWF (`plmns`), in any order. -/
@[req "REQ-23003-28.3.2.2.5.3-002"]
def OnboardingVisitedResponse (zone : Zone) (c : Mcc) (plmns : List PlmnId) : Prop :=
  plmns ≠ [] ∧ ∀ p ∈ plmns, operatorIdOnboardingFqdn p ∈ zone (visitedCountryOnboardingFqdn c)

/-- When the UE selected a PLMN for onboarding and queries the Operator Identifier based
Onboarding FQDN, the response contains the identifier of an N3IWF supporting onboarding
in that PLMN. -/
@[req "REQ-23003-28.3.2.2.5.3-003"]
def OnboardingN3iwfResponse (zone : Zone) (supportsOnboardingIn : PlmnId → List Char → Prop)
    (p : PlmnId) : Prop :=
  ∃ i ∈ zone (operatorIdOnboardingFqdn p), supportsOnboardingIn p i

/-- The same for the SNPN onboarding: query of the Visited Country Onboarding FQDN for SNPN
N3IWF, whose response contains the FQDNs of the SNPNs of the visited country (`snpns`) that
support onboarding, in any order. -/
@[req "REQ-23003-28.3.2.2.7.2-002"]
def SnpnOnboardingVisitedResponse (zone : Zone) (c : Mcc) (snpns : List SnpnId) : Prop :=
  snpns ≠ [] ∧
    ∀ s ∈ snpns, snpnIdOnboardingFqdn ⟨s, c⟩ ∈ zone (visitedSnpnOnboardingFqdn c)

/-- The SNPN selected for onboarding: the response contains the identifier of an N3IWF
supporting onboarding in the SNPN. -/
@[req "REQ-23003-28.3.2.2.7.2-003"]
def SnpnOnboardingN3iwfResponse (zone : Zone)
    (supportsOnboardingIn : SnpnId → List Char → Prop) (x : SnpnCountry) : Prop :=
  ∃ i ∈ zone (snpnIdOnboardingFqdn x), supportsOnboardingIn x.snpn i

/-- A zone built from the NAPTR records satisfies the onboarding response requirement. -/
theorem onboardingVisitedResponse_of_naptr (c : Mcc) (plmns : List PlmnId) (h : plmns ≠ []) :
    OnboardingVisitedResponse (fun q => if q = visitedCountryOnboardingFqdn c then
      (visitedCountryOnboardingNaptr c plmns).replacements else []) c plmns := by
  refine ⟨h, fun p hp => ?_⟩
  simp only [ite_true, visitedCountryOnboardingNaptr, provision_replacements]
  exact List.mem_map_of_mem hp


/-! ## Official examples -/

/-- MCC 345, MNC 12 (as in `Fqdn.lean`). -/
def plmn345_12 : PlmnId := ⟨⟨3, 4, 5⟩, .two 1 2⟩

/-- An SNPN identifier: SNPN MCC `m`, three digit MNC `a b c` and the NID
`<mode digit><10 hexadecimal digits>`. -/
def snpnOf (m : Mcc) (mnc : Mnc) (mode : Fin 16) (v : Nat) (h : v < 2 ^ 40) : SnpnId :=
  ⟨⟨m, mnc⟩, ⟨mode, ⟨v, h⟩⟩⟩

example : String.ofList (operatorIdFqdn plmn345_12) =
    "n3iwf.5gc.mnc012.mcc345.pub.3gppnetwork.org" := by decide

example : String.ofList (taiFqdn16 ⟨plmn345_12, ⟨0x0B21, by decide⟩⟩) =
    "tac-lb21.tac-hb0b.tac.n3iwf.5gc.mnc012.mcc345.pub.3gppnetwork.org" := by decide

example : String.ofList (taiFqdn24 ⟨plmn345_12, ⟨0x0B1A21, by decide⟩⟩) =
    "tac-lb21.tac-mb1a.tac-hb0b.5gstac.n3iwf.5gc.mnc012.mcc345.pub.3gppnetwork.org" := by
  decide

example : String.ofList (visitedCountryFqdn ⟨3, 4, 5⟩) =
    "n3iwf.5gc.mcc345.visited-country.pub.3gppnetwork.org" := by decide

example : String.ofList (visitedCountryEmergencyFqdn ⟨3, 4, 5⟩) =
    "sos.n3iwf.5gc.mcc345.visited-country.pub.3gppnetwork.org" := by decide

example : String.ofList (visitedCountryOnboardingFqdn ⟨3, 4, 5⟩) =
    "onboarding.n3iwf.5gc.mcc345.visited-country.pub.3gppnetwork.org" := by decide

/-- NAPTR records of the Visited Country FQDN for MCC 345 and MNC 012, 013, 014. -/
example :
    let n := visitedCountryNaptr ⟨3, 4, 5⟩
      [⟨⟨3, 4, 5⟩, .three 0 1 2⟩, ⟨⟨3, 4, 5⟩, .three 0 1 3⟩, ⟨⟨3, 4, 5⟩, .three 0 1 4⟩]
    String.ofList n.owner = "n3iwf.5gc.mcc345.visited-country.pub.3gppnetwork.org" ∧
    n.records.map (fun r => (r.order, r.pref, String.ofList r.replacement)) =
      [(100, 999, "n3iwf.5gc.mnc012.mcc345.pub.3gppnetwork.org"),
       (100, 999, "n3iwf.5gc.mnc013.mcc345.pub.3gppnetwork.org"),
       (100, 999, "n3iwf.5gc.mnc014.mcc345.pub.3gppnetwork.org")] := by
  decide

example :
    let n := visitedCountryEmergencyNaptr ⟨3, 4, 5⟩
      [⟨⟨3, 4, 5⟩, .three 0 1 2⟩, ⟨⟨3, 4, 5⟩, .three 0 1 3⟩, ⟨⟨3, 4, 5⟩, .three 0 1 4⟩]
    String.ofList n.owner = "sos.n3iwf.5gc.mcc345.visited-country.pub.3gppnetwork.org" ∧
    n.replacements.map String.ofList =
      ["sos.n3iwf.5gc.mnc012.mcc345.pub.3gppnetwork.org",
       "sos.n3iwf.5gc.mnc013.mcc345.pub.3gppnetwork.org",
       "sos.n3iwf.5gc.mnc014.mcc345.pub.3gppnetwork.org"] := by
  decide

example :
    let n := visitedCountryOnboardingNaptr ⟨3, 4, 5⟩
      [⟨⟨3, 4, 5⟩, .three 0 1 2⟩, ⟨⟨3, 4, 5⟩, .three 0 1 3⟩, ⟨⟨3, 4, 5⟩, .three 0 1 4⟩]
    String.ofList n.owner =
      "onboarding.n3iwf.5gc.mcc345.visited-country.pub.3gppnetwork.org" ∧
    n.replacements.map String.ofList =
      ["onboarding.n3iwf.5gc.mnc012.mcc345.pub.3gppnetwork.org",
       "onboarding.n3iwf.5gc.mnc013.mcc345.pub.3gppnetwork.org",
       "onboarding.n3iwf.5gc.mnc014.mcc345.pub.3gppnetwork.org"] := by
  decide

/-- SNPN Identifier based N3IWF FQDN for MCC 098, SNPN MCC 999, MNC 305 and NID
456789ABCDE. The specification writes the NID in upper case; DNS names are
case-insensitive, so the comparison folds the case. -/
example :
    foldCase (snpnIdFqdn ⟨snpnOf ⟨9, 9, 9⟩ (.three 3 0 5) 4 0x56789ABCDE (by decide),
      ⟨0, 9, 8⟩⟩) =
    foldCase "n3iwf.5gc.snpnid999305456789ABCDE.mcc098.pub.3gppnetwork.org".toList := by
  decide

example :
    foldCase (visitedSnpnFqdn ⟨snpnOf ⟨9, 9, 9⟩ (.three 1 2 3) 4 0x56789ABCDE (by decide),
      ⟨3, 4, 5⟩⟩) =
    foldCase
      "n3iwf.5gc.snpnid999123456789ABCDE.mcc345.visited-country.pub.3gppnetwork.org".toList := by
  decide

example : String.ofList (visitedSnpnOnboardingFqdn ⟨3, 4, 5⟩) =
    "onboarding.n3iwf.snpn-5gc.mcc345.visited-country.pub.3gppnetwork.org" := by decide

example : String.ofList (visitedSnpnEmergencyFqdn ⟨3, 4, 5⟩) =
    "sos.n3iwf.snpn-5gc.mcc345.visited-country.pub.3gppnetwork.org" := by decide

/-- NAPTR records of the Visited Country Emergency SNPN FQDN for MCC 345 (the third
SNPN of the specification example has the NID `234567CDEFG`, which is not hexadecimal; it
is omitted). -/
example :
    let n := visitedSnpnEmergencyNaptr ⟨3, 4, 5⟩
      [snpnOf ⟨9, 9, 9⟩ (.three 0 1 2) 3 0x45678ABCDE (by decide),
       snpnOf ⟨3, 4, 5⟩ (.three 0 1 3) 3 0x45678BCDEF (by decide)]
    n.replacements.map (fun r => String.ofList (foldCase r)) =
      ["sos.n3iwf.5gc.snpnid999012345678abcde.mcc345.pub.3gppnetwork.org",
       "sos.n3iwf.5gc.snpnid345013345678bcdef.mcc345.pub.3gppnetwork.org"] := by
  decide

example :
    let n := visitedSnpnOnboardingNaptr ⟨3, 4, 5⟩
      [snpnOf ⟨9, 9, 9⟩ (.three 1 2 3) 4 0x56789ABCDE (by decide),
       snpnOf ⟨9, 9, 9⟩ (.three 0 1 3) 3 0x45678BCDEF (by decide)]
    n.replacements.map (fun r => String.ofList (foldCase r)) =
      ["onboarding.n3iwf.5gc.snpnid999123456789abcde.mcc345.pub.3gppnetwork.org",
       "onboarding.n3iwf.5gc.snpnid999013345678bcdef.mcc345.pub.3gppnetwork.org"] := by
  decide

def examplePrefix : SlicePrefix := ⟨lit "ssn3iwfprefix-Y", by decide⟩

example : String.ofList (prefixedOperatorIdFqdn examplePrefix ⟨⟨3, 4, 5⟩, .three 1 2 3⟩) =
    "ssn3iwfprefix-Y.n3iwf.5gc.mnc123.mcc345.pub.3gppnetwork.org" := by decide

example : String.ofList (prefixedTaiFqdn16 examplePrefix ⟨plmn345_12, ⟨0x0B21, by decide⟩⟩) =
    "ssn3iwfprefix-Y.tac-lb21.tac-hb0b.tac.n3iwf.5gc.mnc012.mcc345.pub.3gppnetwork.org" := by
  decide

example : String.ofList (prefixedTaiFqdn24 examplePrefix ⟨plmn345_12, ⟨0x0B1A21, by decide⟩⟩) =
    "ssn3iwfprefix-Y.tac-lb21.tac-mb1a.tac-hb0b.5gstac.n3iwf.5gc.mnc012.mcc345.pub.3gppnetwork.org" := by
  decide

example : isDomainName (taiFqdn24 ⟨plmn345_12, ⟨0x0B1A21, by decide⟩⟩) = true := by decide
example : isDomainName (prefixedOperatorIdFqdn examplePrefix plmn345_12) = true := by decide

#guard (operatorId.parseExact? [] true (lit "n3iwf.5gc.mnc012.mcc345.pub.3gppnetwork.org")) =
  some plmn345_12
#guard (operatorId.parseExact? [] true (lit "n3iwf.5gc.mnc012.mcc345.pub.3gppnetwork.com")).isNone
#guard (visited.parseExact? [] false
  (lit "n3iwf.5gc.mcc345.visited-country.pub.3gppnetwork.org")) = some ⟨3, 4, 5⟩
#guard (tai16.parseExact? [] true
  (lit "tac-lb21.tac-hb0B.tac.n3iwf.5gc.mnc012.mcc345.pub.3gppnetwork.org")) =
  some ⟨plmn345_12, ⟨0x0B21, by decide⟩⟩

/-! ## Written-out forms of the N3IWF FQDN formats -/

/-- The Operator Identifier based N3IWF FQDN is
`n3iwf.5gc.mnc<MNC>.mcc<MCC>.pub.3gppnetwork.org`. -/
@[req "REQ-23003-28.3.2.2.2-005"]
theorem operatorIdFqdn_form (p : PlmnId) :
    operatorIdFqdn p = "n3iwf.5gc.".toList ++ p.labels ++ ".pub.3gppnetwork.org".toList := by
  simp [operatorIdFqdn, Fmt.print, operatorId, joinDots, PlmnId.labels, mncLabel, mccLabel, lit]

/-- The `<MNC>` and the `<MCC>` of the Operator Identifier based N3IWF FQDN are 3 digits. -/
@[req "REQ-23003-28.3.2.2.2-007" "REQ-23003-28.3.2.2.2-008" "REQ-23003-28.3.2.2.2-009"]
theorem operatorIdFqdn_digits (p : PlmnId) :
    operatorIdFqdn p = "n3iwf.5gc.".toList ++ ("mnc".toList ++ p.mnc.toChars3 ++ ".mcc".toList ++
      p.mcc.toChars) ++ ".pub.3gppnetwork.org".toList ∧
    p.mnc.toChars3.length = 3 ∧ p.mcc.toChars.length = 3 :=
  ⟨operatorIdFqdn_form p, mnc_toChars3_length _, mcc_toChars_length _⟩

/-- A 2 digit MNC gets one `0` inserted at the left side in the N3IWF FQDN. -/
@[req "REQ-23003-28.3.2.2.2-010"]
theorem operatorIdFqdn_pads_mnc (mcc : Mcc) (d e : Digit) :
    operatorIdFqdn ⟨mcc, .two d e⟩ = "n3iwf.5gc.mnc".toList ++ ['0', d.toChar, e.toChar] ++
      ".mcc".toList ++ mcc.toChars ++ ".pub.3gppnetwork.org".toList := by
  rw [operatorIdFqdn_form]
  simp [PlmnId.labels, Mnc.toChars3, Mnc.padded, digitsToChars,
    show Digit.toChar 0 = '0' from rfl]

/-- The TAI based N3IWF FQDN with a 2 octet TAC is
`tac-lb<lb>.tac-hb<hb>.tac.n3iwf.5gc.mnc<MNC>.mcc<MCC>.pub.3gppnetwork.org`. -/
@[req "REQ-23003-28.3.2.2.3-001"]
theorem taiFqdn16_form (t : PlmnTac 16) :
    taiFqdn16 t = "tac-lb".toList ++ hexFixed 2 (t.tac.val % 256) ++ ".tac-hb".toList ++
      hexFixed 2 (t.tac.val / 256) ++ ".tac.n3iwf.5gc.".toList ++ t.plmn.labels ++
      ".pub.3gppnetwork.org".toList := by
  simp [taiFqdn16, Fmt.print, tai16, joinDots, PlmnId.labels, mncLabel, mccLabel, hexLabel, lit]

/-- The `<MNC>` and `<MCC>` of the PLMN of the N3IWF are encoded on 3 digits. -/
@[req "REQ-23003-28.3.2.2.3-002"]
theorem taiFqdn16_digits (t : PlmnTac 16) :
    t.plmn.mnc.toChars3.length = 3 ∧ t.plmn.mcc.toChars.length = 3 :=
  ⟨mnc_toChars3_length _, mcc_toChars_length _⟩

/-- A 2 digit MNC gets one `0` inserted at the left side. -/
@[req "REQ-23003-28.3.2.2.3-003"]
theorem taiFqdn16_pads_mnc (mcc : Mcc) (d e : Digit) (tac : Fin (2 ^ 16)) :
    taiFqdn16 ⟨⟨mcc, .two d e⟩, tac⟩ = "tac-lb".toList ++ hexFixed 2 (tac.val % 256) ++
      ".tac-hb".toList ++ hexFixed 2 (tac.val / 256) ++ ".tac.n3iwf.5gc.mnc".toList ++
      ['0', d.toChar, e.toChar] ++ ".mcc".toList ++ mcc.toChars ++
      ".pub.3gppnetwork.org".toList := by
  rw [taiFqdn16_form]
  simp [PlmnId.labels, Mnc.toChars3, Mnc.padded, digitsToChars,
    show Digit.toChar 0 = '0' from rfl]

/-- The TAC, the MCC and the MNC identify the Tracking Area Identity. -/
@[req "REQ-23003-28.3.2.2.3-004"]
theorem taiFqdn16_identifies (t u : PlmnTac 16) (hl : t.plmn.mnc.length = u.plmn.mnc.length)
    (h : taiFqdn16 t = taiFqdn16 u) : t = u :=
  taiFqdn16_injective hl h

/-- Each TAC byte is printed on 2 digits, a `0` being inserted at the left side of a byte with
less than 2 significant digits. -/
@[req "REQ-23003-28.3.2.2.3-005"]
theorem taiFqdn16_pads_tac (t : PlmnTac 16) :
    (t.tac.val % 256 < 16 →
      hexFixed 2 (t.tac.val % 256) = '0' :: hexFixed 1 (t.tac.val % 256)) ∧
    (t.tac.val / 256 < 16 →
      hexFixed 2 (t.tac.val / 256) = '0' :: hexFixed 1 (t.tac.val / 256)) :=
  ⟨hexFixed_succ_of_lt 1 _, hexFixed_succ_of_lt 1 _⟩

/-- The 5GS TAI based N3IWF FQDN with a 3 octet TAC is
`tac-lb<lb>.tac-mb<mb>.tac-hb<hb>.5gstac.n3iwf.5gc.mnc<MNC>.mcc<MCC>.pub.3gppnetwork.org`. -/
@[req "REQ-23003-28.3.2.2.3-006"]
theorem taiFqdn24_form (t : PlmnTac 24) :
    taiFqdn24 t = "tac-lb".toList ++ hexFixed 2 (t.tac.val % 256) ++ ".tac-mb".toList ++
      hexFixed 2 (t.tac.val / 256 % 256) ++ ".tac-hb".toList ++ hexFixed 2 (t.tac.val / 65536) ++
      ".5gstac.n3iwf.5gc.".toList ++ t.plmn.labels ++ ".pub.3gppnetwork.org".toList := by
  simp [taiFqdn24, Fmt.print, tai24, joinDots, PlmnId.labels, mncLabel, mccLabel, hexLabel, lit]

/-- The `<MNC>` and `<MCC>` of the PLMN of the N3IWF are encoded on 3 digits. -/
@[req "REQ-23003-28.3.2.2.3-007"]
theorem taiFqdn24_digits (t : PlmnTac 24) :
    t.plmn.mnc.toChars3.length = 3 ∧ t.plmn.mcc.toChars.length = 3 :=
  ⟨mnc_toChars3_length _, mcc_toChars_length _⟩

/-- A 2 digit MNC gets one `0` inserted at the left side. -/
@[req "REQ-23003-28.3.2.2.3-008"]
theorem taiFqdn24_pads_mnc (mcc : Mcc) (d e : Digit) (tac : Fin (2 ^ 24)) :
    taiFqdn24 ⟨⟨mcc, .two d e⟩, tac⟩ = "tac-lb".toList ++ hexFixed 2 (tac.val % 256) ++
      ".tac-mb".toList ++ hexFixed 2 (tac.val / 256 % 256) ++ ".tac-hb".toList ++
      hexFixed 2 (tac.val / 65536) ++ ".5gstac.n3iwf.5gc.mnc".toList ++
      ['0', d.toChar, e.toChar] ++ ".mcc".toList ++ mcc.toChars ++
      ".pub.3gppnetwork.org".toList := by
  rw [taiFqdn24_form]
  simp [PlmnId.labels, Mnc.toChars3, Mnc.padded, digitsToChars,
    show Digit.toChar 0 = '0' from rfl]

/-- The TAC, the MCC and the MNC identify the 5GS Tracking Area Identity. -/
@[req "REQ-23003-28.3.2.2.3-009"]
theorem taiFqdn24_identifies (t u : PlmnTac 24) (hl : t.plmn.mnc.length = u.plmn.mnc.length)
    (h : taiFqdn24 t = taiFqdn24 u) : t = u :=
  taiFqdn24_injective hl h

/-- Each TAC byte is printed on 2 digits, a `0` being inserted at the left side of a byte with
less than 2 significant digits. -/
@[req "REQ-23003-28.3.2.2.3-010"]
theorem taiFqdn24_pads_tac (t : PlmnTac 24) :
    (t.tac.val % 256 < 16 →
      hexFixed 2 (t.tac.val % 256) = '0' :: hexFixed 1 (t.tac.val % 256)) ∧
    (t.tac.val / 256 % 256 < 16 →
      hexFixed 2 (t.tac.val / 256 % 256) = '0' :: hexFixed 1 (t.tac.val / 256 % 256)) ∧
    (t.tac.val / 65536 < 16 →
      hexFixed 2 (t.tac.val / 65536) = '0' :: hexFixed 1 (t.tac.val / 65536)) :=
  ⟨hexFixed_succ_of_lt 1 _, hexFixed_succ_of_lt 1 _, hexFixed_succ_of_lt 1 _⟩

/-- The Visited Country FQDN for N3IWF is
`n3iwf.5gc.mcc<MCC>.visited-country.pub.3gppnetwork.org`. -/
@[req "REQ-23003-28.3.2.2.4.1-001" "REQ-23003-28.3.2.2.4.1-007"]
theorem visitedCountryFqdn_form (c : Mcc) :
    visitedCountryFqdn c = "n3iwf.5gc.mcc".toList ++ c.toChars ++
      ".visited-country.pub.3gppnetwork.org".toList := by
  simp [visitedCountryFqdn, Fmt.print, visited, joinDots, mccLabel, lit]

/-- The Visited Country Emergency N3IWF FQDN is the Visited Country FQDN with the label `sos`
before `n3iwf.5gc`. -/
@[req "REQ-23003-28.3.2.2.4.2-001" "REQ-23003-28.3.2.2.4.2-002"]
theorem visitedCountryEmergencyFqdn_form (c : Mcc) :
    visitedCountryEmergencyFqdn c = "sos.".toList ++ visitedCountryFqdn c ∧
    visitedCountryEmergencyFqdn c = "sos.n3iwf.5gc.mcc".toList ++ c.toChars ++
      ".visited-country.pub.3gppnetwork.org".toList := by
  have h : visitedCountryEmergencyFqdn c = "sos.n3iwf.5gc.mcc".toList ++ c.toChars ++
      ".visited-country.pub.3gppnetwork.org".toList := by
    simp [visitedCountryEmergencyFqdn, Fmt.print, visited, sosPre, joinDots, mccLabel, lit]
  exact ⟨visitedCountryEmergencyFqdn_eq c, h⟩

/-- The onboarding variant adds the label `onboarding` to the Visited Country FQDN. -/
@[req "REQ-23003-28.3.2.2.4.3-001"]
theorem visitedCountryOnboardingFqdn_form (c : Mcc) :
    visitedCountryOnboardingFqdn c =
      "onboarding.n3iwf.5gc.mcc".toList ++ c.toChars ++
      ".visited-country.pub.3gppnetwork.org".toList := by
  simp [visitedCountryOnboardingFqdn, Fmt.print, visited, onboardingPre, joinDots, mccLabel,
    lit]

/-- The SNPN Identifier based N3IWF FQDN is
`n3iwf.5gc.snpnid<SNPNID>.mcc<MCC>.pub.3gppnetwork.org`. -/
@[req "REQ-23003-28.3.2.2.6.1-004"]
theorem snpnIdFqdn_form (x : SnpnCountry) :
    snpnIdFqdn x = "n3iwf.5gc.snpnid".toList ++
      (x.snpn.plmn.mcc.toChars ++ x.snpn.plmn.mnc.toChars3 ++ x.snpn.nid.toChars) ++
      ".mcc".toList ++ x.country.toChars ++ ".pub.3gppnetwork.org".toList := by
  simp [snpnIdFqdn, Fmt.print, snpnId, joinDots, snpnIdLabel, mccLabel, lit]

/-- The Visited Country FQDN for SNPN N3IWF is
`n3iwf.5gc.snpnid<SNPNID>.mcc<MCC>.visited-country.pub.3gppnetwork.org`, where `<SNPNID>` is
the MCC, the MNC and the NID. -/
@[req "REQ-23003-28.3.2.2.6.1-009" "REQ-23003-28.3.2.2.6.1-016"
  "REQ-23003-28.3.2.2.6.1-019"]
theorem visitedSnpnFqdn_form (x : SnpnCountry) :
    visitedSnpnFqdn x = "n3iwf.5gc.snpnid".toList ++
      (x.snpn.plmn.mcc.toChars ++ x.snpn.plmn.mnc.toChars3 ++ x.snpn.nid.toChars) ++
      ".mcc".toList ++ x.country.toChars ++
      ".visited-country.pub.3gppnetwork.org".toList := by
  simp [visitedSnpnFqdn, Fmt.print, visitedSnpn, joinDots, snpnIdLabel, mccLabel, lit]

/-- The Visited Country FQDN for SNPN N3IWF supporting Onboarding is
`onboarding.n3iwf.snpn-5gc.mcc<MCC>.visited-country.pub.3gppnetwork.org`. -/
@[req "REQ-23003-28.3.2.2.6.2-006"]
theorem visitedSnpnOnboardingFqdn_form (c : Mcc) :
    visitedSnpnOnboardingFqdn c = "onboarding.n3iwf.snpn-5gc.mcc".toList ++ c.toChars ++
      ".visited-country.pub.3gppnetwork.org".toList := by
  simp [visitedSnpnOnboardingFqdn, Fmt.print, visitedSnpnLabelled, onboardingPre, joinDots,
    mccLabel, lit]

/-- The Visited Country Emergency SNPN FQDN is
`sos.n3iwf.snpn-5gc.mcc<MCC>.visited-country.pub.3gppnetwork.org`. -/
@[req "REQ-23003-28.3.2.2.6.3-001" "REQ-23003-28.3.2.2.6.3-008"]
theorem visitedSnpnEmergencyFqdn_form (c : Mcc) :
    visitedSnpnEmergencyFqdn c = "sos.n3iwf.snpn-5gc.mcc".toList ++ c.toChars ++
      ".visited-country.pub.3gppnetwork.org".toList := by
  simp [visitedSnpnEmergencyFqdn, Fmt.print, visitedSnpnLabelled, sosPre, joinDots, mccLabel,
    lit]

/-- The emergency replacement field is the SNPN Identifier based N3IWF FQDN with the label
`sos` before `n3iwf.5gc`. -/
@[req "REQ-23003-28.3.2.2.6.4-002"]
theorem snpnIdEmergencyFqdn_form (x : SnpnCountry) :
    snpnIdEmergencyFqdn x = "sos.n3iwf.5gc.snpnid".toList ++
      (x.snpn.plmn.mcc.toChars ++ x.snpn.plmn.mnc.toChars3 ++ x.snpn.nid.toChars) ++
      ".mcc".toList ++ x.country.toChars ++ ".pub.3gppnetwork.org".toList := by
  simp [snpnIdEmergencyFqdn, Fmt.print, snpnId, sosPre, joinDots, snpnIdLabel, mccLabel, lit]

/-- The onboarding replacement field of an SNPN is
`onboarding.n3iwf.5gc.snpnid<SNPNID>.mcc<MCC>.pub.3gppnetwork.org`. -/
@[req "REQ-23003-28.3.2.2.7.2-004"]
theorem snpnIdOnboardingFqdn_form (x : SnpnCountry) :
    snpnIdOnboardingFqdn x = "onboarding.n3iwf.5gc.snpnid".toList ++
      (x.snpn.plmn.mcc.toChars ++ x.snpn.plmn.mnc.toChars3 ++ x.snpn.nid.toChars) ++
      ".mcc".toList ++ x.country.toChars ++ ".pub.3gppnetwork.org".toList := by
  simp [snpnIdOnboardingFqdn, Fmt.print, snpnId, onboardingPre, joinDots, snpnIdLabel, mccLabel,
    lit]

/-- The emergency replacement field is the Operator Identifier based N3IWF FQDN with the label
`sos` before `n3iwf.5gc`. -/
@[req "REQ-23003-28.3.2.2.5.2-002"]
theorem operatorIdEmergencyFqdn_form (p : PlmnId) :
    operatorIdEmergencyFqdn p = "sos.n3iwf.5gc.".toList ++ p.labels ++
      ".pub.3gppnetwork.org".toList := by
  simp [operatorIdEmergencyFqdn, Fmt.print, operatorId, sosPre, joinDots, PlmnId.labels,
    mncLabel, mccLabel, lit]

/-- The onboarding replacement field is
`onboarding.n3iwf.5gc.mnc<MNC>.mcc<MCC>.pub.3gppnetwork.org`. -/
@[req "REQ-23003-28.3.2.2.5.3-004"]
theorem operatorIdOnboardingFqdn_form (p : PlmnId) :
    operatorIdOnboardingFqdn p = "onboarding.n3iwf.5gc.".toList ++ p.labels ++
      ".pub.3gppnetwork.org".toList := by
  simp [operatorIdOnboardingFqdn, Fmt.print, operatorId, onboardingPre, joinDots, PlmnId.labels,
    mncLabel, mccLabel, lit]

/-- The Prefixed Operator Identifier based N3IWF FQDN is the Operator Identifier based one with
`<Prefix>` before `n3iwf.5gc`. -/
@[req "REQ-23003-28.3.2.2.8-001" "REQ-23003-28.3.2.2.8-002"]
theorem prefixedOperatorIdFqdn_form (pfx : SlicePrefix) (p : PlmnId) :
    prefixedOperatorIdFqdn pfx p = pfx.label ++ ".n3iwf.5gc.".toList ++ p.labels ++
      ".pub.3gppnetwork.org".toList := by
  simp [prefixedOperatorIdFqdn, Fmt.print, operatorId, joinDots, PlmnId.labels, mncLabel,
    mccLabel, lit]

/-- The Prefixed TAI based N3IWF FQDN adds `<Prefix>` before the TAC, for a 2 octet and for a
3 octet TAC. -/
@[req "REQ-23003-28.3.2.2.9-001"]
theorem prefixedTaiFqdn_form (pfx : SlicePrefix) (t : PlmnTac 16) (u : PlmnTac 24) :
    prefixedTaiFqdn16 pfx t = pfx.label ++ ".".toList ++ taiFqdn16 t ∧
    prefixedTaiFqdn24 pfx u = pfx.label ++ ".".toList ++ taiFqdn24 u := by
  constructor
  · rw [prefixedTaiFqdn16, tai16.print_prefix _ _ (by simp)]
    simp [joinDots, taiFqdn16]
  · rw [prefixedTaiFqdn24, tai24.print_prefix _ _ (by simp)]
    simp [joinDots, taiFqdn24]

/-- The Prefixed TAI based N3IWF FQDN using a 2 octet TAC. -/
@[req "REQ-23003-28.3.2.2.9-002"]
theorem prefixedTaiFqdn16_form (pfx : SlicePrefix) (t : PlmnTac 16) :
    prefixedTaiFqdn16 pfx t = pfx.label ++ ".tac-lb".toList ++ hexFixed 2 (t.tac.val % 256) ++
      ".tac-hb".toList ++ hexFixed 2 (t.tac.val / 256) ++ ".tac.n3iwf.5gc.".toList ++
      t.plmn.labels ++ ".pub.3gppnetwork.org".toList := by
  simp [prefixedTaiFqdn16, Fmt.print, tai16, joinDots, PlmnId.labels, mncLabel, mccLabel,
    hexLabel, lit]

/-- The 5GS Prefixed TAI based N3IWF FQDN using a 3 octet TAC. -/
@[req "REQ-23003-28.3.2.2.9-003"]
theorem prefixedTaiFqdn24_form (pfx : SlicePrefix) (t : PlmnTac 24) :
    prefixedTaiFqdn24 pfx t = pfx.label ++ ".tac-lb".toList ++ hexFixed 2 (t.tac.val % 256) ++
      ".tac-mb".toList ++ hexFixed 2 (t.tac.val / 256 % 256) ++ ".tac-hb".toList ++
      hexFixed 2 (t.tac.val / 65536) ++ ".5gstac.n3iwf.5gc.".toList ++ t.plmn.labels ++
      ".pub.3gppnetwork.org".toList := by
  simp [prefixedTaiFqdn24, Fmt.print, tai24, joinDots, PlmnId.labels, mncLabel, mccLabel,
    hexLabel, lit]

end N3iwf

end FiveGLean.TS23003.Fqdn5Gc
