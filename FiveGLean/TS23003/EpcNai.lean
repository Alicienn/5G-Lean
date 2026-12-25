/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23003.Basic
import FiveGLean.TS23003.Plmn
import FiveGLean.TS23003.EpcFqdn
import FiveGLean.TS23003.Wlan

/-!
# TS 23.003 clause 19.3 (EPC): Network Access Identifiers

Clauses covered: 19.3.1 (NAI generation), 19.3.2 (Root NAI), 19.3.3 (Decorated NAI),
19.3.4 (Fast Re-authentication NAI), 19.3.5 (Pseudonym), 19.3.6 (Emergency NAI for
Limited Service State), 19.3.7 (Alternative NAI), 19.3.8 (keyname NAI),
19.3.9 (IMSI-based Emergency NAI), 19.3.10 (High Priority Access indication).

An NAI is `username@realm` (IETF RFC 4282). The realms of the EPC are built from the
Home Network Realm/Domain of clause 19.2. Every format has a printer, a parser and a
round-trip theorem, and the official examples of the specification are checked.

Status: formalized. Level target: N3 + N4.
-/

namespace FiveGLean.TS23003.Epc

open FiveGLean.Spec

/-! ## The NAI container -/

/-- An NAI `username@realm` as specified in clause 2.1 of IETF RFC 4282. -/
structure Nai where
  user : List Char
  realm : List Char
  deriving DecidableEq

namespace Nai

/-- The NAI as characters. -/
def toChars (n : Nai) : List Char := n.user ++ '@' :: n.realm

/-- Neither the username nor the realm contains `@`. -/
def Wf (n : Nai) : Prop := (∀ c ∈ n.user, c ≠ '@') ∧ (∀ c ∈ n.realm, c ≠ '@')

/-- Splits at the `@`. -/
def parse? (cs : List Char) : Option Nai :=
  match splitSep '@' cs with
  | [u, r] => some ⟨u, r⟩
  | _ => none

theorem parse?_toChars (n : Nai) (h : n.Wf) : parse? n.toChars = some n := by
  obtain ⟨u, r⟩ := n
  simp only [toChars, parse?, Wf] at *
  rw [splitSep_append '@' u r h.1, splitSep_free '@' r h.2]

theorem toChars_parse? {cs : List Char} {n : Nai} (h : parse? cs = some n) :
    n.toChars = cs := by
  obtain ⟨u, r⟩ := n
  unfold parse? at h
  split at h
  · rename_i a b hs
    cases h
    have := joinSep_splitSep '@' cs
    rw [hs] at this
    simpa [joinSep, toChars] using this
  · cases h

end Nai

/-! ## EAP method and leading digits -/

/-- The EAP method for which the identity is used. -/
inductive EapMethod where
  | aka
  | akaPrime
  deriving DecidableEq

/-- The leading digit of a Root NAI: `0` for EAP-AKA, `6` for EAP-AKA' (clause 19.3.2). -/
def EapMethod.rootDigit : EapMethod → Char
  | .aka => '0'
  | .akaPrime => '6'

/-- The leading digit of a Fast Re-authentication NAI: `4` for EAP-AKA, `8` for EAP-AKA'
(clause 19.3.4). -/
def EapMethod.fastDigit : EapMethod → Char
  | .aka => '4'
  | .akaPrime => '8'

/-- The leading digit of a pseudonym NAI: `2` for EAP-AKA, `7` for EAP-AKA' (clause 19.3.5). -/
def EapMethod.pseudonymDigit : EapMethod → Char
  | .aka => '2'
  | .akaPrime => '7'

/-- The method designated by a Root NAI digit. -/
def EapMethod.ofRootDigit? : Char → Option EapMethod
  | '0' => some .aka
  | '6' => some .akaPrime
  | _ => none

theorem EapMethod.ofRootDigit?_rootDigit (m : EapMethod) : ofRootDigit? m.rootDigit = some m := by
  cases m <;> rfl

/-- The six leading digits are pairwise different: a receiver can tell the kind of
identity and the EAP method from the leading digit. -/
theorem EapMethod.digits_distinct :
    [EapMethod.aka.rootDigit, EapMethod.akaPrime.rootDigit, EapMethod.aka.fastDigit,
     EapMethod.akaPrime.fastDigit, EapMethod.aka.pseudonymDigit,
     EapMethod.akaPrime.pseudonymDigit].Nodup := by decide

/-! ## Realms built from the Home Network Realm/Domain -/

/-- Labels of the realm of a Root NAI (`nai.epc.mnc<MNC>.mcc<MCC>.3gppnetwork.org`) or,
for `sos`, of an IMSI-based Emergency NAI (`sos.nai.epc...`). -/
def naiRealmLabels (sos : Bool) (p : PlmnId) : List Label :=
  sosLabels sos ++ L "nai" :: homeRealm.labels p

/-- The realm of a Root NAI as characters. -/
def naiRealm (sos : Bool) (p : PlmnId) : List Char := joinSep '.' (naiRealmLabels sos p)

theorem naiRealmLabels_wf (sos : Bool) (p : PlmnId) : WellLabelled (naiRealmLabels sos p) := by
  refine ⟨by simp [naiRealmLabels], ?_⟩
  simp only [naiRealmLabels, List.mem_append, List.mem_cons]
  intro l hl
  rcases hl with hl | rfl | hl
  · exact DF_sosLabels sos l hl
  · decide
  · exact (homeRealm.wf p).2 l hl

theorem optSos_nai (b : Bool) (r : List Label) :
    optSos (sosLabels b ++ L "nai" :: r) = (b, L "nai" :: r) :=
  optSos_sosLabels b _ (by intro x hx; simp at hx; subst hx; decide)

/-- Reads a realm of the form `[sos.]nai.epc.mnc<MNC>.mcc<MCC>.3gppnetwork.org`. -/
def parseNaiRealm? (two : Bool) (cs : List Char) : Option (Bool × PlmnId) :=
  match optSos (splitSep '.' cs) with
  | (b, l :: rest) => if isLit "nai" l then (homeRealm.parseL two rest).map (fun p => (b, p)) else none
  | _ => none

theorem parseNaiRealm?_naiRealm (sos : Bool) (p : PlmnId) :
    parseNaiRealm? (decide (p.mnc.length = 2)) (naiRealm sos p) = some (sos, p) := by
  have hw := naiRealmLabels_wf sos p
  have := splitSep_joinSep '.' _ hw.1 hw.2
  have hr := homeRealm.roundtrip p
  unfold parseNaiRealm? naiRealm
  rw [this]
  simp only [naiRealmLabels, optSos_nai, isLit_L, ite_true]
  have h2 : homeRealm.twoDigit p = decide (p.mnc.length = 2) := rfl
  rw [h2] at hr
  simp [hr]

/-! ## Character facts -/

theorem isDnsLabel_noAt {l : Label} (h : isDnsLabel l = true) : ∀ c ∈ l, c ≠ '@' ∧ c ≠ '!' := by
  intro c hc
  unfold isDnsLabel at h
  cases hh : l.head? <;> cases hl : l.getLast? <;> simp [hh, hl] at h
  have := h.1.1.2 c hc
  constructor <;> (intro hc'; subst hc'; simp at this)

theorem mem_joinSep {sep c : Char} {ls : List (List Char)} (h : c ∈ joinSep sep ls) :
    c = sep ∨ ∃ l ∈ ls, c ∈ l := by
  induction ls with
  | nil => simp [joinSep] at h
  | cons l ls ih =>
    cases ls with
    | nil => exact Or.inr ⟨l, by simp, by simpa [joinSep] using h⟩
    | cons m ms =>
      simp only [joinSep, List.mem_append, List.mem_cons] at h
      rcases h with h | h | h
      · exact Or.inr ⟨l, by simp, h⟩
      · exact Or.inl h
      · rcases ih h with h | ⟨x, hx, hc⟩
        · exact Or.inl h
        · exact Or.inr ⟨x, by simp [hx], hc⟩

/-- A realm made of valid DNS labels contains neither `@` nor `!`. -/
theorem noAt_of_VL {ls : List Label} (h : VL ls) : ∀ c ∈ joinSep '.' ls, c ≠ '@' ∧ c ≠ '!' := by
  intro c hc
  rcases mem_joinSep hc with rfl | ⟨l, hl, hcl⟩
  · simp
  · exact isDnsLabel_noAt (h l hl) c hcl

theorem VL_naiRealmLabels (sos : Bool) (p : PlmnId) : VL (naiRealmLabels sos p) := by
  simp only [naiRealmLabels, VL_append, VL_sosLabels, VL_cons, true_and]
  exact ⟨by decide, homeRealm_valid p⟩

theorem naiRealm_noAt (sos : Bool) (p : PlmnId) : ∀ c ∈ naiRealm sos p, c ≠ '@' ∧ c ≠ '!' :=
  noAt_of_VL (VL_naiRealmLabels sos p)

theorem digitsToChars_noAt (ds : List Digit) : ∀ c ∈ digitsToChars ds, c ≠ '@' ∧ c ≠ '!' := by
  intro c hc
  simp only [digitsToChars, List.mem_map] at hc
  obtain ⟨d, _, rfl⟩ := hc
  have : ∀ d : Digit, d.toChar ≠ '@' ∧ d.toChar ≠ '!' := by decide
  exact this d

/-! ## 19.3.2 Root NAI and 19.3.9 IMSI-based Emergency NAI -/

/-- An IMSI-based NAI: the leading digit of the EAP method, the IMSI (PLMN-Id and MSIN)
as username, and the realm `[sos.]nai.epc.mnc<MNC>.mcc<MCC>.3gppnetwork.org`. With
`sos` it is the IMSI-based Emergency NAI of clause 19.3.9. -/
structure RootNai where
  method : EapMethod
  sos : Bool
  plmn : PlmnId
  msin : List Digit
  deriving DecidableEq

namespace RootNai

/-- The IMSI: MCC, MNC and MSIN. -/
def imsi (r : RootNai) : List Digit := r.plmn.digits ++ r.msin

/-- The username `<digit><IMSI>`. -/
def username (r : RootNai) : List Char := r.method.rootDigit :: digitsToChars r.imsi

/-- The Root NAI `0<IMSI>@nai.epc.mnc<MNC>.mcc<MCC>.3gppnetwork.org` (EAP-AKA), `6<IMSI>@...`
(EAP-AKA'), and the emergency variant `0<IMSI>@sos.nai.epc...` of clause 19.3.9. -/
@[req "REQ-23003-19.3.2-001"]
def toNai (r : RootNai) : Nai := ⟨r.username, naiRealm r.sos r.plmn⟩

/-- The IMSI-based Emergency NAI is the Root NAI with the label `sos` put in
front of the realm. -/
@[req "REQ-23003-19.3.9-001"]
theorem toNai_sos (m : EapMethod) (p : PlmnId) (msin : List Digit) :
    (toNai ⟨m, true, p, msin⟩).user = (toNai ⟨m, false, p, msin⟩).user ∧
      (toNai ⟨m, true, p, msin⟩).realm =
        "sos".toList ++ '.' :: (toNai ⟨m, false, p, msin⟩).realm := ⟨rfl, rfl⟩

/-- The realm part is the domain name of clause 19.2 made from the MCC and MNC of
the IMSI, with the label `nai` in front. -/
@[req "REQ-23003-19.3.2-002" "REQ-23003-19.3.2-003" "REQ-23003-19.3.2-004"]
theorem toNai_realm (m : EapMethod) (p : PlmnId) (msin : List Digit) :
    (toNai ⟨m, false, p, msin⟩).realm = "nai".toList ++ '.' :: homeRealm.toChars p := rfl

/-- Reads an IMSI-based NAI. -/
def parse? (two : Bool) (n : Nai) : Option RootNai :=
  match parseNaiRealm? two n.realm, n.user with
  | some (sos, plmn), d :: ds =>
    match EapMethod.ofRootDigit? d, parseDigits ds with
    | some m, some digs =>
      if digs.take plmn.digits.length = plmn.digits then
        some ⟨m, sos, plmn, digs.drop plmn.digits.length⟩
      else none
    | _, _ => none
  | _, _ => none

theorem parse?_toNai (r : RootNai) :
    parse? (decide (r.plmn.mnc.length = 2)) r.toNai = some r := by
  obtain ⟨m, sos, plmn, msin⟩ := r
  simp [parse?, toNai, username, imsi, parseNaiRealm?_naiRealm, EapMethod.ofRootDigit?_rootDigit,
    parseDigits_digitsToChars]

theorem toNai_wf (r : RootNai) : r.toNai.Wf := by
  refine ⟨?_, fun c hc => (naiRealm_noAt _ _ c hc).1⟩
  intro c hc
  simp only [toNai, username, List.mem_cons] at hc
  rcases hc with rfl | hc
  · cases r.method <;> decide
  · exact (digitsToChars_noAt _ c hc).1

/-- The character level round trip of the Root NAI. -/
theorem parse?_toChars (r : RootNai) :
    (Nai.parse? r.toNai.toChars).bind (parse? (decide (r.plmn.mnc.length = 2))) = some r := by
  rw [Nai.parse?_toChars _ r.toNai_wf]
  exact parse?_toNai r

/-- The NAI sent in the Mobile Node Identifier field of PMIPv6 does not include the
digit prepended to the IMSI based username. -/
@[req "REQ-23003-19.3.2-005"]
def pmipNai (r : RootNai) : Nai := ⟨digitsToChars r.imsi, naiRealm r.sos r.plmn⟩

theorem pmipNai_user (r : RootNai) : r.toNai.user = r.method.rootDigit :: r.pmipNai.user := rfl

end RootNai

/-! ## 19.3.3 Decorated NAI -/

/-- A Decorated NAI `realm1!realm2!...!username@otherrealm` (clause 2.7 of IETF RFC 4282):
one decoration (`homerealm!username@otherrealm`) or two
(`visitedrealm!homerealm!username@otherrealm`). -/
structure DecoratedNai where
  decor : List (List Char)
  user : List Char
  realm : List Char
  deriving DecidableEq

namespace DecoratedNai

/-- The decorated NAI as characters. -/
def toChars (d : DecoratedNai) : List Char :=
  joinSep '!' (d.decor ++ [d.user]) ++ '@' :: d.realm

/-- Well-formedness: at least one decoration, no `!` or `@` in a decoration or in the
username, no `@` in the realm. -/
def Wf (d : DecoratedNai) : Prop :=
  d.decor ≠ [] ∧ (∀ x ∈ d.decor ++ [d.user], ∀ c ∈ x, c ≠ '!' ∧ c ≠ '@') ∧
    ∀ c ∈ d.realm, c ≠ '@'

/-- The two forms `homerealm!username@otherrealm` and
`visitedrealm!homerealm!username@otherrealm`: one or two decorations and no empty part. -/
@[req "REQ-23003-19.3.3-001"]
def Conforms (d : DecoratedNai) : Prop :=
  d.Wf ∧ d.decor.length ≤ 2 ∧ (∀ x ∈ d.decor ++ [d.user], x ≠ []) ∧ d.realm ≠ []

/-- Reads a Decorated NAI. -/
def parse? (cs : List Char) : Option DecoratedNai :=
  match Nai.parse? cs with
  | some n =>
    match (splitSep '!' n.user).reverse with
    | u :: dh :: dt => some ⟨(dh :: dt).reverse, u, n.realm⟩
    | _ => none
  | none => none

theorem parse?_toChars (d : DecoratedNai) (h : d.Wf) : parse? d.toChars = some d := by
  obtain ⟨dec, u, r⟩ := d
  obtain ⟨hne, hf, hr⟩ := h
  have hfree : ∀ x ∈ dec ++ [u], ∀ c ∈ x, c ≠ '!' := fun x hx c hc => (hf x hx c hc).1
  have hsplit := splitSep_joinSep '!' (dec ++ [u]) (by simp) hfree
  have hnai : (Nai.mk (joinSep '!' (dec ++ [u])) r).Wf := by
    refine ⟨?_, hr⟩
    intro c hc
    rcases mem_joinSep hc with rfl | ⟨x, hx, hcx⟩
    · decide
    · exact (hf x hx c hcx).2
  have hp := Nai.parse?_toChars _ hnai
  simp only [toChars, Nai.toChars] at hp ⊢
  have hrev : dec.reverse ≠ [] := by simpa using hne
  obtain ⟨a, as, ha⟩ := List.exists_cons_of_ne_nil hrev
  simp only [parse?, hp, hsplit, List.reverse_append, List.reverse_singleton, ha,
    List.cons_append]
  have hd : dec = as.reverse ++ [a] := by
    have := congrArg List.reverse ha; simpa using this
  simp [hd]

end DecoratedNai

/-- The `otherrealm` of a Decorated NAI: the realm built from the PLMN-Id of the selected
PLMN or the domain name of a service provider without PLMN-Id. -/
inductive OtherRealm where
  | plmn (p : PlmnId)
  | domain (d : List Char)

/-- The characters of the other realm. -/
def OtherRealm.chars : OtherRealm → List Char
  | .plmn p => naiRealm false p
  | .domain d => d

/-- Decorated NAI for an IMSI-based permanent username: `homerealm!0<IMSI>@otherrealm`.
When the service provider has a PLMN-Id the steps are those of the Root NAI. -/
def decoratedRoot (r : RootNai) (other : OtherRealm) : DecoratedNai :=
  ⟨[naiRealm false r.plmn], r.username, other.chars⟩

/-- With a service provider that has a PLMN-Id, the realm of the Decorated NAI is the realm
of the Root NAI of that PLMN, and the username is the Root NAI username. -/
@[req "REQ-23003-19.3.3-002"]
theorem decoratedRoot_plmn (r : RootNai) (q : PlmnId) :
    (decoratedRoot r (.plmn q)).realm = (RootNai.toNai ⟨r.method, false, q, r.msin⟩).realm ∧
    (decoratedRoot r (.plmn q)).user = r.toNai.user := ⟨rfl, rfl⟩

/-- Double decoration for a WLAN directly interworking with a service provider of the
EVSP list: `rplmnrealm!homerealm!0<IMSI>@realm.org`. -/
def doubleDecoratedRoot (r : RootNai) (rplmn : PlmnId) (domain : List Char) : DecoratedNai :=
  ⟨[naiRealm false rplmn, naiRealm false r.plmn], r.username, domain⟩

theorem decoratedRoot_wf (r : RootNai) (q : PlmnId) : (decoratedRoot r (.plmn q)).Wf := by
  refine ⟨by simp [decoratedRoot], ?_, fun c hc => (naiRealm_noAt _ _ c hc).1⟩
  intro x hx c hc
  simp only [decoratedRoot, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨(naiRealm_noAt _ _ c hc).2, (naiRealm_noAt _ _ c hc).1⟩
  · simp only [RootNai.username, List.mem_cons] at hc
    rcases hc with rfl | hc
    · cases r.method <;> decide
    · exact ⟨(digitsToChars_noAt _ c hc).2, (digitsToChars_noAt _ c hc).1⟩

/-! ## 19.3.4 Fast Re-authentication NAI and 19.3.5 Pseudonym NAI -/

/-- A NAI, possibly decorated. -/
inductive AnyNai where
  | plain (n : Nai)
  | decorated (d : DecoratedNai)
  deriving DecidableEq

/-- The characters of the NAI. -/
def AnyNai.toChars : AnyNai → List Char
  | .plain n => n.toChars
  | .decorated d => d.toChars

/-- The username part (the part before the `@`, including decorations). -/
def AnyNai.innerUser : AnyNai → List Char
  | .plain n => n.user
  | .decorated d => d.user

/-- The kind of temporary identity returned by the 3GPP AAA server. -/
inductive TempKind where
  | fastReauth
  | pseudonym
  deriving DecidableEq

/-- The digit prepended to the username: `4`/`8` for a fast re-authentication identity
(EAP-AKA/AKA'), `2`/`7` for a pseudonym. -/
def TempKind.digit : TempKind → EapMethod → Char
  | .fastReauth, m => m.fastDigit
  | .pseudonym, m => m.pseudonymDigit

/-- The username portion of a temporary identity: the digit of the method and kind is
prepended. -/
def tempUsername (k : TempKind) (m : EapMethod) (username : List Char) : List Char :=
  k.digit m :: username

/-- The digit prepended is `4` (EAP-AKA) or `8` (EAP-AKA') for a fast
re-authentication identity, `2` or `7` for a pseudonym. -/
@[req "REQ-23003-19.3.4-005" "REQ-23003-19.3.4-006" "REQ-23003-19.3.5-005"
  "REQ-23003-19.3.5-006"]
theorem tempUsername_digits (u : List Char) :
    tempUsername .fastReauth .aka u = '4' :: u ∧
      tempUsername .fastReauth .akaPrime u = '8' :: u ∧
      tempUsername .pseudonym .aka u = '2' :: u ∧
      tempUsername .pseudonym .akaPrime u = '7' :: u := ⟨rfl, rfl, rfl, rfl⟩

/-- What the 3GPP AAA server returns: a bare username or a complete NAI. -/
inductive AaaTempId where
  | username (u : List Char)
  | completeNai (n : Nai)

/-- The username that the UE puts in the NAI. It prepends the digit to a fast
re-authentication identity (examples of clause 19.3.4); a pseudonym already carries its digit
when the server returns it (examples of clause 19.3.5). -/
def TempKind.ueUsername : TempKind → EapMethod → List Char → List Char
  | .fastReauth, m, u => tempUsername .fastReauth m u
  | .pseudonym, _, u => u

/-- The Fast Re-authentication NAI or pseudonym NAI. With a bare username the realm is the
realm of the permanent identity (the Root NAI realm of the HPLMN); with a complete NAI that
NAI is used. If the selected PLMN differs from the HPLMN the username is decorated as in
clause 19.3.3 (the decoration is the realm of the permanent identity). -/
@[req "REQ-23003-19.3.4-002" "REQ-23003-19.3.4-003" "REQ-23003-19.3.4-004"
  "REQ-23003-19.3.3-003" "REQ-23003-19.3.3-004"]
def temporaryNai (k : TempKind) (m : EapMethod) (home selected : PlmnId) : AaaTempId → AnyNai
  | .username u =>
    let user := k.ueUsername m u
    if selected = home then .plain ⟨user, naiRealm false home⟩
    else .decorated ⟨[naiRealm false home], user, naiRealm false selected⟩
  | .completeNai n =>
    let user := k.ueUsername m n.user
    if selected = home then .plain ⟨user, n.realm⟩
    else .decorated ⟨[n.realm], user, naiRealm false selected⟩

/-- The temporary identity that the UE sends, built from what the server returned, takes the
form of a NAI. -/
@[req "REQ-23003-19.3.4-001" "REQ-23003-19.3.5-001"]
def TemporaryNaiConforms (k : TempKind) (m : EapMethod) (home selected : PlmnId)
    (id : AaaTempId) : Prop :=
  FiveGLean.TS23003.Wlan.IsNaiForm (temporaryNai k m home selected id).toChars

/-- A fast re-authentication username is prepended with the digit of the EAP method. -/
theorem temporaryNai_digit (m : EapMethod) (home selected : PlmnId) (id : AaaTempId) :
    ∃ rest, (temporaryNai .fastReauth m home selected id).innerUser = m.fastDigit :: rest := by
  cases id <;> simp only [temporaryNai] <;> split <;> exact ⟨_, rfl⟩

/-- Without decoration and with a bare username, the realm is that of the permanent
identity. -/
theorem temporaryNai_realm (k : TempKind) (m : EapMethod) (home : PlmnId) (u : List Char) :
    temporaryNai k m home home (.username u) =
      .plain ⟨k.ueUsername m u, naiRealm false home⟩ := by
  simp [temporaryNai]

/-- A complete NAI returned by the server keeps its realm. -/
theorem temporaryNai_complete (k : TempKind) (m : EapMethod) (home : PlmnId) (n : Nai) :
    temporaryNai k m home home (.completeNai n) =
      .plain ⟨k.ueUsername m n.user, n.realm⟩ := by
  simp [temporaryNai]

/-- Roaming: the NAI is decorated. -/
theorem temporaryNai_decorated (k : TempKind) (m : EapMethod) {home selected : PlmnId}
    (h : selected ≠ home) (u : List Char) :
    temporaryNai k m home selected (.username u) =
      .decorated ⟨[naiRealm false home], k.ueUsername m u, naiRealm false selected⟩ := by
  simp [temporaryNai, h]

/-- The reserved octet value `FF`. -/
def reservedFF : List (Fin 256) := [255]

/-- The username of a pseudonym follows UTF-8 (the predicate `isUtf8` over octets), except for
the reserved octet value FF, which the UE uses to say that it holds no valid temporary
identity. -/
def PseudonymUsername (isUtf8 : List (Fin 256) → Prop) (b : List (Fin 256)) : Prop :=
  isUtf8 b ∨ b = reservedFF

/-- The pseudonym part follows the UTF-8 transformation format, except for the reserved
octet value `FF`. -/
def PseudonymUsernameUtf8 (b : List (Fin 256)) : Prop :=
  PseudonymUsername
    (fun x => ByteArray.validateUTF8 ⟨(x.map fun o => UInt8.ofNat o.val).toArray⟩ = true) b

/-- The pseudonym part is UTF-8 or else exactly the reserved octet `FF`. -/
@[req "REQ-23003-19.3.5-003"]
theorem pseudonymUsernameUtf8_iff (b : List (Fin 256)) :
    PseudonymUsernameUtf8 b ↔
      ByteArray.validateUTF8 ⟨(b.map fun o => UInt8.ofNat o.val).toArray⟩ = true ∨
        b = [255] := Iff.rfl

/-- The network shall not allocate a temporary identity whose whole username is FF. -/
@[req "REQ-23003-19.3.5-004"]
def NetworkMayAllocate (isUtf8 : List (Fin 256) → Prop) (b : List (Fin 256)) : Prop :=
  PseudonymUsername isUtf8 b ∧ b ≠ reservedFF

theorem NetworkMayAllocate.isUtf8 {isUtf8 : List (Fin 256) → Prop} {b : List (Fin 256)}
    (h : NetworkMayAllocate isUtf8 b) : isUtf8 b := by
  rcases h.1 with h1 | h1
  · exact h1
  · exact absurd h1 h.2

/-! ## 19.3.6 Emergency NAI for Limited Service State -/

/-- Upper-case ASCII character of a hexadecimal digit (the MAC address example of clause
19.3.6 is upper case). -/
def hexUpperChar (d : HexDigit) : Char :=
  if d.val < 10 then Char.ofNat (48 + d.val) else Char.ofNat (55 + d.val)

theorem ofChar?_hexUpperChar : ∀ d : HexDigit, HexDigit.ofChar? (hexUpperChar d) = some d := by
  decide

/-- `n` printed as exactly `w` upper-case hexadecimal digits. -/
def hexUpperFixed (w n : Nat) : List Char := (toFixed 16 w n).map hexUpperChar

theorem parseHexFixed_hexUpperFixed (w n : Nat) (h : n < 16 ^ w) :
    parseHexFixed w (hexUpperFixed w n) = some n := by
  have key : ∀ ds : List HexDigit, parseHex (ds.map hexUpperChar) = some ds := by
    intro ds
    induction ds with
    | nil => rfl
    | cons d ds ih =>
      simp only [parseHex, List.map_cons, List.mapM_cons, ofChar?_hexUpperChar] at ih ⊢
      simp [ih]
  simp [parseHexFixed, hexUpperFixed, key, ofDigitsBE_toFixed, Nat.mod_eq_of_lt h]

/-- The identity of a UE in Limited Service State: an IMEI (15 digits) or a MAC address
(48 bits). -/
inductive LimitedId where
  | imei (d : DigitString 15 15)
  | mac (m : Fin (2 ^ 48))
  deriving DecidableEq

/-- The realm `sos.invalid` (the top level domain `.invalid` is reserved by IETF RFC 2606). -/
def sosInvalid : List Char := "sos.invalid".toList

/-- Prefix `imei` of the username. -/
def imeiPre : List Char := "imei".toList
/-- Prefix `mac` of the username. -/
def macPre : List Char := "mac".toList

namespace LimitedId

/-- `imei<IMEI>@sos.invalid` or `mac<MAC>@sos.invalid` with the MAC address in hexadecimal
without separators. -/
@[req "REQ-23003-19.3.6-001" "REQ-23003-19.3.6-002"]
def toNai : LimitedId → Nai
  | .imei d => ⟨imeiPre ++ d.toChars, sosInvalid⟩
  | .mac m => ⟨macPre ++ hexUpperFixed 12 m.val, sosInvalid⟩

def parse? (n : Nai) : Option LimitedId :=
  if n.realm = sosInvalid then
    match stripPrefix? imeiPre n.user with
    | some r => (DigitString.parse? 15 15 r).map LimitedId.imei
    | none =>
      match stripPrefix? macPre n.user with
      | some r =>
        match parseHexFixed 12 r with
        | some v => if h : v < 2 ^ 48 then some (.mac ⟨v, h⟩) else none
        | none => none
      | none => none
  else none

theorem parse?_toNai (x : LimitedId) : parse? x.toNai = some x := by
  cases x with
  | imei d => simp [parse?, toNai, stripPrefix?_append, DigitString.parse?_toChars]
  | mac m =>
    have h := m.isLt
    have hmac : stripPrefix? imeiPre (macPre ++ hexUpperFixed 12 m.val) = none := by
      simp [stripPrefix?, imeiPre, macPre, List.isPrefixOf]
    simp [parse?, toNai, hmac, stripPrefix?_append,
      parseHexFixed_hexUpperFixed 12 m.val (by simp), h]

end LimitedId

/-! ## 19.3.7 Alternative NAI -/

/-- A username derived from an IMSI: the IMSI digits, optionally with the leading digit of an
EAP method. -/
def ImsiDerived (u : List Char) : Prop :=
  ∃ ds : List Digit, (5 ≤ ds.length ∧ ds.length ≤ 15) ∧
    (u = digitsToChars ds ∨ ∃ m : EapMethod, u = m.rootDigit :: digitsToChars ds)

/-- The realm of the Alternative NAI. -/
def unreachableRealm : List Char := "unreachable.3gppnetwork.org".toList

/-- The Alternative NAI `<any_non_null_string>@unreachable.3gppnetwork.org`. -/
@[req "REQ-23003-19.3.7-004"]
structure AlternativeNai where
  user : List Char
  nonNull : user ≠ []
  noAt : ∀ c ∈ user, c ≠ '@'

namespace AlternativeNai

def toNai (a : AlternativeNai) : Nai := ⟨a.user, unreachableRealm⟩

/-- The result is `<username>@unreachable.3gppnetwork.org`. -/
@[req "REQ-23003-19.3.7-005" "REQ-23003-19.3.7-006"]
theorem toNai_form (a : AlternativeNai) :
    a.toNai.user = a.user ∧ a.toNai.realm = "unreachable.3gppnetwork.org".toList := ⟨rfl, rfl⟩

/-- The Alternative NAI shall contain a username part which is not derived from the IMSI. -/
@[req "REQ-23003-19.3.7-003"]
def Valid (a : AlternativeNai) : Prop := ¬ ImsiDerived a.user

/-- The Alternative NAI takes the form of a NAI. -/
@[req "REQ-23003-19.3.7-001"]
def Conforms (a : AlternativeNai) : Prop := FiveGLean.TS23003.Wlan.IsNaiForm a.toNai.toChars

def parse? (n : Nai) : Option AlternativeNai :=
  if h : n.realm = unreachableRealm ∧ n.user ≠ [] ∧ ∀ c ∈ n.user, c ≠ '@' then
    some ⟨n.user, h.2.1, h.2.2⟩
  else none

theorem parse?_toNai (a : AlternativeNai) : parse? a.toNai = some a := by
  obtain ⟨u, h1, h2⟩ := a
  unfold parse? toNai
  split
  · rfl
  · rename_i h; exact absurd ⟨rfl, h1, h2⟩ h

end AlternativeNai

theorem head?_joinSep (sep : Char) (a : Char) (l : List Char) (ls : List (List Char)) :
    (joinSep sep ((a :: l) :: ls)).head? = some a := by
  cases ls <;> simp [joinSep]

/-- Realms an AAA infrastructure can route to: the NAI realms of a set of PLMNs. -/
def AaaRoutable (served : List (List Char)) (realm : List Char) : Prop := realm ∈ served

/-- The Alternative NAI shall not be routable from any AAA server: its realm is not the
realm of any PLMN (all those begin with `nai.` or `sos.nai.`). -/
@[req "REQ-23003-19.3.7-002"]
theorem alternativeNai_not_routable (plmns : List PlmnId) (sos : Bool) :
    ¬ AaaRoutable (plmns.map (naiRealm sos)) unreachableRealm := by
  intro h
  simp only [AaaRoutable, List.mem_map] at h
  obtain ⟨p, _, hp⟩ := h
  have h1 : (naiRealm sos p).head? = some 'u' := by
    rw [hp]; rfl
  cases sos
  · have : (naiRealm false p).head? = some 'n' :=
      head?_joinSep '.' 'n' ['a', 'i'] _
    rw [this] at h1; cases h1
  · have : (naiRealm true p).head? = some 's' :=
      head?_joinSep '.' 's' ['o', 's'] _
    rw [this] at h1; cases h1

/-! ## 19.3.8 Keyname NAI -/

/-- The realm of a keyname NAI. -/
inductive KeynameRealm where
  /-- ER server in the 3GPP AAA Server: the realm of the Root NAI of the UE. -/
  | aaaServer (p : PlmnId)
  /-- ER server in the TWAP or in the 3GPP AAA Proxy: the realm discovered by the UE in the
  non-3GPP access network. -/
  | discovered (realm : List Char)

/-- The keyname NAI: the username is the EMSK name (IETF RFC 6696). -/
@[req "REQ-23003-19.3.8-002" "REQ-23003-19.3.8-003"]
def keynameNai (emskName : List Char) : KeynameRealm → Nai
  | .aaaServer p => ⟨emskName, naiRealm false p⟩
  | .discovered r => ⟨emskName, r⟩

/-- The keyname NAI takes the form of an NAI, `username@realm`. -/
@[req "REQ-23003-19.3.8-001"]
def KeynameNaiConforms (emskName : List Char) (r : KeynameRealm) : Prop :=
  FiveGLean.TS23003.Wlan.IsNaiForm (keynameNai emskName r).toChars

theorem keynameNai_aaaServer (r : RootNai) (hr : r.sos = false) (e : List Char) :
    (keynameNai e (.aaaServer r.plmn)).realm = r.toNai.realm := by
  simp [keynameNai, RootNai.toNai, hr]

/-! ## 19.3.10 High Priority Access indication -/

/-- The suffix `#hpa`. -/
def hpaSuffix : List Char := "#hpa".toList

/-- Appends `#hpa` to the username part of the NAI. -/
def Nai.withHpa (n : Nai) : Nai := ⟨n.user ++ hpaSuffix, n.realm⟩

/-- When the UE is configured to use AC11 to AC15 in the selected PLMN and is configured to
apply NAI decoration for MPS, the username part is appended with `#hpa`. -/
def hpaNai (ac11to15 mpsDecoration : Bool) (n : Nai) : Nai :=
  if ac11to15 && mpsDecoration then n.withHpa else n

/-- With both configurations, `#hpa` is appended to the username part, the realm
part being unchanged. -/
@[req "REQ-23003-19.3.10-001"]
theorem hpaNai_appends (n : Nai) :
    (hpaNai true true n).user = n.user ++ "#hpa".toList ∧
      (hpaNai true true n).realm = n.realm := ⟨rfl, rfl⟩

theorem hpaNai_realm (a b : Bool) (n : Nai) : (hpaNai a b n).realm = n.realm := by
  unfold hpaNai; split <;> rfl

theorem hpaNai_user (n : Nai) : (hpaNai true true n).user = n.user ++ hpaSuffix := rfl

theorem hpaNai_off (a b : Bool) (h : (a && b) = false) (n : Nai) : hpaNai a b n = n := by
  simp [hpaNai, h]

/-! ## 19.3.1 Which NAI is generated -/

/-- The kind of attach performed by the UE. -/
inductive AttachKind where
  | nonEmergency
  | emergencyWithImsi
  | emergencyWithoutImsi
  deriving DecidableEq

/-- What the NAI is based on. -/
inductive NaiBasis where
  | imsi
  | imei
  | imsiEmergency
  deriving DecidableEq

/-- The NAI generated by the UE: based on the IMSI for a non-emergency attach, on the IMEI
for an emergency attach when no IMSI is available (clause 19.3.6), and an Emergency NAI based
on the IMSI when an IMSI is available (clause 19.3.9). -/
@[req "REQ-23003-19.3.1-001" "REQ-23003-19.3.1-002" "REQ-23003-19.3.1-003"
  "REQ-23003-19.3.1-004"]
def ueNaiBasis : AttachKind → NaiBasis
  | .nonEmergency => .imsi
  | .emergencyWithoutImsi => .imei
  | .emergencyWithImsi => .imsiEmergency

/-- If the IMSI is not authenticated by the network, the network requests the IMEI and
constructs the NAI based on the IMEI. -/
@[req "REQ-23003-19.3.1-005"]
def networkNaiBasis (imsiAuthenticated : Bool) (b : NaiBasis) : NaiBasis :=
  if b = .imsiEmergency ∧ imsiAuthenticated = false then .imei else b

theorem networkNaiBasis_unauthenticated :
    networkNaiBasis false (ueNaiBasis .emergencyWithImsi) = .imei := by decide

theorem networkNaiBasis_authenticated (b : NaiBasis) : networkNaiBasis true b = b := by
  simp [networkNaiBasis]

/-! ## Official examples -/

private def imsiEx : List Digit := [2, 3, 4, 1, 5, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9]
private def plmn234_15 : PlmnId := ⟨⟨2, 3, 4⟩, .two 1 5⟩
private def plmn610_71 : PlmnId := ⟨⟨6, 1, 0⟩, .two 7 1⟩
private def msinEx : List Digit := [0, 9, 9, 9, 9, 9, 9, 9, 9, 9]

/-- IMSI 234150999999999: MCC 234, MNC 15, MSIN 0999999999. -/
example : (RootNai.mk .aka false plmn234_15 msinEx).imsi = imsiEx := by decide

/-- Clause 19.3.2: Root NAI for EAP-AKA. -/
example : String.ofList (RootNai.mk .aka false plmn234_15 msinEx).toNai.toChars =
    "0234150999999999@nai.epc.mnc015.mcc234.3gppnetwork.org" := by decide

/-- Clause 19.3.2: Root NAI for EAP-AKA'. -/
example : String.ofList (RootNai.mk .akaPrime false plmn234_15 msinEx).toNai.toChars =
    "6234150999999999@nai.epc.mnc015.mcc234.3gppnetwork.org" := by decide

/-- Clause 19.3.2: the NAI in the PMIPv6 Mobile Node Identifier has no leading digit. -/
example : String.ofList (RootNai.mk .aka false plmn234_15 msinEx).pmipNai.toChars =
    "234150999999999@nai.epc.mnc015.mcc234.3gppnetwork.org" := by decide

/-- Clause 19.3.9: IMSI-based Emergency NAI. -/
example : String.ofList (RootNai.mk .aka true plmn234_15 msinEx).toNai.toChars =
    "0234150999999999@sos.nai.epc.mnc015.mcc234.3gppnetwork.org" := by decide

example : String.ofList (RootNai.mk .akaPrime true plmn234_15 msinEx).toNai.toChars =
    "6234150999999999@sos.nai.epc.mnc015.mcc234.3gppnetwork.org" := by decide

/-- Clause 19.3.3: Decorated NAI, service provider with a PLMN-Id (selected PLMN 610/71). -/
example : String.ofList (decoratedRoot (RootNai.mk .aka false plmn234_15 msinEx)
    (.plmn plmn610_71)).toChars =
    "nai.epc.mnc015.mcc234.3gppnetwork.org!0234150999999999@nai.epc.mnc071.mcc610.3gppnetwork.org" := by
  decide

example : String.ofList (decoratedRoot (RootNai.mk .akaPrime false plmn234_15 msinEx)
    (.plmn plmn610_71)).toChars =
    "nai.epc.mnc015.mcc234.3gppnetwork.org!6234150999999999@nai.epc.mnc071.mcc610.3gppnetwork.org" := by
  decide

/-- Clause 19.3.3: service provider without PLMN-Id (`realm.org`). -/
example : String.ofList (decoratedRoot (RootNai.mk .aka false plmn234_15 msinEx)
    (.domain "realm.org".toList)).toChars =
    "nai.epc.mnc015.mcc234.3gppnetwork.org!0234150999999999@realm.org" := by decide

/-- Clause 19.3.3: double decoration (RPLMN 610/71, home PLMN 234/15, `realm.org`). -/
example : String.ofList (doubleDecoratedRoot (RootNai.mk .aka false plmn234_15 msinEx)
    plmn610_71 "realm.org".toList).toChars =
    "nai.epc.mnc071.mcc610.3gppnetwork.org!nai.epc.mnc015.mcc234.3gppnetwork.org!0234150999999999@realm.org" := by
  decide

/-- Clause 19.3.4, example 1. -/
example : String.ofList (temporaryNai .fastReauth .aka plmn234_15 plmn234_15
    (.username "358405627015".toList)).toChars =
    "4358405627015@nai.epc.mnc015.mcc234.3gppnetwork.org" := by decide

/-- Clause 19.3.4, example 2. -/
example : String.ofList (temporaryNai .fastReauth .akaPrime plmn234_15 plmn234_15
    (.completeNai ⟨"358405627015".toList, "aaa1.nai.epc.mnc015.mcc234.3gppnetwork.org".toList⟩)).toChars =
    "8358405627015@aaa1.nai.epc.mnc015.mcc234.3gppnetwork.org" := by decide

/-- Clause 19.3.4, example 3. -/
example : String.ofList (temporaryNai .fastReauth .aka plmn234_15 plmn610_71
    (.username "358405627015".toList)).toChars =
    "nai.epc.mnc015.mcc234.3gppnetwork.org!4358405627015@nai.epc.mnc071.mcc610.3gppnetwork.org" := by
  decide

/-- Clause 19.3.5, examples 1 to 4. -/
example : String.ofList (temporaryNai .pseudonym .aka plmn234_15 plmn234_15
    (.username "258405627015".toList)).toChars =
    "258405627015@nai.epc.mnc015.mcc234.3gppnetwork.org" := by decide

example : String.ofList (temporaryNai .pseudonym .akaPrime plmn234_15 plmn234_15
    (.username "758405627015".toList)).toChars =
    "758405627015@nai.epc.mnc015.mcc234.3gppnetwork.org" := by decide

example : String.ofList (temporaryNai .pseudonym .aka plmn234_15 plmn610_71
    (.username "258405627015".toList)).toChars =
    "nai.epc.mnc015.mcc234.3gppnetwork.org!258405627015@nai.epc.mnc071.mcc610.3gppnetwork.org" := by
  decide

example : String.ofList (temporaryNai .pseudonym .akaPrime plmn234_15 plmn610_71
    (.username "758405627015".toList)).toChars =
    "nai.epc.mnc015.mcc234.3gppnetwork.org!758405627015@nai.epc.mnc071.mcc610.3gppnetwork.org" := by
  decide

/-- Clause 19.3.6: IMEI 219551288888888 and MAC 44-45-53-54-00-AB. -/
example : String.ofList (LimitedId.imei ⟨[2,1,9,5,5,1,2,8,8,8,8,8,8,8,8], by decide⟩).toNai.toChars =
    "imei219551288888888@sos.invalid" := by decide

example : String.ofList (LimitedId.mac ⟨0x4445535400AB, by decide⟩).toNai.toChars =
    "mac4445535400AB@sos.invalid" := by decide

/-- Clause 19.3.7. -/
example : String.ofList (AlternativeNai.toNai ⟨"anyuser".toList, by decide, by decide⟩).toChars =
    "anyuser@unreachable.3gppnetwork.org" := by decide

/-- Clause 19.3.8: keyname NAI in the 3GPP AAA server realm. -/
example : String.ofList (keynameNai "0123456789abcdef".toList (.aaaServer plmn234_15)).toChars =
    "0123456789abcdef@nai.epc.mnc015.mcc234.3gppnetwork.org" := by decide

/-- Clause 19.3.10: `6234150999999999#hpa@nai.epc.mnc015.mcc234.3gppnetwork.org`. -/
example : String.ofList (hpaNai true true
    (RootNai.mk .akaPrime false plmn234_15 msinEx).toNai).toChars =
    "6234150999999999#hpa@nai.epc.mnc015.mcc234.3gppnetwork.org" := by decide

-- Parsing examples.
#guard (Nai.parse? "0234150999999999@nai.epc.mnc015.mcc234.3gppnetwork.org".toList).bind
  (RootNai.parse? true) = some (RootNai.mk .aka false plmn234_15 msinEx)
#guard (Nai.parse? "6234150999999999@sos.nai.epc.mnc015.mcc234.3gppnetwork.org".toList).bind
  (RootNai.parse? true) = some (RootNai.mk .akaPrime true plmn234_15 msinEx)
#guard (DecoratedNai.parse?
  "nai.epc.mnc015.mcc234.3gppnetwork.org!0234150999999999@realm.org".toList).isSome
#guard (Nai.parse? "imei219551288888888@sos.invalid".toList).bind LimitedId.parse? ==
  some (LimitedId.imei ⟨[2,1,9,5,5,1,2,8,8,8,8,8,8,8,8], by decide⟩)

end FiveGLean.TS23003.Epc
