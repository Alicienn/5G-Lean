/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23003.Basic
import FiveGLean.TS23003.Plmn
import FiveGLean.TS23003.Wlan

/-!
# TS 23.003 clauses 15 to 18: MBMS, GAA, GAN and IMS service continuity

* Clause 15: MBMS. TMGI (15.2), MBMS Service Area Identities (15.3), the home
  network realm for MBMS roaming (15.4) and the Service Announcement FQDN (15.5).
* Clause 16: Generic Authentication Architecture. The BSF address derived from
  the IMSI (USIM) or from the IMPI (ISIM) (16.2).
* Clause 17: Generic Access Network. Home network realm, Full and Fast
  Re-authentication NAIs (17.2), home network domain name and the provisioning
  GANC-SEGW and GANC FQDNs (17.3).
* Clause 18: IMS service continuity numbers. C-MSISDN and A-MSISDN (18.7, 18.9).

The `3gppnetwork.org` machinery (`realmChars`, `parseRealm?`, `splitDots`, the
label rules of RFC 1035 / RFC 1123) comes from `FiveGLean.TS23003.Wlan`.

Status: formalized. Level target: N3 + N4.
-/

namespace FiveGLean.TS23003.Legacy

open FiveGLean.Spec FiveGLean.TS23003.Wlan

/-! ## Clause 15.2: TMGI -/

/-- Temporary Mobile Group Identity: the MBMS Service ID (three octets, six
hexadecimal digits `000000..FFFFFF`), the MCC of the BM-SC and the MNC of the
PLMN of the BM-SC. -/
structure Tmgi where
  serviceId : Fin (2 ^ 24)
  plmn : PlmnId
  deriving DecidableEq, Repr

namespace Tmgi

/-- The TMGI as six hexadecimal digits, three MCC digits and two or three MNC
digits. -/
def toChars (t : Tmgi) : List Char :=
  hexFixed 6 t.serviceId.val ++ (t.plmn.mcc.toChars ++ t.plmn.mnc.toChars)

/-- Reads a TMGI (the MNC length follows from the total length). -/
def parse? (cs : List Char) : Option Tmgi := do
  let sid ← parseHexFixed 6 (cs.take 6)
  let mcc ← Mcc.parse? ((cs.drop 6).take 3)
  let mnc ← Mnc.parse? ((cs.drop 6).drop 3)
  if h : sid < 2 ^ 24 then some ⟨⟨sid, h⟩, ⟨mcc, mnc⟩⟩ else none

theorem mcc_toChars_length (m : Mcc) : m.toChars.length = 3 := by
  simp [Mcc.toChars, digitsToChars_length, Mcc.digits]

theorem parse?_toChars (t : Tmgi) : parse? t.toChars = some t := by
  obtain ⟨⟨sid, hs⟩, ⟨mcc, mnc⟩⟩ := t
  have hs' : sid < 16 ^ 6 := hs
  have hm : mcc.toChars.length = 3 := mcc_toChars_length mcc
  unfold parse? toChars
  simp only [List.take_left' (hexFixed_length 6 sid), List.drop_left' (hexFixed_length 6 sid),
    List.take_left' hm, List.drop_left' hm, parseHexFixed_hexFixed 6 sid hs',
    Mcc.parse?_toChars, Mnc.parse?_toChars]
  simp [hs]

/-- A TMGI with MCC 901 and MNC 56 identifies neither a country nor a PLMN and
is used only for Receive Only Mode services. -/
def ReceiveOnly (t : Tmgi) : Prop := t.plmn = ⟨⟨9, 0, 1⟩, .two 5 6⟩

/-- A TMGI identifies the PLMN of its BM-SC unless it is a Receive Only Mode
TMGI. -/
def IdentifiesPlmn (t : Tmgi) : Prop := ¬ t.ReceiveOnly

/-- Printing is injective: the TMGI identifies the bearer service within the
PLMN. -/
theorem toChars_injective : Function.Injective toChars := by
  intro a b h
  have := parse?_toChars a
  rw [h, parse?_toChars] at this
  exact (Option.some.inj this).symm

example : String.ofList (Tmgi.toChars ⟨⟨0xABCDEF, by decide⟩, ⟨⟨2, 3, 4⟩, .two 1 5⟩⟩) =
    "abcdef23415" := by decide

example : ReceiveOnly ⟨⟨0, by decide⟩, ⟨⟨9, 0, 1⟩, .two 5 6⟩⟩ := rfl

end Tmgi

/-! ## Clause 15.3: MBMS Service Area Identity -/

/-- An MBMS SAI: a decimal number between 0 and 65 535 inclusive. -/
@[req "REQ-23003-15.3-004"]
abbrev Sai := Fin 65536

/-- The SAI value 0 denotes the whole PLMN as the MBMS Service Area. -/
def Sai.wholePlmn : Sai := 0

/-- The SAI as five decimal digits (fixed width display). -/
def Sai.toChars (s : Sai) : List Char := decFixed 5 s.val

/-- Reads five decimal digits as an SAI. -/
def Sai.parse? (cs : List Char) : Option Sai :=
  match parseDecFixed 5 cs with
  | some n => if h : n < 65536 then some ⟨n, h⟩ else none
  | none => none

theorem Sai.parse?_toChars (s : Sai) : Sai.parse? s.toChars = some s := by
  obtain ⟨n, hn⟩ := s
  have : n < 10 ^ 5 := Nat.lt_of_lt_of_le hn (by decide)
  simp [Sai.parse?, Sai.toChars, parseDecFixed_decFixed 5 n this, hn]

/-- An MBMS Service Area comprises one or more MBMS SAIs and in any case at most
256 distinct SAIs. -/
@[req "REQ-23003-15.3-001"]
structure ServiceArea where
  sais : List Sai
  nonempty : sais ≠ []
  nodup : sais.Nodup
  le256 : sais.length ≤ 256

/-- The cells of a PLMN with their MBMS SAIs. A cell may belong to several MBMS
Service Areas and therefore carry several SAIs. The location (LA/RA/SA) of a cell
is carried along only to state that SAIs do not depend on it. -/
structure SaiAllocation (Cell Loc : Type) where
  cells : List Cell
  location : Cell → Loc
  saisOf : Cell → List Sai
  capable : Cell → Prop

namespace SaiAllocation

variable {Cell Loc : Type}

/-- The group of cells identified by an SAI within the PLMN. -/
@[req "REQ-23003-15.3-002"]
def groupOf (a : SaiAllocation Cell Loc) (s : Sai) : Cell → Prop :=
  fun c => c ∈ a.cells ∧ s ∈ a.saisOf c

/-- The group of cells of an SAI is independent of the Location, Routing or
Service Area of the cells. -/
theorem groupOf_location_irrelevant (a : SaiAllocation Cell Loc) (loc' : Cell → Loc) (s : Sai) :
    groupOf { a with location := loc' } s = groupOf a s := rfl

/-- A cell can belong to several MBMS Service Areas: it is addressable by each
of its SAIs. -/
theorem addressable_by_each (a : SaiAllocation Cell Loc) (c : Cell) (hc : c ∈ a.cells) :
    ∀ s ∈ a.saisOf c, a.groupOf s c := fun _ hs => ⟨hc, hs⟩

/-- The MBMS Service Area defined by a list of SAIs and the cells reachable by
the receiving RNC/BSS/MCE: SAI 0 covers all reachable cells; any other SAI
covers the cells of its group. -/
def covers (a : SaiAllocation Cell Loc) (reachable : Cell → Prop) (sa : List Sai) : Cell → Prop :=
  fun c => reachable c ∧ (Sai.wholePlmn ∈ sa ∨ ∃ s ∈ sa, a.groupOf s c)

/-- With the value 0 in the Service Area, its cells are all the cells that the
receiving RNC/BSS/MCE reaches. -/
@[req "REQ-23003-15.3-005"]
theorem covers_zero (a : SaiAllocation Cell Loc) (reachable : Cell → Prop) (sa : List Sai)
    (h : (0 : Sai) ∈ sa) (c : Cell) : a.covers reachable sa c ↔ reachable c := by
  simp [covers, Sai.wholePlmn, h]

/-- SAI 0 indicates that all cells reachable by the receiving node belong to the
MBMS Service Area. -/
theorem covers_of_wholePlmn (a : SaiAllocation Cell Loc) (reachable : Cell → Prop)
    (sa : List Sai) (h : Sai.wholePlmn ∈ sa) (c : Cell) (hc : reachable c) :
    a.covers reachable sa c := ⟨hc, Or.inl h⟩

/-- With the exception of SAI 0, the SAIs of a cell are defined such that all
the corresponding cells are MBMS capable. (Uniqueness within a PLMN is the fact
that `saisOf` is a function of the PLMN allocation: one SAI value names one
group of cells; the same value in another PLMN names another group.) -/
def Valid (a : SaiAllocation Cell Loc) : Prop :=
  ∀ s : Sai, s ≠ Sai.wholePlmn → ∀ c, a.groupOf s c → a.capable c

theorem Valid.capable_of_covers {a : SaiAllocation Cell Loc} (h : a.Valid)
    {s : Sai} (hs : s ≠ Sai.wholePlmn) {c : Cell} (hc : a.groupOf s c) : a.capable c :=
  h s hs c hc

end SaiAllocation

/-- The SAIs of one PLMN, each with the cells it names. With the exception of SAI 0, an
SAI is unique in the PLMN and all the cells that it names are MBMS capable. -/
@[req "REQ-23003-15.3-006"]
def SaiPlanValid {Cell : Type} (plan : List (Sai × List Cell)) (capable : Cell → Prop) : Prop :=
  ((plan.map Prod.fst).filter (· ≠ Sai.wholePlmn)).Nodup ∧
    ∀ e ∈ plan, e.1 ≠ Sai.wholePlmn → ∀ c ∈ e.2, capable c

/-! ## Clause 15.4: home network realm for MBMS roaming -/

/-- Step 1: first 5 or 6 digits of the IMSI, split into MCC and MNC, with a
leading zero added to a two digit MNC. -/
def mbmsStep1 (i : Imsi) : List Digit × List Digit := derivStep1 i

/-- Step 1 gives the MCC and the MNC of the IMSI, a two digit MNC with a zero
at the beginning. -/
@[req "REQ-23003-15.4-005"]
theorem mbmsStep1_digits (i : Imsi) :
    mbmsStep1 i = (i.plmn.mcc.digits, i.plmn.mnc.padded) := rfl

/-- Step 2: `mnc<MNC>.mcc<MCC>.3gppnetwork.org`. -/
def mbmsStep2 (p : PlmnId) : List Char := mncMccDomain false p

/-- Step 2 gives the realm name `mnc<MNC>.mcc<MCC>.3gppnetwork.org`. -/
@[req "REQ-23003-15.4-006"]
theorem mbmsStep2_form (p : PlmnId) :
    mbmsStep2 p = "mnc".toList ++ p.mnc.toChars3 ++ ".mcc".toList ++ p.mcc.toChars ++
      ".3gppnetwork.org".toList := rfl

/-- Step 3: the label `mbms.` is added at the beginning. -/
@[req "REQ-23003-15.4-007"]
def mbmsStep3 (d : List Char) : List Char := addLabel "mbms".toList d

/-- The home network realm derived by the BM-SC of the visited network during
MBMS service activation in the roaming scenario. -/
@[req "REQ-23003-15.4-004"]
def mbmsHomeRealm (i : Imsi) : List Char := mbmsStep3 (mbmsStep2 i.plmn)

theorem mbmsHomeRealm_eq (i : Imsi) : mbmsHomeRealm i = realmChars "mbms".toList false i.plmn := rfl

/-- Reads the MBMS home network realm. -/
def parseMbmsHomeRealm? (isTwo : Bool) (cs : List Char) : Option PlmnId :=
  parseRealm? "mbms".toList false isTwo cs

theorem parseMbmsHomeRealm?_mbmsHomeRealm (i : Imsi) :
    parseMbmsHomeRealm? (decide (i.plmn.mnc.length = 2)) (mbmsHomeRealm i) = some i.plmn :=
  parseRealm?_realmChars _ _ _

/-- The realm is an Internet domain name (RFC 1035, RFC 1123). -/
@[req "REQ-23003-15.4-001"]
theorem mbmsHomeRealm_isDomain (i : Imsi) : IsDomain (mbmsHomeRealm i) :=
  realmChars_isDomain (by decide) (by decide) false i.plmn

/-- Each label consists of letters, digits and hyphens (RFC 1035). -/
@[req "REQ-23003-15.4-002"]
theorem mbmsHomeRealm_alphabet (i : Imsi) : ∀ l ∈ splitDots (mbmsHomeRealm i), LabelAlphabet l :=
  (mbmsHomeRealm_isDomain i).alphabet

/-- Each label begins and ends with a letter or a digit (RFC 1123). -/
@[req "REQ-23003-15.4-003"]
theorem mbmsHomeRealm_bounds (i : Imsi) : ∀ l ∈ splitDots (mbmsHomeRealm i), LabelBounds l :=
  (mbmsHomeRealm_isDomain i).bounds

/-- Official example: `mbms.mnc015.mcc234.3gppnetwork.org`. -/
example : String.ofList (mbmsHomeRealm exampleImsi) = "mbms.mnc015.mcc234.3gppnetwork.org" := by
  decide

/-! ## Clause 15.5: Service Announcement FQDN -/

/-- `mbmsbs.mnc<MNC>.mcc<MCC>.pub.3gppnetwork.org`, MNC and MCC on three digits. -/
def serviceAnnouncementFqdn (p : PlmnId) : List Char := realmChars "mbmsbs".toList true p

/-- The format is `mbmsbs.mnc<MNC>.mcc<MCC>.pub.3gppnetwork.org`, `<MNC>` and
`<MCC>` being three characters long. -/
@[req "REQ-23003-15.5-006" "REQ-23003-15.5-007" "REQ-23003-15.5-008"]
theorem serviceAnnouncementFqdn_form (p : PlmnId) :
    serviceAnnouncementFqdn p = "mbmsbs.mnc".toList ++ p.mnc.toChars3 ++ ".mcc".toList ++
        p.mcc.toChars ++ ".pub.3gppnetwork.org".toList ∧
      p.mnc.toChars3.length = 3 ∧ p.mcc.toChars.length = 3 := by
  obtain ⟨mcc, mnc⟩ := p
  cases mnc <;> exact ⟨rfl, rfl, rfl⟩

/-- A two-digit MNC gets one `0` on the left in the Service Announcement FQDN. -/
@[req "REQ-23003-15.5-009"]
theorem serviceAnnouncementFqdn_pads_mnc (mcc : Mcc) (d1 d2 : Digit) :
    serviceAnnouncementFqdn ⟨mcc, .two d1 d2⟩ = "mbmsbs.mnc".toList ++
      ['0', d1.toChar, d2.toChar] ++ ".mcc".toList ++ mcc.toChars ++
      ".pub.3gppnetwork.org".toList := rfl

/-- The Service Announcement FQDN used by a UE: in a visited network (`visited`)
derived from the visited PLMN Identity (clause 12.1), in the home network from
the components of the IMSI (clause 2.2). -/
@[req "REQ-23003-15.5-004" "REQ-23003-15.5-005"]
def serviceAnnouncementFqdnFor (imsi : Imsi) (visited : Option PlmnId) : List Char :=
  serviceAnnouncementFqdn (visited.getD imsi.plmn)

theorem serviceAnnouncementFqdnFor_home (i : Imsi) :
    serviceAnnouncementFqdnFor i none = serviceAnnouncementFqdn i.plmn := rfl

/-- The FQDN is composed of six labels, the first one being `mbmsbs`, the
second and third `mnc<MNC>` and `mcc<MCC>`, the last three `pub.3gppnetwork.org`. -/
@[req "REQ-23003-15.5-001" "REQ-23003-15.5-003"]
theorem serviceAnnouncementFqdn_labels (p : PlmnId) :
    splitDots (serviceAnnouncementFqdn p) =
      ["mbmsbs".toList, mncLabel p, mccLabel p, "pub".toList, "3gppnetwork".toList,
        "org".toList] := by
  rw [serviceAnnouncementFqdn, realmChars_labels]
  have : splitDots "mbmsbs".toList = ["mbmsbs".toList] := by decide
  rw [this]
  simp [tailLabels]

/-- The second and third labels together identify the PLMN. -/
@[req "REQ-23003-15.5-002"]
theorem serviceAnnouncementFqdn_identifies {p q : PlmnId}
    (hn : p.mcc = q.mcc → ¬ Mnc.Overlaps p.mnc q.mnc)
    (h : ((splitDots (serviceAnnouncementFqdn p)).drop 1).take 2 =
      ((splitDots (serviceAnnouncementFqdn q)).drop 1).take 2) : p = q := by
  rw [serviceAnnouncementFqdn_labels, serviceAnnouncementFqdn_labels] at h
  simp only [List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
    List.cons.injEq, and_true, mncLabel, mccLabel] at h
  have hmnc := Mnc.widen_eq_of_toChars3_eq (List.append_cancel_left h.1)
  have hmcc : p.mcc.digits = q.mcc.digits :=
    digitsToChars_injective (List.append_cancel_left h.2)
  refine PlmnId.eq_of_widen_eq hn ?_
  obtain ⟨⟨a, b, c⟩, m⟩ := p
  obtain ⟨⟨a', b', c'⟩, n⟩ := q
  simp only [Mcc.digits, List.cons.injEq, and_true] at hmcc
  obtain ⟨rfl, rfl, rfl⟩ := hmcc
  simp [PlmnId.widen, hmnc]

/-- Reads the Service Announcement FQDN. -/
def parseServiceAnnouncementFqdn? (isTwo : Bool) (cs : List Char) : Option PlmnId :=
  parseRealm? "mbmsbs".toList true isTwo cs

theorem parseServiceAnnouncementFqdn?_chars (p : PlmnId) :
    parseServiceAnnouncementFqdn? (decide (p.mnc.length = 2)) (serviceAnnouncementFqdn p) =
      some p :=
  parseRealm?_realmChars _ _ _

/-- Official example: `mbmsbs.mnc012.mcc345.pub.3gppnetwork.org`. -/
example : String.ofList (serviceAnnouncementFqdn ⟨⟨3, 4, 5⟩, .two 1 2⟩) =
    "mbmsbs.mnc012.mcc345.pub.3gppnetwork.org" := by decide

/-! ## Clause 16.2: BSF address -/

/-- USIM case, step 1: the first 5 or 6 IMSI digits split into MCC and MNC, with a
leading zero for a two digit MNC. -/
def bsfStep1 (i : Imsi) : List Digit × List Digit := derivStep1 i

/-- USIM case, step 1 gives the MCC and the MNC of the IMSI, a two digit MNC with
a zero at the beginning. -/
@[req "REQ-23003-16.2-005"]
theorem bsfStep1_digits (i : Imsi) :
    bsfStep1 i = (i.plmn.mcc.digits, i.plmn.mnc.padded) := rfl

/-- USIM case, step 2: `mnc<MNC>.mcc<MCC>.pub.3gppnetwork.org`. -/
def bsfStep2 (p : PlmnId) : List Char := mncMccDomain true p

/-- USIM case, step 2 gives `mnc<MNC>.mcc<MCC>.pub.3gppnetwork.org`. -/
@[req "REQ-23003-16.2-006"]
theorem bsfStep2_form (p : PlmnId) :
    bsfStep2 p = "mnc".toList ++ p.mnc.toChars3 ++ ".mcc".toList ++ p.mcc.toChars ++
      ".pub.3gppnetwork.org".toList := rfl

/-- USIM case, step 3: add the label `bsf.` to the beginning of the domain. -/
@[req "REQ-23003-16.2-007"]
def bsfStep3 (d : List Char) : List Char := addLabel "bsf".toList d

/-- The BSF address when a USIM is used in bootstrapping. -/
@[req "REQ-23003-16.2-004"]
def bsfAddressUsim (i : Imsi) : List Char := bsfStep3 (bsfStep2 i.plmn)

theorem bsfAddressUsim_eq (i : Imsi) : bsfAddressUsim i = realmChars "bsf".toList true i.plmn := rfl

theorem parseBsfUsim (i : Imsi) :
    parseRealm? "bsf".toList true (decide (i.plmn.mnc.length = 2)) (bsfAddressUsim i) =
      some i.plmn := parseRealm?_realmChars _ _ _

/-- The BSF address is a Fully Qualified Domain Name (RFC 1035, RFC 1123). -/
theorem bsfAddressUsim_isDomain (i : Imsi) : IsDomain (bsfAddressUsim i) :=
  realmChars_isDomain (by decide) (by decide) true i.plmn

/-- Each label of the BSF address uses letters, digits and hyphens only. -/
theorem bsfAddressUsim_alphabet (i : Imsi) :
    ∀ l ∈ splitDots (bsfAddressUsim i), LabelAlphabet l := (bsfAddressUsim_isDomain i).alphabet

/-- Each label of the BSF address begins and ends with a letter or a digit. -/
theorem bsfAddressUsim_bounds (i : Imsi) :
    ∀ l ∈ splitDots (bsfAddressUsim i), LabelBounds l := (bsfAddressUsim_isDomain i).bounds

/-- A BSF address, however it was obtained, consists of several labels, each made of letters,
digits and hyphens and beginning and ending with a letter or a digit. -/
@[req "REQ-23003-16.2-001" "REQ-23003-16.2-002"]
def BsfAddressValid (addr : List Char) : Prop := IsDomain addr ∧ 2 ≤ (splitDots addr).length

/-- Case insensitive equality of labels (the case of alphabetic characters is
not significant). -/
def lowerLabel (l : List Char) : List Char := l.map Char.toLower

/-- ISIM case: the BSF address from the labels of the domain name of the IMPI.
If the last two labels are `3gppnetwork.org`, the first label is `bsf`, then
come all labels but the last two, and the last three are `pub.3gppnetwork.org`.
Otherwise the label `bsf` is added at the beginning. -/
def bsfFromImpiLabels (ls : List (List Char)) : List (List Char) :=
  if 2 ≤ ls.length ∧
      (ls.drop (ls.length - 2)).map lowerLabel = ["3gppnetwork".toList, "org".toList] then
    "bsf".toList :: (ls.take (ls.length - 2) ++ ["pub".toList, "3gppnetwork".toList, "org".toList])
  else "bsf".toList :: ls

/-- The domain name of an IMPI `user@domain`. -/
@[req "REQ-23003-16.2-009"]
def impiDomain? (impi : List Char) : Option (List Char) := (splitAt? '@' impi).map (·.2)

/-- The BSF address when an ISIM is used in bootstrapping. -/
@[req "REQ-23003-16.2-008"]
def bsfAddressIsim? (impi : List Char) : Option (List Char) :=
  (impiDomain? impi).map fun d => joinDots (bsfFromImpiLabels (splitDots d))

/-- IMPI domain under `3gppnetwork.org`: `pub` is inserted before it. -/
theorem bsfFromImpiLabels_3gpp (base : List (List Char)) :
    bsfFromImpiLabels (base ++ ["3gppnetwork".toList, "org".toList]) =
      "bsf".toList :: (base ++ ["pub".toList, "3gppnetwork".toList, "org".toList]) := by
  have h : 2 ≤ (base ++ ["3gppnetwork".toList, "org".toList]).length := by simp
  have hl : (base ++ ["3gppnetwork".toList, "org".toList]).length - 2 = base.length := by simp
  have hd : (base ++ ["3gppnetwork".toList, "org".toList]).drop base.length =
      ["3gppnetwork".toList, "org".toList] := List.drop_left' rfl
  have ht : (base ++ ["3gppnetwork".toList, "org".toList]).take base.length = base :=
    List.take_left' rfl
  have hlow : ["3gppnetwork".toList, "org".toList].map lowerLabel =
      ["3gppnetwork".toList, "org".toList] := by decide
  simp only [bsfFromImpiLabels, hl, hd, ht, hlow, h, true_and, ite_true]

/-- Other domain (last two labels differ from `3gppnetwork.org`): the label
`bsf` is simply added. -/
theorem bsfFromImpiLabels_other (ls : List (List Char))
    (h : ¬ (2 ≤ ls.length ∧
      (ls.drop (ls.length - 2)).map lowerLabel = ["3gppnetwork".toList, "org".toList])) :
    bsfFromImpiLabels ls = "bsf".toList :: ls := by
  simp only [bsfFromImpiLabels, h, ite_false]

/-- The two ways of reaching the BSF agree: the BSF address derived from an ISIM
IMPI whose domain is the `3gppnetwork.org` realm of the PLMN (without a prefix
label) is the one derived from the IMSI of that PLMN. -/
theorem bsfFromImpiLabels_plmn (p : PlmnId) :
    bsfFromImpiLabels (splitDots (mncMccDomain false p)) =
      splitDots (bsfAddressUsim ⟨p, []⟩) := by
  rw [mncMccDomain_labels, bsfAddressUsim_eq, realmChars_labels]
  have h1 : splitDots "bsf".toList = ["bsf".toList] := by decide
  have := bsfFromImpiLabels_3gpp [mncLabel p, mccLabel p]
  simp only [tailLabels, h1] at this ⊢
  simpa using this

/-- Example 1: IMSI 234150999999999 gives `bsf.mnc015.mcc234.pub.3gppnetwork.org`. -/
example : String.ofList (bsfAddressUsim exampleImsi) = "bsf.mnc015.mcc234.pub.3gppnetwork.org" := by
  decide

/-- Example 2: IMPI `234150999999999@ims.mnc015.mcc234.3gppnetwork.org`. -/
example : bsfAddressIsim? "234150999999999@ims.mnc015.mcc234.3gppnetwork.org".toList =
    some "bsf.ims.mnc015.mcc234.pub.3gppnetwork.org".toList := by decide

/-- Example 3: IMPI `user@operator.com` gives `bsf.operator.com`. -/
example : bsfAddressIsim? "user@operator.com".toList = some "bsf.operator.com".toList := by
  decide

/-- Example 3 of the IMPI case does not lose the original domain. -/
example : bsfAddressIsim? "user@3gppnetwork.org".toList =
    some "bsf.pub.3gppnetwork.org".toList := by decide

/-- `3GPPNETWORK.ORG` is recognized too (case is not significant). -/
example : bsfAddressIsim? "u@ims.3GPPNETWORK.ORG".toList =
    some "bsf.ims.pub.3gppnetwork.org".toList := by decide

/-- The 3GPP AAA and the BSF discovery requirement of 16.2: the UE discovers the
BSF address from the UICC application identity: IMSI for a USIM, IMPI for an
ISIM. -/
inductive UiccIdentity where
  | usim (imsi : Imsi)
  | isim (impi : List Char)

/-- The discovered BSF address. -/
@[req "REQ-23003-16.2-003"]
def UiccIdentity.bsfAddress? : UiccIdentity → Option (List Char)
  | .usim i => some (bsfAddressUsim i)
  | .isim impi => bsfAddressIsim? impi

/-! ## Clause 17.2.1: GAN home network realm -/

/-- Step 1 of the GAN realm derivation. -/
def ganRealmStep1 (i : Imsi) : List Digit × List Digit := derivStep1 i

/-- Step 1 gives the MCC and the MNC of the IMSI, a two digit MNC with a zero at
the beginning. -/
@[req "REQ-23003-17.2.1-005"]
theorem ganRealmStep1_digits (i : Imsi) :
    ganRealmStep1 i = (i.plmn.mcc.digits, i.plmn.mnc.padded) := rfl

/-- Step 2: `mnc<MNC>.mcc<MCC>.3gppnetwork.org`. -/
def ganRealmStep2 (p : PlmnId) : List Char := mncMccDomain false p

/-- Step 2 gives the network realm `mnc<MNC>.mcc<MCC>.3gppnetwork.org`. -/
@[req "REQ-23003-17.2.1-006"]
theorem ganRealmStep2_form (p : PlmnId) :
    ganRealmStep2 p = "mnc".toList ++ p.mnc.toChars3 ++ ".mcc".toList ++ p.mcc.toChars ++
      ".3gppnetwork.org".toList := rfl

/-- Step 3: add the label `gan.` at the beginning of the network realm. -/
@[req "REQ-23003-17.2.1-007"]
def ganRealmStep3 (d : List Char) : List Char := addLabel "gan".toList d

/-- The GAN home network realm derived by the UE from the IMSI. -/
@[req "REQ-23003-17.2.1-004"]
def ganRealm (i : Imsi) : List Char := ganRealmStep3 (ganRealmStep2 i.plmn)

theorem ganRealm_eq (i : Imsi) : ganRealm i = realmChars "gan".toList false i.plmn := rfl

theorem parseGanRealm (i : Imsi) :
    parseRealm? "gan".toList false (decide (i.plmn.mnc.length = 2)) (ganRealm i) =
      some i.plmn := parseRealm?_realmChars _ _ _

@[req "REQ-23003-17.2.1-001"]
theorem ganRealm_isDomain (i : Imsi) : IsDomain (ganRealm i) :=
  realmChars_isDomain (by decide) (by decide) false i.plmn

@[req "REQ-23003-17.2.1-002"]
theorem ganRealm_alphabet (i : Imsi) : ∀ l ∈ splitDots (ganRealm i), LabelAlphabet l :=
  (ganRealm_isDomain i).alphabet

@[req "REQ-23003-17.2.1-003"]
theorem ganRealm_bounds (i : Imsi) : ∀ l ∈ splitDots (ganRealm i), LabelBounds l :=
  (ganRealm_isDomain i).bounds

/-- Official example: `gan.mnc015.mcc234.3gppnetwork.org`. -/
example : String.ofList (ganRealm exampleImsi) = "gan.mnc015.mcc234.3gppnetwork.org" := by decide

/-! ## Clause 17.2.2: Full Authentication NAI -/

/-- `0<IMSI>@gan.mnc<MNC>.mcc<MCC>.3gppnetwork.org` (EAP-AKA) or
`1<IMSI>@gan...` (EAP-SIM). -/
def ganFullAuthNai (n : FullAuth) : List Char := fullAuthNai "gan".toList n

/-- Reads a GAN Full Authentication NAI. -/
def parseGanFullAuthNai? (isTwo : Bool) (cs : List Char) : Option FullAuth :=
  parseFullAuthNai? "gan".toList isTwo cs

theorem parseGanFullAuthNai?_ganFullAuthNai (n : FullAuth) :
    parseGanFullAuthNai? (decide (n.imsi.plmn.mnc.length = 2)) (ganFullAuthNai n) = some n :=
  parseFullAuthNai?_fullAuthNai _ n

/-- The NAI is `username@realm`: the username is the EAP-AKA or EAP-SIM identity
of the IMSI, the realm the home network realm of clause 17.2.1. -/
@[req "REQ-23003-17.2.2-001" "REQ-23003-17.2.2-002" "REQ-23003-17.2.2-003"]
theorem ganFullAuthNai_realm (n : FullAuth) :
    splitAt? '@' (ganFullAuthNai n) = some (imsiUser n.method n.imsi, ganRealm n.imsi) :=
  splitAt?_append (imsiUser_ne_at n.method n.imsi)

example : String.ofList (ganFullAuthNai ⟨.aka, exampleImsi⟩) =
    "0234150999999999@gan.mnc015.mcc234.3gppnetwork.org" := by decide

example : String.ofList (ganFullAuthNai ⟨.sim, exampleImsi⟩) =
    "1234150999999999@gan.mnc015.mcc234.3gppnetwork.org" := by decide

/-! ## Clause 17.2.3: Fast Re-authentication NAI -/

/-- The Fast Re-authentication NAI: the re-authentication identity received
during the previous EAP procedure is used; a received realm is not modified,
otherwise the home network realm of 17.2.1 is used. -/
@[req "REQ-23003-17.2.3-002" "REQ-23003-17.2.3-003"]
def ganFastReauthNai (id : ReauthId) (imsi : Imsi) : List Char :=
  match id with
  | .completeNai u r => u ++ '@' :: r
  | .usernameOnly u => u ++ '@' :: ganRealm imsi

/-- The Fast Re-authentication NAI, built from the identity received during the previous EAP
procedure, takes the form of a NAI. -/
@[req "REQ-23003-17.2.3-001"]
def GanFastReauthNaiConforms (id : ReauthId) (imsi : Imsi) : Prop :=
  IsNaiForm (ganFastReauthNai id imsi)

/-- A received realm is not modified. -/
theorem ganFastReauthNai_keeps_realm (u r : List Char) (imsi : Imsi) :
    ganFastReauthNai (.completeNai u r) imsi = u ++ '@' :: r := rfl

/-- Without a realm, the home network realm is used. -/
theorem ganFastReauthNai_home_realm (u : List Char) (hu : ∀ c ∈ u, c ≠ '@') (imsi : Imsi) :
    splitAt? '@' (ganFastReauthNai (.usernameOnly u) imsi) = some (u, ganRealm imsi) :=
  splitAt?_append hu

/-- Example 1: re-authentication identity `12345`. -/
example : String.ofList (ganFastReauthNai (.usernameOnly "12345".toList) exampleImsi) =
    "12345@gan.mnc015.mcc234.3gppnetwork.org" := by decide

/-- Example 2: re-authentication identity with a realm. -/
example : String.ofList (ganFastReauthNai
    (.completeNai "12345".toList "aaa1.gan.mnc015.mcc234.3gppnetwork.org".toList) exampleImsi) =
    "12345@aaa1.gan.mnc015.mcc234.3gppnetwork.org" := by decide

/-! ## Clause 17.3.1: GAN home network domain name -/

def ganDomainStep1 (i : Imsi) : List Digit × List Digit := derivStep1 i

/-- Step 1 gives the MCC and the MNC of the IMSI, a two digit MNC with a zero at
the beginning. -/
@[req "REQ-23003-17.3.1-005"]
theorem ganDomainStep1_digits (i : Imsi) :
    ganDomainStep1 i = (i.plmn.mcc.digits, i.plmn.mnc.padded) := rfl

/-- Step 2: `mnc<MNC>.mcc<MCC>.pub.3gppnetwork.org`. -/
def ganDomainStep2 (p : PlmnId) : List Char := mncMccDomain true p

/-- Step 2 gives the domain name `mnc<MNC>.mcc<MCC>.pub.3gppnetwork.org`. -/
@[req "REQ-23003-17.3.1-006"]
theorem ganDomainStep2_form (p : PlmnId) :
    ganDomainStep2 p = "mnc".toList ++ p.mnc.toChars3 ++ ".mcc".toList ++ p.mcc.toChars ++
      ".pub.3gppnetwork.org".toList := rfl

/-- Step 3: add the label `gan.` at the beginning of the domain name. -/
@[req "REQ-23003-17.3.1-007"]
def ganDomainStep3 (d : List Char) : List Char := addLabel "gan".toList d

/-- The GAN home network domain name derived by the UE from the IMSI. -/
@[req "REQ-23003-17.3.1-004"]
def ganDomain (i : Imsi) : List Char := ganDomainStep3 (ganDomainStep2 i.plmn)

theorem ganDomain_eq (i : Imsi) : ganDomain i = realmChars "gan".toList true i.plmn := rfl

theorem parseGanDomain (i : Imsi) :
    parseRealm? "gan".toList true (decide (i.plmn.mnc.length = 2)) (ganDomain i) =
      some i.plmn := parseRealm?_realmChars _ _ _

@[req "REQ-23003-17.3.1-001"]
theorem ganDomain_isDomain (i : Imsi) : IsDomain (ganDomain i) :=
  realmChars_isDomain (by decide) (by decide) true i.plmn

@[req "REQ-23003-17.3.1-002"]
theorem ganDomain_alphabet (i : Imsi) : ∀ l ∈ splitDots (ganDomain i), LabelAlphabet l :=
  (ganDomain_isDomain i).alphabet

@[req "REQ-23003-17.3.1-003"]
theorem ganDomain_bounds (i : Imsi) : ∀ l ∈ splitDots (ganDomain i), LabelBounds l :=
  (ganDomain_isDomain i).bounds

/-- Official example: `gan.mnc015.mcc234.pub.3gppnetwork.org`. -/
example : String.ofList (ganDomain exampleImsi) = "gan.mnc015.mcc234.pub.3gppnetwork.org" := by
  decide

/-! ## Clauses 17.3.2 and 17.3.3: provisioning GANC-SEGW and GANC FQDNs -/

theorem IsDomain.addLabel_ganDomain {l : List Char} (hl : IsDomain l) (hlen : l.length ≤ 100)
    (i : Imsi) : IsDomain (addLabel l (ganDomain i)) :=
  IsDomain.append_dot hl (ganDomain_isDomain i) (by
    have h1 : (ganDomain i).length = "gan".toList.length + 14 + (suffix true).length :=
      realmChars_length "gan".toList true i.plmn
    have h2 : (suffix true).length = 20 := by decide
    have h3 : "gan".toList.length = 3 := by decide
    omega)

/-- The Provisioning GANC-SEGW FQDN: the label `psegw.` added at the beginning of
the domain name of 17.3.1. -/
@[req "REQ-23003-17.3.2-005" "REQ-23003-17.3.2-006"]
def psegwFqdn (i : Imsi) : List Char := addLabel "psegw".toList (ganDomain i)

/-- The Provisioning GANC FQDN: the label `pganc.` added at the beginning of the
domain name of 17.3.1. -/
@[req "REQ-23003-17.3.3-005" "REQ-23003-17.3.3-006"]
def pgancFqdn (i : Imsi) : List Char := addLabel "pganc".toList (ganDomain i)

/-- The Provisioning GANC-SEGW identifier the UE uses: the FQDN or address
provisioned in the (U)SIM, otherwise the FQDN derived from the IMSI. -/
@[req "REQ-23003-17.3.2-004"]
def psegwName (provisioned : Option (List Char)) (i : Imsi) : List Char :=
  provisioned.getD (psegwFqdn i)

/-- The Provisioning GANC identifier the UE uses: the one provisioned in the
(U)SIM, otherwise the FQDN derived from the IMSI. -/
@[req "REQ-23003-17.3.3-004"]
def pgancName (provisioned : Option (List Char)) (i : Imsi) : List Char :=
  provisioned.getD (pgancFqdn i)

/-- Reads a provisioning FQDN with a given first label. -/
def parseProvisioningFqdn? (lbl : List Char) (isTwo : Bool) (cs : List Char) : Option PlmnId := do
  let r ← stripPrefix? (lbl ++ ['.']) cs
  parseRealm? "gan".toList true isTwo r

theorem parseProvisioningFqdn?_psegw (i : Imsi) :
    parseProvisioningFqdn? "psegw".toList (decide (i.plmn.mnc.length = 2)) (psegwFqdn i) =
      some i.plmn := by
  have h : psegwFqdn i = ("psegw".toList ++ ['.']) ++ ganDomain i := by simp [psegwFqdn, addLabel]
  unfold parseProvisioningFqdn?
  rw [h, stripPrefix?_append]
  simp only [Option.bind_eq_bind, Option.bind_some]
  exact parseRealm?_realmChars _ _ _

theorem parseProvisioningFqdn?_pganc (i : Imsi) :
    parseProvisioningFqdn? "pganc".toList (decide (i.plmn.mnc.length = 2)) (pgancFqdn i) =
      some i.plmn := by
  have h : pgancFqdn i = ("pganc".toList ++ ['.']) ++ ganDomain i := by simp [pgancFqdn, addLabel]
  unfold parseProvisioningFqdn?
  rw [h, stripPrefix?_append]
  simp only [Option.bind_eq_bind, Option.bind_some]
  exact parseRealm?_realmChars _ _ _

/-- A Provisioning GANC-SEGW or GANC identifier, provisioned in the (U)SIM or derived, is an
FQDN in the sense of RFC 1035 and RFC 1123. -/
@[req "REQ-23003-17.3.2-001" "REQ-23003-17.3.3-001"]
def GancIdentifierIsFqdn (s : List Char) : Prop := IsDomain s

/-- Its labels consist of letters, digits and hyphens. -/
@[req "REQ-23003-17.3.2-002" "REQ-23003-17.3.3-002"]
def GancIdentifierAlphabet (s : List Char) : Prop := ∀ l ∈ splitDots s, LabelAlphabet l

/-- Each of its labels begins and ends with a letter or a digit. -/
@[req "REQ-23003-17.3.2-003" "REQ-23003-17.3.3-003"]
def GancIdentifierBounds (s : List Char) : Prop := ∀ l ∈ splitDots s, LabelBounds l

/-- The derived identifiers below satisfy the three predicates above. -/
theorem psegwFqdn_isDomain (i : Imsi) : IsDomain (psegwFqdn i) :=
  IsDomain.addLabel_ganDomain (by decide) (by decide) i

theorem psegwFqdn_alphabet (i : Imsi) : ∀ l ∈ splitDots (psegwFqdn i), LabelAlphabet l :=
  (psegwFqdn_isDomain i).alphabet

theorem psegwFqdn_bounds (i : Imsi) : ∀ l ∈ splitDots (psegwFqdn i), LabelBounds l :=
  (psegwFqdn_isDomain i).bounds

theorem pgancFqdn_isDomain (i : Imsi) : IsDomain (pgancFqdn i) :=
  IsDomain.addLabel_ganDomain (by decide) (by decide) i

theorem pgancFqdn_alphabet (i : Imsi) : ∀ l ∈ splitDots (pgancFqdn i), LabelAlphabet l :=
  (pgancFqdn_isDomain i).alphabet

theorem pgancFqdn_bounds (i : Imsi) : ∀ l ∈ splitDots (pgancFqdn i), LabelBounds l :=
  (pgancFqdn_isDomain i).bounds

/-- Official example: `psegw.gan.mnc015.mcc234.pub.3gppnetwork.org`. -/
example : String.ofList (psegwFqdn exampleImsi) =
    "psegw.gan.mnc015.mcc234.pub.3gppnetwork.org" := by decide

/-- Official example: `pganc.gan.mnc015.mcc234.pub.3gppnetwork.org`. -/
example : String.ofList (pgancFqdn exampleImsi) =
    "pganc.gan.mnc015.mcc234.pub.3gppnetwork.org" := by decide

/-! ## Clause 18: IMS service continuity numbers -/

/-- An MSISDN: an international number of at most 15 digits (clause 3.3). Local
model of the structure of clause 3.3 used by clauses 18.7 and 18.9. -/
abbrev Msisdn := DigitString 1 15

/-- CS Domain Routeing Number, IMS Routeing Number, Session Transfer Number and
STN-SR are numbers with the structure of an international number (clauses 3.4,
18.2 to 18.6). -/
abbrev RouteingNumber := DigitString 1 15

/-- An Additional MSISDN assigned to a user with PS subscription in addition to
the already assigned MSISDN(s). Its structure follows the structure of an MSISDN
number: an international number of at most 15 digits. -/
@[req "REQ-23003-18.9-001"]
structure AMsisdn where
  number : Msisdn
  deriving DecidableEq

/-- The A-MSISDN seen as an MSISDN. -/
def AMsisdn.toMsisdn (a : AMsisdn) : Msisdn := a.number

/-- The A-MSISDN is printed and read like an MSISDN. -/
theorem AMsisdn.parse_toChars (a : AMsisdn) :
    DigitString.parse? 1 15 a.number.toChars = some a.toMsisdn :=
  DigitString.parse?_toChars a.number

/-- An A-MSISDN assignment: every A-MSISDN can be used for TS11 (telephony) in
the CS domain (`usableTS11`) and is uniquely assigned per IMSI, that is one IMSI
has at most one A-MSISDN and no two IMSIs share one. -/
@[req "REQ-23003-18.9-002"]
def AMsisdnAssignment (usableTS11 : AMsisdn → Prop) (assign : Imsi → Option AMsisdn) : Prop :=
  (∀ i a, assign i = some a → usableTS11 a) ∧
  (∀ i j a, assign i = some a → assign j = some a → i = j)

/-- In a valid assignment the A-MSISDN identifies the IMSI. -/
theorem AMsisdnAssignment.imsi_unique {usableTS11 : AMsisdn → Prop}
    {assign : Imsi → Option AMsisdn} (h : AMsisdnAssignment usableTS11 assign)
    {i j : Imsi} {a : AMsisdn} (hi : assign i = some a) (hj : assign j = some a) : i = j :=
  h.2 i j a hi hj

/-- The Correlation MSISDN: the A-MSISDN if available, otherwise the MSISDN (or
basic MSISDN) of the CS access chosen by the usual rule. -/
@[req "REQ-23003-18.7-001"]
def cMsisdn (a : Option AMsisdn) (csMsisdn : Msisdn) : Msisdn :=
  match a with
  | some x => x.toMsisdn
  | none => csMsisdn

/-- If an A-MSISDN is available it is used as the C-MSISDN. -/
theorem cMsisdn_of_available (a : AMsisdn) (m : Msisdn) : cMsisdn (some a) m = a.toMsisdn := rfl

theorem cMsisdn_of_unavailable (m : Msisdn) : cMsisdn none m = m := rfl

/-! ## Executable tests -/

#guard (Tmgi.parse? "abcdef23415".toList).isSome
#guard (Tmgi.parse? "abcdef234015".toList).isSome
#guard (Tmgi.parse? "abcdef2".toList).isNone
#guard (Tmgi.parse? "abcdeg23415".toList).isNone
#guard (Sai.parse? "65535".toList).isSome
#guard (Sai.parse? "65536".toList).isNone
#guard (parseServiceAnnouncementFqdn? true "mbmsbs.mnc012.mcc345.pub.3gppnetwork.org".toList) ==
  some ⟨⟨3, 4, 5⟩, .two 1 2⟩
#guard (parseServiceAnnouncementFqdn? true "mbmsbs.mnc012.mcc345.3gppnetwork.org".toList).isNone
#guard (parseGanFullAuthNai? true "0234150999999999@gan.mnc015.mcc234.3gppnetwork.org".toList).isSome
#guard bsfAddressIsim? "noat".toList == none
#guard (UiccIdentity.bsfAddress? (.usim exampleImsi)).isSome
end FiveGLean.TS23003.Legacy
