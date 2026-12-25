/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23003.Basic
import FiveGLean.TS23003.Plmn
import FiveGLean.TS23003.FqdnCodec
import FiveGLean.TS23003.Misc20to27

/-!
# TS 23.003 annexes C and E

* Annex C: the naming convention for GPRS logical names (`.gprs` domain):
  - C.1 old SGSN from the old RAI (`rac<RAC>.lac<LAC>.mnc<MNC>.mcc<MCC>.gprs`) and from
    the old RAI and NRI (`nri<NRI>.rac<RAC>.lac<LAC>.mnc<MNC>.mcc<MCC>.gprs`), and the
    resolution procedure of the new SGSN with its fallbacks;
  - C.2 GSN names (`sgsn<XXXX>.mnc<MNC>.mcc<MCC>.gprs`);
  - C.3 target ID names for SRNS relocation (`rnc<XXXX>.mnc<MNC>.mcc<MCC>.gprs`).
* Annex E: the sub-domain formats of `3gppnetwork.org` (Table E.1) and the
  procedure to register a new sub-domain (CR, endorsement, LS to GSMA NG).

Every name has a printer, a parser and the round trip theorems; hexadecimal fields
are printed in upper case as in the examples of the annex and read in either case.

Status: formalized. Level target: N3 + N4.
-/

namespace FiveGLean.TS23003.Annexes

open FiveGLean.Spec FiveGLean.TS23003 FiveGLean.TS23003.Fqdn FiveGLean.TS23003.Misc20to27

/-! ## Annex C: GPRS logical names -/

/-- The tail `.gprs` of every logical name of Annex C. -/
def gprs : List Char := ".gprs".toList

/-- Is `c` a decimal digit or an upper-case hexadecimal digit? -/
def isHexUpperChar (c : Char) : Bool := ('0' ≤ c && c ≤ '9') || ('A' ≤ c && c ≤ 'F')

theorem hexFixedUpper_hexChars (w n : Nat) : ∀ c ∈ hexFixedUpper w n, isHexUpperChar c = true := by
  intro c hc
  simp only [hexFixedUpper, hexToCharsUpper, hexToChars, List.mem_map] at hc
  obtain ⟨c', ⟨d, _, rfl⟩, rfl⟩ := hc
  have : ∀ d : HexDigit, isHexUpperChar (HexDigit.toChar d).toUpper = true := by decide
  exact this d

theorem hexFixedUpper_alnum (w n : Nat) : ∀ c ∈ hexFixedUpper w n, c.isAlphanum = true := by
  intro c hc
  simp only [hexFixedUpper, hexToCharsUpper, hexToChars, List.mem_map] at hc
  obtain ⟨c', ⟨d, _, rfl⟩, rfl⟩ := hc
  have : ∀ d : HexDigit, (HexDigit.toChar d).toUpper.isAlphanum = true := by decide
  exact this d

/-- The MCC and MNC of a logical name are single digits in the range 0-9, the MNC being
coded with three digits (a `0` inserted at the left when there are only two). -/
theorem plmn_single_digits (p : PlmnId) :
    (∀ c ∈ p.mcc.toChars, '0' ≤ c ∧ c ≤ '9') ∧ (∀ c ∈ p.mnc.toChars3, '0' ≤ c ∧ c ≤ '9') ∧
      ThreeDigitCoding p := by
  have hd : ∀ ds : List Digit, ∀ c ∈ digitsToChars ds, '0' ≤ c ∧ c ≤ '9' := by
    intro ds c hc
    simp only [digitsToChars, List.mem_map] at hc
    obtain ⟨d, _, rfl⟩ := hc
    have : ∀ d : Digit, '0' ≤ d.toChar ∧ d.toChar ≤ '9' := by decide
    exact this d
  exact ⟨hd _, hd _, threeDigitCoding p⟩

/-! ### C.1: old SGSN from the old RAI -/

/-- The logical name of the old RA: `rac<RAC>.lac<LAC>.mnc<MNC>.mcc<MCC>.gprs`. RAC and LAC are
16 bit values printed as four hexadecimal digits (zeros inserted at the left). -/
structure RaiName where
  rac : Fin 65536
  lac : Fin 65536
  plmn : PlmnId

namespace RaiName

/-- Printer. -/
def text (r : RaiName) : List Char :=
  "rac".toList ++ (hexFixedUpper 4 r.rac.val ++ (".lac".toList ++
    (hexFixedUpper 4 r.lac.val ++ ('.' :: printTail gprs r.plmn))))

/-- Parser. -/
def parse? (isTwo : Bool) (cs : List Char) : Option RaiName := do
  let r1 ← stripPrefix? "rac".toList cs
  let (f1, r2) ← readN 4 r1
  let rac ← parseHexFixed 4 f1
  let r3 ← stripPrefix? ".lac".toList r2
  let (f2, r4) ← readN 4 r3
  let lac ← parseHexFixed 4 f2
  let r5 ← stripPrefix? ".".toList r4
  let p ← parseTail? gprs isTwo r5
  if h : rac < 65536 ∧ lac < 65536 then some ⟨⟨rac, h.1⟩, ⟨lac, h.2⟩, p⟩ else none

theorem parse?_text (r : RaiName) : parse? (decide (r.plmn.mnc.length = 2)) r.text = some r := by
  obtain ⟨⟨rac, h1⟩, ⟨lac, h2⟩, p⟩ := r
  have p1 := parseHexFixed_hexFixedUpper 4 rac (by omega)
  have p2 := parseHexFixed_hexFixedUpper 4 lac (by omega)
  simp only [parse?, text]
  rw [stripPrefix?_append]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [readN_append _ _ _ (hexFixedUpper_length _ _)]
  simp only [Option.bind_some, p1]
  rw [stripPrefix?_append]
  simp only [Option.bind_some]
  rw [readN_append _ _ _ (hexFixedUpper_length _ _)]
  simp only [Option.bind_some, p2]
  rw [show ('.' :: printTail gprs p) = ".".toList ++ printTail gprs p from rfl,
    stripPrefix?_append]
  simp only [Option.bind_some, parseTail?_printTail]
  rw [dite_eq_left ⟨h1, h2⟩]

end RaiName

/-- Example of annex C.1: RAC 123A, LAC 234B, MCC 167, MNC 92. -/
example : String.ofList (RaiName.text ⟨⟨0x123A, by decide⟩, ⟨0x234B, by decide⟩,
    ⟨⟨1, 6, 7⟩, .two 9 2⟩⟩) = "rac123A.lac234B.mnc092.mcc167.gprs" := by decide

/-- The logical name of the old SGSN from the old RAI and the NRI:
`nri<NRI>.rac<RAC>.lac<LAC>.mnc<MNC>.mcc<MCC>.gprs` (clause C.1, Intra Domain Connection of
RAN Nodes to Multiple CN Nodes). -/
structure NriName where
  nri : Fin 65536
  rai : RaiName

namespace NriName

def text (n : NriName) : List Char :=
  "nri".toList ++ (hexFixedUpper 4 n.nri.val ++ ('.' :: n.rai.text))

def parse? (isTwo : Bool) (cs : List Char) : Option NriName := do
  let r1 ← stripPrefix? "nri".toList cs
  let (f1, r2) ← readN 4 r1
  let nri ← parseHexFixed 4 f1
  let r3 ← stripPrefix? ".".toList r2
  let rai ← RaiName.parse? isTwo r3
  if h : nri < 65536 then some ⟨⟨nri, h⟩, rai⟩ else none

theorem parse?_text (n : NriName) :
    parse? (decide (n.rai.plmn.mnc.length = 2)) n.text = some n := by
  obtain ⟨⟨nri, h1⟩, rai⟩ := n
  have p1 := parseHexFixed_hexFixedUpper 4 nri (by omega)
  simp only [parse?, text]
  rw [stripPrefix?_append]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [readN_append _ _ _ (hexFixedUpper_length _ _)]
  simp only [Option.bind_some, p1]
  rw [show ('.' :: rai.text) = ".".toList ++ rai.text from rfl, stripPrefix?_append]
  simp only [Option.bind_some, RaiName.parse?_text]
  rw [dite_eq_left h1]

end NriName

/-- Example of annex C.1: NRI 3A, RAC 123A, LAC 234B, MCC 167, MNC 92. -/
example : String.ofList (NriName.text ⟨⟨0x3A, by decide⟩, ⟨⟨0x123A, by decide⟩,
    ⟨0x234B, by decide⟩, ⟨⟨1, 6, 7⟩, .two 9 2⟩⟩⟩) =
    "nri003A.rac123A.lac234B.mnc092.mcc167.gprs" := by decide

/-! ### C.2 and C.3: GSN and target ID names -/

/-- A name `<kind><XXXX>.mnc<MNC>.mcc<MCC>.gprs` with a four hexadecimal digit identifier:
`sgsn` for a GSN (C.2), `rnc` for a target ID of an SRNS relocation (C.3). -/
structure IdName (kind : String) where
  id : Fin 65536
  plmn : PlmnId

namespace IdName

def text {kind : String} (n : IdName kind) : List Char :=
  kind.toList ++ (hexFixedUpper 4 n.id.val ++ ('.' :: printTail gprs n.plmn))

def parse? (kind : String) (isTwo : Bool) (cs : List Char) : Option (IdName kind) := do
  let r1 ← stripPrefix? kind.toList cs
  let (f1, r2) ← readN 4 r1
  let x ← parseHexFixed 4 f1
  let r3 ← stripPrefix? ".".toList r2
  let p ← parseTail? gprs isTwo r3
  if h : x < 65536 then some ⟨⟨x, h⟩, p⟩ else none

theorem parse?_text {kind : String} (n : IdName kind) :
    parse? kind (decide (n.plmn.mnc.length = 2)) n.text = some n := by
  obtain ⟨⟨x, h1⟩, p⟩ := n
  have p1 := parseHexFixed_hexFixedUpper 4 x (by omega)
  simp only [parse?, text]
  rw [stripPrefix?_append]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [readN_append _ _ _ (hexFixedUpper_length _ _)]
  simp only [Option.bind_some, p1]
  rw [show ('.' :: printTail gprs p) = ".".toList ++ printTail gprs p from rfl,
    stripPrefix?_append]
  simp only [Option.bind_some, parseTail?_printTail]
  rw [dite_eq_left h1]

end IdName

/-- `sgsn<XXXX>.mnc<MNC>.mcc<MCC>.gprs` (clause C.2). -/
abbrev SgsnName := IdName "sgsn"

/-- `rnc<XXXX>.mnc<MNC>.mcc<MCC>.gprs` (clause C.3). -/
abbrev RncName := IdName "rnc"

/-- C.2: a GSN is referred to by a logical name. -/
theorem sgsnName_digits (n : SgsnName) :
    (∀ c ∈ hexFixedUpper 4 n.id.val, isHexUpperChar c = true) ∧ ThreeDigitCoding n.plmn :=
  ⟨hexFixedUpper_hexChars _ _, threeDigitCoding _⟩

/-- C.3: the target ID name. -/
theorem rncName_digits (n : RncName) :
    (∀ c ∈ hexFixedUpper 4 n.id.val, isHexUpperChar c = true) ∧ ThreeDigitCoding n.plmn :=
  ⟨hexFixedUpper_hexChars _ _, threeDigitCoding _⟩

/-- Example of annex C.2: SGSN 1B34, MCC 167, MNC 92 (the annex prints a stray space after the
first dot of the example, which is not part of the name). -/
example : String.ofList (IdName.text (kind := "sgsn") ⟨⟨0x1B34, by decide⟩, ⟨⟨1, 6, 7⟩, .two 9 2⟩⟩) =
    "sgsn1B34.mnc092.mcc167.gprs" := by decide

/-- Example of annex C.3: RNC 1B34, MCC 167, MNC 92. -/
example : String.ofList (IdName.text (kind := "rnc") ⟨⟨0x1B34, by decide⟩, ⟨⟨1, 6, 7⟩, .two 9 2⟩⟩) =
    "rnc1B34.mnc092.mcc167.gprs" := by decide

/-! ### FQDN validity of the logical names (clause 19.4.2.1) -/

theorem isDnsLabel_of_alnum (l : List Char) (hne : l ≠ []) (hlen : l.length ≤ 63)
    (h : ∀ c ∈ l, c.isAlphanum = true) : isDnsLabel l = true := by
  cases l with
  | nil => exact absurd rfl hne
  | cons a t =>
    cases hz : (a :: t).getLast? with
    | none => simp at hz
    | some z =>
      have hzm := h z (List.mem_of_getLast? hz)
      have ha := h a (by simp)
      simp only [isDnsLabel, List.head?_cons, hz]
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
      refine ⟨⟨⟨hlen, fun c hc => Or.inl (h c hc)⟩, ha⟩, hzm⟩

theorem alnum_append {a b : List Char} (ha : ∀ c ∈ a, c.isAlphanum = true)
    (hb : ∀ c ∈ b, c.isAlphanum = true) : ∀ c ∈ a ++ b, c.isAlphanum = true := by
  intro c hc
  rcases List.mem_append.mp hc with h | h
  · exact ha c h
  · exact hb c h

/-- A label made of a fixed alphabetic prefix and four hexadecimal digits. -/
theorem prefixed_hex_label (pre : String) (hpre : ∀ c ∈ pre.toList, c.isAlphanum = true)
    (hne : pre.toList ≠ []) (hlen : pre.toList.length ≤ 59) (n : Nat) :
    isDnsLabel (pre.toList ++ hexFixedUpper 4 n) = true := by
  apply isDnsLabel_of_alnum
  · intro h; exact hne (List.append_eq_nil_iff.mp h).1
  · simp; omega
  · exact alnum_append hpre (hexFixedUpper_alnum 4 n)

theorem rai_isFqdn (r : RaiName) : IsFqdn r.text := by
  obtain ⟨⟨rac, h1⟩, ⟨lac, h2⟩, p⟩ := r
  refine ⟨["rac".toList ++ hexFixedUpper 4 rac, "lac".toList ++ hexFixedUpper 4 lac,
    mncLabel p, mccLabel p, "gprs".toList], by simp, ?_, ?_, ?_⟩
  · simp [RaiName.text, printTail, gprs, labels_eq, joinDots]
  · intro l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl
    · exact prefixed_hex_label "rac" (by decide) (by decide) (by decide) _
    · exact prefixed_hex_label "lac" (by decide) (by decide) (by decide) _
    · exact mncLabel_isDnsLabel p
    · exact mccLabel_isDnsLabel p
    · decide
  · have := labels_length p
    simp [RaiName.text, printTail, gprs]; omega

theorem nri_isFqdn (n : NriName) : IsFqdn n.text := by
  obtain ⟨⟨nri, h0⟩, ⟨⟨rac, h1⟩, ⟨lac, h2⟩, p⟩⟩ := n
  refine ⟨["nri".toList ++ hexFixedUpper 4 nri, "rac".toList ++ hexFixedUpper 4 rac,
    "lac".toList ++ hexFixedUpper 4 lac, mncLabel p, mccLabel p, "gprs".toList], by simp, ?_, ?_, ?_⟩
  · simp [NriName.text, RaiName.text, printTail, gprs, labels_eq, joinDots]
  · intro l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prefixed_hex_label "nri" (by decide) (by decide) (by decide) _
    · exact prefixed_hex_label "rac" (by decide) (by decide) (by decide) _
    · exact prefixed_hex_label "lac" (by decide) (by decide) (by decide) _
    · exact mncLabel_isDnsLabel p
    · exact mccLabel_isDnsLabel p
    · decide
  · have := labels_length p
    simp [NriName.text, RaiName.text, printTail, gprs]; omega

theorem idName_isFqdn (kind : String) (hk : ∀ c ∈ kind.toList, c.isAlphanum = true)
    (hne : kind.toList ≠ []) (hlen : kind.toList.length ≤ 59) (n : IdName kind) :
    IsFqdn n.text := by
  obtain ⟨⟨x, h1⟩, p⟩ := n
  refine ⟨[kind.toList ++ hexFixedUpper 4 x, mncLabel p, mccLabel p, "gprs".toList], by simp,
    ?_, ?_, ?_⟩
  · simp [IdName.text, printTail, gprs, labels_eq, joinDots]
  · intro l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact prefixed_hex_label kind hk hne hlen _
    · exact mncLabel_isDnsLabel p
    · exact mccLabel_isDnsLabel p
    · decide
  · have := labels_length p
    simp [IdName.text, printTail, gprs]; omega

/-- Annex C: the fully qualified domain names follow the general encoding rules of
clause 19.4.2.1 (labels of letters, digits and hyphens, at most 255 octets). -/
@[req "REQ-23003-C-002"]
theorem names_isFqdn :
    (∀ r : RaiName, IsFqdn r.text) ∧ (∀ n : NriName, IsFqdn n.text) ∧
    (∀ n : SgsnName, IsFqdn n.text) ∧ (∀ n : RncName, IsFqdn n.text) :=
  ⟨rai_isFqdn, nri_isFqdn, idName_isFqdn "sgsn" (by decide) (by decide) (by decide),
    idName_isFqdn "rnc" (by decide) (by decide) (by decide)⟩

/-- A logical name of annex C. -/
inductive LogicalName where
  | rai (r : RaiName)
  | nri (n : NriName)
  | sgsn (n : SgsnName)
  | rnc (n : RncName)

/-- The text of a logical name. -/
def LogicalName.text : LogicalName → List Char
  | .rai r => r.text
  | .nri n => n.text
  | .sgsn n => n.text
  | .rnc n => n.text

/-- The use of logical names is optional, but if the option is used, every name shall comply
with the naming convention of the annex. The case of letters is not significant (clause 19.4.2.1). -/
@[req "REQ-23003-C-001"]
def NamingConventionRespected (optionUsed : Bool) (names : List (List Char)) : Prop :=
  optionUsed = true → ∀ n ∈ names, ∃ l : LogicalName, l.text.map Char.toLower = n.map Char.toLower

/-- The names of the annex never collide: a name determines the logical name (the identifier
fields and the PLMN, for MNCs of the same length) as long as it is read with the right kind. -/
theorem rai_text_injective {r s : RaiName} (hl : r.plmn.mnc.length = s.plmn.mnc.length)
    (h : r.text = s.text) : r = s := by
  have h1 := RaiName.parse?_text r
  rw [h, hl] at h1
  exact Option.some.inj (h1.symm.trans (RaiName.parse?_text s))

/-! ### The resolution procedure of the new SGSN (clause C.1) -/

/-- Inter-PLMN roaming: the old RA belongs to another PLMN than the new SGSN, so the new SGSN
may be unable to determine the address of the old SGSN by itself (clause C.1). -/
def NewSgsnMayBeUnable (newSgsnPlmn : PlmnId) (oldRai : RaiName) : Prop :=
  oldRai.plmn ≠ newSgsnPlmn

/-- The SGSN may acquire the IP address of the old SGSN from a DNS server, using the logical
name of the old RA. -/
@[req "REQ-23003-C.1-003"]
def acquireFromDns {Addr : Type} (dns : List Char → Option Addr) (oldRai : RaiName) :
    Option Addr :=
  dns oldRai.text

/-- Each PLMN should include at least one DNS server (a recommendation on the network
configuration). -/
@[req "REQ-23003-C.1-004"]
def HasDnsServer {Server : Type} (servers : PlmnId → List Server) : Prop := ∀ p, servers p ≠ []

/-- Where the NRI-to-SGSN assignments come from: configured by O&M in the new SGSN, or
retrieved from a DNS server. -/
inductive NriSource where
  | configured
  | dns
  deriving DecidableEq

/-- The address of the old SGSN as found by the new SGSN. `nri` is the NRI extracted from the
old P-TMSI, if the new SGSN is able to extract it. -/
@[req "REQ-23003-C.1-005" "REQ-23003-C.1-006" "REQ-23003-C.1-008" "REQ-23003-C.1-010"
  "REQ-23003-C.1-007"]
def oldSgsnAddress {Addr : Type} (dns : List Char → Option Addr)
    (configured : NriName → Option Addr) (src : NriSource) (nri : Option (Fin 65536))
    (rai : RaiName) : Option Addr :=
  match nri with
  | none => dns rai.text
  | some n =>
    let direct := match src with
      | .configured => configured ⟨n, rai⟩
      | .dns => dns (NriName.text ⟨n, rai⟩)
    direct.or (dns rai.text)

/-- When the NRI cannot be extracted, the address of the default SGSN serving the old RA is
retrieved with the logical name of the RA. -/
theorem oldSgsn_noNri {Addr : Type} (dns : List Char → Option Addr)
    (configured : NriName → Option Addr) (src : NriSource) (rai : RaiName) :
    oldSgsnAddress dns configured src none rai = dns rai.text := rfl

/-- When the NRI can be extracted and a DNS server is used, it is queried with the logical name
derived from the old RAI and NRI. -/
theorem oldSgsn_dnsQuery {Addr : Type} (dns : List Char → Option Addr)
    (configured : NriName → Option Addr) (n : Fin 65536) (rai : RaiName) :
    oldSgsnAddress dns configured .dns (some n) rai =
      (dns (NriName.text ⟨n, rai⟩)).or (dns rai.text) := rfl

/-- When the assignment is configured, the configured address is used. -/
theorem oldSgsn_configured {Addr : Type} (dns : List Char → Option Addr)
    (configured : NriName → Option Addr) (n : Fin 65536) (rai : RaiName) :
    oldSgsnAddress dns configured .configured (some n) rai =
      (configured ⟨n, rai⟩).or (dns rai.text) := rfl

/-- Fallback: if the direct method fails, the address of the default SGSN serving the old RA
is retrieved. -/
theorem oldSgsn_fallback {Addr : Type} (dns : List Char → Option Addr)
    (configured : NriName → Option Addr) (src : NriSource) (n : Fin 65536) (rai : RaiName)
    (hfail : (match src with
      | .configured => configured ⟨n, rai⟩
      | .dns => dns (NriName.text ⟨n, rai⟩)) = none) :
    oldSgsnAddress dns configured src (some n) rai = dns rai.text := by
  unfold oldSgsnAddress
  simp only [hfail]
  rfl

/-- When the direct method succeeds its address is used. -/
theorem oldSgsn_direct {Addr : Type} (dns : List Char → Option Addr)
    (configured : NriName → Option Addr) (src : NriSource) (n : Fin 65536) (rai : RaiName)
    (a : Addr) (hok : (match src with
      | .configured => configured ⟨n, rai⟩
      | .dns => dns (NriName.text ⟨n, rai⟩)) = some a) :
    oldSgsnAddress dns configured src (some n) rai = some a := by
  unfold oldSgsnAddress
  simp only [hok]
  rfl

/-- C.2: a GSN is referred to by a logical name that is translated into a physical IP
address. -/
@[req "REQ-23003-C.2-001"]
def resolveGsn {Addr : Type} (dns : List Char → Option Addr) (n : SgsnName) : Option Addr :=
  dns n.text

/-- C.3: the old SGSN resolves the IP address of the new SGSN from the target ID by its logical
name; the name carries MCC and MNC, so that it works across PLMNs. -/
@[req "REQ-23003-C.3-001" "REQ-23003-C.3-002"]
def resolveNewSgsn {Addr : Type} (dns : List Char → Option Addr) (target : RncName) :
    Option Addr :=
  dns target.text

/-- Target IDs of different PLMNs (MNCs of the same length) have different logical names. -/
theorem rncName_injective {n m : RncName} (hl : n.plmn.mnc.length = m.plmn.mnc.length)
    (h : n.text = m.text) : n = m := by
  have h1 := IdName.parse?_text n
  rw [h, hl] at h1
  exact Option.some.inj (h1.symm.trans (IdName.parse?_text m))

/-! ## Annex E: sub-domains of `3gppnetwork.org` -/

/-- The five sub-domain formats of Table E.1. -/
inductive Format where
  /-- `<service_id>.mnc<MNC>.mcc<MCC>.3gppnetwork.org`. -/
  | network
  /-- `<service_id>.mnc<MNC>.mcc<MCC>.pub.3gppnetwork.org`. -/
  | pub
  /-- `<service_id>.mnc<MNC>.mcc<MCC>.ipxuni.3gppnetwork.org`. -/
  | ipxuni
  /-- `<service_id>.mcc<MCC>.visited-country.pub.3gppnetwork.org`. -/
  | visitedCountry
  /-- `<service_id>.nid<NID>.mnc<MNC>.mcc<MCC>.3gppnetwork.org`. -/
  | snpn
  deriving DecidableEq, Repr

/-- The intended usages of Table E.1. -/
inductive Usage where
  /-- Resolvable by network nodes only; resolutions from end user equipment fail. -/
  | networkNodesOnly
  /-- Resolvable by UEs and/or network nodes, at the expense of confidentiality of the
  network topology. -/
  | uesAndNodes
  /-- UNI interface, resolvable by UEs connected to an inter-PLMN IP network without Internet
  connectivity (for example IPX). -/
  | closedIpNetworkUes
  /-- In the visited country, resolvable by UEs and/or nodes, not specific to an operator. -/
  | visitedCountry
  /-- Stand-alone non-public network, resolvable by network nodes only. -/
  | snpnNodesOnly
  deriving DecidableEq, Repr

/-- The intended usage of each format. -/
def Format.usage : Format → Usage
  | .network => .networkNodesOnly
  | .pub => .uesAndNodes
  | .ipxuni => .closedIpNetworkUes
  | .visitedCountry => .visitedCountry
  | .snpn => .snpnNodesOnly

/-- Care should be taken when choosing the format: the format fitting an intended usage. -/
def Usage.recommendedFormat : Usage → Format
  | .networkNodesOnly => .network
  | .uesAndNodes => .pub
  | .closedIpNetworkUes => .ipxuni
  | .visitedCountry => .visitedCountry
  | .snpnNodesOnly => .snpn

theorem usage_recommendedFormat (u : Usage) : u.recommendedFormat.usage = u := by
  cases u <;> rfl

theorem recommendedFormat_usage (f : Format) : f.usage.recommendedFormat = f := by
  cases f <;> rfl

/-- A sub-domain name of one of the formats of Table E.1. The `<service_id>` is a chosen label
conformant to DNS naming conventions. -/
inductive Subdomain where
  | network (svc : List Char) (p : PlmnId)
  | pub (svc : List Char) (p : PlmnId)
  | ipxuni (svc : List Char) (p : PlmnId)
  | visitedCountry (svc : List Char) (mcc : Mcc)
  | snpn (svc : List Char) (nid : Nid) (p : PlmnId)

namespace Subdomain

/-- The format of a sub-domain name. -/
def format : Subdomain → Format
  | .network .. => .network
  | .pub .. => .pub
  | .ipxuni .. => .ipxuni
  | .visitedCountry .. => .visitedCountry
  | .snpn .. => .snpn

/-- The `<service_id>` label. -/
def svc : Subdomain → List Char
  | .network s _ => s
  | .pub s _ => s
  | .ipxuni s _ => s
  | .visitedCountry s _ => s
  | .snpn s _ _ => s

def post1 : List Char := ".3gppnetwork.org".toList
def postPub : List Char := ".pub.3gppnetwork.org".toList
def postIpx : List Char := ".ipxuni.3gppnetwork.org".toList
def postVisited : List Char := ".visited-country.pub.3gppnetwork.org".toList

/-- Printer: MNC padded to three digits, NID in hexadecimal digits (clause 12.7). -/
def text : Subdomain → List Char
  | .network s p => s ++ '.' :: printTail post1 p
  | .pub s p => s ++ '.' :: printTail postPub p
  | .ipxuni s p => s ++ '.' :: printTail postIpx p
  | .visitedCountry s m => s ++ '.' :: ("mcc".toList ++ (m.toChars ++ postVisited))
  | .snpn s n p => s ++ '.' :: ("nid".toList ++ (n.toChars ++ ('.' :: printTail post1 p)))

/-- Reads the `nid` form. -/
def parseSnpn? (isTwo : Bool) (svc r : List Char) : Option Subdomain := do
  let r1 ← stripPrefix? "nid".toList r
  let (f, r2) ← readN 11 r1
  let nid ← Nid.parse? f
  let r3 ← stripPrefix? ".".toList r2
  let p ← parseTail? post1 isTwo r3
  some (.snpn svc nid p)

/-- Reads the visited country form. -/
def parseVisited? (svc r : List Char) : Option Subdomain := do
  let r1 ← stripPrefix? "mcc".toList r
  let (f, r2) ← readN 3 r1
  let m ← Mcc.parse? f
  if r2 = postVisited then some (.visitedCountry svc m) else none

/-- Reads the three forms with a PLMN. -/
def parsePlmn? (isTwo : Bool) (svc r : List Char) : Option Subdomain :=
  ((parseTail? post1 isTwo r).map (.network svc)).or
    (((parseTail? postPub isTwo r).map (.pub svc)).or
      ((parseTail? postIpx isTwo r).map (.ipxuni svc)))

/-- Parser. -/
def parse? (isTwo : Bool) (cs : List Char) : Option Subdomain := do
  let (svc, r) ← breakAt '.' cs
  (parseSnpn? isTwo svc r).or ((parseVisited? svc r).or (parsePlmn? isTwo svc r))

/-- The service label is dot-free (it is a DNS label). -/
def WellFormed (d : Subdomain) : Prop := ∀ c ∈ d.svc, c ≠ '.'

theorem tail_not_snpn (r : List Char) (h : ∃ x, r = "mnc".toList ++ x) (isTwo : Bool) (s : List Char) :
    parseSnpn? isTwo s r = none := by
  obtain ⟨x, rfl⟩ := h
  simp [parseSnpn?, stripPrefix?]

theorem tail_not_visited (r : List Char) (h : ∃ x, r = "mnc".toList ++ x) (s : List Char) :
    parseVisited? s r = none := by
  obtain ⟨x, rfl⟩ := h
  simp [parseVisited?, stripPrefix?]

theorem visited_not_snpn (x : List Char) (isTwo : Bool) (s : List Char) :
    parseSnpn? isTwo s ("mcc".toList ++ x) = none := by
  simp [parseSnpn?, stripPrefix?]

theorem labels_start (p : PlmnId) (post : List Char) :
    ∃ x, printTail post p = "mnc".toList ++ x := by
  refine ⟨p.mnc.toChars3 ++ ".mcc".toList ++ p.mcc.toChars ++ post, ?_⟩
  simp [printTail, PlmnId.labels]

theorem parse?_text (d : Subdomain) (hd : d.WellFormed) (isTwo : Bool)
    (hl : match d with
      | .network _ p => isTwo = decide (p.mnc.length = 2)
      | .pub _ p => isTwo = decide (p.mnc.length = 2)
      | .ipxuni _ p => isTwo = decide (p.mnc.length = 2)
      | .visitedCountry .. => True
      | .snpn _ _ p => isTwo = decide (p.mnc.length = 2)) :
    parse? isTwo d.text = some d := by
  cases d with
  | network s p =>
    obtain ⟨x, hx⟩ := labels_start p post1
    simp only [text, parse?]
    rw [breakAt_append _ _ _ (show ∀ c ∈ s, c ≠ '.' from hd)]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [tail_not_snpn _ ⟨x, hx⟩, tail_not_visited _ ⟨x, hx⟩]
    have hl' : isTwo = decide (p.mnc.length = 2) := hl
    subst hl'
    simp [parsePlmn?, parseTail?_printTail]
  | pub s p =>
    obtain ⟨x, hx⟩ := labels_start p postPub
    simp only [text, parse?]
    rw [breakAt_append _ _ _ (show ∀ c ∈ s, c ≠ '.' from hd)]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [tail_not_snpn _ ⟨x, hx⟩, tail_not_visited _ ⟨x, hx⟩]
    have hl' : isTwo = decide (p.mnc.length = 2) := hl
    subst hl'
    have : parseTail? post1 (decide (p.mnc.length = 2)) (printTail postPub p) = none :=
      parseTail?_other (by decide) _ _
    simp [parsePlmn?, this, parseTail?_printTail]
  | ipxuni s p =>
    obtain ⟨x, hx⟩ := labels_start p postIpx
    simp only [text, parse?]
    rw [breakAt_append _ _ _ (show ∀ c ∈ s, c ≠ '.' from hd)]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [tail_not_snpn _ ⟨x, hx⟩, tail_not_visited _ ⟨x, hx⟩]
    have hl' : isTwo = decide (p.mnc.length = 2) := hl
    subst hl'
    have h1 : parseTail? post1 (decide (p.mnc.length = 2)) (printTail postIpx p) = none :=
      parseTail?_other (by decide) _ _
    have h2 : parseTail? postPub (decide (p.mnc.length = 2)) (printTail postIpx p) = none :=
      parseTail?_other (by decide) _ _
    simp [parsePlmn?, h1, h2, parseTail?_printTail]
  | visitedCountry s m =>
    have hm : m.toChars.length = 3 := by
      obtain ⟨a, b, c⟩ := m
      simp [Mcc.toChars, Mcc.digits, digitsToChars_length]
    simp only [text, parse?]
    rw [breakAt_append _ _ _ (show ∀ c ∈ s, c ≠ '.' from hd)]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [visited_not_snpn]
    simp only [Option.none_or]
    unfold parseVisited?
    rw [stripPrefix?_append]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [readN_append _ _ _ hm]
    simp [Mcc.parse?_toChars]
  | snpn s n p =>
    have hn : n.toChars.length = 11 := by simp [Nid.toChars]
    have hl' : isTwo = decide (p.mnc.length = 2) := hl
    subst hl'
    simp only [text, parse?]
    rw [breakAt_append _ _ _ (show ∀ c ∈ s, c ≠ '.' from hd)]
    simp only [Option.bind_eq_bind, Option.bind_some]
    unfold parseSnpn?
    rw [stripPrefix?_append]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [readN_append _ _ _ hn]
    simp only [Option.bind_some, Nid.parse?_toChars]
    rw [show ('.' :: printTail post1 p) = ".".toList ++ printTail post1 p from rfl,
      stripPrefix?_append]
    simp [parseTail?_printTail]

end Subdomain

/-- A proposed new sub-domain name is formatted in one of the formats of Table E.1, with a
`<service_id>` that is a label conformant to DNS naming conventions. -/
@[req "REQ-23003-E-003"]
def IsProposedSubdomain (name : List Char) : Prop :=
  ∃ d : Subdomain, isDnsLabel d.svc = true ∧ d.text = name

/-- Examples of Table E.1 (service label `svc`, MCC 345, MNC 12, NID 000007ed9d5). -/
example : String.ofList (Subdomain.network "svc".toList ⟨⟨3, 4, 5⟩, .two 1 2⟩).text =
    "svc.mnc012.mcc345.3gppnetwork.org" := by decide

example : String.ofList (Subdomain.pub "svc".toList ⟨⟨3, 4, 5⟩, .two 1 2⟩).text =
    "svc.mnc012.mcc345.pub.3gppnetwork.org" := by decide

example : String.ofList (Subdomain.ipxuni "svc".toList ⟨⟨3, 4, 5⟩, .two 1 2⟩).text =
    "svc.mnc012.mcc345.ipxuni.3gppnetwork.org" := by decide

example : String.ofList (Subdomain.visitedCountry "svc".toList ⟨3, 4, 5⟩).text =
    "svc.mcc345.visited-country.pub.3gppnetwork.org" := by decide

example : String.ofList (Subdomain.snpn "svc".toList
    (Nid.ofPen ⟨32473, by decide⟩ ⟨0xd5, by decide⟩) ⟨⟨3, 4, 5⟩, .two 1 2⟩).text =
    "svc.nid000007ed9d5.mnc012.mcc345.3gppnetwork.org" := by decide

example : (Subdomain.parse? true "svc.mnc012.mcc345.pub.3gppnetwork.org".toList).map
    Subdomain.format = some Format.pub := by decide

example : (Subdomain.parse? true "svc.mcc345.visited-country.pub.3gppnetwork.org".toList).map
    Subdomain.format = some Format.visitedCountry := by decide

/-! ### Registration of a new sub-domain (Annex E procedure) -/

/-- A Change Request to TS 23.003 proposing a new sub-domain name of `.3gppnetwork.org`. -/
structure ChangeRequest where
  /-- The working group meeting at which the CR is proposed. -/
  meeting : Nat
  /-- The proposed new sub-domain name, in one of the formats of Table E.1. -/
  subdomain : Subdomain

/-- A 3GPP member company that identifies the need for a new sub-domain shall propose a CR at
the earliest available meeting of the responsible working group. -/
@[req "REQ-23003-E-001"]
def ProposedAtEarliestMeeting (earliestAvailableMeeting : Nat) (cr : ChangeRequest) : Prop :=
  cr.meeting = earliestAvailableMeeting

/-- The CR proposes a new sub-domain name: one that is not already allocated, whatever the case
of its letters. -/
@[req "REQ-23003-E-002"]
def ProposesNewName (allocated : List (List Char)) (cr : ChangeRequest) : Prop :=
  cr.subdomain.text.map Char.toLower ∉ allocated.map (fun a => a.map Char.toLower)

/-- The decision of the responsible working group. -/
inductive Decision where
  | endorse
  | reject
  deriving DecidableEq, Repr

/-- The responsible working group checks the CR (once a format has been chosen) and either
endorses or rejects it. -/
@[req "REQ-23003-E-005"]
def wgDecision (check : Subdomain → Bool) (cr : ChangeRequest) : Decision :=
  if check cr.subdomain then .endorse else .reject

/-- The recipients of the Liaison Statement. -/
inductive Recipient where
  | gsmaNg
  | tsgCt
  | other (name : String)
  deriving DecidableEq, Repr

/-- The key points described by the LS. -/
structure LsContent where
  context : List Char
  service : List Char
  intendedUse : List Char
  involvedActors : List Char
  proposedName : List Char

/-- The LS describes the context. -/
@[req "REQ-23003-E-008"]
def LsContent.hasContext (l : LsContent) : Prop := l.context ≠ []

/-- The LS describes the service. -/
@[req "REQ-23003-E-009"]
def LsContent.hasService (l : LsContent) : Prop := l.service ≠ []

/-- The LS describes the intended use. -/
@[req "REQ-23003-E-010"]
def LsContent.hasIntendedUse (l : LsContent) : Prop := l.intendedUse ≠ []

/-- The LS names the involved actors. -/
@[req "REQ-23003-E-011"]
def LsContent.hasActors (l : LsContent) : Prop := l.involvedActors ≠ []

/-- The LS gives the proposed new sub-domain name, the one of the CR. -/
@[req "REQ-23003-E-012"]
def LsContent.hasProposedName (cr : ChangeRequest) (l : LsContent) : Prop :=
  l.proposedName = cr.subdomain.text

/-- The LS describes the five key points. -/
@[req "REQ-23003-E-007"]
def LsContent.Complete (cr : ChangeRequest) (l : LsContent) : Prop :=
  l.hasContext ∧ l.hasService ∧ l.hasIntendedUse ∧ l.hasActors ∧ l.hasProposedName cr

/-- A Liaison Statement sent by the responsible working group. -/
structure LiaisonStatement where
  to : Recipient
  cc : List Recipient
  content : LsContent

/-- If the CR is endorsed, the responsible working group sends an LS to the GSMA NG with
TSG-CT in copy, describing the key points. -/
@[req "REQ-23003-E-006"]
def LsObligation (cr : ChangeRequest) (d : Decision) (ls : Option LiaisonStatement) : Prop :=
  d = .endorse → ∃ l, ls = some l ∧ l.to = .gsmaNg ∧ .tsgCt ∈ l.cc ∧ l.content.Complete cr

/-- A rejected CR needs no LS. -/
theorem lsObligation_reject (cr : ChangeRequest) (ls : Option LiaisonStatement) :
    LsObligation cr .reject ls := by
  intro h; cases h

/-- A service that is already live and uses the `.gprs` domain name. -/
structure LiveService where
  usesGprs : Bool
  domain : List Char

/-- Services already defined to use the `.gprs` domain name continue to do so and shall not use
the new domain name `.3gppnetwork.org`. The case of letters is not significant. -/
@[req "REQ-23003-E-013"]
def GprsServicesUnchanged (services : List LiveService) : Prop :=
  ∀ s ∈ services, s.usesGprs = true →
    ".gprs".toList <:+ s.domain.map Char.toLower ∧
      ¬ ".3gppnetwork.org".toList <:+ s.domain.map Char.toLower

/-! ### Written-out digits of the logical names of Annex C -/

theorem hexFixedUpper_digit_or_AF (w n : Nat) :
    ∀ c ∈ hexFixedUpper w n, ('0' ≤ c ∧ c ≤ '9') ∨ ('A' ≤ c ∧ c ≤ 'F') := fun c hc => by
  simpa [isHexUpperChar] using hexFixedUpper_hexChars w n c hc

/-- In the old RA logical name the RAC and LAC are hexadecimal digits, and the MNC and MCC are
single digits in the range 0-9. -/
@[req "REQ-23003-C.1-002"]
theorem RaiName.text_digits (r : RaiName) :
    r.text = "rac".toList ++ hexFixedUpper 4 r.rac.val ++ ".lac".toList ++
      hexFixedUpper 4 r.lac.val ++ ".mnc".toList ++ r.plmn.mnc.toChars3 ++ ".mcc".toList ++
      r.plmn.mcc.toChars ++ ".gprs".toList ∧
    (∀ c ∈ hexFixedUpper 4 r.rac.val ++ hexFixedUpper 4 r.lac.val,
      ('0' ≤ c ∧ c ≤ '9') ∨ ('A' ≤ c ∧ c ≤ 'F')) ∧
    (∀ c ∈ r.plmn.mcc.toChars, '0' ≤ c ∧ c ≤ '9') ∧
    (∀ c ∈ r.plmn.mnc.toChars3, '0' ≤ c ∧ c ≤ '9') := by
  have h := plmn_single_digits r.plmn
  refine ⟨?_, fun c hc => ?_, h.1, h.2.1⟩
  · simp [RaiName.text, printTail, PlmnId.labels, gprs]
  · rcases List.mem_append.mp hc with hc | hc <;> exact hexFixedUpper_digit_or_AF _ _ c hc

/-- In the NRI logical name the NRI, RAC and LAC are hexadecimal digits, and the MNC and MCC are
single digits in the range 0-9. -/
@[req "REQ-23003-C.1-009"]
theorem NriName.text_digits (n : NriName) :
    n.text = "nri".toList ++ hexFixedUpper 4 n.nri.val ++ ".rac".toList ++
      hexFixedUpper 4 n.rai.rac.val ++ ".lac".toList ++ hexFixedUpper 4 n.rai.lac.val ++
      ".mnc".toList ++ n.rai.plmn.mnc.toChars3 ++ ".mcc".toList ++ n.rai.plmn.mcc.toChars ++
      ".gprs".toList ∧
    (∀ c ∈ hexFixedUpper 4 n.nri.val ++ hexFixedUpper 4 n.rai.rac.val ++
      hexFixedUpper 4 n.rai.lac.val, ('0' ≤ c ∧ c ≤ '9') ∨ ('A' ≤ c ∧ c ≤ 'F')) ∧
    (∀ c ∈ n.rai.plmn.mcc.toChars, '0' ≤ c ∧ c ≤ '9') ∧
    (∀ c ∈ n.rai.plmn.mnc.toChars3, '0' ≤ c ∧ c ≤ '9') := by
  have h := plmn_single_digits n.rai.plmn
  refine ⟨?_, fun c hc => ?_, h.1, h.2.1⟩
  · simp [NriName.text, RaiName.text, printTail, PlmnId.labels, gprs]
  · rcases List.mem_append.mp hc with hc | hc
    · rcases List.mem_append.mp hc with hc | hc <;> exact hexFixedUpper_digit_or_AF _ _ c hc
    · exact hexFixedUpper_digit_or_AF _ _ c hc

/-- In the GSN and target ID logical names the identifier is hexadecimal digits, and the MNC and
MCC are single digits in the range 0-9. -/
@[req "REQ-23003-C.2-002" "REQ-23003-C.3-003"]
theorem IdName.text_digits {kind : String} (n : IdName kind) :
    n.text = kind.toList ++ hexFixedUpper 4 n.id.val ++ ".mnc".toList ++ n.plmn.mnc.toChars3 ++
      ".mcc".toList ++ n.plmn.mcc.toChars ++ ".gprs".toList ∧
    (∀ c ∈ hexFixedUpper 4 n.id.val, ('0' ≤ c ∧ c ≤ '9') ∨ ('A' ≤ c ∧ c ≤ 'F')) ∧
    (∀ c ∈ n.plmn.mcc.toChars, '0' ≤ c ∧ c ≤ '9') ∧
    (∀ c ∈ n.plmn.mnc.toChars3, '0' ≤ c ∧ c ≤ '9') := by
  have h := plmn_single_digits n.plmn
  refine ⟨?_, hexFixedUpper_digit_or_AF _ _, h.1, h.2.1⟩
  simp [IdName.text, printTail, PlmnId.labels, gprs]

end FiveGLean.TS23003.Annexes
