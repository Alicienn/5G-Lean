/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23003.Plmn

/-!
# TS 23.122: access technologies, PLMN selector data, HPLMN matching

Shared types of the idle mode NAS functions of the UE (the specification calls
it the MS):

* access technologies and PLMN/access technology combinations (clause 1.2);
* the "country" of an MCC (clause 1.2), used by the higher priority PLMN search
  of clause 4.4.3.3;
* the SIM and ME data of the PLMN selector files (clauses 3 and 4.4.3.0);
* the HPLMN matching criteria of Annex A.

Status: formalized. Level target: N3 + N4.
-/

namespace FiveGLean.TS23122

open FiveGLean.Spec
open FiveGLean.TS23003 (PlmnId Mcc Mnc Digit)

/-! ## Access technologies -/

/-- The access technologies of clause 1.2. E-UTRAN and satellite E-UTRAN come in
WB-S1 and NB-S1 variants. -/
inductive AccessTech where
  | gsm
  | gsmCompact
  | ecGsmIot
  | utran
  | eutranWb
  | eutranNb
  | satEutranWb
  | satEutranNb
  | ngRan
  | satNgRan
  | cdma1xRtt
  | cdmaHrpd
  deriving DecidableEq, Repr, Inhabited

namespace AccessTech

/-- Every access technology. -/
def all : List AccessTech :=
  [.gsm, .gsmCompact, .ecGsmIot, .utran, .eutranWb, .eutranNb, .satEutranWb,
   .satEutranNb, .ngRan, .satNgRan, .cdma1xRtt, .cdmaHrpd]

/-- Access through satellite (NG-RAN or E-UTRAN). -/
def isSatellite : AccessTech → Bool
  | .satEutranWb | .satEutranNb | .satNgRan => true
  | _ => false

/-- NG-RAN, terrestrial or satellite. -/
def isNgRan : AccessTech → Bool
  | .ngRan | .satNgRan => true
  | _ => false

/-- E-UTRAN, terrestrial or satellite, WB or NB. -/
def isEutran : AccessTech → Bool
  | .eutranWb | .eutranNb | .satEutranWb | .satEutranNb => true
  | _ => false

/-- GERAN, in the wide sense of GSM, GSM COMPACT and EC-GSM-IoT. -/
def isGeran : AccessTech → Bool
  | .gsm | .gsmCompact | .ecGsmIot => true
  | _ => false

/-- Access technologies that only support GPRS services (EXAMPLE of the
definition of "allowable PLMN/access technology combination"). -/
def gprsOnly (t : AccessTech) : Bool := t.isEutran || t.isNgRan

theorem mem_all (t : AccessTech) : t ∈ all := by cases t <;> simp [all]

end AccessTech

/-- A PLMN/access technology combination. -/
structure Combo where
  plmn : PlmnId
  rat : AccessTech
  deriving DecidableEq, Repr

/-! ## Countries (clause 1.2) -/

/-- The country identified by an MCC value: each MCC is a country, except that
the ranges 310 to 316, 404 to 406, 440 to 441, 460 to 461 and 234 to 235 each
identify a single country. -/
def countryOfMcc (m : Nat) : Nat :=
  if 310 ≤ m ∧ m ≤ 316 then 310
  else if 404 ≤ m ∧ m ≤ 406 then 404
  else if 440 ≤ m ∧ m ≤ 441 then 440
  else if 460 ≤ m ∧ m ≤ 461 then 460
  else if 234 ≤ m ∧ m ≤ 235 then 234
  else m

/-- The country of a PLMN. -/
def countryOf (p : PlmnId) : Nat := countryOfMcc p.mcc.value

/-- Two PLMNs are of the same country (Annex B: only if their MCC values
identify the same country). -/
def sameCountry (a b : PlmnId) : Bool := countryOf a == countryOf b

theorem sameCountry_refl (p : PlmnId) : sameCountry p p = true := by
  simp [sameCountry]

theorem sameCountry_symm (a b : PlmnId) : sameCountry a b = sameCountry b a := by
  unfold sameCountry
  by_cases h : countryOf a = countryOf b
  · rw [h]
  · have h' : ¬countryOf b = countryOf a := fun e => h e.symm
    rw [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr h']

#guard countryOfMcc 313 == countryOfMcc 310
#guard countryOfMcc 235 == countryOfMcc 234
#guard countryOfMcc 208 != countryOfMcc 228

/-! ## SIM and ME selector data -/

/-- An entry of a "PLMN Selector with Access Technology" data file: a PLMN and
the access technologies it indicates (`[]`: no particular access technology is
indicated). -/
structure SelectorEntry where
  plmn : PlmnId
  ats : List AccessTech := []
  deriving DecidableEq, Repr

/-- The access technologies of an entry that the ME uses: all the supported
ones when the entry indicates none; otherwise the indicated ones that the ME
supports. An entry that only indicates unsupported technologies is ignored
(the result is empty). -/
@[req "REQ-23122-4.4.3.0-006" "REQ-23122-4.4.3.0-007" "REQ-23122-4.4.3.0-008"]
def entryAts (supported : List AccessTech) (e : SelectorEntry) : List AccessTech :=
  if e.ats.isEmpty then supported else e.ats.filter (· ∈ supported)

/-- The PLMN/access technology combinations of one entry. -/
def entryCombos (supported : List AccessTech) (e : SelectorEntry) : List Combo :=
  (entryAts supported e).map (⟨e.plmn, ·⟩)

/-- The combinations of a selector file, in priority order. -/
def fileCombos (supported : List AccessTech) (f : List SelectorEntry) : List Combo :=
  f.flatMap (entryCombos supported)

theorem mem_entryCombos {supported : List AccessTech} {e : SelectorEntry} {c : Combo}
    (h : c ∈ entryCombos supported e) : c.plmn = e.plmn := by
  unfold entryCombos at h
  rw [List.mem_map] at h
  obtain ⟨_, _, rfl⟩ := h
  rfl

/-- The part of the SIM (USIM) data used for PLMN selection. -/
structure Sim where
  /-- The HPLMN code derived from the IMSI. -/
  imsiHplmn : PlmnId
  /-- The EHPLMN list; `[]` when it is not present or is empty. -/
  ehplmn : List PlmnId := []
  /-- The "User Controlled PLMN Selector with Access Technology" data file. -/
  userSel : List SelectorEntry := []
  /-- The "Operator Controlled PLMN Selector with Access Technology" data file. -/
  opSel : List SelectorEntry := []
  /-- The SIM has access technology information storage. -/
  hasAtStorage : Bool := true
  /-- The "PLMN Selector" data file of a SIM without access technology
  information storage. -/
  plmnSelector : List PlmnId := []
  /-- The "Operator controlled lower selection-priority PLMN selector with access
  technology" list in the USIM (`none`: not provisioned). -/
  lowerSel : Option (List SelectorEntry) := none
  /-- The "Priority" leaf: `true` for "Descending priority". -/
  lowerDescending : Bool := true
  /-- The "investigation scan" indication of clause 4.4.3.4. -/
  investigationScan : Bool := false

/-- What the ME stores locally and, for the Operator controlled PLMN selector,
the origin of its last update (clause 4.4.3.1.1, requirement p). -/
structure MeStore where
  /-- "Operator Controlled PLMN Selector with Access Technology" stored in the ME. -/
  opSel : Option (List SelectorEntry) := none
  /-- The last update of the ME list was due to steering of roaming information
  containing a list of preferred PLMN/access technology combinations. -/
  opSelFromSor : Bool := false
  /-- The lower selection-priority list provisioned in the ME (TS 24.368). -/
  lowerSel : Option (List SelectorEntry) := none

namespace Sim

/-- The home PLMN identities used for network selection: the EHPLMN list if it
is present and not empty, otherwise the HPLMN derived from the IMSI. -/
@[req "REQ-23122-4.4.3.0-012"]
def homeList (s : Sim) : List PlmnId :=
  if s.ehplmn.isEmpty then [s.imsiHplmn] else s.ehplmn

/-- A PLMN is "home" (HPLMN, or an EHPLMN when the EHPLMN list is present). -/
def isHome (s : Sim) (p : PlmnId) : Bool := s.homeList.contains p

/-- A visited PLMN: different from the home PLMN(s) of the definition. -/
def isVisited (s : Sim) (p : PlmnId) : Bool := !s.isHome p

theorem homeList_ne_nil (s : Sim) : s.homeList ≠ [] := by
  unfold homeList
  by_cases h : s.ehplmn.isEmpty = true
  · rw [ite_eq_left h]; simp
  · rw [ite_eq_right h]
    intro e
    exact h (by rw [e]; rfl)

/-- The HPLMN derived from the IMSI that is not in a non-empty EHPLMN list is
treated as a visited PLMN (clause 1.2, "Equivalent HPLMN list"). -/
theorem imsiHplmn_visited {s : Sim} (hne : s.ehplmn.isEmpty = false)
    (h : s.imsiHplmn ∉ s.ehplmn) : s.isVisited s.imsiHplmn = true := by
  unfold isVisited isHome homeList
  rw [ite_eq_right (by simp [hne])]
  simp [h]

/-- The user controlled selector: the data file, or the "PLMN Selector" file of
a SIM without access technology storage. -/
@[req "REQ-23122-4.4.3.1.1-004"]
def userEntries (s : Sim) : List SelectorEntry :=
  if s.hasAtStorage then s.userSel else s.plmnSelector.map (⟨·, []⟩)

/-- The operator controlled selector used for bullet iii: the ME list if its last
update came from steering of roaming, otherwise the list in the SIM (or, when the
SIM holds none, the ME list). -/
@[req "REQ-23122-4.4.3.0-003" "REQ-23122-4.4.3.1.1-020" "REQ-23122-4.4.3.1.1-021"]
def operatorEntries (s : Sim) (me : MeStore) : List SelectorEntry :=
  if !s.hasAtStorage then []
  else
    match me.opSel with
    | some l => if me.opSelFromSor || s.opSel.isEmpty then l else s.opSel
    | none => s.opSel

/-- The lower selection-priority list: the USIM list has precedence over the ME
list; an ME that does not support it treats it as empty. -/
@[req "REQ-23122-4.4.3.0-004" "REQ-23122-4.4.3.0-005"]
def lowerEntries (s : Sim) (me : MeStore) (meSupports : Bool) : List SelectorEntry :=
  if !meSupports then []
  else
    match s.lowerSel with
    | some l => l
    | none => me.lowerSel.getD []

end Sim

/-! ## HPLMN matching criteria (Annex A) -/

/-- The MCC is in the range 310 to 316 (PCS1900 for North America). -/
def inNaRange (m : Mcc) : Bool := 310 ≤ m.value && m.value ≤ 316

/-- HPLMN matching of the SIM PLMN (`sim`, from the IMSI or the EHPLMN list)
against the broadcast PLMN (`bcch`, where a two digit MNC stands for "third digit
is hex F"). `na` says that the MS supports PCS1900 for North America. -/
@[req "REQ-23122-A-006" "REQ-23122-A-007" "REQ-23122-A-008" "REQ-23122-A-009"]
def hplmnMatch (na : Bool) (sim bcch : PlmnId) : Bool :=
  sim.mcc == bcch.mcc &&
  match bcch.mnc with
  | .three a b c => sim.mnc == .three a b c
  | .two a b =>
    match sim.mnc with
    | .two x y => !(na && inNaRange bcch.mcc) && x == a && y == b
    | .three x y z =>
      (!(na && inNaRange bcch.mcc) || z == 0) && x == a && y == b

/-- The matching procedure over the IMSI, or over all entries of a non-empty
EHPLMN list until a match is found. -/
@[req "REQ-23122-A-010" "REQ-23122-A-011" "REQ-23122-A-018" "REQ-23122-A-019"]
def matchesHome (na : Bool) (s : Sim) (bcch : PlmnId) : Bool :=
  s.homeList.any (hplmnMatch na · bcch)

/-- The North American mobile applies the same first three rules and the "0
suffix" rule; a mobile that does not support PCS1900 for NA compares only the
first two digits. -/
@[req "REQ-23122-A-012" "REQ-23122-A-015" "REQ-23122-A-016" "REQ-23122-A-017"]
theorem hplmnMatch_na_outside {sim bcch : PlmnId} (h : inNaRange bcch.mcc = false) :
    hplmnMatch true sim bcch = hplmnMatch false sim bcch := by
  simp [hplmnMatch, h]

/-- A PLMN identity matches itself (without the NA suffix rule). -/
theorem hplmnMatch_refl (p : PlmnId) : hplmnMatch false p p = true := by
  obtain ⟨mcc, mnc⟩ := p
  cases mnc <;> simp [hplmnMatch]

/-! ## Assumptions and guidance of Annex A -/

/-- The number of digits of an MNC. A broadcast two digit MNC stands for the hex
value F in the third position. -/
@[req "REQ-23122-A-001" "REQ-23122-A-003"]
def mncDigits (m : Mnc) : Nat := m.length

theorem mncDigits_range (m : Mnc) : mncDigits m = 2 ∨ mncDigits m = 3 := by
  cases m <;> simp [mncDigits, Mnc.length, Mnc.digits]

/-- A SIM of North American PCS1900 stores a three digit MNC, with 0 as third
digit for a network that still broadcasts two. -/
@[req "REQ-23122-A-002" "REQ-23122-A-004"]
def naSimWellFormed (sim : PlmnId) : Bool := !inNaRange sim.mcc || mncDigits sim.mnc == 3

/-- Outside the transition, the networks of one country all broadcast MNCs of the
same length. -/
@[req "REQ-23122-A-005"]
def uniformMncLength (networks : List PlmnId) : Prop :=
  ∀ a ∈ networks, ∀ b ∈ networks, countryOf a = countryOf b → mncDigits a.mnc = mncDigits b.mnc

/-- With a three digit broadcast MNC, both kinds of MS compare all three digits. -/
@[req "REQ-23122-A-013" "REQ-23122-A-014"]
theorem hplmnMatch_three (na : Bool) (sim : PlmnId) (mcc : Mcc) (a b c : Digit) :
    hplmnMatch na sim ⟨mcc, .three a b c⟩ = (sim.mcc == mcc && sim.mnc == .three a b c) := rfl

/-- The three digit code of an operator that used the two digit code `xy`. -/
@[req "REQ-23122-A-020" "REQ-23122-A-021"]
def transitionCode (x y : Digit) : Mnc := .three x y 0

/-- A new three digit operator sharing the first two digits of an existing one
must not use 0 as third digit. -/
@[req "REQ-23122-A-022"]
def newOperatorCodeOk (z : Digit) : Bool := z != 0

/-- With the guidance followed, a North American SIM of the old operator does not
match the new one, and still matches its own network after the change. -/
theorem transition_no_confusion (mcc : Mcc) (x y z : Digit) (h : newOperatorCodeOk z = true) :
    hplmnMatch true ⟨mcc, transitionCode x y⟩ ⟨mcc, .three x y z⟩ = false ∧
      hplmnMatch true ⟨mcc, transitionCode x y⟩ ⟨mcc, .three x y 0⟩ = true := by
  have hz : (0 : Digit) ≠ z := by
    simp only [newOperatorCodeOk, bne_iff_ne, ne_eq] at h
    exact fun e => h e.symm
  constructor
  · simp [hplmnMatch, transitionCode, hz]
  · simp [hplmnMatch, transitionCode]

private def mcc310 : Mcc := ⟨3, 1, 0⟩
private def mcc208 : Mcc := ⟨2, 0, 8⟩

-- A network broadcasting `15F` matches a SIM with MNC `150` in North America only with the
-- suffix rule, and with `15x` elsewhere (first two digits).
#guard hplmnMatch true ⟨mcc310, .three 1 5 0⟩ ⟨mcc310, .two 1 5⟩
#guard !hplmnMatch true ⟨mcc310, .three 1 5 1⟩ ⟨mcc310, .two 1 5⟩
#guard hplmnMatch true ⟨mcc208, .three 1 5 1⟩ ⟨mcc208, .two 1 5⟩
#guard !hplmnMatch false ⟨mcc208, .three 1 5 0⟩ ⟨mcc310, .two 1 5⟩
#guard !hplmnMatch false ⟨mcc208, .two 1 5⟩ ⟨mcc208, .three 1 5 0⟩

end FiveGLean.TS23122
