/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23122.Disaster
import FiveGLean.TS23122.Manual
import FiveGLean.TS23122.Sidelink
import FiveGLean.TS23122.Service
import FiveGLean.TS23122.SorNetwork

/-!
# TS 23.122: list items and options of selection, disaster roaming and steering

Alternatives that the clauses spell out item by item: the options after a failed
registration for PC5 services (clauses 3.1B to 3.1D and 3.9A), limited service
(clause 3.5), CAG filtering and disaster roaming in automatic mode (clause
4.4.3.1.1), leaving a manually selected PLMN (clause 4.4.3.1.2) and the steering
of roaming messages of annex C.

Status: formalized. Level target: N3 + N4.
-/

namespace FiveGLean.TS23122

open FiveGLean.Spec FiveGLean.TS23003

/-! ## After a "not allowed" failure for PC5 services (clauses 3.1B to 3.9A) -/

/-- Item B): the MS may return to the stored duplicate selection mode. -/
@[req "REQ-23122-3.1B-032" "REQ-23122-3.1C-029" "REQ-23122-3.1D-029" "REQ-23122-3.9A-025"]
theorem notAllowed_may_return (common refused : Bool) :
    Fallback.returnToStored ∈ fallbacks .notAllowed common refused := by
  cases common <;> simp [fallbacks]

/-- Item C): the MS may select again, excluding the networks that failed. -/
@[req "REQ-23122-3.1B-033" "REQ-23122-3.1C-030" "REQ-23122-3.1D-030" "REQ-23122-3.9A-026"]
theorem notAllowed_may_reselect (common refused : Bool) :
    Fallback.reselectExcluding ∈ fallbacks .notAllowed common refused := by
  cases common <;> simp [fallbacks]

/-! ## Limited service state (clause 3.5) -/

/-- An MS without a valid SIM camps for emergency calls and sends no ordinary
location registration request, so the PLMN need not know that it is there. -/
@[req "REQ-23122-3.5-021"]
theorem presence_unknown_plmn (l : Limited) (hm : l.snpnMode = false) (hs : l.validSim = false)
    (hn : l.nbS1 = false) : mayEmergencyCamp l = true ∧ mayRequestLr l .ordinary = false := by
  simp [mayEmergencyCamp, mayRequestLr, hm, hs, hn]

/-- The same in SNPN access operation mode, without a valid entry of subscriber
data. -/
@[req "REQ-23122-3.5-022"]
theorem presence_unknown_snpn (l : Limited) (hm : l.snpnMode = true) (hv : l.validEntry = false)
    (hn : l.nbS1 = false) : mayEmergencyCamp l = true ∧ mayRequestLr l .ordinary = false := by
  simp [mayEmergencyCamp, mayRequestLr, hm, hv, hn]

/-! ## CAG cells with a non-empty "CAG information list" (clause 4.4.3.1.1) -/

namespace SelContext

variable (X : SelContext)

/-- The entry of the "CAG information list" for the PLMN of the cell. -/
def cagEntry (d : Detection) : Option CagEntry := X.cag.find? (·.plmn == d.combo.plmn)

/-- Item A): a CAG cell is considered only if one of its CAG-IDs is authorized by
the entry of the PLMN. -/
@[req "REQ-23122-4.4.3.1.1-057"]
theorem cagOk_cagCell (d : Detection) (ids : List Nat) (hs : X.cfg.cagSupported = true)
    (hr : d.combo.rat.isNgRan = true) (hne : X.cag.isEmpty = false) (hc : d.cagIds = some ids) :
    X.cagOk d = true ↔ ∃ e, X.cagEntry d = some e ∧ ∃ i ∈ ids, i ∈ e.allowed := by
  simp only [cagOk, cagEntry, hs, hr, hne, hc, Bool.and_self, Bool.not_true, Bool.false_eq_true,
    ite_false]
  cases X.cag.find? (·.plmn == d.combo.plmn) <;> simp

/-- Item B), first case: a cell that is not a CAG cell is considered when the list
has no entry for the PLMN. -/
@[req "REQ-23122-4.4.3.1.1-058"]
theorem cagOk_noEntry (d : Detection) (hs : X.cfg.cagSupported = true)
    (hr : d.combo.rat.isNgRan = true) (hne : X.cag.isEmpty = false) (hc : d.cagIds = none)
    (he : X.cagEntry d = none) : X.cagOk d = true := by
  unfold cagEntry at he
  simp [cagOk, hs, hr, hne, hc, he]

/-- Item B), second case: a cell that is not a CAG cell is considered when the
entry of the PLMN does not restrict the MS to CAG cells, and only then. -/
@[req "REQ-23122-4.4.3.1.1-059"]
theorem cagOk_entry (d : Detection) (e : CagEntry) (hs : X.cfg.cagSupported = true)
    (hr : d.combo.rat.isNgRan = true) (hne : X.cag.isEmpty = false) (hc : d.cagIds = none)
    (he : X.cagEntry d = some e) : X.cagOk d = !e.onlyViaCag := by
  unfold cagEntry at he
  simp [cagOk, hs, hr, hne, hc, he]

end SelContext

/-! ## Cells offering disaster roaming (clause 4.4.3.1.1) -/

/-- The radio access of a disaster clause: MINT concerns NG-RAN and MINT-EPS
E-UTRAN. -/
inductive DisasterRan where
  | ng
  | eps
  deriving DecidableEq, Repr

/-- Whether the access technology belongs to the radio access. -/
def DisasterRan.covers : DisasterRan → AccessTech → Bool
  | .ng, t => t.isNgRan
  | .eps, t => t.isEutran

/-- The cells of the PLMN `q` on that radio access, each with its TAI, that
broadcast the disaster related indication (item A) or a list that includes the
determined PLMN with disaster condition (item B). -/
def offeringCells (r : DisasterRan) (cells : List (Detection × Area)) (q det : PlmnId) :
    List (Detection × Area) :=
  cells.filter fun x => x.1.combo.plmn == q && r.covers x.1.combo.rat && SelContext.offers x.1 det

theorem mem_offeringCells (r : DisasterRan) (cells : List (Detection × Area)) (q det : PlmnId)
    (x : Detection × Area) : x ∈ offeringCells r cells q det ↔
      x ∈ cells ∧ x.1.combo.plmn = q ∧ r.covers x.1.combo.rat = true ∧
        (x.1.disasterIndication = true ∨ det ∈ x.1.disasterList) := by
  simp [offeringCells, SelContext.offers, and_assoc]

/-- The MS disregards the restriction of the combination of the PLMN. -/
def disregardsRestriction (r : DisasterRan) (cells : List (Detection × Area)) (q det : PlmnId) :
    Bool :=
  !(offeringCells r cells q det).isEmpty

/-- The TAIs whose presence in the forbidden lists the MS disregards, and which it
removes from them when the combination is selected. -/
def disasterAreas (r : DisasterRan) (cells : List (Detection × Area)) (q det : PlmnId) :
    List Area :=
  (offeringCells r cells q det).map (·.2)

theorem disregardsRestriction_iff (r : DisasterRan) (cells : List (Detection × Area))
    (q det : PlmnId) : disregardsRestriction r cells q det = true ↔
      ∃ x ∈ cells, x.1.combo.plmn = q ∧ r.covers x.1.combo.rat = true ∧
        (x.1.disasterIndication = true ∨ det ∈ x.1.disasterList) := by
  simp only [disregardsRestriction, Bool.not_eq_eq_eq_not, Bool.not_true, List.isEmpty_eq_false_iff]
  constructor
  · intro h
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ h
    exact ⟨x, (mem_offeringCells r cells q det x).mp hx⟩
  · rintro ⟨x, hx⟩
    exact List.ne_nil_of_mem ((mem_offeringCells r cells q det x).mpr hx)

theorem mem_disasterAreas (r : DisasterRan) (cells : List (Detection × Area)) (q det : PlmnId)
    (a : Area) : a ∈ disasterAreas r cells q det ↔
      ∃ d, (d, a) ∈ cells ∧ d.combo.plmn = q ∧ r.covers d.combo.rat = true ∧
        (d.disasterIndication = true ∨ det ∈ d.disasterList) := by
  simp [disasterAreas, mem_offeringCells]

/-- MINT, restriction list: disregarded for an NG-RAN cell offering by either
means. -/
@[req "REQ-23122-4.4.3.1.1-060" "REQ-23122-4.4.3.1.1-061"]
theorem disregards_restriction_ng (d : Detection) (a : Area) (det : PlmnId)
    (hr : d.combo.rat.isNgRan = true)
    (ho : d.disasterIndication = true ∨ det ∈ d.disasterList) :
    disregardsRestriction .ng [(d, a)] d.combo.plmn det = true :=
  (disregardsRestriction_iff _ _ _ _).mpr ⟨(d, a), by simp, rfl, hr, ho⟩

/-- MINT, forbidden tracking areas: the TAI of such a cell is disregarded. -/
@[req "REQ-23122-4.4.3.1.1-062" "REQ-23122-4.4.3.1.1-063"]
theorem disregards_area_ng (d : Detection) (a : Area) (det : PlmnId)
    (hr : d.combo.rat.isNgRan = true)
    (ho : d.disasterIndication = true ∨ det ∈ d.disasterList) :
    a ∈ disasterAreas .ng [(d, a)] d.combo.plmn det :=
  (mem_disasterAreas _ _ _ _ _).mpr ⟨d, by simp, rfl, hr, ho⟩

/-- MINT-EPS, restriction list: the same for an E-UTRAN cell. -/
@[req "REQ-23122-4.4.3.1.1-064" "REQ-23122-4.4.3.1.1-065"]
theorem disregards_restriction_eps (d : Detection) (a : Area) (det : PlmnId)
    (hr : d.combo.rat.isEutran = true)
    (ho : d.disasterIndication = true ∨ det ∈ d.disasterList) :
    disregardsRestriction .eps [(d, a)] d.combo.plmn det = true :=
  (disregardsRestriction_iff _ _ _ _).mpr ⟨(d, a), by simp, rfl, hr, ho⟩

/-- MINT-EPS, forbidden tracking areas: the TAI of such a cell is disregarded. -/
@[req "REQ-23122-4.4.3.1.1-066" "REQ-23122-4.4.3.1.1-067"]
theorem disregards_area_eps (d : Detection) (a : Area) (det : PlmnId)
    (hr : d.combo.rat.isEutran = true)
    (ho : d.disasterIndication = true ∨ det ∈ d.disasterList) :
    a ∈ disasterAreas .eps [(d, a)] d.combo.plmn det :=
  (mem_disasterAreas _ _ _ _ _).mpr ⟨d, by simp, rfl, hr, ho⟩

/-- "PLMNs with E-UTRAN not allowed" is disregarded exactly when some E-UTRAN
cell of the PLMN offers disaster roaming by either means. -/
@[req "REQ-23122-4.4.3.1.1-068" "REQ-23122-4.4.3.1.1-069"]
theorem disregards_eutran_not_allowed (cells : List (Detection × Area)) (q det : PlmnId) :
    disregardsRestriction .eps cells q det = true ↔
      ∃ x ∈ cells, x.1.combo.plmn = q ∧ x.1.combo.rat.isEutran = true ∧
        (x.1.disasterIndication = true ∨ det ∈ x.1.disasterList) :=
  disregardsRestriction_iff .eps cells q det

/-- Selecting an NG-RAN combination removes the TAIs of its offering cells from
the 5GS forbidden tracking area lists. -/
@[req "REQ-23122-4.4.3.1.1-070" "REQ-23122-4.4.3.1.1-071"]
theorem selected_removes_areas_ng (s : Lists) (c : Combo) (cells : List (Detection × Area))
    (det : PlmnId) (a : Area) (l : AreaList) (hr : c.rat.isNgRan = true)
    (hl : l = .ta5gsRoaming ∨ l = .ta5gsRegional)
    (ha : a ∈ disasterAreas .ng cells c.plmn det) :
    (l, a) ∉ (SelContext.onDisasterSelected s c (disasterAreas .ng cells c.plmn det)).areas := by
  have hn : c.rat.isEutran = false := by
    revert hr; cases c.rat <;> simp [AccessTech.isNgRan, AccessTech.isEutran]
  rcases hl with rfl | rfl <;> simp [SelContext.onDisasterSelected, hr, hn, ha]

/-- Selecting an E-UTRAN combination removes the TAIs of its offering cells from
the EPS forbidden tracking area lists. -/
@[req "REQ-23122-4.4.3.1.1-072" "REQ-23122-4.4.3.1.1-073"]
theorem selected_removes_areas_eps (s : Lists) (c : Combo) (cells : List (Detection × Area))
    (det : PlmnId) (a : Area) (l : AreaList) (hr : c.rat.isEutran = true)
    (hl : l = .taRoaming ∨ l = .taRegional)
    (ha : a ∈ disasterAreas .eps cells c.plmn det) :
    (l, a) ∉ (SelContext.onDisasterSelected s c (disasterAreas .eps cells c.plmn det)).areas := by
  have hn : c.rat.isNgRan = false := by
    revert hr; cases c.rat <;> simp [AccessTech.isNgRan, AccessTech.isEutran]
  rcases hl with rfl | rfl <;>
    simp [SelContext.onDisasterSelected, hr, hn, ha, Lists.removeSoft]

/-! ## Leaving a manually selected PLMN (clause 4.4.3.1.2) -/

/-- Emergency service cannot be had from limited service state. -/
def emergencyUnavailableFrom (broadcastsSupport registrationRejected attachRejected : Bool) :
    Bool :=
  !broadcastsSupport || registrationRejected || attachRejected

/-- RLOS cannot be had from limited service state. -/
def rlosUnavailableFrom (broadcastsSupport attachRejected tauRejected : Bool) : Bool :=
  !broadcastsSupport || attachRejected || tauRejected

/-- Item iii): an emergency call in limited service state that the network cannot
serve ends the manual choice. -/
@[req "REQ-23122-4.4.3.1.2-059"]
theorem leaves_for_emergency (m : ManualStay) (b r a : Bool) (hu : m.userEmergencyCall = true)
    (hl : m.limitedService = true)
    (he : m.emergencyUnavailable = emergencyUnavailableFrom b r a)
    (hf : b = false ∨ r = true ∨ a = true) : mayLeaveManual m = true := by
  have : m.emergencyUnavailable = true := by
    rw [he]; rcases hf with h | h | h <;> simp [emergencyUnavailableFrom, h]
  simp [mayLeaveManual, hu, hl, this]

/-- The same for access to RLOS. -/
@[req "REQ-23122-4.4.3.1.2-060"]
theorem leaves_for_rlos (m : ManualStay) (b a t : Bool) (hu : m.userRlos = true)
    (hl : m.limitedService = true) (he : m.rlosUnavailable = rlosUnavailableFrom b a t)
    (hf : b = false ∨ a = true ∨ t = true) : mayLeaveManual m = true := by
  have : m.rlosUnavailable = true := by
    rw [he]; rcases hf with h | h | h <;> simp [rlosUnavailableFrom, h]
  simp [mayLeaveManual, hu, hl, this]

/-- An emergency call in normal service that cannot be completed over IMS also
ends the manual choice. -/
@[req "REQ-23122-4.4.3.1.2-061"]
theorem leaves_for_ims_emergency (m : ManualStay) (hu : m.userEmergencyCall = true)
    (hl : m.limitedService = false) (hf : m.normalServiceEmergencyFails = true) :
    mayLeaveManual m = true := by
  simp [mayLeaveManual, hu, hl, hf]

/-! ## Steering of roaming (annex C) -/

/-- A UDM may rely on the SOR-AF alone to obtain the steering information. -/
@[req "REQ-23122-C.1.1-019"]
theorem sorAf_is_a_source : supportsSorSource ⟨false, true⟩ = true := rfl

/-- The REGISTRATION COMPLETE message, with its optional SOR transparent
container. -/
structure RegistrationComplete where
  sorContainer : Option AckContainer
  deriving DecidableEq, Repr

/-- The REGISTRATION COMPLETE message the UE sends after the security check. -/
def registrationComplete (requested checkOk : Bool) (s : SorSupport) : RegistrationComplete :=
  ⟨ackContainer requested checkOk s⟩

/-- A requested acknowledgement travels in the container of REGISTRATION
COMPLETE. -/
@[req "REQ-23122-C.2-067" "REQ-23122-C.5-046"]
theorem registrationComplete_acknowledges (s : SorSupport) :
    (registrationComplete true true s).sorContainer =
      some { cmci := true, snpnSi := s.snpnHolder, snpnSiLs := s.localized } := rfl

theorem registrationComplete_unrequested (checkOk : Bool) (s : SorSupport) :
    (registrationComplete false checkOk s).sorContainer = none := rfl

/-- A DL NAS TRANSPORT message of the AMF carrying steering of roaming
information to a served UE. -/
structure SorDownlink (κ α : Type) where
  ue : κ
  sor : α

/-- What the AMF sends when the UDM gives it steering information for a UE. -/
def amfSorDownlink {κ α : Type} (ue : κ) (fromUdm : α) : SorDownlink κ α := ⟨ue, fromUdm⟩

/-- The AMF sends the message to that UE, with the information of the UDM. -/
@[req "REQ-23122-C.4.3-018" "REQ-23122-C.4.3-019"]
theorem amfSorDownlink_carries {κ α : Type} (ue : κ) (i : α) :
    (amfSorDownlink ue i).ue = ue ∧ (amfSorDownlink ue i).sor = i := ⟨rfl, rfl⟩

end FiveGLean.TS23122
