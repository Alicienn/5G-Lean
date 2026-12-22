/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23122.Disaster
import FiveGLean.TS23122.Rlos

/-!
# TS 23.122 clauses 4.4.3.1.2 and 4.4.3.1.3: manual selection

In manual mode the MS presents what it found (also the forbidden PLMNs), the user
chooses, and the registration that follows ignores the lists that would block an
automatic registration. The MS then stays on the chosen PLMN, except in the cases
listed by the specification.

Status: formalized. Level target: N4.
-/

namespace FiveGLean.TS23122

open FiveGLean.Spec
open FiveGLean.TS23003 (PlmnId)

/-- Choices about the presentation. -/
structure Presentation where
  /-- SIM data field: present all available EHPLMNs instead of only the highest
  priority one (`none`: the field is absent). -/
  allEhplmns : Option Bool := none
  /-- The MS presents the lower selection-priority combinations (home operator
  policy). -/
  showLower : Bool := true

namespace SelContext

variable (X : SelContext) (ch : Choices)

/-- A cell that may be presented: supported technology and, in bullets i to v-0,
the requirements j), k) and l) of automatic mode. Forbidden lists are not
applied. -/
def presentable (d : Detection) : Bool :=
  X.cfg.supported.contains d.combo.rat && X.epsOk d && X.eCallOk d

/-- The combination is available. -/
def availableAny (c : Combo) : Bool := X.scan.any fun d => d.combo == c && X.presentable d

/-- The best quality of the presentable cells of the combination. -/
def manualQuality (c : Combo) : Int :=
  ((X.scan.filter fun d => d.combo == c && X.presentable d).map (·.quality)).max?.getD 0

private def presentableCombos : List Combo := X.detected.filter X.availableAny

/-- Bullet i of the manual list: the highest priority available home PLMN, or
all of them when the SIM says so. -/
@[req "REQ-23122-4.4.3.1.2-002"]
def manualHome (p : Presentation) : List Combo :=
  let ofHome (h : PlmnId) := X.presentableCombos.filter fun c => hplmnMatch X.cfg.pcs1900na h c.plmn
  if p.allEhplmns == some true then X.sim.homeList.flatMap ofHome
  else
    match X.sim.homeList.find? (fun h => !(ofHome h).isEmpty) with
    | some h => ofHome h
    | none => []

/-- The combinations presented to the user, in the order of bullets i to v-0.
Every available PLMN is included, whatever list it is in. -/
def manualList (p : Presentation) : List Combo :=
  let lower := X.lowerCombos.filter X.availableAny
  let others := X.presentableCombos.filter fun c => !X.lowerCombos.contains c
  X.manualHome p ++ (fileCombos X.cfg.supported X.sim.userEntries).filter X.availableAny ++
    (fileCombos X.cfg.supported (X.sim.operatorEntries X.me)).filter X.availableAny ++
    ch.random (others.filter fun c => X.scan.any fun d => d.combo == c && d.highQuality) ++
    ch.byQuality X.manualQuality (others.filter fun c =>
      !(X.scan.any fun d => d.combo == c && d.highQuality)) ++
    (if p.showLower then lower else [])

/-- The manual list does not depend on the forbidden lists, the temporary lists,
the location lists or the restrictions. -/
@[req "REQ-23122-4.4.3.1.2-001"]
theorem manualList_ignores_lists (p : Presentation) (l : Lists) :
    ({ X with lists := l } : SelContext).manualList ch p =
      ({ X with lists := {} } : SelContext).manualList ch p := rfl

/-- The GSM COMPACT PLMNs are indicated by an MS that supports GSM COMPACT, and
the lack of voice support is told to the user. -/
@[req "REQ-23122-4.4.3.1.2-003"]
def indicatesNoVoice (c : Combo) : Bool := c.rat == .gsmCompact

/-! ## Information shown with the PLMNs -/

/-- The information the MS may show about an available PLMN: the SIM's free text
for the PLMN, and the lists the PLMN is on. -/
structure Indication where
  text : Option String := none
  onEhplmn : Bool := false
  onForbidden : Bool := false
  onUser : Bool := false
  onOperator : Bool := false
  onNone : Bool := false

@[req "REQ-23122-4.4.3.1.2-004" "REQ-23122-4.4.3.1.2-005" "REQ-23122-4.4.3.1.2-006"
  "REQ-23122-4.4.3.1.2-007"]
def indication (info : PlmnId → Option String) (p : PlmnId) : Indication :=
  let user := (X.sim.userEntries.map (·.plmn)).contains p
  let op := ((X.sim.operatorEntries X.me).map (·.plmn)).contains p
  let forb := X.lists.forbidden.contains p
  let home := X.sim.ehplmn.contains p
  { text := info p, onEhplmn := home, onForbidden := forb, onUser := user, onOperator := op,
    onNone := !(user || op || forb || home) }

@[req "REQ-23122-4.4.3.1.2-008" "REQ-23122-4.4.3.1.2-009" "REQ-23122-4.4.3.1.2-010"
  "REQ-23122-4.4.3.1.2-011"]
theorem indication_onNone (info : PlmnId → Option String) (p : PlmnId) :
    (X.indication info p).onNone = true ↔
      (X.indication info p).onEhplmn = false ∧ (X.indication info p).onForbidden = false ∧
        (X.indication info p).onUser = false ∧ (X.indication info p).onOperator = false := by
  simp only [indication, Bool.not_eq_true', Bool.or_eq_false_iff]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; exact ⟨h4, h3, h1, h2⟩
  · rintro ⟨h4, h3, h1, h2⟩; exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩

/-- The MS may tell the user that PLMNs offer disaster roaming services when only
forbidden PLMNs are available, or no allowable one can be selected. -/
@[req "REQ-23122-4.4.3.1.2-012"]
def mayIndicateDisaster (d : DisasterConfig) : Bool :=
  (d.mint || d.mintEps) && !d.servedByNon3gpp && d.rplmn.isSome &&
    (X.determinedPlmn d == d.rplmn) && (X.select).isNone && !(X.disasterOrder d {}).isEmpty

/-! ## CAG cells in the manual list -/

/-- The CAG-IDs presented for a combination of NG-RAN: broadcast by an available
CAG cell, and authorized by the "Allowed CAG list" or advertised as manually
selectable. -/
@[req "REQ-23122-4.4.3.1.2-013" "REQ-23122-4.4.3.1.2-014" "REQ-23122-4.4.3.1.2-015"
  "REQ-23122-4.4.3.1.2-016"]
def presentedCagIds (manuallySelectable : Nat → Bool) (c : Combo) : List Nat :=
  let ids := (X.scan.filter fun d => d.combo == c && X.presentable d).flatMap
    fun d => d.cagIds.getD []
  ids.filter fun i => (X.cag.any fun e => e.plmn == c.plmn && e.allowed.contains i) ||
    manuallySelectable i

/-- Whether the CAG-ID is authorized, which the MS may show. -/
@[req "REQ-23122-4.4.3.1.2-017"]
def cagAuthorized (p : PlmnId) (i : Nat) : Bool :=
  X.cag.any fun e => e.plmn == p && e.allowed.contains i

/-- The combination is also presented without CAG-ID when a cell is not a CAG
cell. -/
def presentedWithoutCag (c : Combo) : Bool :=
  X.scan.any fun d => d.combo == c && X.presentable d && d.cagIds.isNone

/-- The MS may tell the user that the PLMN is reachable only through CAG cells. -/
@[req "REQ-23122-4.4.3.1.2-018" "REQ-23122-4.4.3.1.2-019"]
def onlyViaCag (p : PlmnId) : Bool := X.cag.any fun e => e.plmn == p && e.onlyViaCag

end SelContext

/-! ## The registration on the user's choice -/

/-- What the user selected: a PLMN, an access technology and possibly a CAG-ID. -/
structure UserSelection where
  plmn : PlmnId
  rat : AccessTech
  cagId : Option Nat := none
  deriving DecidableEq, Repr

/-- The NAS gives the lower layers the selection: the CAG-ID, or the indication to
select a non-CAG cell. -/
inductive CagIndication where
  | cagId (i : Nat)
  | nonCagCell
  deriving DecidableEq, Repr

@[req "REQ-23122-4.4.3.1.2-020"]
def cagIndication (s : UserSelection) : CagIndication :=
  s.cagId.elim .nonCagCell .cagId

/-- For the registration on the user's choice the MS ignores the forbidden area
lists, the forbidden PLMN lists, the temporary and location lists and the
restrictions: only the capability of the ME and the availability matter. -/
@[req "REQ-23122-4.4.3.1.2-021" "REQ-23122-4.4.3.1.2-022" "REQ-23122-4.4.3.1.2-023"
  "REQ-23122-4.4.3.1.2-024"]
def manualCandidate (supported : List AccessTech) (s : UserSelection) (scan : List Detection) :
    Bool :=
  supported.contains s.rat && scan.any fun d => d.combo == ⟨s.plmn, s.rat⟩

@[req "REQ-23122-4.4.3.1.2-025" "REQ-23122-4.4.3.1.2-026" "REQ-23122-4.4.3.1.2-027"
  "REQ-23122-4.4.3.1.2-028"]
theorem manualCandidate_of_available (supported : List AccessTech) (s : UserSelection)
    (scan : List Detection) (d : Detection) (hs : s.rat ∈ supported) (hd : d ∈ scan)
    (hc : d.combo = ⟨s.plmn, s.rat⟩) : manualCandidate supported s scan = true := by
  unfold manualCandidate
  rw [Bool.and_eq_true, List.any_eq_true]
  exact ⟨by simpa using hs, d, hd, by simp [hc]⟩

/-- A PLMN of the "forbidden PLMNs" list, or with a location entry ("not allowed
to operate at the present UE location", also the LSP one), stays a manual choice. -/
@[req "REQ-23122-4.4.3.1.2-029" "REQ-23122-4.4.3.1.2-030" "REQ-23122-4.4.3.1.2-040"]
theorem manualCandidate_of_forbidden (supported : List AccessTech) (s : UserSelection)
    (scan : List Detection) (d : Detection) (l : Lists) (hs : s.rat ∈ supported)
    (hd : d ∈ scan) (hc : d.combo = ⟨s.plmn, s.rat⟩)
    (_h : s.plmn ∈ l.forbidden ∨ ∃ e ∈ l.located, e.plmn = s.plmn) :
    manualCandidate supported s scan = true :=
  manualCandidate_of_available supported s scan d hs hd hc

/-- A PLMN of one of the temporary lists (NB-IoT, N1 mode, voice service) stays a
manual choice. -/
@[req "REQ-23122-4.4.3.1.2-031" "REQ-23122-4.4.3.1.2-032" "REQ-23122-4.4.3.1.2-033"
  "REQ-23122-4.4.3.1.2-034"]
theorem manualCandidate_of_soft_service (supported : List AccessTech) (s : UserSelection)
    (scan : List Detection) (d : Detection) (l : Lists) (k : SoftList) (hs : s.rat ∈ supported)
    (hd : d ∈ scan) (hc : d.combo = ⟨s.plmn, s.rat⟩) (_h : (k, s.plmn) ∈ l.soft) :
    manualCandidate supported s scan = true :=
  manualCandidate_of_available supported s scan d hs hd hc

/-- The same for the lists of access technologies not allowed or disabled. -/
@[req "REQ-23122-4.4.3.1.2-035" "REQ-23122-4.4.3.1.2-036" "REQ-23122-4.4.3.1.2-037"
  "REQ-23122-4.4.3.1.2-038"]
theorem manualCandidate_of_soft_access (supported : List AccessTech) (s : UserSelection)
    (scan : List Detection) (d : Detection) (l : Lists) (k : SoftList) (hs : s.rat ∈ supported)
    (hd : d ∈ scan) (hc : d.combo = ⟨s.plmn, s.rat⟩) (_h : (k, s.plmn) ∈ l.soft) :
    manualCandidate supported s scan = true :=
  manualCandidate_of_available supported s scan d hs hd hc

/-- A PLMN with access technology restrictions stays a manual choice. -/
@[req "REQ-23122-4.4.3.1.2-039"]
theorem manualCandidate_of_restricted (supported : List AccessTech) (s : UserSelection)
    (scan : List Detection) (d : Detection) (l : Lists) (hs : s.rat ∈ supported)
    (hd : d ∈ scan) (hc : d.combo = ⟨s.plmn, s.rat⟩) (_h : l.restrictions ≠ []) :
    manualCandidate supported s scan = true :=
  manualCandidate_of_available supported s scan d hs hd hc

/-- In the "CAG information list", the choice of a non-CAG cell lifts "only via
CAG cells", and a selected unauthorized CAG-ID is treated as authorized for that
registration. -/
@[req "REQ-23122-4.4.3.1.2-041" "REQ-23122-4.4.3.1.2-042"]
def overrideCag (s : UserSelection) (e : CagEntry) : CagEntry :=
  if e.plmn != s.plmn then e
  else
    match s.cagId with
    | none => { e with onlyViaCag := false }
    | some i => { e with allowed := i :: e.allowed }

theorem overrideCag_selected (s : UserSelection) (e : CagEntry) (i : Nat)
    (hp : e.plmn = s.plmn) (hi : s.cagId = some i) : i ∈ (overrideCag s e).allowed := by
  simp [overrideCag, hp, hi]

/-- After the selection of a PLMN and CAG-ID, when no suitable cell broadcasting
the CAG-ID is found, the MS reports it and may camp elsewhere. -/
@[req "REQ-23122-4.4.3.1.2-044" "REQ-23122-4.4.3.1.2-045"]
def afterCagNotFound (onlyViaCag : Bool) : String × List CagIndication :=
  ("selected PLMN and CAG-ID not found",
    if onlyViaCag then [] else [.nonCagCell])

/-- Manual selection is not performed while the MS has, or is establishing, an
emergency session or CS emergency call, is registered for emergency services or
runs emergency services fallback. -/
@[req "REQ-23122-4.4.3.1.2-043"]
def manualSelectionAllowed (emergencySession registeredEmergency fallback : Bool) : Bool :=
  !(emergencySession || registeredEmergency || fallback)

/-! ## Leaving the chosen PLMN -/

/-- The situation of an MS registered on a PLMN selected by the user, when another
PLMN appears. -/
structure ManualStay where
  /-- The new PLMN is declared equivalent by the registered PLMN. -/
  equivalentNew : Bool := false
  disasterRoaming : Bool := false
  /-- The new PLMN offers disaster roaming to the same determined PLMN. -/
  sameDisasterOnNew : Bool := false
  userSelectsAutomatic : Bool := false
  limitedService : Bool := false
  userEmergencyCall : Bool := false
  /-- The network broadcasts no emergency call support, or rejected the request. -/
  emergencyUnavailable : Bool := false
  userRlos : Bool := false
  rlosUnavailable : Bool := false
  normalServiceEmergencyFails : Bool := false
  mintSupported : Bool := false
  disasterEnabled : Bool := false
  equivalentAvailable : Bool := false
  rplmnIsDisaster : Bool := false
  deriving Repr

/-- The only cases in which the MS leaves a PLMN that the user selected. -/
@[req "REQ-23122-4.4.3.1.2-046" "REQ-23122-4.4.3.1.2-047" "REQ-23122-4.4.3.1.2-048"
  "REQ-23122-4.4.3.1.2-049"]
def mayLeaveManual (m : ManualStay) : Bool :=
  (m.equivalentNew && (!m.disasterRoaming || m.sameDisasterOnNew)) ||
  m.userSelectsAutomatic ||
  (m.userEmergencyCall && m.limitedService && m.emergencyUnavailable) ||
  (m.userRlos && m.limitedService && m.rlosUnavailable) ||
  (m.userEmergencyCall && !m.limitedService && m.normalServiceEmergencyFails) ||
  (m.mintSupported && m.disasterEnabled && !m.equivalentAvailable && m.rplmnIsDisaster)

/-- An MS with no reason at all stays on the user's choice. -/
theorem stays_by_default : mayLeaveManual {} = false := rfl

/-- Without a user action, an equivalent PLMN or disaster roaming, the MS does not
leave the chosen PLMN. -/
@[req "REQ-23122-4.4.3.1.2-050" "REQ-23122-4.4.3.1.2-051" "REQ-23122-4.4.3.1.2-052"
  "REQ-23122-4.4.3.1.2-053"]
theorem stays_without_action (m : ManualStay) (h1 : m.equivalentNew = false)
    (h2 : m.userSelectsAutomatic = false) (h3 : m.userEmergencyCall = false)
    (h4 : m.userRlos = false) (h5 : m.disasterEnabled = false) : mayLeaveManual m = false := by
  simp [mayLeaveManual, h1, h2, h3, h4, h5]

/-- The disaster case requires an RPLMN considered under disaster. -/
@[req "REQ-23122-4.4.3.1.2-054"]
theorem leaves_for_disaster (m : ManualStay) (h1 : m.mintSupported = true)
    (h2 : m.disasterEnabled = true) (h3 : m.equivalentAvailable = false)
    (h4 : m.rplmnIsDisaster = true) : mayLeaveManual m = true := by
  simp [mayLeaveManual, h1, h2, h3, h4]

/-- The user selects nothing: the previously selected PLMN stays selected; without
one (or when it is gone) the MS camps on any acceptable cell in limited service. -/
@[req "REQ-23122-4.4.3.1.2-055" "REQ-23122-4.4.3.1.2-056"]
def noUserChoice (previous : Option PlmnId) (available : PlmnId → Bool) : Option PlmnId :=
  previous.filter available

theorem noUserChoice_available {previous : Option PlmnId} {available : PlmnId → Bool}
    {p : PlmnId} (h : noUserChoice previous available = some p) :
    previous = some p ∧ available p = true := by
  unfold noUserChoice at h
  cases previous with
  | none => simp at h
  | some q =>
    simp only [Option.filter] at h
    split at h
    · simp at h; subst h; rename_i hq; exact ⟨rfl, hq⟩
    · simp at h

/-- When manual mode ends on a PLMN of the lower selection-priority list, the MS
should run automatic selection. -/
@[req "REQ-23122-4.4.3.1.2-057"]
def reselectAfterManual (registeredInLower exitedManual : Bool) : Bool :=
  registeredInLower && exitedManual

/-- A PLMN chosen by the user for RLOS is registered for access to RLOS. -/
@[req "REQ-23122-4.4.3.1.2-058"]
def manualRlos (c : RlosConfig) (offering : List PlmnId) (chosen : PlmnId) : Bool :=
  (rlosOrder c offering).contains chosen

theorem manualRlos_offered {c : RlosConfig} {offering : List PlmnId} {p : PlmnId}
    (h : manualRlos c offering p = true) : p ∈ offering := by
  unfold manualRlos at h
  exact (rlosOrder_allowed c offering p (by simpa using h)).2

/-! ## Manual CSG selection (clause 4.4.3.1.3) -/

/-- What the MS offers for manual CSG selection in a PLMN. -/
structure CsgOffer where
  /-- The HPLMN restricts the offer to the "Operator CSG list". -/
  operatorOnly : Bool := false
  allowed : List Nat := []
  operatorList : List Nat := []
  deriving Repr

/-- The CSGs presented among the available ones. -/
@[req "REQ-23122-4.4.3.1.3.1-001" "REQ-23122-4.4.3.1.3.1-005" "REQ-23122-4.4.3.1.3.1-006"]
def presentedCsgs (o : CsgOffer) (available : List Nat) : List Nat :=
  if o.operatorOnly then available.filter o.operatorList.contains else available

theorem presentedCsgs_unrestricted (o : CsgOffer) (a : List Nat) (h : o.operatorOnly = false) :
    presentedCsgs o a = a := by simp [presentedCsgs, h]

/-- The configuration of the restriction comes from the USIM when the Operator CSG
list is there, otherwise from the TS 24.285 management object; without
configuration there is no restriction. -/
@[req "REQ-23122-4.4.3.1.3.1-002" "REQ-23122-4.4.3.1.3.1-003" "REQ-23122-4.4.3.1.3.1-004"]
def csgConfiguration (usim nvm : Option CsgOffer) : CsgOffer :=
  usim.getD (nvm.getD {})

/-- Manual CSG selection is not performed with a PDN connection for emergency
bearer services. -/
@[req "REQ-23122-4.4.3.1.3.1-007"]
def manualCsgAllowed (emergencyPdn : Bool) : Bool := !emergencyPdn

/-- Registration on a CSG the user selected ignores the forbidden area lists and,
in a PLMN different from the RPLMN, also the "forbidden PLMNs" list. -/
@[req "REQ-23122-4.4.3.1.3.2-001" "REQ-23122-4.4.3.1.3.2-002" "REQ-23122-4.4.3.1.3.3-003"
  "REQ-23122-4.4.3.1.3.3-004"]
def csgIgnoresList (samePlmnAsRplmn : Bool) (list : String) : Bool :=
  list ∈ ["forbidden location areas for roaming", "forbidden tracking areas for roaming",
    "forbidden location areas for regional provision of service",
    "forbidden tracking areas for regional provision of service",
    "forbidden PLMNs for GPRS service"] || (!samePlmnAsRplmn && list == "forbidden PLMNs")

/-- The CSG selection mode. -/
inductive CsgSelectionMode where
  | automatic
  | manual
  deriving DecidableEq, Repr

/-- After a manual CSG selection within the RPLMN, whether the registration
succeeded or not and also after loss of coverage, the MS returns to automatic CSG
selection; the PLMN selection mode is not touched. -/
@[req "REQ-23122-4.4.3.1.3.2-003"]
def csgModeAfterManual (_registered : Bool) : CsgSelectionMode := .automatic

/-- What the MS stored before a manual CSG selection in another PLMN. -/
structure CsgDuplicate where
  rplmn : Option PlmnId
  mode : SelMode
  deriving Repr

/-- The duplicate of RPLMN and selection mode is stored unless the selection
follows another manual CSG selection or one triggered by ProSe, V2X or A2X. -/
@[req "REQ-23122-4.4.3.1.3.3-001"]
def storeDuplicate (chained : Bool) (old : Option CsgDuplicate) (now : CsgDuplicate) :
    CsgDuplicate :=
  if chained then old.getD now else now

/-- The MS enters manual mode (state M4) on the PLMN of the CSG. -/
@[req "REQ-23122-4.4.3.1.3.3-002"]
def modeDuringCsg : SelMode := .manual

/-- Why a manual CSG selection ends. -/
inductive CsgEnd where
  | registrationFailed
  | coverageLost
  | switchedOff
  | userPlmnSelection
  | eutraDisabledByRegistration
  | eutraDisabledByServiceRequest
  deriving DecidableEq, Repr

/-- When a manual CSG selection ends, the stored duplicate is restored; a user
PLMN selection keeps the RPLMN duplicate and discards the stored mode. -/
@[req "REQ-23122-4.4.3.1.3.3-005" "REQ-23122-4.4.3.1.3.3-006" "REQ-23122-4.4.3.1.3.3-007"
  "REQ-23122-4.4.3.1.3.3-008"]
def endCsg (d : CsgDuplicate) (current : SelMode) : CsgEnd → Option PlmnId × SelMode
  | .userPlmnSelection => (d.rplmn, current)
  | _ => (d.rplmn, d.mode)

theorem endCsg_rplmn (d : CsgDuplicate) (current : SelMode) (e : CsgEnd) :
    (endCsg d current e).1 = d.rplmn := by cases e <;> rfl

/-- The stored duplicate is deleted once the PLMN selection succeeded; a
registration that succeeds keeps the MS in manual CSG mode. -/
@[req "REQ-23122-4.4.3.1.3.3-009" "REQ-23122-4.4.3.1.3.3-010" "REQ-23122-4.4.3.1.3.3-011"]
def afterSelectionSuccess (_ : Option CsgDuplicate) : Option CsgDuplicate := none

end FiveGLean.TS23122
