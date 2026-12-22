/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23122.Lists

/-!
# TS 23.122 clause 3: CSG, regional provision, access control, limited service

* the "permitted CSG list" given to the access stratum (3.1A);
* the lists of forbidden areas for regional provision of service, and the ones an
  MS keeps for each SNPN (3.2);
* when EAB and ACDC apply (3.4);
* what an MS in limited service state may do (3.5);
* CTS fixed part attachment (3.6), provisioning of the "CAG information list"
  (3.8) and applicability of signal level enhanced network selection (3.11).

Status: formalized. Level target: N3 + N4.
-/

namespace FiveGLean.TS23122

open FiveGLean.Spec FiveGLean.TS23003

/-! ## CSG selection (clause 3.1A) -/

/-- A CSG identity with its PLMN. -/
structure CsgEntry where
  plmn : PlmnId
  csg : Nat
  deriving DecidableEq, Repr

/-- The Operator and Allowed CSG lists, and the entries of the Operator list
refused with cause #25 (for at least 60 minutes, or until switch off, removal of
the USIM or update of the list). -/
structure CsgLists where
  allowed : List CsgEntry := []
  operator : List CsgEntry := []
  refused : List CsgEntry := []
  deriving Repr

/-- The permitted CSG list provided to the access stratum: both lists, without
duplicates and without the refused entries of the Operator list. -/
@[req "REQ-23122-3.1A-002" "REQ-23122-3.1A-003" "REQ-23122-3.1A-004"]
def CsgLists.permitted (l : CsgLists) : List CsgEntry :=
  (l.operator.filter (!l.refused.contains ·) ++ l.allowed).eraseDups

/-- In manual CSG selection the MS does not show a refused entry as part of the
Operator list. -/
@[req "REQ-23122-3.1A-005"]
def CsgLists.shownAsOperator (l : CsgLists) (e : CsgEntry) : Bool :=
  l.operator.contains e && !l.refused.contains e

theorem CsgLists.refused_not_shown (l : CsgLists) (e : CsgEntry) (h : e ∈ l.refused) :
    l.shownAsOperator e = false := by
  simp [CsgLists.shownAsOperator, h]

/-- After a manual CSG choice the MS camps on a cell of the chosen CSG identity
and may register with its PLMN. -/
@[req "REQ-23122-3.1A-001"]
def csgCampTarget (chosen : CsgEntry) (cells : List CsgEntry) : Option CsgEntry :=
  cells.find? (· == chosen)

/-- The duration for which a refused entry is kept: at least 60 minutes. -/
def csgRefusalOk (minutes : Nat) : Bool := 60 ≤ minutes

/-! ## Regional provision of service (clause 3.2) -/

/-- The regional list used for a "#12" message, by the mode it was received in. -/
@[req "REQ-23122-3.2-001" "REQ-23122-3.2-002"]
def regionalListFor : Mode → AreaList
  | .agbOrIu => .laRegional
  | .s1 => .taRegional
  | .n1 => .ta5gsRegional

theorem regionalListFor_injective : Function.Injective regionalListFor := by
  intro a b; cases a <;> cases b <;> simp [regionalListFor]

/-- The regional lists are deleted periodically, with a period of 12 to 24
hours. -/
def regionalPeriodOk (hours : Nat) : Bool := 12 ≤ hours && hours ≤ 24

/-- A SoLSA exclusive access cell is for MSs with a Localised Service Area
subscription; the others may enter limited service state. -/
@[req "REQ-23122-3.2-003" "REQ-23122-3.2-004"]
def solsaNormalCamping (exclusiveCell subscribed : Bool) : Bool := !exclusiveCell || subscribed

/-- The lists of "5GS forbidden tracking areas for regional provision of
service" an MS in SNPN access operation mode keeps, one per key (SNPN and entry
of subscriber data, or PLMN subscription), newest first. -/
structure SnpnAreaLists (κ : Type) where
  lists : List (κ × List Nat) := []
  deriving Repr

namespace SnpnAreaLists

variable {κ : Type} [BEq κ]

/-- The list used for the selected key. -/
@[req "REQ-23122-3.2-005" "REQ-23122-3.2-006"]
def current (s : SnpnAreaLists κ) (k : κ) : List Nat :=
  ((s.lists.find? (·.1 == k)).map (·.2)).getD []

/-- Records a tracking area for the key; when more than `cap` lists exist, the
oldest one is deleted. The lists of the other keys are kept. -/
@[req "REQ-23122-3.2-007" "REQ-23122-3.2-008"]
def add (cap : Nat) (k : κ) (tac : Nat) (s : SnpnAreaLists κ) : SnpnAreaLists κ :=
  { lists := ((k, tac :: s.current k) :: s.lists.filter (·.1 != k)).take (max cap 1) }

/-- Switching off deletes all the lists. -/
@[req "REQ-23122-3.2-009"]
def switchOff (_ : SnpnAreaLists κ) : SnpnAreaLists κ := {}

/-- The list of a key is deleted when its entry of subscriber data is updated, or
when the USIM is removed and the authentication used it. -/
@[req "REQ-23122-3.2-010" "REQ-23122-3.2-011" "REQ-23122-3.2-012"]
def delete (k : κ) (s : SnpnAreaLists κ) : SnpnAreaLists κ :=
  { lists := s.lists.filter (·.1 != k) }

theorem current_add [LawfulBEq κ] (cap : Nat) (k : κ) (tac : Nat) (s : SnpnAreaLists κ) :
    tac ∈ (s.add cap k tac).current k := by
  have h : max cap 1 = (max cap 1 - 1) + 1 := by omega
  unfold current add
  rw [h, List.take_succ_cons, List.find?_cons_of_pos (by simp)]
  exact List.mem_cons_self

theorem current_switchOff (s : SnpnAreaLists κ) (k : κ) : s.switchOff.current k = [] := rfl

end SnpnAreaLists

/-! ## Access control (clause 3.4) -/

/-- The situation of an access attempt. -/
structure AccessAttempt where
  /-- Access class 11 to 15. -/
  specialClass : Bool := false
  emergencyCall : Bool := false
  respondingToPaging : Bool := false
  /-- MO MMTEL voice, MMTEL video or SMSoIP starting. -/
  mmtelOrSmsoip : Bool := false
  eabConfigured : Bool := false
  eabSupported : Bool := true
  acdcConfigured : Bool := false
  acdcSupported : Bool := true
  /-- Configured to override EAB, when the MS supports overriding. -/
  overrideEab : Bool := false
  deriving Repr

/-- Whether extended access barring is checked. -/
@[req "REQ-23122-3.4.1-002" "REQ-23122-3.4.1-004" "REQ-23122-3.4.1-006"
  "REQ-23122-3.4.1-007"]
def eabApplies (a : AccessAttempt) : Bool :=
  a.eabConfigured && a.eabSupported && !a.overrideEab && !a.specialClass && !a.emergencyCall &&
  !a.respondingToPaging

/-- Whether application specific congestion control for data is checked. -/
@[req "REQ-23122-3.4.1-003" "REQ-23122-3.4.1-009" "REQ-23122-3.4.1-010"
  "REQ-23122-3.4.1-011"]
def acdcApplies (a : AccessAttempt) : Bool :=
  a.acdcConfigured && a.acdcSupported && !a.specialClass && !a.respondingToPaging &&
  !a.emergencyCall && !a.mmtelOrSmsoip

@[req "REQ-23122-3.4.1-008"]
theorem eab_ignored_for_paging (a : AccessAttempt) (h : a.respondingToPaging = true) :
    eabApplies a = false := by simp [eabApplies, h]

theorem emergency_never_barred (a : AccessAttempt) (h : a.emergencyCall = true) :
    eabApplies a = false ∧ acdcApplies a = false := by simp [eabApplies, acdcApplies, h]

/-- Access control may restrict an MS while leaving it allowed to answer paging
or to perform location registrations (an operator option). -/
@[req "REQ-23122-3.4.1-001" "REQ-23122-3.4.1-005"]
def restrictedAllowed (restricted pagingOrLr operatorOption : Bool) : Bool :=
  !restricted || (pagingOrLr && operatorOption)

/-- What the MS wants to do on a cell of a forbidden area for regional provision
of service. -/
inductive Activity where
  | answerPaging
  | cmConnection
  | gprsService
  | fiveGsService
  | emergency
  | rlos
  deriving DecidableEq, Repr

/-- On such a cell only paging, emergency services and (for GPRS) RLOS are
allowed. -/
@[req "REQ-23122-3.4.2-001"]
def allowedInForbiddenRegionalArea : Activity → Bool
  | .answerPaging | .emergency | .rlos => true
  | .cmConnection | .gprsService | .fiveGsService => false

/-! ## Limited service state (clause 3.5) -/

/-- What the MS knows about its situation. -/
structure Limited where
  nbS1 : Bool := false
  validSim : Bool := true
  eCallOnly : Bool := false
  snpnMode : Bool := false
  /-- A suitable cell is found or a manual network selection is performed. -/
  cellOrManual : Bool := false
  /-- A valid entry in the "list of subscriber data". -/
  validEntry : Bool := false
  defaultCredentials : Bool := false
  deriving Repr

/-- The kinds of location registration request. -/
inductive LrKind where
  | ordinary
  | emergencyAttach
  | emergencyRegistration
  | rlosAttach
  deriving DecidableEq, Repr

/-- The MS camps on an acceptable cell for emergency calls (or RLOS), except in
NB-S1 mode. -/
@[req "REQ-23122-3.5-003"]
def mayEmergencyCamp (l : Limited) : Bool := !l.nbS1

/-- Which location registration requests an MS in limited service state sends. -/
@[req "REQ-23122-3.5-004" "REQ-23122-3.5-009"]
def mayRequestLr (l : Limited) : LrKind → Bool
  | .emergencyAttach => !l.nbS1
  | .emergencyRegistration => !l.nbS1
  | .rlosAttach => !l.nbS1 && !l.eCallOnly && !l.snpnMode
  | .ordinary =>
    if l.snpnMode then l.validEntry && l.cellOrManual
    else l.validSim && !l.eCallOnly && l.cellOrManual

@[req "REQ-23122-3.5-011"]
theorem eCallOnly_no_ordinary (l : Limited) (h : l.eCallOnly = true) (h' : l.snpnMode = false) :
    mayRequestLr l .ordinary = false := by simp [mayRequestLr, h, h']

theorem no_ordinary_without_sim (l : Limited) (h : l.validSim = false) (h' : l.snpnMode = false) :
    mayRequestLr l .ordinary = false := by simp [mayRequestLr, h, h']

/-- What the MS searches for while in limited service state. -/
inductive LimitedSearch where
  | plmns
  | snpns
  | onboardingSnpns
  | nothing
  deriving DecidableEq, Repr

/-- Items a to f and l: search for PLMNs, or in SNPN mode for SNPNs; without any
subscriber data an MS with default credentials may search for onboarding. -/
@[req "REQ-23122-3.5-001" "REQ-23122-3.5-002" "REQ-23122-3.5-010"]
def limitedSearch (l : Limited) : LimitedSearch :=
  if l.snpnMode then
    if l.validEntry then .snpns
    else if l.defaultCredentials then .onboardingSnpns
    else .nothing
  else if l.validSim then .plmns
  else .nothing

/-- The changes of access operation mode that emergency calls, onboarding and
configuration of SNPN subscriptions allow. -/
inductive ModeSwitch where
  | toSnpn
  | toPlmn
  | stay
  deriving DecidableEq, Repr

/-- The reasons for changing between SNPN access operation mode and PLMN
selection. -/
inductive SwitchReason where
  /-- Emergency call, no PLMN supports it, an SNPN does. -/
  | emergencyViaSnpn
  /-- Emergency call, no SNPN supports it, a PLMN does. -/
  | emergencyViaPlmn
  /-- Configuration of SNPN subscription parameters in PLMN via user plane
  impossible, default credentials present. -/
  | configureViaSnpn
  /-- Onboarding finds no suitable SNPN, PLMN credentials present. -/
  | onboardingFailed
  /-- The emergency call made over an SNPN has been released. -/
  | emergencyOverSnpnDone
  /-- The emergency call made over a PLMN has been released. -/
  | emergencyOverPlmnDone
  | onboardingDone
  | configurationDone
  deriving DecidableEq, Repr

@[req "REQ-23122-3.5-005" "REQ-23122-3.5-006" "REQ-23122-3.5-007" "REQ-23122-3.5-008"]
def switchFor : SwitchReason → ModeSwitch
  | .emergencyViaSnpn | .configureViaSnpn => .toSnpn
  | .emergencyViaPlmn | .onboardingFailed => .toPlmn
  | .emergencyOverSnpnDone | .onboardingDone => .toPlmn
  | .emergencyOverPlmnDone | .configurationDone => .toSnpn

@[req "REQ-23122-3.5-012" "REQ-23122-3.5-013" "REQ-23122-3.5-014" "REQ-23122-3.5-015"]
theorem emergency_returns :
    switchFor .emergencyOverSnpnDone = .toPlmn ∧ switchFor .emergencyOverPlmnDone = .toSnpn :=
  ⟨rfl, rfl⟩

@[req "REQ-23122-3.5-016" "REQ-23122-3.5-017"]
def validityBecameMet (before after : Bool) : Bool := !before && after

/-- The CAG situations (items i and j) in automatic mode: an authorization that
starts to match, on another PLMN, restarts selection, after any emergency PDU
session. -/
@[req "REQ-23122-3.5-018" "REQ-23122-3.5-019" "REQ-23122-3.5-020"]
def cagReselect (becameAuthorized emergencyPdu : Bool) : Bool := becameAuthorized && !emergencyPdu

theorem cagReselect_waits_for_emergency (b : Bool) : cagReselect b true = false := by
  cases b <;> rfl

/-! ## CTS fixed part selection (clause 3.6) -/

/-- The MS attaches to a CTS fixed part it is enrolled on when C1_CTS is greater
than zero, and leaves CTS coverage when C2_CTS is below zero. -/
@[req "REQ-23122-3.6-001" "REQ-23122-3.6-002" "REQ-23122-3.6-003" "REQ-23122-3.6-004"]
def ctsStep (attached enrolled : Bool) (c1 c2 : Int) : Bool :=
  if attached then decide (0 ≤ c2) else enrolled && decide (0 < c1)

theorem ctsStep_hysteresis (c1 c2 : Int) (h1 : c1 ≤ 0) (h2 : 0 ≤ c2) :
    ctsStep false true c1 c2 = false ∧ ctsStep true true c1 c2 = true := by
  constructor
  · simp only [ctsStep, Bool.false_eq_true, ite_false, Bool.true_and, decide_eq_false_iff_not]
    omega
  · simp [ctsStep, h2]

/-! ## CAG selection (clause 3.8) -/

/-- CAG support of the MS; enhanced CAG information requires CAG support. -/
structure CagSupport where
  cag : Bool := false
  enhanced : Bool := false
  deriving Repr

@[req "REQ-23122-3.8-001" "REQ-23122-3.8-002" "REQ-23122-3.8-003"]
def CagSupport.wellFormed (s : CagSupport) : Bool := !s.enhanced || s.cag

/-- The "CAG information list" of the ME, with the SUPI it was stored with. -/
structure CagStore where
  supi : Option Nat := none
  list : List (PlmnId × List Nat) := []
  deriving Repr

/-- At insertion of a USIM, its list replaces the ME one when the ME has none or
it belongs to another SUPI. -/
@[req "REQ-23122-3.8-004"]
def CagStore.usimInserted (s : CagStore) (supi : Nat) (usim : List (PlmnId × List Nat)) :
    CagStore :=
  if (s.list.isEmpty || s.supi != some supi) && !usim.isEmpty then
    { supi := some supi, list := usim }
  else s

/-- The list provided to the access stratum: only the CAG-IDs authorized now. -/
@[req "REQ-23122-3.8-005" "REQ-23122-3.8-006"]
def cagForAs (authorizedNow : PlmnId → Nat → Bool) (s : CagStore) : List (PlmnId × List Nat) :=
  s.list.map fun e => (e.1, e.2.filter (authorizedNow e.1))

theorem cagForAs_authorized (ok : PlmnId → Nat → Bool) (s : CagStore) (p : PlmnId) (l : List Nat)
    (h : (p, l) ∈ cagForAs ok s) (i : Nat) (hi : i ∈ l) : ok p i = true := by
  unfold cagForAs at h
  obtain ⟨e, _, he⟩ := List.mem_map.mp h
  simp only [Prod.mk.injEq] at he
  obtain ⟨hp, hl⟩ := he
  subst hp hl
  exact (List.mem_filter.mp hi).2

/-! ## Signal level enhanced network selection (clause 3.11) -/

/-- The conditions for applying signal level enhanced network selection. -/
structure SenseConfig where
  /-- NB-IoT, EC-GSM-IoT or Category M1/M2. -/
  iot : Bool := false
  automaticMode : Bool := true
  supportsThreshold : Bool := false
  configuredMe : Bool := false
  configuredUsim : Bool := false
  thresholdInUsim : Bool := false
  deriving Repr

@[req "REQ-23122-3.11-001" "REQ-23122-3.11-002" "REQ-23122-3.11-003" "REQ-23122-3.11-004"]
def senseApplies (c : SenseConfig) : Bool :=
  c.iot && c.automaticMode && c.supportsThreshold && c.configuredMe && c.configuredUsim &&
  c.thresholdInUsim

@[req "REQ-23122-3.11-005" "REQ-23122-3.11-006"]
theorem sense_needs_configuration (c : SenseConfig) (h : senseApplies c = true) :
    c.configuredUsim = true ∧ c.thresholdInUsim = true := by
  simp only [senseApplies, Bool.and_eq_true] at h
  exact ⟨h.1.2, h.2⟩

/-- After a USAT REFRESH, the threshold of the HPLMN is used for later
selections. -/
@[req "REQ-23122-3.11-007"]
def senseThreshold (applies : Bool) (old refreshed : Option (Nat → Int)) :
    Option (Nat → Int) :=
  if applies then refreshed.or old else old

end FiveGLean.TS23122
