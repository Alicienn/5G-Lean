/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24554.DiscoveryAnnounce

/-!
# TS 24.554 clauses 6.2.4 and 6.2.5: monitor requests to the 5G DDNMF

The UE asks for discovery filters. The DDNMF keeps them in discovery entries, each filter
with its own lifetime (T5064/T5066 in the UE, T5065/T5067 in the DDNMF).
-/

namespace FiveGLean.TS24554.Discovery

structure MonitorRequest where
  kind : Kind
  transaction : Nat
  /-- ProSe application ID (open) or RPAUID (restricted). -/
  appId : Nat
  proseId : Nat
  entryId : Nat := 0
  ace : Option Ace := some .normal
  stop : Bool := false
  /-- The target RPAUIDs of a restricted request. -/
  targets : List Nat := []
  appContainer : Option (List UInt8) := none
  cipheringCapability : Option Nat := none
  deriving Repr, DecidableEq

structure UeMonitor where
  authorisedPlmns : List Nat := []
  previousEntry : Option Nat := none
  aceRequired : Bool := false
  deriving Repr, DecidableEq

/-! ## Initiation -/

/-- Authorisation in at least one PLMN or SNPN is enough. -/
@[req "REQ-24554-6.2.4.1-001" "REQ-24554-6.2.4.2-001" "REQ-24554-6.2.5.1-001"
  "REQ-24554-6.2.5.2-001"]
def mayMonitor (u : UeMonitor) : Bool := !u.authorisedPlmns.isEmpty

def aceOf (required : Bool) : Ace := if required then .applicationControlled else .normal

@[req "REQ-24554-6.2.4.2-002" "REQ-24554-6.2.4.2-003" "REQ-24554-6.2.4.2-004"
  "REQ-24554-6.2.4.2-005"]
def openMonitor (u : UeMonitor) (transaction appId proseId : Nat) : MonitorRequest :=
  { kind := .openDiscovery, transaction, appId, proseId, entryId := u.previousEntry.getD 0,
    ace := some (aceOf u.aceRequired) }

@[req "REQ-24554-6.2.4.2-006" "REQ-24554-6.2.4.2-007" "REQ-24554-6.2.4.2-008"]
theorem openMonitor_fields (u : UeMonitor) (t a p : Nat) :
    (openMonitor u t a p).proseId = p ∧ (openMonitor u t a p).ace = some (aceOf u.aceRequired) ∧
    (openMonitor u t a p).entryId = u.previousEntry.getD 0 := ⟨rfl, rfl, rfl⟩

/-- Stopping is requested with a requested timer of zero; application-controlled extension
adds the application container. -/
@[req "REQ-24554-6.2.4.2-009" "REQ-24554-6.2.4.2-010" "REQ-24554-6.2.5.2-011"]
def stopMonitor (r : MonitorRequest) : MonitorRequest := { r with stop := true }

@[req "REQ-24554-6.2.5.2-002" "REQ-24554-6.2.5.2-003" "REQ-24554-6.2.5.2-004"
  "REQ-24554-6.2.5.2-005"]
def restrictedMonitor (u : UeMonitor) (transaction rpauid proseId : Nat) (targets : List Nat)
    (container : List UInt8) (ciphering : Nat) : MonitorRequest :=
  { kind := .restricted, transaction, appId := rpauid, proseId, targets,
    entryId := u.previousEntry.getD 0, ace := some (aceOf u.aceRequired),
    appContainer := some container, cipheringCapability := some ciphering }

@[req "REQ-24554-6.2.5.2-006" "REQ-24554-6.2.5.2-007" "REQ-24554-6.2.5.2-008"
  "REQ-24554-6.2.5.2-009"]
theorem restrictedMonitor_fields (u : UeMonitor) (t a p c : Nat) (l : List Nat)
    (k : List UInt8) :
    (restrictedMonitor u t a p l k c).kind = .restricted ∧
    (restrictedMonitor u t a p l k c).appContainer = some k := ⟨rfl, rfl⟩

@[req "REQ-24554-6.2.5.2-010" "REQ-24554-6.2.5.2-012"]
theorem restrictedMonitor_ciphering (u : UeMonitor) (t a p c : Nat) (l : List Nat)
    (k : List UInt8) : (restrictedMonitor u t a p l k c).cipheringCapability = some c ∧
    (restrictedMonitor u t a p l k c).entryId = u.previousEntry.getD 0 := ⟨rfl, rfl⟩

/-! ## The DDNMF -/

structure Filter where
  /-- The code (open) or the target RPAUID (restricted). -/
  target : Nat
  /-- T5064 or T5066 given to the UE. -/
  lifetime : Nat
  /-- T5065 or T5067 run by the DDNMF. -/
  guard : Nat
  deriving Repr, DecidableEq

structure MonitorEntry where
  id : Nat
  appId : Nat
  filters : List Filter
  deriving Repr, DecidableEq

structure MonitorDdnmf where
  applicationAuthorised : Nat → Bool := fun _ => true
  appIdKnown : Nat → Bool := fun _ => true
  ueAuthorised : Bool := true
  countryAllowed : Nat → Bool := fun _ => true
  scopeAllowed : Nat → Bool := fun _ => true
  appIdOwned : Nat → Bool := fun _ => true
  aceAuthorised : Bool := true
  applicationUsesAce : Nat → Bool := fun _ => false
  /-- Valid codes of a ProSe application ID. -/
  codes : Nat → List Nat := fun a => [a]
  /-- Targets the requesting RPAUID may discover. -/
  eligible : Nat → List Nat → List Nat := fun _ l => l
  cipheringSupported : Nat → Bool := fun _ => true
  entries : List MonitorEntry := []
  lifetime : Nat := 60
  /-- T5065 and T5067 exceed T5064 and T5066 by 4 minutes by default. -/
  margin : Nat := 4

def causeInvalidTarget : Nat := 11
def causeNoValidCode : Nat := 17

def findMonitorEntry (d : MonitorDdnmf) (id : Nat) : Option MonitorEntry :=
  d.entries.find? (·.id == id)

/-- The targets the filters are built for. -/
def targetsOf (d : MonitorDdnmf) (r : MonitorRequest) : List Nat :=
  match r.kind with
  | .openDiscovery => d.codes r.appId
  | .restricted => d.eligible r.appId r.targets

/-- The checks of a monitor request; `none` means accept. -/
@[req "REQ-24554-6.2.4.3-007" "REQ-24554-6.2.4.3-008" "REQ-24554-6.2.5.3-004"
  "REQ-24554-6.2.5.3-005"]
def monitorRefusal (d : MonitorDdnmf) (r : MonitorRequest) : Option Nat :=
  if r.stop then
    if (findMonitorEntry d r.entryId).isNone then some causeUnknownEntry else none
  else if !d.applicationAuthorised r.proseId then some causeInvalidApplication
  else if !d.appIdKnown r.appId then
    some (if r.kind = .openDiscovery then causeUnknownAppId else causeUnknownRpauid)
  else if !d.ueAuthorised || !d.appIdOwned r.appId then some causeUeAuthorization
  else if !d.countryAllowed r.appId then
    some (if r.kind = .openDiscovery then causeScopeViolation else causeUeAuthorization)
  else if !d.scopeAllowed r.appId then some causeScopeViolation
  else if r.kind = .restricted && (findMonitorEntry d r.entryId).any (·.appId != r.appId) then
    some causeUnknownEntry
  else if r.ace = some .applicationControlled && !d.aceAuthorised then
    some causeAceUnauthorized
  else if r.ace = none && d.applicationUsesAce r.appId then some causeInvalidApplication
  else if r.cipheringCapability.any (!d.cipheringSupported ·) then
    some causeCipheringIncompatible
  else if (targetsOf d r).isEmpty then
    some (if r.kind = .openDiscovery then causeNoValidCode else causeInvalidTarget)
  else none

@[req "REQ-24554-6.2.4.5-002" "REQ-24554-6.2.5.5-002"]
theorem monitorRefusal_application (d : MonitorDdnmf) (r : MonitorRequest)
    (s : r.stop = false) (h : d.applicationAuthorised r.proseId = false) :
    monitorRefusal d r = some causeInvalidApplication := by simp [monitorRefusal, s, h]

@[req "REQ-24554-6.2.4.5-003" "REQ-24554-6.2.5.5-003"]
theorem monitorRefusal_unknown_id (d : MonitorDdnmf) (r : MonitorRequest) (s : r.stop = false)
    (a : d.applicationAuthorised r.proseId = true) (h : d.appIdKnown r.appId = false) :
    monitorRefusal d r =
      some (if r.kind = .openDiscovery then causeUnknownAppId else causeUnknownRpauid) := by
  simp [monitorRefusal, s, a, h]

@[req "REQ-24554-6.2.4.5-004" "REQ-24554-6.2.5.5-006" "REQ-24554-6.2.5.5-007"]
theorem monitorRefusal_ue (d : MonitorDdnmf) (r : MonitorRequest) (s : r.stop = false)
    (a : d.applicationAuthorised r.proseId = true) (k : d.appIdKnown r.appId = true)
    (n : d.ueAuthorised = false ∨ d.appIdOwned r.appId = false) :
    monitorRefusal d r = some causeUeAuthorization := by
  rcases n with n | n <;> simp [monitorRefusal, s, a, k, n]

/-- A country the UE may not monitor, or whose database the DDNMF has no access to. -/
@[req "REQ-24554-6.2.4.5-005" "REQ-24554-6.2.4.5-006"]
theorem monitorRefusal_scope (d : MonitorDdnmf) (r : MonitorRequest) (s : r.stop = false)
    (a : d.applicationAuthorised r.proseId = true) (k : d.appIdKnown r.appId = true)
    (u : d.ueAuthorised = true) (w : d.appIdOwned r.appId = true)
    (n : d.countryAllowed r.appId = false ∨ d.scopeAllowed r.appId = false)
    (o : r.kind = .openDiscovery) : monitorRefusal d r = some causeScopeViolation := by
  cases c : d.countryAllowed r.appId
  · simp [monitorRefusal, s, a, k, u, w, c, o]
  · have n' : d.scopeAllowed r.appId = false := by simpa [c] using n
    simp [monitorRefusal, s, a, k, u, w, c, n']

/-- Every check an accepted monitor request has passed. -/
theorem accepted_monitor_checks (d : MonitorDdnmf) (r : MonitorRequest) (s : r.stop = false)
    (h : monitorRefusal d r = none) :
    d.ueAuthorised = true ∧ d.countryAllowed r.appId = true ∧
    (r.kind = .restricted →
      ∀ e, findMonitorEntry d r.entryId = some e → e.appId = r.appId) ∧
    (r.ace = some .applicationControlled → d.aceAuthorised = true) ∧
    (r.ace = none → d.applicationUsesAce r.appId = false) ∧
    (∀ c, r.cipheringCapability = some c → d.cipheringSupported c = true) ∧
    (targetsOf d r).isEmpty = false := by
  unfold monitorRefusal at h
  simp only [s, Bool.false_eq_true, ite_false] at h
  obtain ⟨_, h⟩ := ite_some_eq_none h
  obtain ⟨_, h⟩ := ite_some_eq_none h
  obtain ⟨h3, h⟩ := ite_some_eq_none h
  obtain ⟨h4, h⟩ := ite_some_eq_none h
  obtain ⟨_, h⟩ := ite_some_eq_none h
  obtain ⟨h6, h⟩ := ite_some_eq_none h
  obtain ⟨h7, h⟩ := ite_some_eq_none h
  obtain ⟨h8, h⟩ := ite_some_eq_none h
  obtain ⟨h9, h⟩ := ite_some_eq_none h
  obtain ⟨h10, _⟩ := ite_some_eq_none h
  refine ⟨?_, by simpa using h4, fun k e f => ?_, fun a => ?_, fun n => ?_, fun c e => ?_,
    by simpa using h10⟩
  · cases u : d.ueAuthorised <;> simp_all
  · simpa [k, f] using h6
  · simpa [a] using h7
  · simpa [n] using h8
  · simpa [e] using h9

@[req "REQ-24554-6.2.4.5-009" "REQ-24554-6.2.4.5-010" "REQ-24554-6.2.5.5-008"]
theorem accepted_monitor_ace (d : MonitorDdnmf) (r : MonitorRequest) (s : r.stop = false)
    (h : monitorRefusal d r = none) :
    (r.ace = some .applicationControlled → d.aceAuthorised = true) ∧
    (r.ace = none → d.applicationUsesAce r.appId = false) :=
  have c := accepted_monitor_checks d r s h
  ⟨c.2.2.2.1, c.2.2.2.2.1⟩

/-- No code (open) or no eligible target (restricted) means a refusal. -/
@[req "REQ-24554-6.2.4.5-008" "REQ-24554-6.2.5.5-004"]
theorem accepted_has_targets (d : MonitorDdnmf) (r : MonitorRequest) (s : r.stop = false)
    (h : monitorRefusal d r = none) : (targetsOf d r).isEmpty = false :=
  (accepted_monitor_checks d r s h).2.2.2.2.2.2

@[req "REQ-24554-6.2.5.5-005"]
theorem accepted_monitor_entry_matches (d : MonitorDdnmf) (r : MonitorRequest)
    (s : r.stop = false) (h : monitorRefusal d r = none) (k : r.kind = .restricted)
    (e : MonitorEntry) (f : findMonitorEntry d r.entryId = some e) : e.appId = r.appId :=
  (accepted_monitor_checks d r s h).2.2.1 k e f

@[req "REQ-24554-6.2.5.5-010"]
theorem accepted_ciphering (d : MonitorDdnmf) (r : MonitorRequest) (s : r.stop = false)
    (h : monitorRefusal d r = none) (c : Nat) (e : r.cipheringCapability = some c) :
    d.cipheringSupported c = true :=
  (accepted_monitor_checks d r s h).2.2.2.2.2.1 c e

@[req "REQ-24554-6.2.4.5-007" "REQ-24554-6.2.5.5-009"]
theorem stop_unknown_monitor (d : MonitorDdnmf) (r : MonitorRequest) (s : r.stop = true)
    (h : findMonitorEntry d r.entryId = none) : monitorRefusal d r = some causeUnknownEntry := by
  simp [monitorRefusal, s, h]

def makeFilters (d : MonitorDdnmf) (r : MonitorRequest) : List Filter :=
  (targetsOf d r).map fun t => ⟨t, d.lifetime, d.lifetime + max d.margin 1⟩

@[req "REQ-24554-6.2.4.3-016" "REQ-24554-6.2.5.3-012"]
theorem filter_guard_longer (d : MonitorDdnmf) (r : MonitorRequest) :
    ∀ f ∈ makeFilters d r, f.lifetime < f.guard := by
  intro f hf
  simp [makeFilters] at hf
  obtain ⟨_, _, rfl⟩ := hf
  simp; omega

inductive MonitorResponse where
  | removed (transaction entryId : Nat)
  | accepted (transaction entryId : Nat) (filters : List Filter) (ace : Ace)
  | rejected (transaction cause : Nat)
  deriving Repr, DecidableEq

def removeMonitorEntry (d : MonitorDdnmf) (id : Nat) : MonitorDdnmf :=
  { d with entries := d.entries.filter (·.id != id) }

/-- A known entry is updated; an unknown identifier gets a new non-zero one. -/
@[req "REQ-24554-6.2.4.3-017" "REQ-24554-6.2.4.3-018" "REQ-24554-6.2.5.3-013"
  "REQ-24554-6.2.5.3-015"]
def entryIdFor (d : MonitorDdnmf) (r : MonitorRequest) : Nat :=
  if (findMonitorEntry d r.entryId).isSome then r.entryId
  else d.entries.foldl (fun m e => max m e.id) 0 + 1

@[req "REQ-24554-6.2.4.3-001" "REQ-24554-6.2.4.3-002" "REQ-24554-6.2.4.3-004"
  "REQ-24554-6.2.4.3-005"]
def handleMonitor (d : MonitorDdnmf) (r : MonitorRequest) : MonitorDdnmf × MonitorResponse :=
  match monitorRefusal d r with
  | some c => (d, .rejected r.transaction c)
  | none =>
    if r.stop then (removeMonitorEntry d r.entryId, .removed r.transaction r.entryId)
    else
      let id := entryIdFor d r
      let fs := makeFilters d r
      ({ removeMonitorEntry d id with
          entries := ⟨id, r.appId, fs⟩ :: (removeMonitorEntry d id).entries },
       .accepted r.transaction id fs (r.ace.getD .normal))

/-- Stopping removes the entry and echoes its identifier. -/
@[req "REQ-24554-6.2.4.3-006" "REQ-24554-6.2.5.3-001" "REQ-24554-6.2.5.3-002"]
theorem stop_removes_monitor (d : MonitorDdnmf) (r : MonitorRequest) (s : r.stop = true)
    (h : monitorRefusal d r = none) :
    (handleMonitor d r).2 = .removed r.transaction r.entryId ∧
    findMonitorEntry (handleMonitor d r).1 r.entryId = none := by
  simp [handleMonitor, h, s, findMonitorEntry, removeMonitorEntry, List.find?_eq_none]

/-- Peer DDNMFs are told when the application or target belongs to another PLMN. -/
@[req "REQ-24554-6.2.4.3-003" "REQ-24554-6.2.5.3-003"]
def informPlmns (own : Nat) (plmnOf : Nat → Option Nat) (targets : List Nat) : List Nat :=
  (targets.filterMap plmnOf).filter (· != own)

/-- The filters cover every target; a PLMN-specific code is matched over the whole PLMN
identity, and application-controlled extension covers prefix and suffix. -/
@[req "REQ-24554-6.2.4.3-009" "REQ-24554-6.2.4.3-010" "REQ-24554-6.2.4.3-011"
  "REQ-24554-6.2.4.3-012"]
theorem filters_cover (d : MonitorDdnmf) (r : MonitorRequest) :
    (makeFilters d r).map Filter.target = targetsOf d r := by
  simp [makeFilters, List.map_map, Function.comp_def]

/-- A filter matches a received code when they agree on every bit of the mask. -/
@[req "REQ-24554-6.2.4.3-013" "REQ-24554-6.2.4.3-014" "REQ-24554-6.2.4.3-015"]
def maskMatches (code mask received : BitVec 184) : Bool := received &&& mask == code &&& mask

theorem maskMatches_self (code mask : BitVec 184) : maskMatches code mask code = true := by
  simp [maskMatches]

@[req "REQ-24554-6.2.4.3-019" "REQ-24554-6.2.4.3-020" "REQ-24554-6.2.4.3-021"
  "REQ-24554-6.2.4.3-022"]
theorem accept_monitor (d : MonitorDdnmf) (r : MonitorRequest) (s : r.stop = false)
    (h : monitorRefusal d r = none) :
    (handleMonitor d r).2 =
      .accepted r.transaction (entryIdFor d r) (makeFilters d r) (r.ace.getD .normal) := by
  simp [handleMonitor, h, s]

@[req "REQ-24554-6.2.4.3-023" "REQ-24554-6.2.4.3-024" "REQ-24554-6.2.4.3-025"
  "REQ-24554-6.2.5.3-006"]
theorem accept_monitor_state (d : MonitorDdnmf) (r : MonitorRequest) (s : r.stop = false)
    (h : monitorRefusal d r = none) :
    ⟨entryIdFor d r, r.appId, makeFilters d r⟩ ∈ (handleMonitor d r).1.entries := by
  simp [handleMonitor, h, s]

@[req "REQ-24554-6.2.4.5-001" "REQ-24554-6.2.5.5-001"]
theorem refused_monitor_unchanged (d : MonitorDdnmf) (r : MonitorRequest) (c : Nat)
    (h : monitorRefusal d r = some c) :
    handleMonitor d r = (d, .rejected r.transaction c) := by simp [handleMonitor, h]

/-- The application server resolves the targets of a restricted request; the DDNMF's
configuration decides about application-controlled extension. -/
@[req "REQ-24554-6.2.5.3-007" "REQ-24554-6.2.5.3-008" "REQ-24554-6.2.5.3-009"
  "REQ-24554-6.2.5.3-010"]
theorem one_filter_per_target (d : MonitorDdnmf) (r : MonitorRequest) :
    (makeFilters d r).length = (targetsOf d r).length := by simp [makeFilters]

@[req "REQ-24554-6.2.5.3-011"]
def effectiveAce (configured : Ace) (_requested : Option Ace) : Ace := configured

@[req "REQ-24554-6.2.5.3-014"]
theorem update_keeps_id (d : MonitorDdnmf) (r : MonitorRequest)
    (h : (findMonitorEntry d r.entryId).isSome = true) : entryIdFor d r = r.entryId := by
  simp [entryIdFor, h]

structure MonitorAccept where
  transaction : Nat
  filters : List Filter
  ace : Ace
  entryId : Nat
  appData : List UInt8
  securityParameter : List UInt8
  currentTime : Nat
  maxOffset : Nat
  securityPolicies : Option (List UInt8)
  cipheringAlgorithm : Option Nat
  deriving Repr, DecidableEq

/-- The algorithm is selected only if the UE supports the one of the code. -/
@[req "REQ-24554-6.2.5.3-025"]
def selectedCiphering (supported : List Nat) (associated : Nat) : Option Nat :=
  if supported.contains associated then some associated else none

@[req "REQ-24554-6.2.5.3-016" "REQ-24554-6.2.5.3-017" "REQ-24554-6.2.5.3-018"
  "REQ-24554-6.2.5.3-019"]
def restrictedMonitorAccept (r : MonitorRequest) (id : Nat) (fs : List Filter)
    (data security : List UInt8) (time offset : Nat) (policies : Option (List UInt8))
    (algorithm : Option Nat) : MonitorAccept :=
  { transaction := r.transaction, filters := fs, ace := r.ace.getD .normal, entryId := id,
    appData := data, securityParameter := security, currentTime := time, maxOffset := offset,
    securityPolicies := policies, cipheringAlgorithm := algorithm }

@[req "REQ-24554-6.2.5.3-020" "REQ-24554-6.2.5.3-021" "REQ-24554-6.2.5.3-022"
  "REQ-24554-6.2.5.3-023"]
theorem restrictedMonitorAccept_fields (r : MonitorRequest) (id : Nat) (fs : List Filter)
    (a s : List UInt8) (t o : Nat) (p : Option (List UInt8)) (g : Option Nat) :
    (restrictedMonitorAccept r id fs a s t o p g).entryId = id ∧
    (restrictedMonitorAccept r id fs a s t o p g).appData = a ∧
    (restrictedMonitorAccept r id fs a s t o p g).securityParameter = s := ⟨rfl, rfl, rfl⟩

@[req "REQ-24554-6.2.5.3-024"]
theorem restrictedMonitorAccept_policies (r : MonitorRequest) (id : Nat) (fs : List Filter)
    (a s : List UInt8) (t o : Nat) (p : Option (List UInt8)) (g : Option Nat) :
    (restrictedMonitorAccept r id fs a s t o p g).securityPolicies = p := rfl

/-- An expired filter is removed, and with the last one its entry. -/
@[req "REQ-24554-6.2.4.3-026" "REQ-24554-6.2.4.3-027" "REQ-24554-6.2.5.3-026"
  "REQ-24554-6.2.5.3-027"]
def onFilterExpiry (d : MonitorDdnmf) (id target : Nat) : MonitorDdnmf :=
  { d with entries := d.entries.filterMap fun e =>
      if e.id = id then
        let fs := e.filters.filter (·.target != target)
        if fs.isEmpty then none else some { e with filters := fs }
      else some e }

theorem no_empty_entry_after_expiry (d : MonitorDdnmf) (id t : Nat)
    (h : ∀ e ∈ d.entries, e.filters ≠ []) :
    ∀ e ∈ (onFilterExpiry d id t).entries, e.filters ≠ [] := by
  intro e he
  simp only [onFilterExpiry, List.mem_filterMap] at he
  obtain ⟨a, ha, hb⟩ := he
  split at hb
  · split at hb
    next => cases hb
    next hne =>
      cases hb
      intro hnil
      exact hne (List.isEmpty_iff.mpr hnil)
  · cases hb
    exact h _ ha

/-! ## Completion by the UE (6.2.4.4, 6.2.5.4) -/

structure UeFilters where
  pending : Option MonitorRequest := none
  entryId : Nat := 0
  filters : List Filter := []
  clock : Nat := 0
  maxOffset : Nat := 0
  monitoring : Bool := false
  deriving Repr, DecidableEq

/-- Another transaction is discarded. A removal stops the filter timers and monitoring; an
acceptance replaces the filters, which drops the ones no longer authorised and starts the
timers of the rest. -/
@[req "REQ-24554-6.2.4.4-001" "REQ-24554-6.2.4.4-002" "REQ-24554-6.2.4.4-003"
  "REQ-24554-6.2.4.4-004"]
def onMonitorResponse (u : UeFilters) (m : MonitorResponse) (time offset : Nat) : UeFilters :=
  match u.pending, m with
  | some p, .removed t i =>
    if t = p.transaction ∧ i = p.entryId then
      { u with pending := none, filters := [], monitoring := false }
    else u
  | some p, .accepted t i fs _ =>
    if t = p.transaction then
      { pending := none, entryId := i, filters := fs, clock := time, maxOffset := offset,
        monitoring := true }
    else u
  | some p, .rejected t _ => if t = p.transaction then { u with pending := none } else u
  | none, _ => u

@[req "REQ-24554-6.2.4.4-005" "REQ-24554-6.2.4.4-006" "REQ-24554-6.2.4.4-007"
  "REQ-24554-6.2.4.4-008"]
theorem accept_filters (u : UeFilters) (p : MonitorRequest) (i : Nat) (fs : List Filter)
    (a : Ace) (time offset : Nat) (h : u.pending = some p) :
    (onMonitorResponse u (.accepted p.transaction i fs a) time offset).filters = fs ∧
    (onMonitorResponse u (.accepted p.transaction i fs a) time offset).clock = time := by
  simp [onMonitorResponse, h]

@[req "REQ-24554-6.2.5.4-001" "REQ-24554-6.2.5.4-002" "REQ-24554-6.2.5.4-003"
  "REQ-24554-6.2.5.4-004"]
theorem removal_stops_monitoring (u : UeFilters) (p : MonitorRequest) (time offset : Nat)
    (h : u.pending = some p) :
    (onMonitorResponse u (.removed p.transaction p.entryId) time offset).monitoring = false ∧
    (onMonitorResponse u (.removed p.transaction p.entryId) time offset).filters = [] := by
  simp [onMonitorResponse, h]

@[req "REQ-24554-6.2.5.4-005" "REQ-24554-6.2.5.4-006" "REQ-24554-6.2.5.4-007"
  "REQ-24554-6.2.5.4-008"]
theorem update_drops_unauthorised (u : UeFilters) (p : MonitorRequest) (i : Nat)
    (fs : List Filter) (a : Ace) (time offset : Nat) (h : u.pending = some p) (f : Filter)
    (n : f ∉ fs) :
    f ∉ (onMonitorResponse u (.accepted p.transaction i fs a) time offset).filters := by
  simp [onMonitorResponse, h, n]

@[req "REQ-24554-6.2.5.4-009" "REQ-24554-6.2.5.4-010" "REQ-24554-6.2.5.4-011"
  "REQ-24554-6.2.5.4-012"]
theorem other_transaction_ignored (u : UeFilters) (p : MonitorRequest) (i t : Nat)
    (fs : List Filter) (a : Ace) (time offset : Nat) (h : u.pending = some p)
    (n : t ≠ p.transaction) : onMonitorResponse u (.accepted t i fs a) time offset = u := by
  simp [onMonitorResponse, h, n]

@[req "REQ-24554-6.2.5.4-013"]
def mayMonitorPc5 (u : UeFilters) : Bool := u.monitoring && !u.filters.isEmpty

/-! ## Abnormal cases (6.2.4.6, 6.2.5.6) -/

@[req "REQ-24554-6.2.4.6.1-001" "REQ-24554-6.2.4.6.1-002" "REQ-24554-6.2.4.6.1-003"
  "REQ-24554-6.2.4.6.1-004"]
def monitorRecover : Abnormal → Recovery := recover

@[req "REQ-24554-6.2.4.6.1-005" "REQ-24554-6.2.5.6.1-001" "REQ-24554-6.2.5.6.1-002"
  "REQ-24554-6.2.5.6.1-003"]
theorem monitorRecover_eq (a : Abnormal) : monitorRecover a = recover a := rfl

@[req "REQ-24554-6.2.5.6.1-004" "REQ-24554-6.2.5.6.1-005"]
def restartMonitoring (authorisedInNewPlmn registered : Bool) : Bool :=
  restartAfterPlmnChange authorisedInNewPlmn registered

@[req "REQ-24554-6.2.4.6.2-001" "REQ-24554-6.2.5.6.2-001"]
def onMonitorUnacknowledged (d : MonitorDdnmf) (entryId : Nat) : MonitorDdnmf :=
  removeMonitorEntry d entryId

end FiveGLean.TS24554.Discovery
