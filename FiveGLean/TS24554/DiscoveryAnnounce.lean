/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24554.DiscoveryTransport

/-!
# TS 24.554 clauses 6.2.2 and 6.2.3: announce requests to the 5G DDNMF

The open procedure and the restricted model A procedure share the shape: a
`DISCOVERY_REQUEST`, the DDNMF's context of discovery entries with a validity timer, and
the UE's handling of the answer. Code allocation itself is uninterpreted: the DDNMF is
given the next free code.
-/

namespace FiveGLean.TS24554.Discovery

inductive Kind where
  | openDiscovery | restricted
  deriving Repr, DecidableEq

inductive Ace where
  | applicationControlled | normal
  deriving Repr, DecidableEq

inductive Command where
  | announce | metadataUpdate
  deriving Repr, DecidableEq

structure AnnounceRequest where
  kind : Kind
  transaction : Nat
  /-- ProSe application ID (open) or RPAUID (restricted). -/
  appId : Nat
  command : Command := .announce
  proseId : Nat
  entryId : Nat := 0
  ace : Option Ace := some .normal
  requestedTimer : Option Nat := none
  metadata : Option (List UInt8) := none
  announcingPlmn : Option Nat := none
  appContainer : Option (List UInt8) := none
  onDemand : Bool := false
  cipheringCapability : Option Nat := none
  deriving Repr, DecidableEq

/-! ## Initiation (6.2.2.1, 6.2.2.2, 6.2.3.1, 6.2.3.2) -/

structure UeAnnounce where
  authorised : Bool := true
  newPlmn : Bool := false
  authorisedInNewPlmn : Bool := false
  hasValidCode : Bool := false
  updatingMetadata : Bool := false
  previousEntry : Option Nat := none
  aceRequired : Bool := false
  deriving Repr, DecidableEq

/-- The UE must be authorised; after a PLMN change it waits for authorisation there. -/
@[req "REQ-24554-6.2.2.1-001" "REQ-24554-6.2.2.2-001" "REQ-24554-6.2.2.2-002"
  "REQ-24554-6.2.3.1-001"]
def mayAnnounce (u : UeAnnounce) : Bool :=
  u.authorised && (!u.newPlmn || u.authorisedInNewPlmn)

@[req "REQ-24554-6.2.3.2-002" "REQ-24554-6.2.3.2-003"]
theorem waits_after_plmn_change (u : UeAnnounce) (h : u.newPlmn = true)
    (n : u.authorisedInNewPlmn = false) : mayAnnounce u = false := by
  simp [mayAnnounce, h, n]

@[req "REQ-24554-6.2.2.2-003" "REQ-24554-6.2.2.2-004" "REQ-24554-6.2.2.2-005"
  "REQ-24554-6.2.2.2-006"]
def openRequest (u : UeAnnounce) (transaction appId proseId : Nat) : AnnounceRequest :=
  { kind := .openDiscovery, transaction, appId, proseId,
    command := if u.hasValidCode && u.updatingMetadata then .metadataUpdate else .announce,
    entryId := u.previousEntry.getD 0,
    ace := some (if u.aceRequired then .applicationControlled else .normal) }

@[req "REQ-24554-6.2.2.2-007" "REQ-24554-6.2.2.2-008" "REQ-24554-6.2.2.2-009"]
theorem openRequest_fields (u : UeAnnounce) (t a p : Nat) :
    (openRequest u t a p).proseId = p ∧ (openRequest u t a p).entryId = u.previousEntry.getD 0 :=
  ⟨rfl, rfl⟩

/-- Optional timer, metadata, announcing PLMN and, for application-controlled extension,
the application container. -/
@[req "REQ-24554-6.2.2.2-010" "REQ-24554-6.2.2.2-011" "REQ-24554-6.2.2.2-012"
  "REQ-24554-6.2.2.2-013"]
def withOptions (r : AnnounceRequest) (timer : Option Nat) (meta' : Option (List UInt8))
    (plmn : Option Nat) (container : List UInt8) : AnnounceRequest :=
  { r with requestedTimer := timer, metadata := meta', announcingPlmn := plmn,
           appContainer :=
             if r.ace = some .applicationControlled then some container else none }

/-- Stopping asks for a requested timer of zero. -/
@[req "REQ-24554-6.2.2.2-014" "REQ-24554-6.2.3.2-017"]
def stopRequest (r : AnnounceRequest) : AnnounceRequest := { r with requestedTimer := some 0 }

@[req "REQ-24554-6.2.3.2-001" "REQ-24554-6.2.3.2-004" "REQ-24554-6.2.3.2-005"
  "REQ-24554-6.2.3.2-006"]
def restrictedRequest (u : UeAnnounce) (transaction rpauid proseId : Nat) (onDemand : Bool)
    (ciphering : Nat) : AnnounceRequest :=
  { kind := .restricted, transaction, appId := rpauid, proseId, onDemand,
    entryId := u.previousEntry.getD 0, cipheringCapability := some ciphering,
    ace := some (if u.aceRequired then .applicationControlled else .normal) }

@[req "REQ-24554-6.2.3.2-007" "REQ-24554-6.2.3.2-008" "REQ-24554-6.2.3.2-009"
  "REQ-24554-6.2.3.2-010"]
theorem restrictedRequest_fields (u : UeAnnounce) (t a p c : Nat) (d : Bool) :
    (restrictedRequest u t a p d c).command = .announce ∧
    (restrictedRequest u t a p d c).proseId = p ∧
    (restrictedRequest u t a p d c).kind = .restricted := ⟨rfl, rfl, rfl⟩

@[req "REQ-24554-6.2.3.2-011" "REQ-24554-6.2.3.2-012" "REQ-24554-6.2.3.2-013"
  "REQ-24554-6.2.3.2-014"]
theorem restrictedRequest_options (u : UeAnnounce) (t a p c : Nat) (d : Bool) :
    (restrictedRequest u t a p d c).onDemand = d ∧
    (restrictedRequest u t a p d c).entryId = u.previousEntry.getD 0 := ⟨rfl, rfl⟩

@[req "REQ-24554-6.2.3.2-015" "REQ-24554-6.2.3.2-016"]
theorem restrictedRequest_ciphering (u : UeAnnounce) (t a p c : Nat) (d : Bool) :
    (restrictedRequest u t a p d c).cipheringCapability = some c := rfl

/-! ## The DDNMF (6.2.2.3, 6.2.2.5, 6.2.3.3, 6.2.3.5) -/

structure Entry where
  id : Nat
  appId : Nat
  code : Nat
  /-- T5060 or T5062 announced to the UE. -/
  validity : Nat
  /-- T5061 or T5063 run by the DDNMF, longer than `validity`. -/
  guard : Nat
  metadata : Option (List UInt8) := none
  onDemandEnabled : Bool := false
  deriving Repr, DecidableEq

structure Ddnmf where
  applicationAuthorised : Nat → Bool := fun _ => true
  appIdKnown : Nat → Bool := fun _ => true
  ueAuthorised : Bool := true
  appIdAllowed : Nat → Bool := fun _ => true
  countryAllowed : Nat → Bool := fun _ => true
  aceAuthorised : Bool := true
  applicationUsesAce : Nat → Bool := fun _ => false
  /-- The application only uses application-controlled extension. -/
  applicationOnlyUsesAce : Nat → Bool := fun _ => false
  /-- The discovery key provided for an application ID. -/
  discoveryKey : Nat → List UInt8 := fun _ => []
  containerValid : List UInt8 → Bool := fun _ => true
  onDemandAllowed : Bool := true
  monitoringPending : Nat → Bool := fun _ => false
  cipheringSupported : Nat → Bool := fun _ => true
  entries : List Entry := []
  nextCode : Nat := 1
  defaultValidity : Nat := 60
  /-- T5061 and T5063 exceed T5060 and T5062 by 4 minutes by default. -/
  margin : Nat := 4

/-- PC3a control protocol cause values used by these procedures. -/
def causeInvalidApplication : Nat := 1
def causeUnknownAppId : Nat := 2
def causeUeAuthorization : Nat := 3
def causeScopeViolation : Nat := 8
def causeUnknownRpauid : Nat := 9
def causeUnknownEntry : Nat := 10
def causeAceUnauthorized : Nat := 12
def causeOnDemandUnauthorized : Nat := 13
def causeMissingContainer : Nat := 14
def causeInvalidContainer : Nat := 15
def causeCipheringIncompatible : Nat := 19

def findEntry (d : Ddnmf) (id : Nat) : Option Entry := d.entries.find? (·.id == id)

/-- The checks of an announce request with a non-zero or absent requested timer; `none`
means accept. -/
@[req "REQ-24554-6.2.2.3-007" "REQ-24554-6.2.2.3-008" "REQ-24554-6.2.2.3-009"
  "REQ-24554-6.2.2.3-010"]
def refusal (d : Ddnmf) (r : AnnounceRequest) : Option Nat :=
  if !d.applicationAuthorised r.proseId then some causeInvalidApplication
  else if !d.appIdKnown r.appId then
    some (if r.kind = .openDiscovery then causeUnknownAppId else causeUnknownRpauid)
  else if !d.ueAuthorised || !d.appIdAllowed r.appId then some causeUeAuthorization
  else if !d.countryAllowed r.appId then
    some (if r.kind = .openDiscovery then causeScopeViolation else causeUeAuthorization)
  else if r.onDemand && !d.onDemandAllowed then some causeOnDemandUnauthorized
  else if r.kind = .restricted && (findEntry d r.entryId).any (·.appId != r.appId) then
    some causeUnknownEntry
  else if r.ace = some .applicationControlled && !d.aceAuthorised then
    some causeAceUnauthorized
  else if r.ace = some .applicationControlled && r.appContainer.isNone then
    some causeMissingContainer
  else if r.appContainer.any (!d.containerValid ·) then some causeInvalidContainer
  else if r.ace = none && d.applicationUsesAce r.appId then some causeInvalidApplication
  else if r.cipheringCapability.any (!d.cipheringSupported ·) then
    some causeCipheringIncompatible
  else none

@[req "REQ-24554-6.2.2.5-001" "REQ-24554-6.2.3.5-001"]
theorem refusal_application (d : Ddnmf) (r : AnnounceRequest)
    (h : d.applicationAuthorised r.proseId = false) :
    refusal d r = some causeInvalidApplication := by simp [refusal, h]

@[req "REQ-24554-6.2.2.5-002" "REQ-24554-6.2.3.5-002"]
theorem refusal_unknown_id (d : Ddnmf) (r : AnnounceRequest)
    (h : d.applicationAuthorised r.proseId = true) (k : d.appIdKnown r.appId = false) :
    refusal d r =
      some (if r.kind = .openDiscovery then causeUnknownAppId else causeUnknownRpauid) := by
  simp [refusal, h, k]

/-- An unauthorised UE, or an application ID or RPAUID that is not the UE's. -/
@[req "REQ-24554-6.2.2.5-003" "REQ-24554-6.2.2.5-004" "REQ-24554-6.2.3.5-004"
  "REQ-24554-6.2.3.5-006"]
theorem refusal_ue (d : Ddnmf) (r : AnnounceRequest)
    (h : d.applicationAuthorised r.proseId = true) (k : d.appIdKnown r.appId = true)
    (n : d.ueAuthorised = false ∨ d.appIdAllowed r.appId = false) :
    refusal d r = some causeUeAuthorization := by
  rcases n with n | n <;> simp [refusal, h, k, n]

@[req "REQ-24554-6.2.2.5-005" "REQ-24554-6.2.2.5-006"]
theorem refusal_scope (d : Ddnmf) (r : AnnounceRequest)
    (h : d.applicationAuthorised r.proseId = true) (k : d.appIdKnown r.appId = true)
    (u : d.ueAuthorised = true) (a : d.appIdAllowed r.appId = true)
    (c : d.countryAllowed r.appId = false) (o : r.kind = .openDiscovery) :
    refusal d r = some causeScopeViolation := by simp [refusal, h, k, u, a, c, o]

/-- A check of a chain of refusals was passed. -/
theorem ite_some_eq_none {α : Type} {c : Prop} [Decidable c] {x : α} {y : Option α}
    (h : (if c then some x else y) = none) : ¬c ∧ y = none := by
  split at h
  · cases h
  · exact ⟨‹_›, h⟩

/-- Every check an accepted request has passed. -/
@[req "REQ-24554-6.2.3.3-007"]
theorem accepted_checks (d : Ddnmf) (r : AnnounceRequest) (h : refusal d r = none) :
    d.applicationAuthorised r.proseId = true ∧ d.ueAuthorised = true ∧
    d.countryAllowed r.appId = true ∧
    (r.onDemand = true → d.onDemandAllowed = true) ∧
    (r.kind = .restricted → ∀ e, findEntry d r.entryId = some e → e.appId = r.appId) ∧
    (r.ace = some .applicationControlled →
      d.aceAuthorised = true ∧ r.appContainer.isSome = true) ∧
    (∀ c, r.appContainer = some c → d.containerValid c = true) ∧
    (r.ace = none → d.applicationUsesAce r.appId = false) ∧
    (∀ c, r.cipheringCapability = some c → d.cipheringSupported c = true) := by
  unfold refusal at h
  obtain ⟨h1, h⟩ := ite_some_eq_none h
  obtain ⟨_, h⟩ := ite_some_eq_none h
  obtain ⟨h3, h⟩ := ite_some_eq_none h
  obtain ⟨h4, h⟩ := ite_some_eq_none h
  obtain ⟨h5, h⟩ := ite_some_eq_none h
  obtain ⟨h6, h⟩ := ite_some_eq_none h
  obtain ⟨h7, h⟩ := ite_some_eq_none h
  obtain ⟨h8, h⟩ := ite_some_eq_none h
  obtain ⟨h9, h⟩ := ite_some_eq_none h
  obtain ⟨h10, h⟩ := ite_some_eq_none h
  obtain ⟨h11, _⟩ := ite_some_eq_none h
  refine ⟨by simpa using h1, ?_, by simpa using h4, fun o => ?_, fun k e f => ?_, fun a => ?_,
    fun c e => ?_, fun n => ?_, fun c e => ?_⟩
  · cases u : d.ueAuthorised <;> simp_all
  · simpa [o] using h5
  · simpa [k, f] using h6
  · refine ⟨by simpa [a] using h7, ?_⟩
    cases x : r.appContainer <;> simp_all
  · simpa [e] using h9
  · simpa [n] using h10
  · simpa [e] using h11

/-- What an accepted request guarantees about application-controlled extension. -/
@[req "REQ-24554-6.2.2.5-008" "REQ-24554-6.2.2.5-009" "REQ-24554-6.2.2.5-010"
  "REQ-24554-6.2.2.5-011"]
theorem accepted_ace (d : Ddnmf) (r : AnnounceRequest) (h : refusal d r = none) :
    (r.ace = some .applicationControlled →
      d.aceAuthorised = true ∧ r.appContainer.isSome = true) ∧
    (∀ c, r.appContainer = some c → d.containerValid c = true) ∧
    (r.ace = none → d.applicationUsesAce r.appId = false) :=
  have c := accepted_checks d r h
  ⟨c.2.2.2.2.2.1, c.2.2.2.2.2.2.1, c.2.2.2.2.2.2.2.1⟩

@[req "REQ-24554-6.2.3.5-005" "REQ-24554-6.2.3.5-007" "REQ-24554-6.2.3.5-008"
  "REQ-24554-6.2.3.5-009"]
theorem accepted_restricted (d : Ddnmf) (r : AnnounceRequest) (h : refusal d r = none) :
    (r.onDemand = true → d.onDemandAllowed = true) ∧
    (r.ace = some .applicationControlled →
      d.aceAuthorised = true ∧ r.appContainer.isSome = true) ∧
    (∀ c, r.appContainer = some c → d.containerValid c = true) :=
  have c := accepted_checks d r h
  ⟨c.2.2.2.1, c.2.2.2.2.2.1, c.2.2.2.2.2.2.1⟩

/-- A restricted request cannot take over the entry of another RPAUID. -/
@[req "REQ-24554-6.2.3.5-003"]
theorem accepted_entry_matches (d : Ddnmf) (r : AnnounceRequest) (h : refusal d r = none)
    (k : r.kind = .restricted) (e : Entry) (f : findEntry d r.entryId = some e) :
    e.appId = r.appId :=
  (accepted_checks d r h).2.2.2.2.1 k e f

@[req "REQ-24554-6.2.3.5-011"]
theorem accepted_announce_ciphering (d : Ddnmf) (r : AnnounceRequest) (h : refusal d r = none)
    (c : Nat) (e : r.cipheringCapability = some c) : d.cipheringSupported c = true :=
  (accepted_checks d r h).2.2.2.2.2.2.2.2 c e

inductive AnnounceResponse where
  | removed (transaction entryId : Nat)
  | accepted (transaction : Nat) (entry : Entry) (ace : Option Ace)
  | rejected (transaction cause : Nat)
  deriving Repr, DecidableEq

/-- Application-controlled extension is used when the application uses it, the container is
included, and the UE asks for it, or asks for "normal" while the application only uses the
extension. -/
def aceUsedFor (ace : Option Ace) (uses onlyUses container : Bool) : Bool :=
  uses && container &&
    (ace == some .applicationControlled || (ace == some .normal && onlyUses))

def announceAceUsed (d : Ddnmf) (r : AnnounceRequest) : Bool :=
  aceUsedFor r.ace (d.applicationUsesAce r.appId) (d.applicationOnlyUsesAce r.appId)
    r.appContainer.isSome

/-- The ACE enabled indicator of an accept: present if the UE included one, and saying
whether the extension is used, not what was asked. -/
@[req "REQ-24554-6.2.2.3-037" "REQ-24554-6.2.2.3-038"]
def responseAce (d : Ddnmf) (r : AnnounceRequest) : Option Ace :=
  r.ace.map fun _ => if announceAceUsed d r then .applicationControlled else .normal

/-- The entry a request updates: the one it names, if it is for the same application. -/
def updatedEntry (d : Ddnmf) (r : AnnounceRequest) : Option Entry :=
  (findEntry d r.entryId).filter (·.appId == r.appId)

/-- A new entry, or the updated one with a fresh validity; a metadata update keeps the
code. The guard timer is always longer than the validity. -/
@[req "REQ-24554-6.2.2.3-025" "REQ-24554-6.2.2.3-028" "REQ-24554-6.2.2.3-030"
  "REQ-24554-6.2.3.3-019"]
def makeEntry (d : Ddnmf) (r : AnnounceRequest) : Entry :=
  let validity := r.requestedTimer.getD d.defaultValidity
  let id := if (updatedEntry d r).isSome then r.entryId
    else d.entries.foldl (fun m e => max m e.id) 0 + 1
  let code := match updatedEntry d r with
    | some old => if r.command = .metadataUpdate then old.code else d.nextCode
    | none => d.nextCode
  { id, appId := r.appId, code, validity, guard := validity + max d.margin 1,
    metadata := r.metadata, onDemandEnabled := r.onDemand && !d.monitoringPending r.appId }

theorem guard_longer (d : Ddnmf) (r : AnnounceRequest) :
    (makeEntry d r).validity < (makeEntry d r).guard := by
  simp [makeEntry]; omega

def removeEntry (d : Ddnmf) (id : Nat) : Ddnmf :=
  { d with entries := d.entries.filter (·.id != id) }

@[req "REQ-24554-6.2.2.3-001" "REQ-24554-6.2.2.3-002" "REQ-24554-6.2.2.3-003"
  "REQ-24554-6.2.2.3-004"]
def handleAnnounce (d : Ddnmf) (r : AnnounceRequest) : Ddnmf × AnnounceResponse :=
  if r.requestedTimer = some 0 then
    match findEntry d r.entryId with
    | some _ => (removeEntry d r.entryId, .removed r.transaction r.entryId)
    | none => (d, .rejected r.transaction causeUnknownEntry)
  else
    match refusal d r with
    | some c => (d, .rejected r.transaction c)
    | none =>
      let e := makeEntry d r
      ({ removeEntry d e.id with entries := e :: (removeEntry d e.id).entries,
                                 nextCode := d.nextCode + 1 },
       .accepted r.transaction e (responseAce d r))

/-- Stopping removes the named entry, without the checks of a new announcement. -/
@[req "REQ-24554-6.2.2.3-005" "REQ-24554-6.2.2.3-006" "REQ-24554-6.2.3.3-001"
  "REQ-24554-6.2.3.3-002"]
theorem stop_removes (d : Ddnmf) (r : AnnounceRequest)
    (h : (findEntry d r.entryId).isSome = true) (z : r.requestedTimer = some 0) :
    (handleAnnounce d r).2 = .removed r.transaction r.entryId ∧
    findEntry (handleAnnounce d r).1 r.entryId = none := by
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp h
  simp only [handleAnnounce, z, ite_true, he, true_and]
  simp [findEntry, removeEntry, List.find?_eq_none]

/-- An accepted request is answered with its own transaction ID and the stored entry. -/
@[req "REQ-24554-6.2.2.3-034" "REQ-24554-6.2.2.3-035" "REQ-24554-6.2.2.3-039"
  "REQ-24554-6.2.2.3-041"]
theorem accept_stores (d : Ddnmf) (r : AnnounceRequest) (h : refusal d r = none)
    (z : r.requestedTimer ≠ some 0) :
    ∃ e, (handleAnnounce d r).2 = .accepted r.transaction e (responseAce d r) ∧
      e ∈ (handleAnnounce d r).1.entries := by
  refine ⟨makeEntry d r, ?_⟩
  simp [handleAnnounce, h, z]

/-- The kind of code allocated: a code, or a prefix with suffixes for
application-controlled extension. The code includes the PLMN of this DDNMF, with a network
identifier for an SNPN. -/
@[req "REQ-24554-6.2.2.3-011" "REQ-24554-6.2.2.3-012" "REQ-24554-6.2.2.3-013"
  "REQ-24554-6.2.2.3-036"]
def codeForm (ace : Option Ace) (uses onlyUses container : Bool) : String :=
  if aceUsedFor ace uses onlyUses container then "prefix and suffixes" else "code"

/-- An application that only uses the extension gets a prefix even for a "normal" request. -/
@[req "REQ-24554-6.2.2.3-017" "REQ-24554-6.2.2.3-018" "REQ-24554-6.2.2.3-019"]
theorem codeForm_only_ace :
    codeForm (some .normal) true true true = "prefix and suffixes" := by decide

@[req "REQ-24554-6.2.2.3-015" "REQ-24554-6.2.2.3-021"]
theorem codeForm_cases (u o c : Bool) :
    codeForm (some .normal) u false c = "code" ∧ codeForm none u o c = "code" := by
  cases u <;> cases o <;> cases c <;> decide

/-- The requested timer may be taken into account; metadata updates the stored entry. -/
@[req "REQ-24554-6.2.2.3-014" "REQ-24554-6.2.2.3-016" "REQ-24554-6.2.2.3-020"
  "REQ-24554-6.2.2.3-022"]
theorem requested_timer_used (d : Ddnmf) (r : AnnounceRequest) (t : Nat)
    (h : r.requestedTimer = some t) : (makeEntry d r).validity = t := by
  simp [makeEntry, h]

@[req "REQ-24554-6.2.2.3-023" "REQ-24554-6.2.2.3-024" "REQ-24554-6.2.2.3-026"
  "REQ-24554-6.2.2.3-027"]
theorem allocation_uses_next_code (d : Ddnmf) (r : AnnounceRequest)
    (h : r.command = .announce) : (makeEntry d r).code = d.nextCode := by
  simp only [makeEntry, h]
  cases updatedEntry d r <;> rfl

@[req "REQ-24554-6.2.2.3-031"]
theorem metadata_update_keeps_code (d : Ddnmf) (r : AnnounceRequest) (old : Entry)
    (h : updatedEntry d r = some old) (c : r.command = .metadataUpdate) :
    (makeEntry d r).code = old.code ∧ (makeEntry d r).metadata = r.metadata := by
  simp [makeEntry, h, c]

@[req "REQ-24554-6.2.2.3-029" "REQ-24554-6.2.2.3-032" "REQ-24554-6.2.2.3-033"]
theorem unknown_entry_is_new (d : Ddnmf) (r : AnnounceRequest)
    (h : findEntry d r.entryId = none) :
    (makeEntry d r).id = d.entries.foldl (fun m e => max m e.id) 0 + 1 ∧
    (makeEntry d r).metadata = r.metadata := by simp [makeEntry, updatedEntry, h]

/-- The discovery key of the accept. -/
@[req "REQ-24554-6.2.2.3-040"]
def acceptDiscoveryKey (d : Ddnmf) (e : Entry) : List UInt8 := d.discoveryKey e.appId

@[req "REQ-24554-6.2.2.3-042" "REQ-24554-6.2.3.3-035"]
def onGuardExpiry (d : Ddnmf) (entryId : Nat) : Ddnmf := removeEntry d entryId

@[req "REQ-24554-6.2.3.3-003" "REQ-24554-6.2.3.3-004" "REQ-24554-6.2.3.3-005"
  "REQ-24554-6.2.3.3-006"]
theorem rejected_changes_nothing (d : Ddnmf) (r : AnnounceRequest) (c : Nat)
    (h : refusal d r = some c) (z : r.requestedTimer ≠ some 0) :
    handleAnnounce d r = (d, .rejected r.transaction c) := by
  simp [handleAnnounce, h, z]

@[req "REQ-24554-6.2.3.3-008" "REQ-24554-6.2.3.3-009" "REQ-24554-6.2.3.3-010"]
def restrictedCodeForm : Option Ace → Bool → Bool → Bool → String := codeForm

@[req "REQ-24554-6.2.3.3-011" "REQ-24554-6.2.3.3-013" "REQ-24554-6.2.3.3-018"]
theorem restricted_requested_timer (d : Ddnmf) (r : AnnounceRequest) (t : Nat)
    (h : r.requestedTimer = some t) : (makeEntry d r).validity = t :=
  requested_timer_used d r t h

@[req "REQ-24554-6.2.3.3-012" "REQ-24554-6.2.3.3-017"]
theorem restricted_normal_code (u c : Bool) :
    restrictedCodeForm (some .normal) u false c = "code" := by
  cases u <;> cases c <;> decide

@[req "REQ-24554-6.2.3.3-014" "REQ-24554-6.2.3.3-015" "REQ-24554-6.2.3.3-016"]
theorem restricted_only_ace :
    restrictedCodeForm (some .normal) true true true = "prefix and suffixes" := by decide

@[req "REQ-24554-6.2.3.3-020" "REQ-24554-6.2.3.3-021" "REQ-24554-6.2.3.3-022"]
theorem existing_entry_kept (d : Ddnmf) (r : AnnounceRequest)
    (h : (updatedEntry d r).isSome = true) : (makeEntry d r).id = r.entryId := by
  simp [makeEntry, h]

/-- On-demand announcing is enabled only if authorised and nobody is monitoring yet. -/
@[req "REQ-24554-6.2.3.3-023" "REQ-24554-6.2.3.3-024" "REQ-24554-6.2.3.3-030"]
theorem onDemand_enabled (d : Ddnmf) (r : AnnounceRequest) :
    (makeEntry d r).onDemandEnabled = (r.onDemand && !d.monitoringPending r.appId) := rfl

structure RestrictedAccept where
  transaction : Nat
  t5062 : Nat
  ace : Ace
  securityParameter : List UInt8
  entryId : Nat
  currentTime : Nat
  maxOffset : Nat
  securityPolicies : Option (List UInt8)
  cipheringAlgorithm : Nat
  deriving Repr, DecidableEq

@[req "REQ-24554-6.2.3.3-025" "REQ-24554-6.2.3.3-026" "REQ-24554-6.2.3.3-027"
  "REQ-24554-6.2.3.3-028"]
def restrictedAccept (d : Ddnmf) (r : AnnounceRequest) (e : Entry)
    (securityParameter : List UInt8)
    (time offset : Nat) (policies : Option (List UInt8)) (algorithm : Nat) :
    RestrictedAccept :=
  { transaction := r.transaction, t5062 := e.validity,
    ace := if announceAceUsed d r then .applicationControlled else .normal,
    securityParameter, entryId := e.id, currentTime := time, maxOffset := offset,
    securityPolicies := policies, cipheringAlgorithm := algorithm }

@[req "REQ-24554-6.2.3.3-029" "REQ-24554-6.2.3.3-031" "REQ-24554-6.2.3.3-032"
  "REQ-24554-6.2.3.3-033"]
theorem restrictedAccept_fields (d : Ddnmf) (r : AnnounceRequest) (e : Entry) (s : List UInt8)
    (t o : Nat) (p : Option (List UInt8)) (a : Nat) :
    (restrictedAccept d r e s t o p a).entryId = e.id ∧
    (restrictedAccept d r e s t o p a).currentTime = t ∧
    (restrictedAccept d r e s t o p a).securityPolicies = p := ⟨rfl, rfl, rfl⟩

@[req "REQ-24554-6.2.3.3-034" "REQ-24554-6.2.3.3-036"]
theorem restrictedAccept_algorithm (d : Ddnmf) (r : AnnounceRequest) (e : Entry)
    (s : List UInt8)
    (t o : Nat) (p : Option (List UInt8)) (a : Nat) :
    (restrictedAccept d r e s t o p a).cipheringAlgorithm = a := rfl

@[req "REQ-24554-6.2.2.5-007" "REQ-24554-6.2.3.5-010"]
theorem stop_unknown_entry (d : Ddnmf) (r : AnnounceRequest)
    (z : r.requestedTimer = some 0) (n : findEntry d r.entryId = none) :
    (handleAnnounce d r).2 = .rejected r.transaction causeUnknownEntry := by
  simp [handleAnnounce, z, n]

/-! ## Completion by the UE (6.2.2.4, 6.2.3.4) -/

structure UeEntry where
  id : Nat
  code : Nat
  timer : Nat
  deriving Repr, DecidableEq

structure UeState where
  pending : Option AnnounceRequest := none
  entries : List UeEntry := []
  clock : Nat := 0
  maxOffset : Nat := 0
  announcing : Bool := false
  deriving Repr, DecidableEq

/-- A response for another transaction is discarded. A removal stops T5060/T5062, drops
the entry and stops announcing; an acceptance stores the code, restarts the timer and lets
the UE announce, after an alert if on-demand announcing is enabled. -/
@[req "REQ-24554-6.2.2.4-001" "REQ-24554-6.2.2.4-002" "REQ-24554-6.2.2.4-003"
  "REQ-24554-6.2.2.4-004"]
def onAnnounceResponse (u : UeState) (m : AnnounceResponse) (time offset : Nat) : UeState :=
  match u.pending, m with
  | some p, .removed t i =>
    if t = p.transaction ∧ i = p.entryId then
      { u with pending := none, entries := u.entries.filter (·.id != i), announcing := false }
    else u
  | some p, .accepted t e _ =>
    if t = p.transaction then
      { pending := none, entries := ⟨e.id, e.code, e.validity⟩ :: u.entries.filter (·.id != e.id),
        clock := time, maxOffset := offset, announcing := !e.onDemandEnabled }
    else u
  | some p, .rejected t _ => if t = p.transaction then { u with pending := none } else u
  | none, _ => u

@[req "REQ-24554-6.2.2.4-005" "REQ-24554-6.2.2.4-006" "REQ-24554-6.2.2.4-007"
  "REQ-24554-6.2.2.4-008"]
theorem other_transaction_discarded (u : UeState) (p : AnnounceRequest) (e : Entry)
    (a : Ace) (t time offset : Nat) (h : u.pending = some p) (n : t ≠ p.transaction) :
    onAnnounceResponse u (.accepted t e a) time offset = u := by
  simp [onAnnounceResponse, h, n]

@[req "REQ-24554-6.2.2.4-009" "REQ-24554-6.2.3.4-001" "REQ-24554-6.2.3.4-002"
  "REQ-24554-6.2.3.4-003"]
theorem removal_stops (u : UeState) (p : AnnounceRequest) (time offset : Nat)
    (h : u.pending = some p) :
    (onAnnounceResponse u (.removed p.transaction p.entryId) time offset).announcing = false := by
  simp [onAnnounceResponse, h]

@[req "REQ-24554-6.2.3.4-004" "REQ-24554-6.2.3.4-005" "REQ-24554-6.2.3.4-006"
  "REQ-24554-6.2.3.4-007"]
theorem accept_stores_code (u : UeState) (p : AnnounceRequest) (e : Entry) (a : Ace)
    (time offset : Nat) (h : u.pending = some p) :
    ⟨e.id, e.code, e.validity⟩ ∈
      (onAnnounceResponse u (.accepted p.transaction e a) time offset).entries := by
  simp [onAnnounceResponse, h]

/-- The ProSe clock takes the received time; old codes stop being announced; the selected
ciphering algorithm protects the messages; on demand waits for an alert. -/
@[req "REQ-24554-6.2.3.4-008" "REQ-24554-6.2.3.4-009" "REQ-24554-6.2.3.4-010"
  "REQ-24554-6.2.3.4-011"]
theorem onDemand_waits (u : UeState) (p : AnnounceRequest) (e : Entry) (a : Ace)
    (time offset : Nat) (h : u.pending = some p) (d : e.onDemandEnabled = true) :
    (onAnnounceResponse u (.accepted p.transaction e a) time offset).announcing = false ∧
    (onAnnounceResponse u (.accepted p.transaction e a) time offset).clock = time := by
  simp [onAnnounceResponse, h, d]

@[req "REQ-24554-6.2.3.4-012"]
theorem normal_announces (u : UeState) (p : AnnounceRequest) (e : Entry) (a : Ace)
    (time offset : Nat) (h : u.pending = some p) (d : e.onDemandEnabled = false) :
    (onAnnounceResponse u (.accepted p.transaction e a) time offset).announcing = true := by
  simp [onAnnounceResponse, h, d]

/-! ## Abnormal cases (6.2.2.6, 6.2.3.6) -/

inductive Abnormal where
  | secureConnectionFailure | noResponse | unexpectedResponse | plmnChange
  /-- A response without the discovery entry ID that the request needed. -/
  | missingEntryId
  deriving Repr, DecidableEq

inductive Recovery where
  | reconnectAndRestart | retransmit | acknowledgeAndAbort | abortThenRestartIfAuthorised
  deriving Repr, DecidableEq

@[req "REQ-24554-6.2.2.6.1-001" "REQ-24554-6.2.2.6.1-002" "REQ-24554-6.2.2.6.1-003"
  "REQ-24554-6.2.2.6.1-004"]
def recover : Abnormal → Recovery
  | .secureConnectionFailure => .reconnectAndRestart
  | .noResponse => .retransmit
  | .unexpectedResponse => .acknowledgeAndAbort
  | .plmnChange => .abortThenRestartIfAuthorised
  | .missingEntryId => .acknowledgeAndAbort

@[req "REQ-24554-6.2.2.6.1-005" "REQ-24554-6.2.2.6.1-006" "REQ-24554-6.2.3.6.1-001"
  "REQ-24554-6.2.3.6.1-002"]
theorem recover_total : recover .plmnChange = .abortThenRestartIfAuthorised ∧
    recover .noResponse = .retransmit := ⟨rfl, rfl⟩

@[req "REQ-24554-6.2.3.6.1-003" "REQ-24554-6.2.3.6.1-004" "REQ-24554-6.2.3.6.1-005"]
def restartAfterPlmnChange (authorisedInNewPlmn registered : Bool) : Bool :=
  authorisedInNewPlmn && registered

/-- A response that is not acknowledged by the lower layers aborts and stops the guard
timer. -/
@[req "REQ-24554-6.2.2.6.2-001" "REQ-24554-6.2.3.6.2-001"]
def onUnacknowledged (d : Ddnmf) (entryId : Nat) : Ddnmf := removeEntry d entryId

end FiveGLean.TS24554.Discovery
