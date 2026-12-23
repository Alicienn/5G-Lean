/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24554.DiscoveryMonitor

/-!
# TS 24.554 clauses 6.2.6 and 6.2.7: restricted discovery, model B

The discoveree obtains a response code and query filters (T5068, guarded by T5069); the
discoverer obtains a query code and response filters for a target (T5070, guarded by
T5071). Code and filter values are uninterpreted.
-/

namespace FiveGLean.TS24554.Discovery

inductive Role where
  | discoveree | discoverer
  deriving Repr, DecidableEq

structure ModelBRequest where
  role : Role
  transaction : Nat
  rpauid : Nat
  proseId : Nat
  entryId : Nat := 0
  announcingPlmn : Option Nat := none
  cipheringCapability : Nat := 0
  /-- Application layer information naming the targets of a discoverer. -/
  targets : List Nat := []
  deriving Repr, DecidableEq

def Role.command : Role → String
  | .discoveree => "response"
  | .discoverer => "query"

structure UeModelB where
  authorised : Bool := true
  newPlmn : Bool := false
  authorisedInNewPlmn : Bool := false
  previousEntry : Option Nat := none
  deriving Repr, DecidableEq

/-! ## Initiation -/

/-- Authorisation is needed, also in a newly selected PLMN. -/
@[req "REQ-24554-6.2.6.1-001" "REQ-24554-6.2.6.2-001" "REQ-24554-6.2.6.2-002"
  "REQ-24554-6.2.7.1-001"]
def mayRequestModelB (u : UeModelB) : Bool :=
  u.authorised && (!u.newPlmn || u.authorisedInNewPlmn)

@[req "REQ-24554-6.2.7.2-001" "REQ-24554-6.2.7.2-002"]
theorem modelB_waits (u : UeModelB) (h : u.newPlmn = true) (n : u.authorisedInNewPlmn = false) :
    mayRequestModelB u = false := by simp [mayRequestModelB, h, n]

/-- The discoveree includes its response code in a discovery message when a query matches. -/
@[req "REQ-24554-6.2.6.1-002"]
def respondsToQuery (queryMatches : Bool) (responseCode : Nat) : Option Nat :=
  if queryMatches then some responseCode else none

@[req "REQ-24554-6.2.6.2-003" "REQ-24554-6.2.6.2-004" "REQ-24554-6.2.6.2-005"
  "REQ-24554-6.2.6.2-006"]
def discovereeRequest (u : UeModelB) (transaction rpauid proseId ciphering : Nat)
    (plmn : Option Nat) : ModelBRequest :=
  { role := .discoveree, transaction, rpauid, proseId, entryId := u.previousEntry.getD 0,
    announcingPlmn := plmn, cipheringCapability := ciphering }

@[req "REQ-24554-6.2.6.2-007" "REQ-24554-6.2.6.2-008" "REQ-24554-6.2.6.2-009"
  "REQ-24554-6.2.6.2-010"]
theorem discovereeRequest_fields (u : UeModelB) (t a p c : Nat) (m : Option Nat) :
    (discovereeRequest u t a p c m).role.command = "response" ∧
    (discovereeRequest u t a p c m).proseId = p ∧
    (discovereeRequest u t a p c m).entryId = u.previousEntry.getD 0 := ⟨rfl, rfl, rfl⟩

@[req "REQ-24554-6.2.6.2-011" "REQ-24554-6.2.6.2-012"]
theorem discovereeRequest_options (u : UeModelB) (t a p c : Nat) (m : Option Nat) :
    (discovereeRequest u t a p c m).announcingPlmn = m ∧
    (discovereeRequest u t a p c m).cipheringCapability = c := ⟨rfl, rfl⟩

@[req "REQ-24554-6.2.7.2-003" "REQ-24554-6.2.7.2-004" "REQ-24554-6.2.7.2-005"
  "REQ-24554-6.2.7.2-006"]
def discovererRequest (u : UeModelB) (transaction rpauid proseId ciphering : Nat)
    (targets : List Nat) (plmn : Option Nat) : ModelBRequest :=
  { role := .discoverer, transaction, rpauid, proseId, targets,
    entryId := u.previousEntry.getD 0, announcingPlmn := plmn, cipheringCapability := ciphering }

@[req "REQ-24554-6.2.7.2-007" "REQ-24554-6.2.7.2-008" "REQ-24554-6.2.7.2-009"
  "REQ-24554-6.2.7.2-010"]
theorem discovererRequest_fields (u : UeModelB) (t a p c : Nat) (l : List Nat)
    (m : Option Nat) : (discovererRequest u t a p c l m).role.command = "query" ∧
    (discovererRequest u t a p c l m).targets = l := ⟨rfl, rfl⟩

@[req "REQ-24554-6.2.7.2-011" "REQ-24554-6.2.7.2-012" "REQ-24554-6.2.7.2-013"]
theorem discovererRequest_options (u : UeModelB) (t a p c : Nat) (l : List Nat)
    (m : Option Nat) : (discovererRequest u t a p c l m).entryId = u.previousEntry.getD 0 ∧
    (discovererRequest u t a p c l m).announcingPlmn = m ∧
    (discovererRequest u t a p c l m).cipheringCapability = c := ⟨rfl, rfl, rfl⟩

/-! ## The DDNMF -/

/-- The codes a discoverer got for one target. -/
structure Subquery where
  target : Nat
  queryCode : Nat
  responseCode : Nat
  deriving Repr, DecidableEq

structure ModelBEntry where
  id : Nat
  role : Role
  rpauid : Nat
  /-- The discoveree's own codes. -/
  queryCode : Nat
  responseCode : Nat
  /-- T5068 or T5070. -/
  validity : Nat
  /-- T5069 or T5071, longer than `validity`. -/
  guard : Nat
  /-- One per target of a discoverer. -/
  subqueries : List Subquery := []
  deriving Repr, DecidableEq

structure ModelBDdnmf where
  applicationAuthorised : Nat → Bool := fun _ => true
  rpauidKnown : Nat → Bool := fun _ => true
  rpauidOwned : Nat → Bool := fun _ => true
  ueAuthorised : Bool := true
  cipheringSupported : Nat → Bool := fun _ => true
  /-- Targets the application server returns for the application layer information. -/
  resolve : List Nat → List Nat := fun l => l
  entries : List ModelBEntry := []
  nextCode : Nat := 1
  validity : Nat := 60
  /-- T5069 and T5071 exceed T5068 and T5070 by 4 minutes by default. -/
  margin : Nat := 4

def findModelB (d : ModelBDdnmf) (id : Nat) : Option ModelBEntry := d.entries.find? (·.id == id)

/-- The discoveree context of a target RPAUID. -/
def discovereeOf (d : ModelBDdnmf) (t : Nat) : Option ModelBEntry :=
  d.entries.find? fun e => e.role == .discoveree && e.rpauid == t

/-- The valid targets with a discoveree context. -/
def liveTargets (d : ModelBDdnmf) (r : ModelBRequest) : List Nat :=
  (d.resolve r.targets).filter fun t => (discovereeOf d t).isSome

@[req "REQ-24554-6.2.6.3-001" "REQ-24554-6.2.6.3-004" "REQ-24554-6.2.7.3-001"
  "REQ-24554-6.2.7.3-003"]
def modelBRefusal (d : ModelBDdnmf) (r : ModelBRequest) : Option Nat :=
  if !d.applicationAuthorised r.proseId then some causeInvalidApplication
  else if !d.rpauidKnown r.rpauid then some causeUnknownRpauid
  else if (findModelB d r.entryId).any (·.rpauid != r.rpauid) then some causeUnknownEntry
  else if !d.ueAuthorised || !d.rpauidOwned r.rpauid then some causeUeAuthorization
  else if !d.cipheringSupported r.cipheringCapability then some causeCipheringIncompatible
  else if r.role = .discoverer && (liveTargets d r).isEmpty then some causeInvalidTarget
  else none

@[req "REQ-24554-6.2.6.5-001" "REQ-24554-6.2.7.5-001"]
theorem modelBRefusal_application (d : ModelBDdnmf) (r : ModelBRequest)
    (h : d.applicationAuthorised r.proseId = false) :
    modelBRefusal d r = some causeInvalidApplication := by simp [modelBRefusal, h]

@[req "REQ-24554-6.2.6.5-002" "REQ-24554-6.2.7.5-002"]
theorem modelBRefusal_rpauid (d : ModelBDdnmf) (r : ModelBRequest)
    (a : d.applicationAuthorised r.proseId = true) (h : d.rpauidKnown r.rpauid = false) :
    modelBRefusal d r = some causeUnknownRpauid := by simp [modelBRefusal, a, h]

/-- Every check an accepted request has passed, against the UE context. -/
@[req "REQ-24554-6.2.6.3-002" "REQ-24554-6.2.6.3-003" "REQ-24554-6.2.7.3-002"]
theorem accepted_modelB_checks (d : ModelBDdnmf) (r : ModelBRequest)
    (h : modelBRefusal d r = none) :
    (findModelB d r.entryId).any (·.rpauid != r.rpauid) = false ∧ d.ueAuthorised = true ∧
    d.rpauidOwned r.rpauid = true ∧ d.cipheringSupported r.cipheringCapability = true ∧
    (r.role = .discoverer → (liveTargets d r).isEmpty = false) := by
  unfold modelBRefusal at h
  obtain ⟨_, h⟩ := ite_some_eq_none h
  obtain ⟨_, h⟩ := ite_some_eq_none h
  obtain ⟨h3, h⟩ := ite_some_eq_none h
  obtain ⟨h4, h⟩ := ite_some_eq_none h
  obtain ⟨h5, h⟩ := ite_some_eq_none h
  obtain ⟨h6, _⟩ := ite_some_eq_none h
  refine ⟨by simpa using h3, ?_, ?_, by simpa using h5, fun k => by simpa [k] using h6⟩
  · cases u : d.ueAuthorised <;> simp_all
  · cases u : d.rpauidOwned r.rpauid <;> simp_all

/-- A request with the identifier of another RPAUID's entry is not accepted. -/
@[req "REQ-24554-6.2.6.5-003" "REQ-24554-6.2.7.5-003"]
theorem accepted_modelB_entry (d : ModelBDdnmf) (r : ModelBRequest)
    (h : modelBRefusal d r = none) :
    (findModelB d r.entryId).any (·.rpauid != r.rpauid) = false :=
  (accepted_modelB_checks d r h).1

@[req "REQ-24554-6.2.6.5-004" "REQ-24554-6.2.6.5-005" "REQ-24554-6.2.7.5-004"
  "REQ-24554-6.2.7.5-005"]
theorem accepted_modelB_ue (d : ModelBDdnmf) (r : ModelBRequest) (h : modelBRefusal d r = none) :
    d.ueAuthorised = true ∧ d.rpauidOwned r.rpauid = true :=
  ⟨(accepted_modelB_checks d r h).2.1, (accepted_modelB_checks d r h).2.2.1⟩

@[req "REQ-24554-6.2.6.5-006" "REQ-24554-6.2.7.5-008"]
theorem accepted_modelB_ciphering (d : ModelBDdnmf) (r : ModelBRequest)
    (h : modelBRefusal d r = none) : d.cipheringSupported r.cipheringCapability = true :=
  (accepted_modelB_checks d r h).2.2.2.1

@[req "REQ-24554-6.2.7.5-006" "REQ-24554-6.2.7.5-007"]
theorem accepted_has_target (d : ModelBDdnmf) (r : ModelBRequest)
    (h : modelBRefusal d r = none) (k : r.role = .discoverer) :
    (liveTargets d r).isEmpty = false :=
  (accepted_modelB_checks d r h).2.2.2.2 k

def modelBEntryId (d : ModelBDdnmf) (r : ModelBRequest) : Nat :=
  if (findModelB d r.entryId).isSome then r.entryId
  else d.entries.foldl (fun m e => max m e.id) 0 + 1

/-- The codes of the discoveree context of each live target. -/
def subqueriesFor (d : ModelBDdnmf) (r : ModelBRequest) : List Subquery :=
  (liveTargets d r).filterMap fun t =>
    (discovereeOf d t).map fun e => ⟨t, e.queryCode, e.responseCode⟩

/-- A discoveree gets fresh response and query codes; a discoverer takes those of each
target's discoveree context. -/
@[req "REQ-24554-6.2.6.3-005" "REQ-24554-6.2.6.3-006" "REQ-24554-6.2.6.3-007"
  "REQ-24554-6.2.6.3-008"]
def makeModelBEntry (d : ModelBDdnmf) (r : ModelBRequest) : ModelBEntry :=
  let timers := (d.validity, d.validity + max d.margin 1)
  match r.role with
  | .discoveree =>
    ⟨modelBEntryId d r, .discoveree, r.rpauid, d.nextCode, d.nextCode + 1, timers.1, timers.2,
     []⟩
  | .discoverer =>
    ⟨modelBEntryId d r, .discoverer, r.rpauid, 0, 0, timers.1, timers.2, subqueriesFor d r⟩

@[req "REQ-24554-6.2.7.3-005"]
theorem modelB_guard_longer (d : ModelBDdnmf) (r : ModelBRequest) :
    (makeModelBEntry d r).validity < (makeModelBEntry d r).guard := by
  unfold makeModelBEntry
  cases r.role <;> simp <;> omega

def removeModelB (d : ModelBDdnmf) (id : Nat) : ModelBDdnmf :=
  { d with entries := d.entries.filter (·.id != id) }

inductive ModelBResponse where
  | accepted (transaction : Nat) (entry : ModelBEntry)
  | rejected (transaction cause : Nat)
  deriving Repr, DecidableEq

@[req "REQ-24554-6.2.6.3-009" "REQ-24554-6.2.7.3-006"]
def handleModelB (d : ModelBDdnmf) (r : ModelBRequest) : ModelBDdnmf × ModelBResponse :=
  match modelBRefusal d r with
  | some c => (d, .rejected r.transaction c)
  | none =>
    let e := makeModelBEntry d r
    let rest := (removeModelB d e.id).entries
    let d' : ModelBDdnmf := { d with entries := e :: rest, nextCode := d.nextCode + 2 }
    (d', .accepted r.transaction e)

@[req "REQ-24554-6.2.6.3-011" "REQ-24554-6.2.6.3-012" "REQ-24554-6.2.7.3-008"
  "REQ-24554-6.2.7.3-009"]
theorem modelB_accept (d : ModelBDdnmf) (r : ModelBRequest) (h : modelBRefusal d r = none) :
    (handleModelB d r).2 = .accepted r.transaction (makeModelBEntry d r) ∧
    makeModelBEntry d r ∈ (handleModelB d r).1.entries := by simp [handleModelB, h]

@[req "REQ-24554-6.2.6.3-018"]
theorem known_entry_reused (d : ModelBDdnmf) (r : ModelBRequest)
    (h : (findModelB d r.entryId).isSome = true) : (makeModelBEntry d r).id = r.entryId := by
  unfold makeModelBEntry modelBEntryId
  cases r.role <;> simp [h]

@[req "REQ-24554-6.2.6.3-010" "REQ-24554-6.2.7.3-007"]
theorem unknown_entry_new (d : ModelBDdnmf) (r : ModelBRequest)
    (h : findModelB d r.entryId = none) :
    (makeModelBEntry d r).id = d.entries.foldl (fun m e => max m e.id) 0 + 1 := by
  unfold makeModelBEntry modelBEntryId
  cases r.role <;> simp [h]

@[req "REQ-24554-6.2.6.3-022"]
def onModelBGuardExpiry (d : ModelBDdnmf) (id : Nat) : ModelBDdnmf := removeModelB d id

/-- T5071 runs per target: only that target's codes leave the entry. -/
@[req "REQ-24554-6.2.7.3-021"]
def onSubqueryExpiry (d : ModelBDdnmf) (id target : Nat) : ModelBDdnmf :=
  { d with entries := d.entries.map fun e =>
      if e.id = id then { e with subqueries := e.subqueries.filter (·.target != target) }
      else e }

/-- The answer to a discoverer has the codes of every target with a discoveree context. -/
@[req "REQ-24554-6.2.7.3-004"]
theorem discoverer_copies_codes (d : ModelBDdnmf) (r : ModelBRequest) (t : Nat)
    (e : ModelBEntry) (k : r.role = .discoverer) (h : t ∈ liveTargets d r)
    (f : discovereeOf d t = some e) :
    ⟨t, e.queryCode, e.responseCode⟩ ∈ (makeModelBEntry d r).subqueries := by
  simp only [makeModelBEntry, k, subqueriesFor, List.mem_filterMap]
  exact ⟨t, h, by simp [f]⟩

structure DiscovereeAccept where
  transaction : Nat
  responseCode : Nat
  queryFilters : List Nat
  t5068 : Nat
  sendingParameter : List UInt8
  receivingParameter : List UInt8
  entryId : Nat
  currentTime : Nat
  maxOffset : Nat
  securityPolicies : Option (List UInt8)
  cipheringAlgorithm : Option Nat
  deriving Repr, DecidableEq

/-- The query filters match the query code of the entry. -/
@[req "REQ-24554-6.2.6.3-023"]
def discovereeAccept (r : ModelBRequest) (e : ModelBEntry) (send receive : List UInt8)
    (time offset : Nat) (policies : Option (List UInt8)) (algorithm : Option Nat) :
    DiscovereeAccept :=
  { transaction := r.transaction, responseCode := e.responseCode, queryFilters := [e.queryCode],
    t5068 := e.validity, sendingParameter := send, receivingParameter := receive,
    entryId := e.id, currentTime := time, maxOffset := offset, securityPolicies := policies,
    cipheringAlgorithm := algorithm }

@[req "REQ-24554-6.2.6.3-013" "REQ-24554-6.2.6.3-014" "REQ-24554-6.2.6.3-015"]
theorem discovereeAccept_codes (r : ModelBRequest) (e : ModelBEntry) (s v : List UInt8)
    (t o : Nat) (p : Option (List UInt8)) (a : Option Nat) :
    (discovereeAccept r e s v t o p a).responseCode = e.responseCode ∧
    (discovereeAccept r e s v t o p a).queryFilters = [e.queryCode] ∧
    (discovereeAccept r e s v t o p a).t5068 = e.validity := ⟨rfl, rfl, rfl⟩

@[req "REQ-24554-6.2.6.3-016" "REQ-24554-6.2.6.3-017" "REQ-24554-6.2.6.3-019"]
theorem discovereeAccept_security (r : ModelBRequest) (e : ModelBEntry) (s v : List UInt8)
    (t o : Nat) (p : Option (List UInt8)) (a : Option Nat) :
    (discovereeAccept r e s v t o p a).sendingParameter = s ∧
    (discovereeAccept r e s v t o p a).receivingParameter = v ∧
    (discovereeAccept r e s v t o p a).currentTime = t := ⟨rfl, rfl, rfl⟩

@[req "REQ-24554-6.2.6.3-020" "REQ-24554-6.2.6.3-021"]
theorem discovereeAccept_policies (r : ModelBRequest) (e : ModelBEntry) (s v : List UInt8)
    (t o : Nat) (p : Option (List UInt8)) (a : Option Nat) :
    (discovereeAccept r e s v t o p a).securityPolicies = p ∧
    (discovereeAccept r e s v t o p a).cipheringAlgorithm = a := ⟨rfl, rfl⟩

structure SubqueryResult where
  target : Nat
  queryCode : Nat
  responseFilters : List Nat
  t5070 : Nat
  metadata : Option (List UInt8)
  sendingParameter : List UInt8
  receivingParameter : List UInt8
  deriving Repr, DecidableEq

structure DiscovererAccept where
  transaction : Nat
  results : List SubqueryResult
  entryId : Nat
  currentTime : Nat
  maxOffset : Nat
  securityPolicies : Option (List UInt8)
  cipheringAlgorithm : Option Nat
  deriving Repr, DecidableEq

@[req "REQ-24554-6.2.7.3-010" "REQ-24554-6.2.7.3-011" "REQ-24554-6.2.7.3-012"
  "REQ-24554-6.2.7.3-013"]
def subqueryResult (validity : Nat) (metadata : Nat → Option (List UInt8))
    (send receive : Nat → List UInt8) (q : Subquery) : SubqueryResult :=
  ⟨q.target, q.queryCode, [q.responseCode], validity, metadata q.target, send q.target,
   receive q.target⟩

@[req "REQ-24554-6.2.7.3-017" "REQ-24554-6.2.7.3-018" "REQ-24554-6.2.7.3-019"
  "REQ-24554-6.2.7.3-020"]
def discovererAccept (r : ModelBRequest) (e : ModelBEntry) (metadata : Nat → Option (List UInt8))
    (send receive : Nat → List UInt8) (time offset : Nat) (policies : Option (List UInt8))
    (algorithm : Option Nat) : DiscovererAccept :=
  { transaction := r.transaction,
    results := e.subqueries.map (subqueryResult e.validity metadata send receive),
    entryId := e.id, currentTime := time, maxOffset := offset, securityPolicies := policies,
    cipheringAlgorithm := algorithm }

@[req "REQ-24554-6.2.7.3-014" "REQ-24554-6.2.7.3-015" "REQ-24554-6.2.7.3-016"]
theorem discovererAccept_results (r : ModelBRequest) (e : ModelBEntry)
    (m : Nat → Option (List UInt8)) (s v : Nat → List UInt8) (t o : Nat)
    (p : Option (List UInt8)) (a : Option Nat) (q : Subquery) (h : q ∈ e.subqueries) :
    ⟨q.target, q.queryCode, [q.responseCode], e.validity, m q.target, s q.target, v q.target⟩
      ∈ (discovererAccept r e m s v t o p a).results :=
  List.mem_map.mpr ⟨q, h, rfl⟩

/-! ## Completion by the UE (6.2.6.4, 6.2.7.4) -/

structure UeCodes where
  pending : Option ModelBRequest := none
  entry : Option ModelBEntry := none
  announcingPlmn : Option Nat := none
  clock : Nat := 0
  cipheringAlgorithm : Option Nat := none
  deriving Repr, DecidableEq

/-- A matching answer replaces the codes and filters (old ones stop being used), restarts
the validity timer, updates the clock and stores the algorithm; anything else is
discarded. -/
@[req "REQ-24554-6.2.6.4-001" "REQ-24554-6.2.6.4-002" "REQ-24554-6.2.6.4-003"
  "REQ-24554-6.2.6.4-004"]
def onModelBResponse (u : UeCodes) (transaction : Nat) (e : ModelBEntry) (time : Nat)
    (algorithm : Option Nat) : UeCodes :=
  match u.pending with
  | some p =>
    if transaction = p.transaction then
      { pending := none, entry := some e, clock := time, cipheringAlgorithm := algorithm,
        announcingPlmn := p.announcingPlmn.or u.announcingPlmn }
    else u
  | none => u

@[req "REQ-24554-6.2.6.4-005" "REQ-24554-6.2.7.4-007"]
theorem modelB_other_transaction (u : UeCodes) (p : ModelBRequest) (t : Nat) (e : ModelBEntry)
    (time : Nat) (a : Option Nat) (h : u.pending = some p) (n : t ≠ p.transaction) :
    onModelBResponse u t e time a = u := by simp [onModelBResponse, h, n]

@[req "REQ-24554-6.2.6.4-006" "REQ-24554-6.2.7.4-001" "REQ-24554-6.2.7.4-008"]
theorem modelB_stores (u : UeCodes) (p : ModelBRequest) (e : ModelBEntry) (time : Nat)
    (a : Option Nat) (h : u.pending = some p) :
    (onModelBResponse u p.transaction e time a).entry = some e ∧
    (onModelBResponse u p.transaction e time a).clock = time := by simp [onModelBResponse, h]

/-- The answer replaces the entry as a whole: codes that are no longer in it are dropped,
and the timers of those that are start again. -/
@[req "REQ-24554-6.2.7.4-002" "REQ-24554-6.2.7.4-003" "REQ-24554-6.2.7.4-004"
  "REQ-24554-6.2.7.4-005"]
theorem modelB_replaces (u : UeCodes) (p : ModelBRequest) (e : ModelBEntry) (time : Nat)
    (a : Option Nat) (h : u.pending = some p) (q : Subquery) (n : q ∉ e.subqueries) :
    ∀ e' ∈ (onModelBResponse u p.transaction e time a).entry, q ∉ e'.subqueries := by
  simp [onModelBResponse, h, n]

@[req "REQ-24554-6.2.7.4-006"]
theorem modelB_plmn_updated (u : UeCodes) (p : ModelBRequest) (e : ModelBEntry) (time n : Nat)
    (a : Option Nat) (h : u.pending = some p) (k : p.announcingPlmn = some n) :
    (onModelBResponse u p.transaction e time a).announcingPlmn = some n := by
  simp [onModelBResponse, h, k]

@[req "REQ-24554-6.2.6.4-007" "REQ-24554-6.2.7.4-009"]
theorem modelB_algorithm_stored (u : UeCodes) (p : ModelBRequest) (e : ModelBEntry)
    (time : Nat) (a : Option Nat) (h : u.pending = some p) :
    (onModelBResponse u p.transaction e time a).cipheringAlgorithm = a := by
  simp [onModelBResponse, h]

/-! ## Abnormal cases (6.2.6.6, 6.2.7.6) -/

@[req "REQ-24554-6.2.6.6.1-001" "REQ-24554-6.2.6.6.1-002" "REQ-24554-6.2.6.6.1-003"
  "REQ-24554-6.2.6.6.1-004"]
def modelBRecover : Abnormal → Recovery := recover

@[req "REQ-24554-6.2.7.6.1-001" "REQ-24554-6.2.7.6.1-002"
  "REQ-24554-6.2.7.6.1-003"]
theorem modelBRecover_eq (a : Abnormal) : modelBRecover a = recover a := rfl

@[req "REQ-24554-6.2.6.6.1-005" "REQ-24554-6.2.7.6.1-004" "REQ-24554-6.2.7.6.1-005"]
def restartModelB (authorisedInNewPlmn registered : Bool) : Bool :=
  restartAfterPlmnChange authorisedInNewPlmn registered

@[req "REQ-24554-6.2.6.6.2-001" "REQ-24554-6.2.7.6.2-001"]
def onModelBUnacknowledged (d : ModelBDdnmf) (id : Nat) : ModelBDdnmf := removeModelB d id

end FiveGLean.TS24554.Discovery
