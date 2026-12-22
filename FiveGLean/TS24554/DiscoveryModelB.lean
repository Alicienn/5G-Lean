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

structure ModelBEntry where
  id : Nat
  role : Role
  rpauid : Nat
  queryCode : Nat
  responseCode : Nat
  /-- T5068 or T5070. -/
  validity : Nat
  /-- T5069 or T5071, longer than `validity`. -/
  guard : Nat
  target : Option Nat := none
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
  margin : Nat := 10

def findModelB (d : ModelBDdnmf) (id : Nat) : Option ModelBEntry := d.entries.find? (·.id == id)

/-- The discoveree context of a target RPAUID. -/
def discovereeOf (d : ModelBDdnmf) (t : Nat) : Option ModelBEntry :=
  d.entries.find? fun e => e.role == .discoveree && e.rpauid == t

/-- The valid targets with a discoveree context. -/
def liveTargets (d : ModelBDdnmf) (r : ModelBRequest) : List Nat :=
  (d.resolve r.targets).filter fun t => (discovereeOf d t).isSome

@[req "REQ-24554-6.2.6.3-001" "REQ-24554-6.2.6.3-002" "REQ-24554-6.2.6.3-003"
  "REQ-24554-6.2.6.3-004"]
def modelBRefusal (d : ModelBDdnmf) (r : ModelBRequest) : Option Nat :=
  if !d.applicationAuthorised r.proseId then some causeInvalidApplication
  else if !d.rpauidKnown r.rpauid then some causeUnknownRpauid
  else if (findModelB d r.entryId).any (·.rpauid != r.rpauid) then some causeUnknownEntry
  else if !d.ueAuthorised || !d.rpauidOwned r.rpauid then some causeUeAuthorization
  else if !d.cipheringSupported r.cipheringCapability then some causeCipheringIncompatible
  else if r.role = .discoverer && (liveTargets d r).isEmpty then some causeInvalidTarget
  else none

@[req "REQ-24554-6.2.6.5-001" "REQ-24554-6.2.6.5-002" "REQ-24554-6.2.7.5-001"
  "REQ-24554-6.2.7.5-002"]
theorem modelBRefusal_application (d : ModelBDdnmf) (r : ModelBRequest)
    (h : d.applicationAuthorised r.proseId = false) :
    modelBRefusal d r = some causeInvalidApplication := by simp [modelBRefusal, h]

@[req "REQ-24554-6.2.6.5-003" "REQ-24554-6.2.6.5-004" "REQ-24554-6.2.6.5-005"
  "REQ-24554-6.2.6.5-006"]
theorem accepted_modelB (d : ModelBDdnmf) (r : ModelBRequest) (h : modelBRefusal d r = none) :
    d.ueAuthorised = true ∧ d.rpauidOwned r.rpauid = true ∧
    d.cipheringSupported r.cipheringCapability = true := by
  unfold modelBRefusal at h
  repeat' split at h
  all_goals try contradiction
  simp_all

@[req "REQ-24554-6.2.7.5-003" "REQ-24554-6.2.7.5-004" "REQ-24554-6.2.7.5-005"
  "REQ-24554-6.2.7.5-008"]
theorem accepted_discoverer_entry (d : ModelBDdnmf) (r : ModelBRequest)
    (h : modelBRefusal d r = none) :
    (findModelB d r.entryId).any (·.rpauid != r.rpauid) = false := by
  unfold modelBRefusal at h
  repeat' split at h
  all_goals try contradiction
  simp_all

@[req "REQ-24554-6.2.7.5-006" "REQ-24554-6.2.7.5-007"]
theorem accepted_has_target (d : ModelBDdnmf) (r : ModelBRequest)
    (h : modelBRefusal d r = none) (k : r.role = .discoverer) :
    (liveTargets d r).isEmpty = false := by
  unfold modelBRefusal at h
  repeat' split at h
  all_goals try contradiction
  simp_all

def modelBEntryId (d : ModelBDdnmf) (r : ModelBRequest) : Nat :=
  if (findModelB d r.entryId).isSome then r.entryId
  else d.entries.foldl (fun m e => max m e.id) 0 + 1

/-- A discoveree gets fresh response and query codes; a discoverer takes those of its
target's discoveree context. -/
@[req "REQ-24554-6.2.6.3-005" "REQ-24554-6.2.6.3-006" "REQ-24554-6.2.6.3-007"
  "REQ-24554-6.2.6.3-008"]
def makeModelBEntry (d : ModelBDdnmf) (r : ModelBRequest) : ModelBEntry :=
  let timers := (d.validity, d.validity + d.margin + 1)
  match r.role with
  | .discoveree =>
    ⟨modelBEntryId d r, .discoveree, r.rpauid, d.nextCode, d.nextCode + 1, timers.1, timers.2,
     none⟩
  | .discoverer =>
    let target := (liveTargets d r).head?
    let e := target.bind (discovereeOf d)
    ⟨modelBEntryId d r, .discoverer, r.rpauid, (e.map (·.queryCode)).getD 0,
     (e.map (·.responseCode)).getD 0, timers.1, timers.2, target⟩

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

@[req "REQ-24554-6.2.6.3-009" "REQ-24554-6.2.6.3-010" "REQ-24554-6.2.6.3-011"
  "REQ-24554-6.2.6.3-012"]
def handleModelB (d : ModelBDdnmf) (r : ModelBRequest) : ModelBDdnmf × ModelBResponse :=
  match modelBRefusal d r with
  | some c => (d, .rejected r.transaction c)
  | none =>
    let e := makeModelBEntry d r
    let rest := (removeModelB d e.id).entries
    let d' : ModelBDdnmf := { d with entries := e :: rest, nextCode := d.nextCode + 2 }
    (d', .accepted r.transaction e)

@[req "REQ-24554-6.2.6.3-013" "REQ-24554-6.2.6.3-014" "REQ-24554-6.2.6.3-015"
  "REQ-24554-6.2.6.3-016"]
theorem modelB_accept (d : ModelBDdnmf) (r : ModelBRequest) (h : modelBRefusal d r = none) :
    (handleModelB d r).2 = .accepted r.transaction (makeModelBEntry d r) ∧
    makeModelBEntry d r ∈ (handleModelB d r).1.entries := by simp [handleModelB, h]

@[req "REQ-24554-6.2.6.3-017" "REQ-24554-6.2.6.3-018" "REQ-24554-6.2.6.3-019"
  "REQ-24554-6.2.6.3-020"]
theorem known_entry_reused (d : ModelBDdnmf) (r : ModelBRequest)
    (h : (findModelB d r.entryId).isSome = true) : (makeModelBEntry d r).id = r.entryId := by
  unfold makeModelBEntry modelBEntryId
  cases r.role <;> simp [h]

@[req "REQ-24554-6.2.6.3-021" "REQ-24554-6.2.6.3-023"]
theorem unknown_entry_new (d : ModelBDdnmf) (r : ModelBRequest)
    (h : findModelB d r.entryId = none) :
    (makeModelBEntry d r).id = d.entries.foldl (fun m e => max m e.id) 0 + 1 := by
  unfold makeModelBEntry modelBEntryId
  cases r.role <;> simp [h]

@[req "REQ-24554-6.2.6.3-022" "REQ-24554-6.2.7.3-021"]
def onModelBGuardExpiry (d : ModelBDdnmf) (id : Nat) : ModelBDdnmf := removeModelB d id

/-- The discoverer checks mirror the discoveree ones, and the answer carries the query
code of the target. -/
@[req "REQ-24554-6.2.7.3-001" "REQ-24554-6.2.7.3-002" "REQ-24554-6.2.7.3-003"
  "REQ-24554-6.2.7.3-004"]
theorem discoverer_copies_codes (d : ModelBDdnmf) (r : ModelBRequest) (t : Nat)
    (e : ModelBEntry) (k : r.role = .discoverer) (h : (liveTargets d r).head? = some t)
    (f : discovereeOf d t = some e) :
    (makeModelBEntry d r).queryCode = e.queryCode ∧
    (makeModelBEntry d r).responseCode = e.responseCode := by
  simp [makeModelBEntry, k, h, f]

@[req "REQ-24554-6.2.7.3-006" "REQ-24554-6.2.7.3-007" "REQ-24554-6.2.7.3-008"
  "REQ-24554-6.2.7.3-009"]
theorem discoverer_answer (d : ModelBDdnmf) (r : ModelBRequest) (h : modelBRefusal d r = none) :
    ∃ e, (handleModelB d r).2 = .accepted r.transaction e :=
  ⟨_, (modelB_accept d r h).1⟩

structure DiscovererAccept where
  transaction : Nat
  target : Nat
  queryCode : Nat
  responseFilters : List Nat
  t5070 : Nat
  metadata : Option (List UInt8)
  sendingParameter : List UInt8
  receivingParameter : List UInt8
  entryId : Nat
  currentTime : Nat
  maxOffset : Nat
  securityPolicies : Option (List UInt8)
  cipheringAlgorithm : Option Nat
  deriving Repr, DecidableEq

@[req "REQ-24554-6.2.7.3-010" "REQ-24554-6.2.7.3-011" "REQ-24554-6.2.7.3-012"
  "REQ-24554-6.2.7.3-013"]
def discovererAccept (r : ModelBRequest) (e : ModelBEntry) (meta' : Option (List UInt8))
    (send receive : List UInt8) (time offset : Nat) (policies : Option (List UInt8))
    (algorithm : Option Nat) : DiscovererAccept :=
  { transaction := r.transaction, target := e.target.getD 0, queryCode := e.queryCode,
    responseFilters := [e.responseCode], t5070 := e.validity, metadata := meta',
    sendingParameter := send, receivingParameter := receive, entryId := e.id,
    currentTime := time, maxOffset := offset, securityPolicies := policies,
    cipheringAlgorithm := algorithm }

@[req "REQ-24554-6.2.7.3-014" "REQ-24554-6.2.7.3-015" "REQ-24554-6.2.7.3-016"
  "REQ-24554-6.2.7.3-017"]
theorem discovererAccept_fields (r : ModelBRequest) (e : ModelBEntry) (m : Option (List UInt8))
    (s v : List UInt8) (t o : Nat) (p : Option (List UInt8)) (a : Option Nat) :
    (discovererAccept r e m s v t o p a).metadata = m ∧
    (discovererAccept r e m s v t o p a).sendingParameter = s ∧
    (discovererAccept r e m s v t o p a).receivingParameter = v ∧
    (discovererAccept r e m s v t o p a).entryId = e.id := ⟨rfl, rfl, rfl, rfl⟩

@[req "REQ-24554-6.2.7.3-018" "REQ-24554-6.2.7.3-019" "REQ-24554-6.2.7.3-020"]
theorem discovererAccept_security (r : ModelBRequest) (e : ModelBEntry)
    (m : Option (List UInt8)) (s v : List UInt8) (t o : Nat) (p : Option (List UInt8))
    (a : Option Nat) : (discovererAccept r e m s v t o p a).currentTime = t ∧
    (discovererAccept r e m s v t o p a).securityPolicies = p ∧
    (discovererAccept r e m s v t o p a).cipheringAlgorithm = a := ⟨rfl, rfl, rfl⟩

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

@[req "REQ-24554-6.2.6.4-005" "REQ-24554-6.2.6.4-006" "REQ-24554-6.2.6.4-007"
  "REQ-24554-6.2.7.4-001"]
theorem modelB_other_transaction (u : UeCodes) (p : ModelBRequest) (t : Nat) (e : ModelBEntry)
    (time : Nat) (a : Option Nat) (h : u.pending = some p) (n : t ≠ p.transaction) :
    onModelBResponse u t e time a = u := by simp [onModelBResponse, h, n]

@[req "REQ-24554-6.2.7.4-002" "REQ-24554-6.2.7.4-003" "REQ-24554-6.2.7.4-004"
  "REQ-24554-6.2.7.4-005"]
theorem modelB_stores (u : UeCodes) (p : ModelBRequest) (e : ModelBEntry) (time : Nat)
    (a : Option Nat) (h : u.pending = some p) :
    (onModelBResponse u p.transaction e time a).entry = some e ∧
    (onModelBResponse u p.transaction e time a).clock = time := by simp [onModelBResponse, h]

@[req "REQ-24554-6.2.7.4-006"]
theorem modelB_plmn_updated (u : UeCodes) (p : ModelBRequest) (e : ModelBEntry) (time n : Nat)
    (a : Option Nat) (h : u.pending = some p) (k : p.announcingPlmn = some n) :
    (onModelBResponse u p.transaction e time a).announcingPlmn = some n := by
  simp [onModelBResponse, h, k]

@[req "REQ-24554-6.2.7.4-007" "REQ-24554-6.2.7.4-008" "REQ-24554-6.2.7.4-009"]
theorem modelB_algorithm_stored (u : UeCodes) (p : ModelBRequest) (e : ModelBEntry)
    (time : Nat) (a : Option Nat) (h : u.pending = some p) :
    (onModelBResponse u p.transaction e time a).cipheringAlgorithm = a := by
  simp [onModelBResponse, h]

/-! ## Abnormal cases (6.2.6.6, 6.2.7.6) -/

@[req "REQ-24554-6.2.6.6.1-001" "REQ-24554-6.2.6.6.1-002" "REQ-24554-6.2.6.6.1-003"
  "REQ-24554-6.2.6.6.1-004"]
def modelBRecover : Abnormal → Recovery := recover

@[req "REQ-24554-6.2.6.6.1-005" "REQ-24554-6.2.7.6.1-001" "REQ-24554-6.2.7.6.1-002"
  "REQ-24554-6.2.7.6.1-003"]
theorem modelBRecover_eq (a : Abnormal) : modelBRecover a = recover a := rfl

@[req "REQ-24554-6.2.7.6.1-004" "REQ-24554-6.2.7.6.1-005"]
def restartModelB (authorisedInNewPlmn registered : Bool) : Bool :=
  restartAfterPlmnChange authorisedInNewPlmn registered

@[req "REQ-24554-6.2.6.6.2-001" "REQ-24554-6.2.7.6.2-001"]
def onModelBUnacknowledged (d : ModelBDdnmf) (id : Nat) : ModelBDdnmf := removeModelB d id

end FiveGLean.TS24554.Discovery
