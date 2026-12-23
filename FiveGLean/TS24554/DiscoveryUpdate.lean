/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24554.DiscoveryMatchReport

/-!
# TS 24.554 clauses 6.2.11 to 6.2.13: network initiated discovery procedures

The 5G DDNMF updates or revokes codes and filters (DISCOVERY_UPDATE_REQUEST) and asks an
on-demand announcing UE to start announcing (ANNOUNCING_ALERT_REQUEST). Timer values are
inputs; the UTC-based counter check is that of clause 6.2.2.
-/

namespace FiveGLean.TS24554.Discovery

def causeUnknownEntryId : Nat := 10

/-- A discovery entry held by the UE. -/
structure HeldEntry where
  id : Nat
  codes : List (List UInt8)
  filters : List (List UInt8) := []
  /-- T5060, T5062 or the TTL timer, with its remaining value. -/
  timer : Option Nat := none
  deriving Repr, DecidableEq

inductive UpdateInfo where
  /-- Open or model A: a new application code and its T5060. -/
  | newCode (code : List UInt8) (t5060 : Nat)
  /-- A monitoring UE: new discovery filters and their TTL. -/
  | newFilters (filters : List (List UInt8)) (ttl : Nat)
  /-- A new ProSe restricted code and its T5062. -/
  | restrictedCode (code : List UInt8) (t5062 : Nat)
  deriving Repr, DecidableEq

structure UpdateRequest where
  transaction : Nat
  entry : Nat
  info : Option UpdateInfo
  deriving Repr, DecidableEq

inductive UpdateResponse where
  | accept (transaction entry : Nat)
  | reject (transaction entry cause : Nat)
  deriving Repr, DecidableEq

/-! ## The DDNMF -/

structure UpdateDdnmf where
  nextTransaction : Nat := 0
  /-- Transactions not yet answered, with the entry and whether it revokes. -/
  pending : List (Nat × Nat × Bool) := []
  entries : List Nat := []
  deriving Repr, DecidableEq

/-- A request carries a transaction identifier not used before, the discovery entry ID of
the entry to change and the update information (absent to revoke everything). -/
@[req "REQ-24554-6.2.11.2-001" "REQ-24554-6.2.11.2-002" "REQ-24554-6.2.11.2-003"
  "REQ-24554-6.2.11.2-004"]
def initiateUpdate (d : UpdateDdnmf) (entry : Nat) (info : Option UpdateInfo) :
    UpdateDdnmf × UpdateRequest :=
  ({ d with nextTransaction := d.nextTransaction + 1,
            pending := (d.nextTransaction, entry, info.isNone) :: d.pending },
   { transaction := d.nextTransaction, entry, info })

@[req "REQ-24554-6.2.11.2-005" "REQ-24554-6.2.11.2-006" "REQ-24554-6.2.11.2-007"
  "REQ-24554-6.2.11.2-008"]
theorem initiateUpdate_fields (d : UpdateDdnmf) (entry : Nat) (info : Option UpdateInfo) :
    (initiateUpdate d entry info).2.entry = entry ∧
    (initiateUpdate d entry info).2.info = info := ⟨rfl, rfl⟩

@[req "REQ-24554-6.2.12.2.1-001" "REQ-24554-6.2.12.2.1-002" "REQ-24554-6.2.12.2.1-003"
  "REQ-24554-6.2.12.2.1-004"]
def revokeFilters (d : UpdateDdnmf) (entry : Nat) (kept : Option (List (List UInt8)))
    (ttl : Nat) : UpdateDdnmf × UpdateRequest :=
  initiateUpdate d entry (kept.map (.newFilters · ttl))

@[req "REQ-24554-6.2.12.3.1-001" "REQ-24554-6.2.12.3.1-002" "REQ-24554-6.2.12.3.1-003"
  "REQ-24554-6.2.12.3.1-004"]
def allocateRestrictedCode (d : UpdateDdnmf) (entry : Nat) (code : List UInt8) (t5062 : Nat) :
    UpdateDdnmf × UpdateRequest :=
  initiateUpdate d entry (some (.restrictedCode code t5062))

/-- A response for an unknown transaction is discarded; a completed revocation deletes the
entry. -/
@[req "REQ-24554-6.2.11.4-001" "REQ-24554-6.2.11.4-002" "REQ-24554-6.2.11.4-004"
  "REQ-24554-6.2.12.2.3-001"]
def completeUpdate (d : UpdateDdnmf) (transaction : Nat) : UpdateDdnmf :=
  match d.pending.find? (·.1 == transaction) with
  | none => d
  | some (_, entry, revoke) =>
    { d with pending := d.pending.filter (·.1 != transaction),
             entries := if revoke then d.entries.filter (· != entry) else d.entries }

@[req "REQ-24554-6.2.12.3.3-001"]
theorem completeUpdate_unknown (d : UpdateDdnmf) (t : Nat)
    (h : d.pending.find? (·.1 == t) = none) : completeUpdate d t = d := by
  simp [completeUpdate, h]

/-- An announcing UE served by another PLMN makes the DDNMF inform that DDNMF
(TS 29.555). -/
@[req "REQ-24554-6.2.11.4-003"]
def informsOtherPlmn (announcing : Bool) (radioPlmn homePlmn : Nat) : Bool :=
  announcing && radioPlmn != homePlmn

/-- For a monitoring UE, a PLMN-specific application ID of another PLMN makes the DDNMF
inform the DDNMF of that PLMN. -/
def informsIdPlmn (monitoring : Bool) (idPlmn : Option Nat) (ownPlmn : Nat) : Bool :=
  monitoring && idPlmn.any (· != ownPlmn)

/-! ## The UE -/

def applyInfo (e : HeldEntry) : UpdateInfo → HeldEntry
  | .newCode c t => { e with codes := [c], timer := some t }
  | .newFilters f t => { e with filters := f, timer := some t }
  | .restrictedCode c t => { e with codes := [c], timer := some t }

/-- The UE's answer: without update information the entry and its timers are deleted,
with it the codes or filters are replaced and the validity timer restarted. -/
@[req "REQ-24554-6.2.11.3-001" "REQ-24554-6.2.11.3-002" "REQ-24554-6.2.11.3-003"
  "REQ-24554-6.2.11.3-004"]
def onUpdateRequest (entries : List HeldEntry) (r : UpdateRequest) : List HeldEntry × UpdateResponse :=
  if entries.any (·.id == r.entry) then
    match r.info with
    | none => (entries.filter (·.id != r.entry), .accept r.transaction r.entry)
    | some i =>
      (entries.map (fun e => if e.id = r.entry then applyInfo e i else e),
       .accept r.transaction r.entry)
  else (entries, .reject r.transaction r.entry causeUnknownEntryId)

@[req "REQ-24554-6.2.11.3-005" "REQ-24554-6.2.11.3-006" "REQ-24554-6.2.12.3.2-003"
  "REQ-24554-6.2.12.3.2-004"]
theorem applyInfo_restarts_timer (e : HeldEntry) (i : UpdateInfo) :
    (applyInfo e i).timer = some (match i with
      | .newCode _ t => t | .newFilters _ t => t | .restrictedCode _ t => t) := by
  cases i <;> rfl

@[req "REQ-24554-6.2.11.3-007" "REQ-24554-6.2.11.3-008" "REQ-24554-6.2.11.3-009"
  "REQ-24554-6.2.12.2.2-001"]
theorem known_entry_accepted (es : List HeldEntry) (r : UpdateRequest)
    (h : es.any (·.id == r.entry) = true) :
    (onUpdateRequest es r).2 = .accept r.transaction r.entry := by
  unfold onUpdateRequest
  rw [ite_eq_left h]
  cases r.info <;> rfl

@[req "REQ-24554-6.2.12.2.2-002" "REQ-24554-6.2.12.2.2-003"]
theorem revoked_entry_gone (es : List HeldEntry) (r : UpdateRequest)
    (h : es.any (·.id == r.entry) = true) (n : r.info = none) :
    ∀ e ∈ (onUpdateRequest es r).1, e.id ≠ r.entry := by
  intro e he
  unfold onUpdateRequest at he
  rw [ite_eq_left h, n] at he
  simp at he
  exact he.2

@[req "REQ-24554-6.2.12.2.2-004" "REQ-24554-6.2.12.2.2-005" "REQ-24554-6.2.12.2.2-006"
  "REQ-24554-6.2.12.3.2-001"]
theorem response_echoes_ids (es : List HeldEntry) (r : UpdateRequest) (t e : Nat)
    (h : (onUpdateRequest es r).2 = .accept t e) : t = r.transaction ∧ e = r.entry := by
  unfold onUpdateRequest at h
  split at h
  · cases i : r.info <;> simp [i] at h <;> exact ⟨h.1.symm, h.2.symm⟩
  · cases h

@[req "REQ-24554-6.2.11.5-001" "REQ-24554-6.2.12.2.4-001" "REQ-24554-6.2.12.3.4-001"]
theorem unknown_entry_rejected (es : List HeldEntry) (r : UpdateRequest)
    (h : es.any (·.id == r.entry) = false) :
    onUpdateRequest es r = (es, .reject r.transaction r.entry causeUnknownEntryId) := by
  simp [onUpdateRequest, h]

@[req "REQ-24554-6.2.12.3.2-002" "REQ-24554-6.2.12.3.2-005" "REQ-24554-6.2.12.3.2-006"
  "REQ-24554-6.2.12.3.2-007"]
theorem restricted_code_replaced (e : HeldEntry) (c : List UInt8) (t : Nat) :
    (applyInfo e (.restrictedCode c t)).codes = [c] := rfl

/-! ## Abnormal cases of the update procedures -/

inductive NetworkAbnormal where
  | connectionProblem | noAcknowledgement
  deriving Repr, DecidableEq

inductive NetworkRecovery where
  | closeConnection | retransmitRequest
  deriving Repr, DecidableEq

@[req "REQ-24554-6.2.11.6.1-001" "REQ-24554-6.2.11.6.1-002" "REQ-24554-6.2.12.2.5.1-001"
  "REQ-24554-6.2.12.2.5.1-002"]
def networkRecover : NetworkAbnormal → NetworkRecovery
  | .connectionProblem => .closeConnection
  | .noAcknowledgement => .retransmitRequest

@[req "REQ-24554-6.2.12.3.5.1-001" "REQ-24554-6.2.12.3.5.1-002" "REQ-24554-6.2.13.6.1-001"
  "REQ-24554-6.2.13.6.1-002"]
theorem networkRecover_cases (a : NetworkAbnormal) :
    networkRecover a = .closeConnection ∨ networkRecover a = .retransmitRequest := by
  cases a <;> simp [networkRecover]

/-- A response that the lower layers could not deliver aborts the procedure in the UE. -/
@[req "REQ-24554-6.2.11.6.2-001" "REQ-24554-6.2.12.2.5.2-001" "REQ-24554-6.2.12.3.5.2-001"
  "REQ-24554-6.2.13.6.2-001"]
def abortsOnUnacknowledged (acknowledged : Bool) : Bool := !acknowledged

/-! ## Announcing alert -/

structure AlertContext where
  /-- The UE announced with restricted model A before. -/
  announced : Bool
  onDemandEnabled : Bool
  /-- The DDNMF judged the two UEs close enough. -/
  inVicinity : Bool
  targetRpauid : Nat
  storedRpauid : Nat
  deriving Repr, DecidableEq

/-- The alert is initiated only for an on-demand announcing UE with the right target and a
nearby monitoring UE. -/
@[req "REQ-24554-6.2.13.1-001" "REQ-24554-6.2.13.2-001"]
def shouldAlert (c : AlertContext) : Bool :=
  c.announced && c.onDemandEnabled && c.inVicinity && c.targetRpauid == c.storedRpauid

structure AlertRequest where
  transaction : Nat
  rpauid : Nat
  code : List UInt8
  entry : Nat
  deriving Repr, DecidableEq

@[req "REQ-24554-6.2.13.2-002" "REQ-24554-6.2.13.2-003" "REQ-24554-6.2.13.2-004"
  "REQ-24554-6.2.13.2-005"]
def makeAlert (transaction : Nat) (c : AlertContext) (code : List UInt8) (entry : Nat) :
    AlertRequest := { transaction, rpauid := c.targetRpauid, code, entry }

@[req "REQ-24554-6.2.13.2-006"]
theorem makeAlert_entry (t : Nat) (c : AlertContext) (code : List UInt8) (e : Nat) :
    (makeAlert t c code e).entry = e := rfl

inductive AlertResponse where
  | accept (transaction : Nat)
  | reject (transaction cause : Nat)
  deriving Repr, DecidableEq

@[req "REQ-24554-6.2.13.3-001" "REQ-24554-6.2.13.3-002" "REQ-24554-6.2.13.5-001"]
def onAlert (entries : List HeldEntry) (r : AlertRequest) : AlertResponse :=
  if entries.any (·.id == r.entry) then .accept r.transaction
  else .reject r.transaction causeUnknownEntryId

structure AnnounceConditions where
  lowerLayersSupport : Bool
  /-- In 5GMM-IDLE with resources to request, a service request or registration is done. -/
  resourcesGranted : Bool
  validTime : Bool
  counterWithinMaxOffset : Bool
  /-- T5062 of the restricted code or prefix is running. -/
  validityRunning : Bool
  /-- Still authorised in the PLMN or SNPN operating the radio resources. -/
  authorised : Bool := true
  /-- The upper layers still ask to announce this RPAUID. -/
  requestInPlace : Bool := true
  deriving Repr, DecidableEq

/-- The UE announces only while every condition holds. -/
@[req "REQ-24554-6.2.13.3-003" "REQ-24554-6.2.13.3-004" "REQ-24554-6.2.13.3-005"
  "REQ-24554-6.2.13.3-006"]
def mayAnnounceOnAlert (c : AnnounceConditions) : Bool :=
  c.lowerLayersSupport && c.resourcesGranted && c.validTime && c.counterWithinMaxOffset &&
  c.validityRunning && c.authorised && c.requestInPlace

@[req "REQ-24554-6.2.13.3-007" "REQ-24554-6.2.13.3-008" "REQ-24554-6.2.13.3-010"
  "REQ-24554-6.2.13.3-011"]
theorem stops_when_condition_fails (c : AnnounceConditions)
    (h : c.validityRunning = false ∨ c.counterWithinMaxOffset = false ∨ c.authorised = false ∨
      c.requestInPlace = false) : mayAnnounceOnAlert c = false := by
  rcases h with h | h | h | h <;> simp [mayAnnounceOnAlert, h]

/-- The code used is the one received, or one built from the prefix and a suffix in the
allocated range. -/
@[req "REQ-24554-6.2.13.3-009"]
def alertCode (received : List UInt8) (suffix : Option (List UInt8)) : List UInt8 :=
  match suffix with
  | none => received
  | some s => received ++ s

/-- On stopping, a connected UE that must send a discovery indication does so. -/
@[req "REQ-24554-6.2.13.3-012"]
def sendsIndicationOnStop (indicationRequired connected : Bool) : Bool :=
  indicationRequired && connected

end FiveGLean.TS24554.Discovery
