/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24554.RelayProcedures

/-!
# TS 24.554 clauses 8.2.10 and 8.2.12: relay security procedures over PC8 and PC3a

The security parameters (PC8, 5G PKMF) and security material (PC3a, 5G DDNMF) requests have
the same shape and share one model; the PRUK and key requests are those of the PKMF. Keys
are uninterpreted octets. HTTP transport and TLS are represented by the choice of the PDU
session and of the PKMF address.
-/

namespace FiveGLean.TS24554.Relay

open Discovery

/-! ## Transport and server address -/

inductive Transport where
  | establishThenSend | sendOnExisting
  deriving Repr, DecidableEq

/-- An HTTP request goes on the PDU session towards the server, established first if it
does not exist. -/
@[req "REQ-24554-8.2.10.1.1-001" "REQ-24554-8.2.10.1.1-002" "REQ-24554-8.2.10.1.2.1-001"
  "REQ-24554-8.2.10.1.2.1-002"]
def transportFor (sessionExists : Bool) : Transport :=
  if sessionExists then .sendOnExisting else .establishThenSend

@[req "REQ-24554-8.2.10.1.2.1-003" "REQ-24554-8.2.12.1.1-001" "REQ-24554-8.2.12.1.1-002"
  "REQ-24554-8.2.12.1.2.1-001"]
theorem transport_cases (b : Bool) :
    transportFor b = .sendOnExisting ∨ transportFor b = .establishThenSend := by
  cases b <;> simp [transportFor]

@[req "REQ-24554-8.2.12.1.2.1-002" "REQ-24554-8.2.12.1.2.1-003"]
theorem no_session_establishes : transportFor false = .establishThenSend := rfl

/-- The PKMF address by decreasing precedence: from the PCF, from the DDNMF, then the
pre-configured one. -/
@[req "REQ-24554-8.2.10.1.2.2-001" "REQ-24554-8.2.10.1.2.2-002" "REQ-24554-8.2.10.1.2.2-003"
  "REQ-24554-8.2.10.1.2.2-004"]
def pkmfAddress (pcf ddnmf preconfigured : Option Nat) : Option Nat :=
  pcf.or (ddnmf.or preconfigured)

theorem pcf_wins (a : Nat) (d p : Option Nat) : pkmfAddress (some a) d p = some a := rfl

/-- With only a pre-configured address, or when it cannot be reached, the DDNMF may be
asked for the address. -/
@[req "REQ-24554-8.2.10.1.2.2-005" "REQ-24554-8.2.10.1.2.2-006"]
def mayAskDdnmf (pcf ddnmf : Option Nat) (preconfiguredReachable : Bool) : Bool :=
  pcf.isNone && ddnmf.isNone || !preconfiguredReachable

@[req "REQ-24554-8.2.10.2.1-001" "REQ-24554-8.2.12.2.1-001" "REQ-24554-8.2.12.2.1-002"]
def acceptsOnChannel (securedByGbaOrAkma : Bool) : Bool := securedByGbaOrAkma

/-! ## Security parameters and security material request -/

inductive Roles where
  | remote | relay | both
  deriving Repr, DecidableEq

def Roles.hasRemote : Roles → Bool | .relay => false | _ => true
def Roles.hasRelay : Roles → Bool | .remote => false | _ => true

inductive RequestedModel where
  | modelA | modelB
  deriving Repr, DecidableEq

structure ParamRequest where
  transaction : Nat
  roles : Roles
  capabilities : List Nat
  visitedPlmns : List Nat := []
  model : Option RequestedModel := none
  rsc : Nat
  deriving Repr, DecidableEq

/-- A UE authorised to use this security procedure requests parameters or material when
it has none for the role, or its expiry timer (T5094, T5095, T5078 or T5079) has run out,
and it is in, or enters, coverage. -/
@[req "REQ-24554-8.2.10.2.2.2-001" "REQ-24554-8.2.10.2.2.2-002" "REQ-24554-8.2.10.2.2.2-003"
  "REQ-24554-8.2.10.2.2.2-004"]
def shouldRequest (authorised hasParameters timerExpired inCoverage : Bool) : Bool :=
  authorised && (!hasParameters || timerExpired) && inCoverage

@[req "REQ-24554-8.2.12.2.2.2-001" "REQ-24554-8.2.12.2.2.2-002" "REQ-24554-8.2.12.2.2.2-003"
  "REQ-24554-8.2.12.2.2.2-004"]
theorem request_iff (a h t c : Bool) :
    shouldRequest a h t c = true ↔ a = true ∧ (h = false ∨ t = true) ∧ c = true := by
  cases a <;> cases h <;> cases t <;> cases c <;> simp [shouldRequest]

/-- A new request: the roles, capabilities, the model and the relay service code; visited
PLMNs only for a remote UE. -/
@[req "REQ-24554-8.2.10.2.2.2-005" "REQ-24554-8.2.10.2.2.2-006" "REQ-24554-8.2.10.2.2.2-007"
  "REQ-24554-8.2.10.2.2.2-008"]
def makeRequest (next : Nat) (roles : Roles) (capabilities visited : List Nat)
    (model : Option RequestedModel) (rsc : Nat) : ParamRequest :=
  { transaction := next, roles, capabilities,
    visitedPlmns := if roles.hasRemote then visited else [], model, rsc }

@[req "REQ-24554-8.2.10.2.2.2-009" "REQ-24554-8.2.10.2.2.2-010" "REQ-24554-8.2.12.2.2.2-005"
  "REQ-24554-8.2.12.2.2.2-006"]
theorem makeRequest_fields (n : Nat) (r : Roles) (c v : List Nat) (m : Option RequestedModel)
    (rsc : Nat) : (makeRequest n r c v m rsc).rsc = rsc ∧
    (makeRequest n r c v m rsc).model = m ∧ (makeRequest n r c v m rsc).transaction = n :=
  ⟨rfl, rfl, rfl⟩

@[req "REQ-24554-8.2.12.2.2.2-007" "REQ-24554-8.2.12.2.2.2-008" "REQ-24554-8.2.12.2.2.2-009"
  "REQ-24554-8.2.12.2.2.2-010"]
theorem relay_only_no_plmns (n : Nat) (c v : List Nat) (m : Option RequestedModel)
    (rsc : Nat) : (makeRequest n .relay c v m rsc).visitedPlmns = [] := rfl

structure ModelKeys where
  codeKeys : List (List UInt8)
  cipher : Nat
  deriving Repr, DecidableEq

structure RoleParameters where
  plmn : Nat
  expiry : Nat
  modelA : Option ModelKeys := none
  modelB : Option ModelKeys := none
  policies : Option (List UInt8) := none
  deriving Repr, DecidableEq

structure ParamResponse where
  transaction : Nat
  remote : List RoleParameters := []
  relay : Option RoleParameters := none
  currentTime : Nat
  maxOffset : Nat
  deriving Repr, DecidableEq

inductive ParamAnswer where
  | accept (r : ParamResponse)
  | reject (transaction cause : Nat)
  deriving Repr, DecidableEq

structure KeyServer where
  /-- The UE may act as a remote UE, as a relay UE. -/
  remoteUe : Nat → Bool
  relayUe : Nat → Bool
  /-- The UE may do so for the relay service code. -/
  remoteRsc : Nat → Nat → Bool
  relayRsc : Nat → Nat → Bool
  ownPlmn : Nat
  /-- PLMNs of potential relays when the request names none. -/
  potentialPlmns : List Nat
  keys : Nat → Nat → RequestedModel → Option ModelKeys
  policies : Nat → Option (List UInt8) := fun _ => none
  time : Nat := 0
  maxOffset : Nat := 0
  expiry : Nat := 60

/-- The parameters for one PLMN and relay service code: keys of the requested model and
the security policies, only for a code the UE is authorised for. -/
def parametersFor (s : KeyServer) (authorised : Bool) (plmn rsc : Nat)
    (model : Option RequestedModel) : RoleParameters :=
  { plmn, expiry := s.expiry,
    modelA := if authorised && model != some .modelB then s.keys plmn rsc .modelA else none,
    modelB := if authorised && model != some .modelA then s.keys plmn rsc .modelB else none,
    policies := if authorised then s.policies rsc else none }

/-- The UE is authorised for every role it asks for. -/
def mayRequest (s : KeyServer) (ue : Nat) (roles : Roles) : Bool :=
  (!roles.hasRemote || s.remoteUe ue) && (!roles.hasRelay || s.relayUe ue)

/-- The server answers with the parameters of the requested roles, or a rejection. -/
@[req "REQ-24554-8.2.10.2.2.3-001" "REQ-24554-8.2.10.2.2.3-002" "REQ-24554-8.2.10.2.2.3-003"
  "REQ-24554-8.2.10.2.2.3-004"]
def handleRequest (s : KeyServer) (ue : Nat) (r : ParamRequest) : ParamAnswer :=
  if mayRequest s ue r.roles then
    let plmns := if r.visitedPlmns.isEmpty then s.potentialPlmns else r.visitedPlmns
    .accept
      { transaction := r.transaction,
        remote := if r.roles.hasRemote then
            plmns.map (parametersFor s (s.remoteRsc ue r.rsc) · r.rsc r.model)
          else [],
        relay := if r.roles.hasRelay then
            some (parametersFor s (s.relayRsc ue r.rsc) s.ownPlmn r.rsc r.model)
          else none,
        currentTime := s.time, maxOffset := s.maxOffset }
  else .reject r.transaction causeUeAuthorization

@[req "REQ-24554-8.2.10.2.2.3-005" "REQ-24554-8.2.10.2.2.3-006" "REQ-24554-8.2.10.2.2.3-013"
  "REQ-24554-8.2.10.2.2.3-014"]
theorem requested_model_only (s : KeyServer) (a : Bool) (p c : Nat) :
    (parametersFor s a p c (some .modelA)).modelB = none ∧
    (parametersFor s a p c (some .modelB)).modelA = none := by
  cases a <;> simp [parametersFor]

@[req "REQ-24554-8.2.10.2.2.3-009" "REQ-24554-8.2.10.2.2.3-010" "REQ-24554-8.2.10.2.2.3-016"
  "REQ-24554-8.2.10.2.2.3-017"]
theorem policies_of_authorised_code (s : KeyServer) (p c : Nat) (m : Option RequestedModel) :
    (parametersFor s true p c m).policies = s.policies c := rfl

/-- The keys are delivered with their ciphering algorithm, for the named PLMN. -/
@[req "REQ-24554-8.2.10.2.2.3-007" "REQ-24554-8.2.10.2.2.3-008" "REQ-24554-8.2.10.2.2.3-015"
  "REQ-24554-8.2.12.2.2.3-007"]
theorem delivered_keys (s : KeyServer) (p c : Nat) (k : ModelKeys)
    (h : s.keys p c .modelA = some k) :
    (parametersFor s true p c none).modelA = some k ∧
    (parametersFor s true p c none).plmn = p := by simp [parametersFor, h]

@[req "REQ-24554-8.2.12.2.2.3-009" "REQ-24554-8.2.12.2.2.3-010" "REQ-24554-8.2.12.2.2.3-016"
  "REQ-24554-8.2.12.2.2.3-017"]
theorem policies_follow_authorisation (s : KeyServer) (a : Bool) (p c : Nat)
    (m : Option RequestedModel) :
    (parametersFor s a p c m).policies = if a then s.policies c else none := rfl

@[req "REQ-24554-8.2.12.2.2.3-015"]
theorem delivered_model_b_keys (s : KeyServer) (p c : Nat) (k : ModelKeys)
    (h : s.keys p c .modelB = some k) :
    (parametersFor s true p c none).modelB = some k := by simp [parametersFor, h]

theorem nothing_for_unauthorised_code (s : KeyServer) (p c : Nat) (m : Option RequestedModel) :
    (parametersFor s false p c m).modelA = none ∧ (parametersFor s false p c m).modelB = none ∧
    (parametersFor s false p c m).policies = none := by simp [parametersFor]

@[req "REQ-24554-8.2.10.2.2.3-018" "REQ-24554-8.2.12.2.2.3-018"]
theorem accepted_echoes (s : KeyServer) (u : Nat) (r : ParamRequest) (x : ParamResponse)
    (h : handleRequest s u r = .accept x) :
    x.transaction = r.transaction ∧ x.currentTime = s.time ∧ x.maxOffset = s.maxOffset := by
  unfold handleRequest at h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl⟩
  · cases h

theorem remote_only_has_no_relay (s : KeyServer) (u : Nat) (r : ParamRequest)
    (x : ParamResponse) (h : handleRequest s u r = .accept x) (n : r.roles = .remote) :
    x.relay = none := by
  unfold handleRequest at h
  split at h
  · cases h; simp [n, Roles.hasRelay]
  · cases h

/-- Each requested role needs its own authorisation. -/
theorem accept_needs_authorisation (s : KeyServer) (u : Nat) (r : ParamRequest)
    (x : ParamResponse) (h : handleRequest s u r = .accept x) :
    (r.roles.hasRemote = true → s.remoteUe u = true) ∧
    (r.roles.hasRelay = true → s.relayUe u = true) := by
  unfold handleRequest at h
  split at h
  · rename_i m
    simp only [mayRequest, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at m
    exact ⟨fun t => m.1.resolve_left (by simp [t]), fun t => m.2.resolve_left (by simp [t])⟩
  · cases h

@[req "REQ-24554-8.2.12.2.2.3-001" "REQ-24554-8.2.12.2.2.3-002"]
theorem unauthorised_request_rejected (s : KeyServer) (u : Nat) (r : ParamRequest)
    (h : mayRequest s u r.roles = false) :
    handleRequest s u r = .reject r.transaction causeUeAuthorization := by
  simp [handleRequest, h]

@[req "REQ-24554-8.2.12.2.2.3-003" "REQ-24554-8.2.12.2.2.3-004" "REQ-24554-8.2.12.2.2.3-008"
  "REQ-24554-8.2.12.2.2.3-019"]
theorem remote_parameters_cover_plmns (s : KeyServer) (u : Nat) (r : ParamRequest)
    (x : ParamResponse) (h : handleRequest s u r = .accept x)
    (role : r.roles.hasRemote = true) (v : r.visitedPlmns.isEmpty = false) :
    x.remote.map (·.plmn) = r.visitedPlmns ∧ ∀ p ∈ x.remote, p.expiry = s.expiry := by
  unfold handleRequest at h
  split at h
  · cases h
    simp [v, parametersFor, Function.comp_def]
  · cases h

@[req "REQ-24554-8.2.12.2.2.3-011" "REQ-24554-8.2.12.2.2.3-012" "REQ-24554-8.2.10.2.2.3-011"
  "REQ-24554-8.2.10.2.2.3-012"]
theorem relay_gets_parameters (s : KeyServer) (u : Nat) (r : ParamRequest)
    (x : ParamResponse) (h : handleRequest s u r = .accept x)
    (role : r.roles.hasRelay = true) :
    x.relay = some (parametersFor s (s.relayRsc u r.rsc) s.ownPlmn r.rsc r.model) := by
  unfold handleRequest at h
  split at h
  · cases h; simp
  · cases h

@[req "REQ-24554-8.2.12.2.2.3-005" "REQ-24554-8.2.12.2.2.3-006" "REQ-24554-8.2.12.2.2.3-013"
  "REQ-24554-8.2.12.2.2.3-014"]
theorem both_models_when_unspecified (s : KeyServer) (p c : Nat) :
    (parametersFor s true p c none).modelA = s.keys p c .modelA ∧
    (parametersFor s true p c none).modelB = s.keys p c .modelB := by simp [parametersFor]

@[req "REQ-24554-8.2.10.2.2.3-019" "REQ-24554-8.2.10.2.2.3-020" "REQ-24554-8.2.12.2.2.3-020"]
theorem potential_plmns_when_unnamed (s : KeyServer) (u : Nat) (r : ParamRequest)
    (x : ParamResponse) (h : handleRequest s u r = .accept x)
    (role : r.roles.hasRemote = true) (v : r.visitedPlmns = []) :
    x.remote.map (·.plmn) = s.potentialPlmns := by
  unfold handleRequest at h
  split at h
  · cases h
    simp [v, parametersFor, Function.comp_def]
  · cases h

structure UeKeys where
  pending : Option Nat := none
  remote : List RoleParameters := []
  relay : Option RoleParameters := none
  remotePolicy : Option (List UInt8) := none
  relayPolicy : Option (List UInt8) := none
  /-- T5094 (user plane) or T5078 (control plane), with its value. -/
  remoteTimer : Option Nat := none
  /-- T5095 (user plane, AMB-2455412) or T5079 (control plane). -/
  relayTimer : Option Nat := none
  clock : Nat := 0
  maxOffset : Nat := 0
  deriving Repr, DecidableEq

/-- A matching response stores what it contains, starts the expiry timers and sets the
ProSe clock; what it does not contain is kept. -/
@[req "REQ-24554-8.2.10.2.2.4-001" "REQ-24554-8.2.10.2.2.4-002" "REQ-24554-8.2.10.2.2.4-003"
  "REQ-24554-8.2.10.2.2.4-004"]
def onParamAccept (u : UeKeys) (x : ParamResponse) : UeKeys :=
  if u.pending = some x.transaction then
    { pending := none,
      remote := if x.remote.isEmpty then u.remote else x.remote,
      relay := x.relay.or u.relay,
      remotePolicy := (x.remote.findSome? (·.policies)).or u.remotePolicy,
      relayPolicy := (x.relay.bind (·.policies)).or u.relayPolicy,
      remoteTimer := (x.remote.map (·.expiry)).min?.or u.remoteTimer,
      relayTimer := (x.relay.map (·.expiry)).or u.relayTimer,
      clock := x.currentTime, maxOffset := x.maxOffset }
  else u

@[req "REQ-24554-8.2.10.2.2.4-005" "REQ-24554-8.2.12.2.2.4-001" "REQ-24554-8.2.12.2.2.4-005"]
theorem accept_stores (u : UeKeys) (x : ParamResponse) (h : u.pending = some x.transaction)
    (r : x.remote.isEmpty = false) :
    (onParamAccept u x).clock = x.currentTime ∧ (onParamAccept u x).remote = x.remote ∧
    (onParamAccept u x).maxOffset = x.maxOffset := by
  simp [onParamAccept, h, r]

@[req "REQ-24554-8.2.12.2.2.4-003" "REQ-24554-8.2.12.2.2.4-004"]
theorem accept_stores_relay (u : UeKeys) (x : ParamResponse) (p : RoleParameters)
    (h : u.pending = some x.transaction) (r : x.relay = some p) :
    (onParamAccept u x).relay = some p ∧ (onParamAccept u x).relayTimer = some p.expiry := by
  simp [onParamAccept, h, r]

/-- A relay-only answer does not erase what the UE holds as a remote UE. -/
theorem absent_role_kept (u : UeKeys) (x : ParamResponse) (r : x.remote = []) :
    (onParamAccept u x).remote = u.remote ∧ (onParamAccept u x).remoteTimer = u.remoteTimer := by
  unfold onParamAccept
  split <;> simp [r]

@[req "REQ-24554-8.2.12.2.2.4-002"]
theorem remote_policy_kept_or_replaced (u : UeKeys) (x : ParamResponse)
    (h : u.pending = some x.transaction) :
    (onParamAccept u x).remotePolicy =
      (x.remote.findSome? (·.policies)).or u.remotePolicy := by
  simp [onParamAccept, h]

theorem unmatched_accept_ignored (u : UeKeys) (x : ParamResponse)
    (h : u.pending ≠ some x.transaction) : onParamAccept u x = u := by simp [onParamAccept, h]

/-- A rejection of the pending transaction ends the procedure without storing keys. -/
@[req "REQ-24554-8.2.10.2.2.5-001" "REQ-24554-8.2.10.2.2.5-002" "REQ-24554-8.2.10.2.2.5-003"
  "REQ-24554-8.2.12.2.2.5-001"]
def onParamReject (u : UeKeys) (transaction : Nat) : UeKeys :=
  if u.pending = some transaction then { u with pending := none } else u

@[req "REQ-24554-8.2.12.2.2.5-002" "REQ-24554-8.2.12.2.2.5-003"]
theorem reject_keeps_keys (u : UeKeys) (t : Nat) :
    (onParamReject u t).remote = u.remote ∧ (onParamReject u t).relay = u.relay := by
  unfold onParamReject
  split <;> exact ⟨rfl, rfl⟩

/-! ## PRUK and key requests -/

structure PrukState where
  authorised : Bool
  stored : Option (Nat × List UInt8) := none
  pending : Option Nat := none
  deriving Repr, DecidableEq

structure PrukRequest where
  transaction : Nat
  prukId : Option Nat
  deriving Repr, DecidableEq

/-- A new request carries the identity of the stored UP-PRUK, if any. -/
@[req "REQ-24554-8.2.10.2.3.2-001" "REQ-24554-8.2.10.2.3.2-002" "REQ-24554-8.2.10.2.3.2-003"
  "REQ-24554-8.2.10.2.3.2-004"]
def requestPruk (u : PrukState) (next : Nat) : Option PrukRequest :=
  if u.authorised then some ⟨next, u.stored.map (·.1)⟩ else none

inductive PrukAnswer where
  | accept (transaction prukId : Nat) (pruk : List UInt8)
  | reject (transaction cause : Nat)
  deriving Repr, DecidableEq

@[req "REQ-24554-8.2.10.2.3.3-001" "REQ-24554-8.2.10.2.3.3-002" "REQ-24554-8.2.10.2.3.3-003"
  "REQ-24554-8.2.10.2.3.3-004"]
def handlePruk (authorised : Bool) (allocated : Nat × List UInt8) (r : PrukRequest) :
    PrukAnswer :=
  if authorised then .accept r.transaction allocated.1 allocated.2
  else .reject r.transaction causeUeAuthorization

@[req "REQ-24554-8.2.10.2.3.3-005" "REQ-24554-8.2.10.2.3.3-006" "REQ-24554-8.2.10.2.3.5-002"]
theorem handlePruk_cases (a : Nat × List UInt8) (r : PrukRequest) :
    handlePruk true a r = .accept r.transaction a.1 a.2 ∧
    handlePruk false a r = .reject r.transaction causeUeAuthorization := ⟨rfl, rfl⟩

/-- A matching acceptance replaces the stored UP-PRUK; a rejection leaves the UE without
one for the procedure. -/
@[req "REQ-24554-8.2.10.2.3.4-001" "REQ-24554-8.2.10.2.3.5-001"]
def onPrukAnswer (u : PrukState) : PrukAnswer → PrukState
  | .accept t i k =>
    if u.pending = some t then { u with stored := some (i, k), pending := none } else u
  | .reject t _ => if u.pending = some t then { u with pending := none } else u

structure KeyRequest where
  transaction : Nat
  rsc : Nat
  suciOrPrukId : Nat
  nonce1 : List UInt8
  remoteHplmn : Option Nat := none
  resync : Option (List UInt8 × List UInt8) := none
  deriving Repr, DecidableEq

/-- The relay's key request: the RSC, the remote UE identity and freshness parameter, and
AUTS and RAND after a synchronisation failure. -/
@[req "REQ-24554-8.2.10.2.4.2-001" "REQ-24554-8.2.10.2.4.2-002" "REQ-24554-8.2.10.2.4.2-003"
  "REQ-24554-8.2.10.2.4.2-004"]
def keyRequest (next rsc identity : Nat) (nonce1 : List UInt8) (hplmn : Option Nat)
    (resync : Option (List UInt8 × List UInt8)) : KeyRequest :=
  ⟨next, rsc, identity, nonce1, hplmn, resync⟩

@[req "REQ-24554-8.2.10.2.4.2-005" "REQ-24554-8.2.10.2.4.2-006" "REQ-24554-8.2.10.2.4.2-007"
  "REQ-24554-8.2.10.2.4.2-008"]
theorem keyRequest_fields (n r i : Nat) (k : List UInt8) (h : Option Nat)
    (s : Option (List UInt8 × List UInt8)) :
    (keyRequest n r i k h s).suciOrPrukId = i ∧ (keyRequest n r i k h s).nonce1 = k ∧
    (keyRequest n r i k h s).remoteHplmn = h ∧ (keyRequest n r i k h s).resync = s :=
  ⟨rfl, rfl, rfl, rfl⟩

structure KeyResponse where
  transaction : Nat
  prukId : Nat
  knrp : List UInt8
  nonce2 : List UInt8
  /-- GBA push information, after a resynchronisation or for a new UP-PRUK. -/
  gpi : Option (List UInt8)
  deriving Repr, DecidableEq

def answerKey (r : KeyRequest) (prukId : Nat) (knrp nonce2 gpi : List UInt8)
    (newPruk : Bool) : KeyResponse :=
  { transaction := r.transaction, prukId, knrp, nonce2,
    gpi := if r.resync.isSome || newPruk then some gpi else none }

theorem resync_gets_gpi (r : KeyRequest) (i : Nat) (k n g : List UInt8)
    (h : r.resync.isSome = true) : (answerKey r i k n g false).gpi = some g := by
  simp [answerKey, h]

/-- What the 5G PKMF allocates when it accepts a key request. -/
structure KeyMaterial where
  prukId : Nat
  knrp : List UInt8
  nonce2 : List UInt8
  gpi : List UInt8
  newPruk : Bool := false
  deriving Repr, DecidableEq

inductive KeyAnswer where
  | accept (r : KeyResponse)
  | reject (transaction cause : Nat)
  deriving Repr, DecidableEq

/-- The request of the relay is accepted if the relay may serve the code and the remote UE,
identified from the SUCI, the UP-PRUK ID or the AUTS, may use it. -/
@[req "REQ-24554-8.2.10.2.4.3-001" "REQ-24554-8.2.10.2.4.3-002" "REQ-24554-8.2.10.2.4.3-003"
  "REQ-24554-8.2.10.2.4.3-004"]
def handleKey (s : KeyServer) (relay : Nat) (identify : KeyRequest → Option Nat)
    (m : KeyMaterial) (r : KeyRequest) : KeyAnswer :=
  if s.relayRsc relay r.rsc && (identify r).any (s.remoteRsc · r.rsc) then
    .accept (answerKey r m.prukId m.knrp m.nonce2 m.gpi m.newPruk)
  else .reject r.transaction causeUeAuthorization

@[req "REQ-24554-8.2.10.2.4.3-005" "REQ-24554-8.2.10.2.4.3-006"]
theorem accepted_key (s : KeyServer) (u : Nat) (f : KeyRequest → Option Nat) (m : KeyMaterial)
    (r : KeyRequest) (x : KeyResponse) (h : handleKey s u f m r = .accept x) :
    s.relayRsc u r.rsc = true ∧ (f r).any (s.remoteRsc · r.rsc) = true ∧
    x.transaction = r.transaction ∧ (r.resync.isSome = true → x.gpi = some m.gpi) := by
  unfold handleKey at h
  split at h
  · rename_i c
    cases h
    simp only [Bool.and_eq_true] at c
    exact ⟨c.1, c.2, rfl, fun t => by simp [answerKey, t]⟩
  · cases h

@[req "REQ-24554-8.2.10.2.4.5-001" "REQ-24554-8.2.10.2.4.5-002"]
theorem unknown_remote_rejected (s : KeyServer) (u : Nat) (f : KeyRequest → Option Nat)
    (m : KeyMaterial) (r : KeyRequest) (h : f r = none) :
    handleKey s u f m r = .reject r.transaction causeUeAuthorization := by
  simp [handleKey, h]

inductive KeyOutcome where
  | use (r : KeyResponse)
  | rejected
  | ignored
  deriving Repr, DecidableEq

/-- The relay takes the answer to its pending transaction only. -/
@[req "REQ-24554-8.2.10.2.4.4-001" "REQ-24554-8.2.10.2.4.5-003"]
def onKeyAnswer (pending : Option Nat) : KeyAnswer → KeyOutcome
  | .accept x => if pending = some x.transaction then .use x else .ignored
  | .reject t _ => if pending = some t then .rejected else .ignored

/-! ## Abnormal cases -/

/-- A connection problem closes it, opens a new one and restarts; a missing answer leads to
a retransmission. -/
@[req "REQ-24554-8.2.10.2.2.6-001" "REQ-24554-8.2.10.2.2.6-002" "REQ-24554-8.2.10.2.3.6-001"
  "REQ-24554-8.2.10.2.3.6-002"]
def secureRecovery (a : Abnormal) : Recovery := recover a

@[req "REQ-24554-8.2.10.2.4.6-001" "REQ-24554-8.2.10.2.4.6-002" "REQ-24554-8.2.12.2.2.6-001"
  "REQ-24554-8.2.12.2.2.6-002"]
theorem secureRecovery_is_recover (a : Abnormal) : secureRecovery a = recover a := rfl

/-- The server aborts when its response is not acknowledged. -/
@[req "REQ-24554-8.2.10.2.2.7-001" "REQ-24554-8.2.10.2.3.7-001" "REQ-24554-8.2.10.2.4.7-001"
  "REQ-24554-8.2.12.2.2.7-001"]
def serverAborts (acknowledged : Bool) : Bool := !acknowledged

end FiveGLean.TS24554.Relay
