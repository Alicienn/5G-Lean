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

/-- The request is (re)sent when an expiry timer (T5094, T5095, T5078 or T5079) has run
out and the UE is in, or enters, coverage. -/
@[req "REQ-24554-8.2.10.2.2.2-001" "REQ-24554-8.2.10.2.2.2-002" "REQ-24554-8.2.10.2.2.2-003"
  "REQ-24554-8.2.10.2.2.2-004"]
def shouldRequest (timerExpired inCoverage : Bool) : Bool := timerExpired && inCoverage

@[req "REQ-24554-8.2.12.2.2.2-001" "REQ-24554-8.2.12.2.2.2-002" "REQ-24554-8.2.12.2.2.2-003"
  "REQ-24554-8.2.12.2.2.2-004"]
theorem no_request_outside_coverage (t : Bool) : shouldRequest t false = false := by
  simp [shouldRequest]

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
  authorised : Nat → Bool
  /-- PLMNs of potential relays when the request names none. -/
  potentialPlmns : List Nat
  keys : Nat → RequestedModel → Option ModelKeys
  time : Nat := 0
  maxOffset : Nat := 0
  expiry : Nat := 60

/-- The parameters for one PLMN, limited to the requested model. -/
def parametersFor (s : KeyServer) (plmn : Nat) (model : Option RequestedModel) :
    RoleParameters :=
  { plmn, expiry := s.expiry,
    modelA := if model = some .modelB then none else s.keys plmn .modelA,
    modelB := if model = some .modelA then none else s.keys plmn .modelB }

/-- The server answers with the parameters of the requested roles, or a rejection. -/
@[req "REQ-24554-8.2.10.2.2.3-001" "REQ-24554-8.2.10.2.2.3-002" "REQ-24554-8.2.10.2.2.3-003"
  "REQ-24554-8.2.10.2.2.3-004"]
def handleRequest (s : KeyServer) (ue : Nat) (r : ParamRequest) : ParamAnswer :=
  if s.authorised ue then
    let plmns := if r.visitedPlmns.isEmpty then s.potentialPlmns else r.visitedPlmns
    .accept
      { transaction := r.transaction,
        remote := if r.roles.hasRemote then plmns.map (parametersFor s · r.model) else [],
        relay := if r.roles.hasRelay then some (parametersFor s ue r.model) else none,
        currentTime := s.time, maxOffset := s.maxOffset }
  else .reject r.transaction causeUeAuthorization

@[req "REQ-24554-8.2.10.2.2.3-005" "REQ-24554-8.2.10.2.2.3-006" "REQ-24554-8.2.10.2.2.3-007"
  "REQ-24554-8.2.10.2.2.3-008"]
theorem requested_model_only (s : KeyServer) (p : Nat) :
    (parametersFor s p (some .modelA)).modelB = none ∧
    (parametersFor s p (some .modelB)).modelA = none := ⟨rfl, rfl⟩

@[req "REQ-24554-8.2.10.2.2.3-009" "REQ-24554-8.2.10.2.2.3-010" "REQ-24554-8.2.10.2.2.3-011"
  "REQ-24554-8.2.10.2.2.3-012"]
theorem accepted_echoes (s : KeyServer) (u : Nat) (r : ParamRequest) (x : ParamResponse)
    (h : handleRequest s u r = .accept x) :
    x.transaction = r.transaction ∧ x.currentTime = s.time ∧ x.maxOffset = s.maxOffset := by
  unfold handleRequest at h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl⟩
  · cases h

@[req "REQ-24554-8.2.10.2.2.3-013" "REQ-24554-8.2.10.2.2.3-014" "REQ-24554-8.2.10.2.2.3-015"
  "REQ-24554-8.2.10.2.2.3-016"]
theorem remote_only_has_no_relay (s : KeyServer) (u : Nat) (r : ParamRequest)
    (x : ParamResponse) (h : handleRequest s u r = .accept x) (n : r.roles = .remote) :
    x.relay = none := by
  unfold handleRequest at h
  split at h
  · cases h; simp [n, Roles.hasRelay]
  · cases h

@[req "REQ-24554-8.2.10.2.2.3-017" "REQ-24554-8.2.10.2.2.3-018" "REQ-24554-8.2.10.2.2.3-019"
  "REQ-24554-8.2.10.2.2.3-020"]
theorem accept_needs_authorisation (s : KeyServer) (u : Nat) (r : ParamRequest)
    (x : ParamResponse) (h : handleRequest s u r = .accept x) : s.authorised u = true := by
  unfold handleRequest at h
  split at h
  · assumption
  · cases h

@[req "REQ-24554-8.2.12.2.2.3-001" "REQ-24554-8.2.12.2.2.3-002" "REQ-24554-8.2.12.2.2.3-003"
  "REQ-24554-8.2.12.2.2.3-004"]
theorem unauthorised_request_rejected (s : KeyServer) (u : Nat) (r : ParamRequest)
    (h : s.authorised u = false) :
    handleRequest s u r = .reject r.transaction causeUeAuthorization := by
  simp [handleRequest, h]

@[req "REQ-24554-8.2.12.2.2.3-005" "REQ-24554-8.2.12.2.2.3-006" "REQ-24554-8.2.12.2.2.3-007"
  "REQ-24554-8.2.12.2.2.3-008"]
theorem remote_parameters_cover_plmns (s : KeyServer) (u : Nat) (r : ParamRequest)
    (x : ParamResponse) (h : handleRequest s u r = .accept x)
    (role : r.roles.hasRemote = true) (v : r.visitedPlmns.isEmpty = false) :
    x.remote.map (·.plmn) = r.visitedPlmns := by
  unfold handleRequest at h
  split at h
  · cases h
    simp [v, parametersFor, Function.comp_def]
  · cases h

@[req "REQ-24554-8.2.12.2.2.3-009" "REQ-24554-8.2.12.2.2.3-010" "REQ-24554-8.2.12.2.2.3-011"
  "REQ-24554-8.2.12.2.2.3-012"]
theorem relay_gets_parameters (s : KeyServer) (u : Nat) (r : ParamRequest)
    (x : ParamResponse) (h : handleRequest s u r = .accept x)
    (role : r.roles.hasRelay = true) : x.relay = some (parametersFor s u r.model) := by
  unfold handleRequest at h
  split at h
  · cases h; simp
  · cases h

@[req "REQ-24554-8.2.12.2.2.3-013" "REQ-24554-8.2.12.2.2.3-014" "REQ-24554-8.2.12.2.2.3-015"
  "REQ-24554-8.2.12.2.2.3-016"]
theorem both_models_when_unspecified (s : KeyServer) (p : Nat) :
    (parametersFor s p none).modelA = s.keys p .modelA ∧
    (parametersFor s p none).modelB = s.keys p .modelB := ⟨rfl, rfl⟩

@[req "REQ-24554-8.2.12.2.2.3-017" "REQ-24554-8.2.12.2.2.3-018" "REQ-24554-8.2.12.2.2.3-019"
  "REQ-24554-8.2.12.2.2.3-020"]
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
  clock : Nat := 0
  maxOffset : Nat := 0
  deriving Repr, DecidableEq

/-- A matching response stores the parameters, starts their timers and sets the ProSe
clock. -/
@[req "REQ-24554-8.2.10.2.2.4-001" "REQ-24554-8.2.10.2.2.4-002" "REQ-24554-8.2.10.2.2.4-003"
  "REQ-24554-8.2.10.2.2.4-004"]
def onParamAccept (u : UeKeys) (x : ParamResponse) : UeKeys :=
  if u.pending = some x.transaction then
    { pending := none, remote := x.remote, relay := x.relay, clock := x.currentTime,
      maxOffset := x.maxOffset }
  else u

@[req "REQ-24554-8.2.10.2.2.4-005" "REQ-24554-8.2.12.2.2.4-001" "REQ-24554-8.2.12.2.2.4-002"
  "REQ-24554-8.2.12.2.2.4-003"]
theorem accept_stores (u : UeKeys) (x : ParamResponse) (h : u.pending = some x.transaction) :
    (onParamAccept u x).clock = x.currentTime ∧ (onParamAccept u x).remote = x.remote ∧
    (onParamAccept u x).relay = x.relay := by simp [onParamAccept, h]

@[req "REQ-24554-8.2.12.2.2.4-004" "REQ-24554-8.2.12.2.2.4-005"]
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

@[req "REQ-24554-8.2.10.2.4.3-001" "REQ-24554-8.2.10.2.4.3-002" "REQ-24554-8.2.10.2.4.3-003"
  "REQ-24554-8.2.10.2.4.3-004"]
def answerKey (r : KeyRequest) (prukId : Nat) (knrp nonce2 gpi : List UInt8)
    (newPruk : Bool) : KeyResponse :=
  { transaction := r.transaction, prukId, knrp, nonce2,
    gpi := if r.resync.isSome || newPruk then some gpi else none }

@[req "REQ-24554-8.2.10.2.4.3-005" "REQ-24554-8.2.10.2.4.3-006" "REQ-24554-8.2.10.2.4.4-001"]
theorem resync_gets_gpi (r : KeyRequest) (i : Nat) (k n g : List UInt8)
    (h : r.resync.isSome = true) : (answerKey r i k n g false).gpi = some g := by
  simp [answerKey, h]

@[req "REQ-24554-8.2.10.2.4.5-001" "REQ-24554-8.2.10.2.4.5-002" "REQ-24554-8.2.10.2.4.5-003"]
def rejectKey (r : KeyRequest) (cause : Nat) : Nat × Nat := (r.transaction, cause)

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
