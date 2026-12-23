/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29561.Types
import FiveGLean.TS29502.Enums

/-!
# TS 29.561 clauses 11.1.1, 11.2.1, 12.1.1 and 12.2.1: authentication with a DN-AAA

The secondary authentication of a PDU Session (or PDN Connection) by a DN-AAA server, over
RADIUS or Diameter, as one state machine of the SMF. The central safety property is
`established_needs_accept`: whatever the sequence of events, the session is only completed
after the DN-AAA server has accepted it.
-/

namespace FiveGLean.TS29561

open FiveGLean.Spec
open FiveGLean.TS29502.Enums (RequestType)

/-! ## Who is contacted, and with what -/

/-- The AAA client of authentication may live in the SMF, or in the SMF+PGW-C. -/
@[req "REQ-29561-11.1.1-004" "REQ-29561-12.1.1-005" "REQ-29561-12.1.1-037"]
def authClientHosts : Protocol → List Host
  | .radius => [.smf]
  | .diameter => [.smf, .smfPgwc]

/-- The specifications a RADIUS or Diameter authentication exchange follows, as IETF RFC
numbers. -/
inductive Purpose where
  | authorization
  | eapExtension
  deriving DecidableEq, Repr

@[req "REQ-29561-11.1.1-001" "REQ-29561-11.1.1-031" "REQ-29561-11.1.1-003"
  "REQ-29561-11.1.1-032"]
def radiusRfcs : Purpose → List Nat
  | .authorization => [2865, 3162, 4818]
  | .eapExtension => [3579]

@[req "REQ-29561-12.1.1-001" "REQ-29561-12.1.1-033" "REQ-29561-12.1.1-003"
  "REQ-29561-12.1.1-035"]
def diameterRfcs : Purpose → List Nat
  | .authorization => [7155]
  | .eapExtension => [4072]

/-- EAP methods the text names; others may be used. -/
inductive EapMethod where
  | tls
  | ttls
  | other (type : Nat)
  deriving DecidableEq, Repr

/-- The RFC that defines a named EAP method. -/
@[req "REQ-29561-11.1.1-002" "REQ-29561-12.1.1-002" "REQ-29561-12.1.1-034"]
def eapMethodRfc : EapMethod → Option Nat
  | .tls => some 5216
  | .ttls => some 5281
  | .other _ => none

/-- The authentication protocol between the UE and the DN-AAA. -/
inductive AuthProtocol where
  | eap
  | papChap
  deriving DecidableEq, Repr

/-- PAP/CHAP is only an option for legacy applications whose DN-AAA cannot do EAP; the
external network then carries the risk assessment. -/
@[req "REQ-29561-11.1.1-006" "REQ-29561-11.1.1-034" "REQ-29561-12.1.1-007"
  "REQ-29561-12.1.1-039"]
def allowedProtocols (legacyNeedsPapChap serverSupportsEap : Bool) : List AuthProtocol :=
  if legacyNeedsPapChap && !serverSupportsEap then [.eap, .papChap] else [.eap]

theorem papChap_only_for_legacy (l e : Bool) (h : .papChap ∈ allowedProtocols l e) :
    l = true ∧ e = false := by
  unfold allowedProtocols at h
  cases l <;> cases e <;> simp at h
  simp

/-- What starts the dialogue with the DN-AAA server. -/
inductive Trigger where
  /-- `Nsmf_PDUSession_CreateSMContext` at the SMF, non-roaming or local breakout. -/
  | createSmContext (type : RequestType)
  /-- `Nsmf_PDUSession_Create` at the H-SMF, home routed. -/
  | create (type : RequestType)
  /-- A Create Session Request from the MME at the SMF+PGW-C. -/
  | createSession
  deriving DecidableEq, Repr

/-- Whether the event is an initial access request for the node. -/
def Trigger.initialAccess : Trigger → Node → Bool
  | .createSmContext .initialRequest, .smf => true
  | .create .initialRequest, .smf => true
  | .createSession, .smfPgwc => true
  | _, _ => false

/-- What the DNN configuration and the subscription ask of the SMF. -/
structure AaaPolicy where
  /-- The DN-AAA server identified during DNN provisioning. -/
  server : Option Nat
  /-- EAP based secondary authentication is wanted (DNN, subscription from the UDM, or
  local configuration). -/
  secondaryAuth : Bool
  /-- SMF policy wants authorization without authentication. -/
  authorizationOnly : Bool
  deriving DecidableEq, Repr

/-- The server the SMF contacts for an access request, if any. It is the one of the DNN
provisioning, and only an initial access request, or a subscription that asks for it,
starts the dialogue. -/
@[req "REQ-29561-11.1.1-005" "REQ-29561-11.1.1-033" "REQ-29561-12.1.1-006"
  "REQ-29561-12.1.1-038"]
def contact (node : Node) (t : Trigger) (p : AaaPolicy) : Option Nat :=
  if t.initialAccess node && (p.secondaryAuth || p.authorizationOnly) then p.server else none

/-- The subscription data of the UDM may also start the DN authentication, authorization or
address allocation. -/
@[req "REQ-29561-11.1.1-026" "REQ-29561-11.1.1-054" "REQ-29561-12.1.1-027"
  "REQ-29561-12.1.1-059"]
def triggeredBySubscription (subscriptionAsks : Bool) (p : AaaPolicy) : AaaPolicy :=
  if subscriptionAsks then { p with secondaryAuth := true } else p

/-- The same initial access request: whether to send it to the DN-AAA is a configuration
choice (`may`) of the DNN. -/
@[req "REQ-29561-11.2.1-001" "REQ-29561-11.2.1-033" "REQ-29561-12.2.1-001"
  "REQ-29561-12.2.1-027"]
def sendsFirstRequest (node : Node) (t : Trigger) (configured : Bool) : Bool :=
  t.initialAccess node && configured

/-- Authorization without authentication: the GPSI is given when it is known. -/
@[req "REQ-29561-11.1.1-019" "REQ-29561-11.1.1-047" "REQ-29561-12.1.1-020"
  "REQ-29561-12.1.1-052"]
def needsAuthentication (p : AaaPolicy) : Bool := p.secondaryAuth

/-- The identity attributes of the request: the GPSI when authorizing, and, when the DNN is
configured for it, the S-NSSAI and PDU Session Id of the session. -/
structure Identity where
  gpsi : Option String
  snssai : Option (Nat × Option Nat)
  sessionId : Option Nat
  deriving DecidableEq, Repr

@[req "REQ-29561-11.1.1-020" "REQ-29561-11.1.1-048" "REQ-29561-12.1.1-021"
  "REQ-29561-12.1.1-053"]
def requestGpsi (authorizationOnly : Bool) (gpsi : Option String) : Option String :=
  if authorizationOnly then gpsi else none

theorem requestGpsi_available (gpsi : String) : requestGpsi true (some gpsi) = some gpsi := rfl

/-- The S-NSSAI and the PDU Session Id are sent in the 3GPP-Session-S-NSSAI and
3GPP-Session-Id attributes when the DNN configuration says so. -/
@[req "REQ-29561-11.2.1-002" "REQ-29561-12.2.1-002"]
def sliceIdentity (configured : Bool) (snssai : Nat × Option Nat) (session : Nat)
    (gpsi : Option String) : Identity :=
  if configured then ⟨gpsi, some snssai, some session⟩ else ⟨gpsi, none, none⟩

/-! ## Authorization data -/

/-- A list that may be restricted: `none` means every value is permitted. -/
abbrev Allowed := Option (List Nat)

/-- Whether a value passes the restriction. -/
def Allowed.permits (a : Allowed) (x : Nat) : Bool :=
  match a with
  | none => true
  | some l => l.contains x

/-- VLAN handling instruction for one tag. -/
structure VlanHandling where
  tag : Nat
  sTag : Bool
  deriving DecidableEq, Repr

/-- The DN authorization data of an accepted session. -/
structure AuthzData where
  policyReference : Option String := none
  allowedMacs : Allowed := none
  allowedVlans : Allowed := none
  vlanHandling : List VlanHandling := []
  sessionAmbr : Option (String × String) := none
  l2tpServer : Option String := none
  framedRoutes : List String := []
  deriving DecidableEq, Repr

/-- At most 16 MAC addresses, 16 VLAN identifiers and 2 VLAN handling instructions. -/
@[req "REQ-29561-11.1.1-013" "REQ-29561-11.1.1-014" "REQ-29561-11.1.1-015"
  "REQ-29561-12.1.1-014"]
def AuthzData.valid (a : AuthzData) : Bool :=
  decide ((a.allowedMacs.getD []).length ≤ 16) && decide ((a.allowedVlans.getD []).length ≤ 16) &&
    decide (a.vlanHandling.length ≤ 2)

@[req "REQ-29561-11.1.1-041" "REQ-29561-11.1.1-042" "REQ-29561-11.1.1-043"
  "REQ-29561-12.1.1-015"]
theorem AuthzData.valid_bounds (a : AuthzData) (h : a.valid = true) :
    (a.allowedMacs.getD []).length ≤ 16 ∧ (a.allowedVlans.getD []).length ≤ 16 ∧
      a.vlanHandling.length ≤ 2 := by
  simp only [AuthzData.valid, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- The items of the DN authorization data: policy reference, MAC and VLAN lists, VLAN
handling, Session-AMBR, L2TP information and Framed Routes. -/
inductive Item where
  | policy
  | macs
  | vlans
  | vlanHandling
  | ambr
  | l2tp
  | framedRoute
  deriving DecidableEq, Repr

/-- Which items the data carries: it may include any subset of them. -/
@[req "REQ-29561-11.1.1-010" "REQ-29561-11.1.1-011" "REQ-29561-12.1.1-011"
  "REQ-29561-12.1.1-012"]
def AuthzData.items (a : AuthzData) : List Item :=
  (if a.policyReference.isSome then [.policy] else []) ++
  (if a.allowedMacs.isSome then [.macs] else []) ++
  (if a.allowedVlans.isSome then [.vlans] else []) ++
  (if !a.vlanHandling.isEmpty then [.vlanHandling] else []) ++
  (if a.sessionAmbr.isSome then [.ambr] else []) ++
  (if a.l2tpServer.isSome then [.l2tp] else []) ++
  (if !a.framedRoutes.isEmpty then [.framedRoute] else [])

/-- The policy reference names data held locally by the SMF (or SMF+PGW-C) or the PCF. -/
@[req "REQ-29561-11.1.1-012" "REQ-29561-11.1.1-040" "REQ-29561-12.1.1-013"
  "REQ-29561-12.1.1-045"]
def resolvePolicy (local_ pcf : String → Option Nat) (ref : String) : Option Nat :=
  (local_ ref).or (pcf ref)

/-- A new list of allowed values replaces the earlier one entirely; an update without the
list leaves it. -/
def replaceList (old new : Allowed) : Allowed := new.or old

/-- Apply new authorization data to the current one. -/
def AuthzData.update (old new : AuthzData) : AuthzData :=
  { policyReference := new.policyReference.or old.policyReference
    allowedMacs := replaceList old.allowedMacs new.allowedMacs
    allowedVlans := replaceList old.allowedVlans new.allowedVlans
    vlanHandling := if new.vlanHandling.isEmpty then old.vlanHandling else new.vlanHandling
    sessionAmbr := new.sessionAmbr.or old.sessionAmbr
    l2tpServer := new.l2tpServer.or old.l2tpServer
    framedRoutes := if new.framedRoutes.isEmpty then old.framedRoutes else new.framedRoutes }

/-- The data of an Access-Accept for an Ethernet session carry the MAC and VLAN lists. -/
@[req "REQ-29561-12.1.1-016" "REQ-29561-12.1.1-017" "REQ-29561-12.1.1-018"
  "REQ-29561-12.1.1-019"]
theorem items_after_update (old : AuthzData) (l : List Nat) (amb : String × String)
    (lns path : String) :
    let new : AuthzData := ⟨none, some l, none, [], some amb, some lns, [path]⟩
    Item.macs ∈ (old.update new).items ∧ Item.ambr ∈ (old.update new).items ∧
      Item.l2tp ∈ (old.update new).items ∧ Item.framedRoute ∈ (old.update new).items := by
  simp [AuthzData.update, AuthzData.items, replaceList]

/-- The SMF+PGW-C receives the same data for the PDN Connection. -/
@[req "REQ-29561-11.1.1-038" "REQ-29561-11.1.1-039" "REQ-29561-12.1.1-043"
  "REQ-29561-12.1.1-044"]
def authorizationFor (_node : Node) (a : AuthzData) : List Item := a.items

/-- Session-AMBR, L2TP information and Framed Routes are carried whenever the DN-AAA sends
them. -/
@[req "REQ-29561-11.1.1-016" "REQ-29561-11.1.1-017" "REQ-29561-11.1.1-018"]
theorem items_carry_session_data (amb : String × String) (lns path : String) :
    ({ sessionAmbr := some amb, l2tpServer := some lns, framedRoutes := [path] } :
      AuthzData).items = [.ambr, .l2tp, .framedRoute] := rfl

@[req "REQ-29561-11.1.1-044" "REQ-29561-11.1.1-045" "REQ-29561-11.1.1-046"]
theorem authorizationFor_ambr (n : Node) (a : AuthzData) (h : a.sessionAmbr.isSome)
    (l : a.l2tpServer.isSome) (r : a.framedRoutes ≠ []) :
    Item.ambr ∈ authorizationFor n a ∧ Item.l2tp ∈ authorizationFor n a ∧
      Item.framedRoute ∈ authorizationFor n a := by
  simp [authorizationFor, AuthzData.items, h, l, r]

@[req "REQ-29561-12.1.1-046" "REQ-29561-12.1.1-047" "REQ-29561-12.1.1-048"]
theorem authorizationFor_lists (n : Node) (a : AuthzData) (m : a.allowedMacs.isSome)
    (v : a.allowedVlans.isSome) (hv : a.vlanHandling ≠ []) :
    Item.macs ∈ authorizationFor n a ∧ Item.vlans ∈ authorizationFor n a ∧
      Item.vlanHandling ∈ authorizationFor n a := by
  simp [authorizationFor, AuthzData.items, m, v, hv]

@[req "REQ-29561-12.1.1-049" "REQ-29561-12.1.1-050" "REQ-29561-12.1.1-051"]
theorem authorizationFor_complete (n : Node) (s : String × String) (l r : String) :
    let a : AuthzData := { sessionAmbr := some s, l2tpServer := some l, framedRoutes := [r] }
    authorizationFor n a = [.ambr, .l2tp, .framedRoute] := rfl

/-- After an update with a complete list, only its members are permitted. -/
theorem update_macs_replaces (old new : AuthzData) (l : List Nat) (h : new.allowedMacs = some l)
    (x : Nat) : (old.update new).allowedMacs.permits x = l.contains x := by
  simp [AuthzData.update, replaceList, h, Allowed.permits]

/-- VLAN handling instructions may be derived from what the DN-AAA, the UDM subscription or
the local configuration give, in the order the operator prefers. -/
@[req "REQ-29561-11.1.1-030" "REQ-29561-11.1.1-060" "REQ-29561-12.1.1-032"
  "REQ-29561-12.1.1-067"]
def vlanInstructions (preference : List (Option (List VlanHandling))) :
    Option (List VlanHandling) :=
  preference.findSome? (fun x => x.filter (fun l => decide (l.length ≤ 2) && !l.isEmpty))

theorem vlanInstructions_bounded (p : List (Option (List VlanHandling))) (l : List VlanHandling)
    (h : vlanInstructions p = some l) : l.length ≤ 2 := by
  simp only [vlanInstructions, List.findSome?_eq_some_iff] at h
  obtain ⟨_, a, _, _, ha, _⟩ := h
  cases a with
  | none => simp at ha
  | some v =>
    simp only [Option.filter_some] at ha
    split at ha
    · rename_i hb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      cases ha
      exact hb.1
    · cases ha

/-! ## The dialogue -/

/-- The DN-AAA answers: a challenge (RADIUS Access-Challenge, or DEA with
`DIAMETER_MULTI_ROUND_AUTH`), an acceptance, or a rejection (Access-Reject, or DEA with
`DIAMETER_AUTHENTICATION_REJECTED`). -/
inductive Answer where
  | challenge
  | accept (data : AuthzData) (address : IpSet)
  | reject
  deriving DecidableEq, Repr

/-- What the SMF receives. -/
inductive Event where
  | start
  | answer (a : Answer)
  /-- The UE's EAP response, forwarded to the DN-AAA in the next request. -/
  | ueResponse
  /-- No response arrived from the DN-AAA. -/
  | noResponse
  deriving DecidableEq, Repr

/-- What the SMF does. -/
inductive Action where
  | sendRequest
  | askUe
  | completeAccess
  | rejectAccess
  deriving DecidableEq, Repr

inductive State where
  | idle
  | waitingAaa (rounds : Nat)
  | waitingUe (rounds : Nat)
  | established (data : AuthzData) (address : IpSet)
  | rejected
  deriving DecidableEq, Repr

/-- One step of the SMF. Challenges and requests alternate until the DN-AAA accepts or
rejects; silence rejects; answers out of turn are ignored. -/
@[req "REQ-29561-11.2.1-004" "REQ-29561-11.2.1-007" "REQ-29561-11.2.1-035"
  "REQ-29561-11.2.1-038"]
def step : State → Event → State × List Action
  | .idle, .start => (.waitingAaa 0, [.sendRequest])
  | .waitingAaa n, .answer .challenge => (.waitingUe (n + 1), [.askUe])
  | .waitingUe n, .ueResponse => (.waitingAaa n, [.sendRequest])
  | .waitingAaa _, .answer (.accept d a) => (.established d a, [.completeAccess])
  | .waitingAaa _, .answer .reject => (.rejected, [.rejectAccess])
  | .waitingAaa _, .noResponse => (.rejected, [.rejectAccess])
  | s, _ => (s, [])

/-- The Diameter dialogue is the same, with DER and DEA. -/
@[req "REQ-29561-12.2.1-004" "REQ-29561-12.2.1-007" "REQ-29561-12.2.1-029"
  "REQ-29561-12.2.1-032"]
theorem multi_round (n : Nat) :
    step (.waitingAaa n) (.answer .challenge) = (.waitingUe (n + 1), [.askUe]) ∧
    step (.waitingUe (n + 1)) .ueResponse = (.waitingAaa (n + 1), [.sendRequest]) :=
  ⟨rfl, rfl⟩

@[req "REQ-29561-11.1.1-008" "REQ-29561-11.1.1-036" "REQ-29561-12.1.1-009"
  "REQ-29561-12.1.1-041"]
theorem accept_completes (n : Nat) (d : AuthzData) (a : IpSet) :
    step (.waitingAaa n) (.answer (.accept d a)) = (.established d a, [.completeAccess]) := rfl

@[req "REQ-29561-11.1.1-009" "REQ-29561-11.1.1-037" "REQ-29561-12.1.1-010"
  "REQ-29561-12.1.1-042"]
theorem reject_or_silence_rejects (n : Nat) :
    step (.waitingAaa n) (.answer .reject) = (.rejected, [.rejectAccess]) ∧
    step (.waitingAaa n) .noResponse = (.rejected, [.rejectAccess]) := ⟨rfl, rfl⟩

/-- The positive answer may carry the addresses allocated by the DN-AAA. -/
@[req "REQ-29561-11.1.1-007" "REQ-29561-11.1.1-035" "REQ-29561-12.1.1-008"
  "REQ-29561-12.1.1-040"]
theorem accept_keeps_address (n : Nat) (d : AuthzData) (a : IpSet) :
    (step (.waitingAaa n) (.answer (.accept d a))).1 = .established d a := rfl

/-- Run a sequence of events. -/
def run (s : State) : List Event → State
  | [] => s
  | e :: es => run (step s e).1 es

/-- A rejected session stays rejected. -/
theorem rejected_final (es : List Event) : run .rejected es = .rejected := by
  induction es with
  | nil => rfl
  | cons e es ih => cases e <;> exact ih

theorem step_established (s : State) (e : Event) (d : AuthzData) (a : IpSet)
    (h : (step s e).1 = .established d a) :
    s = .established d a ∨ e = .answer (.accept d a) := by
  cases s <;> cases e <;> simp_all [step] <;>
    (rename_i x; cases x <;> simp_all)

/-- **Safety**: from the start, the session is completed only if the DN-AAA accepted it,
with exactly the data it sent. -/
theorem established_needs_accept (es : List Event) (d : AuthzData) (a : IpSet)
    (h : run .idle es = .established d a) : .answer (.accept d a) ∈ es := by
  suffices ∀ (s : State) (es : List Event), run s es = .established d a →
      s = .established d a ∨ .answer (.accept d a) ∈ es by
    rcases this .idle es h with h' | h'
    · cases h'
    · exact h'
  intro s es
  induction es generalizing s with
  | nil => intro h; exact Or.inl h
  | cons e es ih =>
    intro h
    rcases ih (step s e).1 h with h' | h'
    · rcases step_established s e d a h' with h'' | h''
      · exact Or.inl h''
      · exact Or.inr (by simp [h''])
    · exact Or.inr (by simp [h'])

/-- Events of `k` challenge and response rounds. -/
def rounds : Nat → List Event
  | 0 => []
  | k + 1 => .answer .challenge :: .ueResponse :: rounds k

theorem run_rounds (k n : Nat) (es : List Event) :
    run (.waitingAaa n) (rounds k ++ es) = run (.waitingAaa (n + k)) es := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    have e : n + 1 + k = n + (k + 1) := by omega
    simp only [rounds, List.cons_append, run, step, ih, e]

/-- **Progress**: any number of EAP rounds followed by an acceptance completes the session. -/
theorem rounds_then_accept (k : Nat) (d : AuthzData) (a : IpSet) :
    run .idle (.start :: (rounds k ++ [.answer (.accept d a)])) = .established d a := by
  simp only [run, step, run_rounds]

/-- Re-authentication and re-authorization restart the same dialogue from the established
state. -/
@[req "REQ-29561-11.2.1-006" "REQ-29561-11.2.1-037" "REQ-29561-12.2.1-006"
  "REQ-29561-12.2.1-031"]
def reauthenticate : State → State × List Action
  | .established _ _ => (.waitingAaa 0, [.sendRequest])
  | s => (s, [])

/-! ## The DN-AAA side -/

/-- A request seen by the DN-AAA server: its round number and the addresses the server
would allocate. -/
structure ServerView where
  round : Nat
  needed : Nat
  allocates : Bool
  pool : IpSet
  deriving DecidableEq, Repr

/-- The server answers the first request with a challenge, continues until `needed` rounds
have passed, and then accepts, returning the allocated addresses when it allocates them. -/
def serverAnswer (v : ServerView) (data : AuthzData) : Answer :=
  if v.round < max v.needed 1 then .challenge
  else .accept data (if v.allocates then v.pool else {})

@[req "REQ-29561-11.2.1-003" "REQ-29561-11.2.1-034" "REQ-29561-12.2.1-003"
  "REQ-29561-12.2.1-028"]
theorem server_first_challenge (v : ServerView) (d : AuthzData) (h : v.round = 0) :
    serverAnswer v d = .challenge := by
  unfold serverAnswer
  rw [ite_eq_left (by omega)]

@[req "REQ-29561-11.2.1-005" "REQ-29561-11.2.1-036" "REQ-29561-12.2.1-005"
  "REQ-29561-12.2.1-030"]
theorem server_accept_has_address (v : ServerView) (d d' : AuthzData) (a : IpSet)
    (h : v.allocates = true) (hs : serverAnswer v d = .accept d' a) : a = v.pool := by
  unfold serverAnswer at hs
  split at hs
  · cases hs
  · simp at hs
    exact hs.2.symm

end FiveGLean.TS29561
