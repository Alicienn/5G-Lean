/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29561.DnAuth

/-!
# TS 29.561 clauses 11.2.3 to 11.2.4 and 12.2.3 to 12.2.5: requests from the DN-AAA

Disconnect-Request and ASR (termination of QoS flows), CoA-Request and RAR (change of
authorization and re-authentication). The central isolation property is
`other_sessions_untouched`: a termination never deletes a flow of another user session, even
when the two share the user's IP address.
-/

namespace FiveGLean.TS29561

open FiveGLean.Spec

/-! ## Termination of QoS flows -/

/-- One QoS flow with the user session it belongs to (`Acct-Session-Id` or Diameter
`Session-Id`). -/
structure Flow where
  session : Nat
  qfi : Nat
  isDefault : Bool
  userIp : Nat
  network : Nat
  deriving DecidableEq, Repr

/-- A RADIUS Disconnect-Request. The Acct-Session-Id identifies the QoS flow to disconnect,
with the 3GPP-NSAPI when given; the Teardown-Indicator asks for all flows of the session. -/
structure Disconnect where
  session : Nat
  qfi : Option Nat
  teardown : Option Bool
  deriving DecidableEq, Repr

/-- The flows of the request's user session. -/
def sessionFlows (flows : List Flow) (session : Nat) : List Flow :=
  flows.filter (·.session == session)

/-- The flows the request identifies. -/
def identified (flows : List Flow) (r : Disconnect) : List Flow :=
  (sessionFlows flows r.session).filter (fun f => r.qfi.all (· == f.qfi))

/-- The flows to delete on a Disconnect-Request. With the Teardown-Indicator, or when it is 0
or missing and the identified flow is the one of the default QoS rule, every flow of the user
session goes; otherwise only the identified flow. -/
@[req "REQ-29561-11.2.3-004" "REQ-29561-11.2.3-005" "REQ-29561-11.2.3-007"]
def disconnected (flows : List Flow) (r : Disconnect) : List Flow :=
  if r.teardown = some true || (identified flows r).any (·.isDefault) then
    sessionFlows flows r.session
  else identified flows r

/-- Only flows linked to the identified user session are deleted. -/
@[req "REQ-29561-11.2.3-006" "REQ-29561-12.2.3-004"]
theorem other_sessions_untouched (flows : List Flow) (r : Disconnect) :
    ∀ f ∈ disconnected flows r, f.session = r.session := by
  intro f hf
  unfold disconnected identified sessionFlows at hf
  split at hf
  · simpa using (List.mem_filter.mp hf).2
  · simpa using (List.mem_filter.mp (List.mem_filter.mp hf).1).2

theorem default_tears_down_all (flows : List Flow) (r : Disconnect)
    (h : (identified flows r).any (·.isDefault) = true) :
    disconnected flows r = sessionFlows flows r.session := by
  simp [disconnected, h]

/-- The answer of the SMF. -/
inductive DisconnectAnswer where
  | ack
  | nak
  deriving DecidableEq, Repr

/-- The SMF releases the resources and answers Disconnect-ACK, or Disconnect-NAK if it cannot
release them. -/
@[req "REQ-29561-11.2.3-001" "REQ-29561-11.2.3-002" "REQ-29561-11.2.3-003"
  "REQ-29561-11.1.1-029"]
def onDisconnect (flows : List Flow) (r : Disconnect) (canRelease : Bool) :
    List Flow × DisconnectAnswer :=
  if canRelease then
    (flows.filter (fun f => !(disconnected flows r).contains f), .ack)
  else (flows, .nak)

theorem nak_changes_nothing (flows : List Flow) (r : Disconnect) :
    onDisconnect flows r false = (flows, .nak) := rfl

/-- If the UE has moved to the EPS, the SMF+PGW-C sends a Delete Bearer Request to the S-GW for
the EPS bearer of the accounting session (TS 23.401 clause 5.4.4.1). -/
@[req "REQ-29561-11.2.3-008" "REQ-29561-12.2.3-005" "REQ-29561-11.1.1-057"]
def deleteBearerRequest (ueInEps : Bool) (bearerOfSession : Nat → Option Nat) (session : Nat) :
    Option Nat :=
  if ueInEps then bearerOfSession session else none

/-- A Diameter Abort-Session-Request; it carries the QoS flow identifier in 3GPP-NSAPI if it
is available. -/
structure AbortSession where
  session : Nat
  qfi : Option Nat
  deriving DecidableEq, Repr

/-- Deletes the named flow, or with no identifier every flow of the user session. -/
@[req "REQ-29561-12.2.3-001" "REQ-29561-12.2.3-002" "REQ-29561-12.2.3-003"
  "REQ-29561-12.1.1-030"]
def onAbortSession (flows : List Flow) (a : AbortSession) : List Flow × String :=
  (flows.filter (fun f => !(f.session == a.session && a.qfi.all (· == f.qfi))), "ASA")

theorem abort_without_qfi (flows : List Flow) (s : Nat) :
    (onAbortSession flows ⟨s, none⟩).1 = flows.filter (fun f => f.session != s) := by
  simp only [onAbortSession, Option.all_none, Bool.and_true]
  rfl

theorem abort_keeps_others (flows : List Flow) (a : AbortSession) (f : Flow) (h : f ∈ flows)
    (hs : f.session ≠ a.session) : f ∈ (onAbortSession flows a).1 := by
  simp only [onAbortSession, List.mem_filter]
  exact ⟨h, by simp [hs]⟩

/-! ## Change of authorization (CoA-Request and RAR `AUTHORIZE_ONLY`) -/

/-- A CoA-Request: the Service-Type may be `Authorize Only`. -/
structure CoaRequest where
  authorizeOnly : Bool
  data : AuthzData
  deriving DecidableEq, Repr

/-- What the SMF does with it. -/
inductive CoaOutcome where
  | ack (updated : AuthzData)
  /-- The procedure of RFC 5176. -/
  | rfc5176
  deriving DecidableEq, Repr

/-- Without `Authorize Only` the SMF updates the session's authorization attributes and
answers CoA-ACK. -/
@[req "REQ-29561-11.2.4-001" "REQ-29561-11.2.4-002" "REQ-29561-11.2.4-004"
  "REQ-29561-11.2.4-005"]
def onCoa (current : AuthzData) (r : CoaRequest) : CoaOutcome :=
  if r.authorizeOnly then .rfc5176 else .ack (current.update r.data)

/-- The DN-AAA may revoke the authorization or update the authorization data, such as the
allowed UE MAC addresses. -/
@[req "REQ-29561-11.2.4-003" "REQ-29561-11.2.4-006" "REQ-29561-12.2.4-003"
  "REQ-29561-12.2.4-006"]
def onRevoke (current : AuthzData) (revoke : Bool) (update : AuthzData) : Option AuthzData :=
  if revoke then none else some (current.update update)

theorem coa_replaces_macs (cur d : AuthzData) (l : List Nat) (h : d.allowedMacs = some l)
    (x : Nat) : ∃ a, onCoa cur ⟨false, d⟩ = .ack a ∧ a.allowedMacs.permits x = l.contains x :=
  ⟨_, rfl, update_macs_replaces cur d l h x⟩

/-- A Diameter RAR, with the Re-Auth-Request-Type. -/
inductive ReAuthType where
  | authorizeOnly
  | authorizeAuthenticate
  deriving DecidableEq, Repr

structure Rar where
  type : ReAuthType
  data : AuthzData
  deriving DecidableEq, Repr

/-- `AUTHORIZE_ONLY`: the session's authorization attributes are updated and the SMF answers
RAA. -/
@[req "REQ-29561-12.2.4-001" "REQ-29561-12.2.4-002" "REQ-29561-12.2.4-004"
  "REQ-29561-12.2.4-005"]
def onRarAuthorize (current : AuthzData) (r : Rar) : Option (AuthzData × String) :=
  match r.type with
  | .authorizeOnly => some (current.update r.data, "RAA")
  | .authorizeAuthenticate => none

/-- A RAR `AUTHORIZE_AUTHENTICATE` carries no authorization attribute. -/
@[req "REQ-29561-12.2.5-001" "REQ-29561-12.2.5-002" "REQ-29561-12.2.5-007"
  "REQ-29561-12.2.5-008"]
def Rar.valid (r : Rar) : Bool :=
  match r.type with
  | .authorizeOnly => true
  | .authorizeAuthenticate => decide (r.data = {})

/-! ## Re-authentication (RAR `AUTHORIZE_AUTHENTICATE`) -/

/-- Whether the UE can be re-authenticated: 5GS or EPS reachability, for single access or
multi access PDU sessions. -/
structure Reach where
  node : Node
  multiAccess : Bool
  /-- The AMF reported that the UE is unreachable. -/
  amfFailure : Bool
  /-- The MME reported that the UE is unreachable. -/
  mmeFailure : Bool
  /-- A single access UE that is unreachable. -/
  unreachable : Bool
  deriving DecidableEq, Repr

/-- The answer to a re-authentication request. -/
inductive ReauthAnswer where
  /-- RAA, then the authentication and authorization procedure starts. -/
  | raaAndStart
  /-- RAA with error 3002 and the RAT types in 3GPP-RAT-Type. -/
  | error (resultCode : Nat) (ratTypes : List String)
  deriving DecidableEq, Repr

/-- Re-authentication in 5GS goes through (clause 12.2.5 steps 4 to 13); in EPS it is not
supported. A single access UE that cannot be reached is reported with 3002, `NR` or `EUTRA`;
a multi access session only when both accesses fail. -/
@[req "REQ-29561-12.2.5-003" "REQ-29561-12.2.5-005" "REQ-29561-12.2.5-010"
  "REQ-29561-12.2.5-013"]
def onReauthenticate (r : Reach) : ReauthAnswer :=
  if r.multiAccess then
    if r.amfFailure && r.mmeFailure then .error 3002 ["WLAN", "EUTRA"] else .raaAndStart
  else match r.node, r.unreachable with
    | .smf, false => .raaAndStart
    | .smf, true => .error 3002 ["NR"]
    | .smfPgwc, _ => .error 3002 ["EUTRA"]

/-- The SMF, or SMF+PGW-C, does not release the session because a re-authentication cannot be
done. -/
@[req "REQ-29561-12.2.5-006" "REQ-29561-12.2.5-011"]
def releaseOnReauthFailure (_r : Reach) : Bool := false

/-- For a multi access PDU session, the DN-AAA is told that the UE is not reachable only when
both the AMF and the MME reported failure; with one access failed the session stays. -/
@[req "REQ-29561-12.2.5-014" "REQ-29561-12.2.5-015"]
theorem ma_unreachable_iff (n : Node) (a b u : Bool) :
    (∃ c l, onReauthenticate ⟨n, true, a, b, u⟩ = .error c l) ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> simp [onReauthenticate]

/-- The DN-AAA decides, from the SMF's result, to keep the session or to have it released. -/
@[req "REQ-29561-12.2.5-004" "REQ-29561-12.2.5-012"]
def dnAaaDecision (authenticated : Bool) (keepAnyway : Bool) : Bool := authenticated || keepAnyway

/-- The DN-AAA may ask for re-authorization and, optionally, re-authentication. -/
@[req "REQ-29561-12.1.1-031" "REQ-29561-12.1.1-062" "REQ-29561-12.1.1-063"
  "REQ-29561-12.1.1-066"]
def serverInitiates (authenticate : Bool) : ReAuthType :=
  if authenticate then .authorizeAuthenticate else .authorizeOnly

/-- A re-authentication answered `raaAndStart` restarts the dialogue with the DN-AAA. -/
@[req "REQ-29561-12.2.5-009"]
def afterRaa (s : State) : ReauthAnswer → State × List Action
  | .raaAndStart => reauthenticate s
  | .error _ _ => (s, [])

theorem error_keeps_session (s : State) (c : Nat) (l : List String) :
    afterRaa s (.error c l) = (s, []) := rfl

end FiveGLean.TS29561
