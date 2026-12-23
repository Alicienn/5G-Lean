/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29561.DnAuth

/-!
# TS 29.561 clauses 16 and 17: Network Slice Specific Authentication and Authorization

The NSSAAF as RADIUS or Diameter client of the NSS-AAA server, possibly through an AAA proxy.
The dialogue is the state machine of `DnAuth`, so that `established_needs_accept` holds for
slices too. The second security property is `unauthorized_cannot_revoke`: a server that the
local configuration does not allow for an S-NSSAI can neither revoke nor re-authenticate it.

Clause 17.2.3 says that an unauthorized RAR is answered with an ASA; see AMB-2956103.
-/

namespace FiveGLean.TS29561

open FiveGLean.Spec

/-! ## Who is involved -/

/-- The NSS-AAA server belongs to the home operator, or to a third party, in which case the
operator may put an AAA proxy in front of it. -/
structure NssAaa where
  thirdParty : Bool
  proxy : Bool
  deriving DecidableEq, Repr

@[req "REQ-29561-6-001" "REQ-29561-16.1.1-001" "REQ-29561-17.1.1-001"
  "REQ-29561-16.1.1-002"]
def NssAaa.valid (s : NssAaa) : Bool := !s.proxy || s.thirdParty

@[req "REQ-29561-17.1.1-002"]
theorem homeAaa_direct (s : NssAaa) (h : s.valid = true) (t : s.thirdParty = false) :
    s.proxy = false := by
  simp [NssAaa.valid, t] at h
  exact h

/-- The path of a message towards the NSS-AAA server. -/
def path (s : NssAaa) : List String :=
  if s.proxy then ["AAA-P", "NSS-AAA"] else ["NSS-AAA"]

/-! ## Authentication -/

/-- What the NSSAAF sends on `Nnssaaf_NSSAA_Authenticate`: a RADIUS Access-Request with EAP, or
a Diameter DER, with the GPSI and the network slice. -/
structure NssaaRequest where
  command : String
  gpsi : String
  snssai : Nat × Option Nat
  via : List String
  deriving DecidableEq, Repr

@[req "REQ-29561-16.1.2-005" "REQ-29561-16.2.1-001" "REQ-29561-16.2.1-002"
  "REQ-29561-16.1.2-004"]
def radiusNssaaRequest (s : NssAaa) (gpsi : String) (snssai : Nat × Option Nat) : NssaaRequest :=
  ⟨"Access-Request", gpsi, snssai, path s⟩

@[req "REQ-29561-17.1.2-005" "REQ-29561-17.1.2-006" "REQ-29561-17.2.1-001"
  "REQ-29561-17.2.1-011"]
def diameterNssaaRequest (s : NssAaa) (gpsi : String) (snssai : Nat × Option Nat) :
    NssaaRequest := ⟨"DER", gpsi, snssai, path s⟩

theorem request_via_proxy (s : NssAaa) (h : s.proxy = true) (g : String) (n : Nat × Option Nat) :
    (radiusNssaaRequest s g n).via = ["AAA-P", "NSS-AAA"] := by
  simp [radiusNssaaRequest, path, h]

/-- Standards of the two protocols: RADIUS with EAP (RFC 3579), Diameter EAP (RFC 4072). -/
@[req "REQ-29561-16.1.2-001" "REQ-29561-16.1.2-002" "REQ-29561-16.1.2-003"
  "REQ-29561-17.1.2-001"]
def nssaaRfcs : Protocol → List Nat
  | .radius => [2865, 3162, 4818, 3579, 5216, 5281]
  | .diameter => [7155, 4072, 5216, 5281]

@[req "REQ-29561-17.1.2-002" "REQ-29561-17.1.2-003"]
theorem eap_methods (p : Protocol) : 5216 ∈ nssaaRfcs p ∧ 5281 ∈ nssaaRfcs p := by
  cases p <;> decide

/-- The server answers the first request with a challenge (RADIUS) or a DEA (Diameter), and may
run several EAP rounds before the final answer. -/
@[req "REQ-29561-16.2.1-003" "REQ-29561-16.2.1-004" "REQ-29561-17.2.1-002"
  "REQ-29561-17.2.1-003"]
def nssAaaAnswer (round needed : Nat) (ok : Bool) : Answer :=
  if round < max needed 1 then .challenge else if ok then .accept {} {} else .reject

theorem nssaa_first_answer (n : Nat) (ok : Bool) : nssAaaAnswer 0 n ok = .challenge := by
  unfold nssAaaAnswer
  rw [ite_eq_left (by omega)]

/-- The NSSAAF completes the procedure on acceptance and rejects it on a rejection, or without
any answer. -/
@[req "REQ-29561-16.1.2-006" "REQ-29561-16.1.2-007" "REQ-29561-17.1.2-007"
  "REQ-29561-17.1.2-008"]
theorem nssaa_outcome (n : Nat) (d : AuthzData) (a : IpSet) :
    step (.waitingAaa n) (.answer (.accept d a)) = (.established d a, [.completeAccess]) ∧
    step (.waitingAaa n) (.answer .reject) = (.rejected, [.rejectAccess]) ∧
    step (.waitingAaa n) .noResponse = (.rejected, [.rejectAccess]) := ⟨rfl, rfl, rfl⟩

/-- **Slice safety**: a slice is authorized only after the NSS-AAA server accepted it. -/
theorem slice_needs_accept (es : List Event) (d : AuthzData) (a : IpSet)
    (h : run .idle es = .established d a) : .answer (.accept d a) ∈ es :=
  established_needs_accept es d a h

/-- Re-authentication and re-authorization use the same exchange. -/
@[req "REQ-29561-16.2.1-005" "REQ-29561-16.2.1-006" "REQ-29561-17.2.1-004"
  "REQ-29561-17.2.1-005"]
def nssaaReauth (s : State) : State × List Action := reauthenticate s

/-- When the slice authentication is no longer required, the Diameter session is closed with
STR, answered with STA. -/
@[req "REQ-29561-17.2.1-006" "REQ-29561-17.2.1-007"]
def closeSession (stillRequired : Bool) : Option (String × String) :=
  if stillRequired then none else some ("STR", "STA")

/-- The AMF starts the procedure and may ask the UE for its EAP identity with a NAS command;
the UE answers in the NAS complete message, which the AMF forwards to the NSSAAF. -/
inductive NssaaStep where
  | trigger
  | eapIdentityRequest
  | eapIdentityResponse
  | nnssaafAuthenticate
  deriving DecidableEq, Repr

@[req "REQ-29561-16.2.1-007" "REQ-29561-17.2.1-008" "REQ-29561-17.2.1-009"
  "REQ-29561-17.2.1-010"]
def nssaaStart (askIdentity : Bool) : List NssaaStep :=
  if askIdentity then
    [.trigger, .eapIdentityRequest, .eapIdentityResponse, .nnssaafAuthenticate]
  else [.trigger, .nnssaafAuthenticate]

theorem nssaaStart_ends_at_nssaaf (b : Bool) :
    (nssaaStart b).getLast? = some .nnssaafAuthenticate := by
  cases b <;> rfl

/-! ## Requests of the NSS-AAA: revocation and re-authentication -/

/-- The NSS-AAA server addresses the local configuration allows for each S-NSSAI. -/
structure ServerConfig where
  allowed : List ((Nat × Option Nat) × Nat)
  deriving DecidableEq, Repr

def ServerConfig.authorized (c : ServerConfig) (snssai : Nat × Option Nat) (server : Nat) : Bool :=
  c.allowed.contains (snssai, server)

/-- What a revocation or re-authentication request leads to. -/
structure ServerOutcome where
  /-- The NSSAAF asks the UDM (`Nudm_UECM_GET`, by GPSI) for the AMF and notifies it. -/
  notifyAmf : Option String
  answer : String
  resultCode : Option Nat
  released : Bool
  deriving DecidableEq, Repr

/-- A RADIUS Disconnect-Request: the server is checked against the configuration; if allowed,
resources are released and the AMF notified, else the request is refused. -/
@[req "REQ-29561-16.2.2-001" "REQ-29561-16.2.2-002" "REQ-29561-16.2.2-003"
  "REQ-29561-16.1.2-008"]
def onNssaaDisconnect (c : ServerConfig) (snssai : Nat × Option Nat) (server : Nat)
    (gpsi : String) (canRelease : Bool) : ServerOutcome :=
  if c.authorized snssai server && canRelease then
    ⟨some gpsi, "Disconnect-ACK", none, true⟩
  else ⟨none, "Disconnect-NAK", none, false⟩

/-- A Diameter ASR: the same check, with 5003 `DIAMETER_AUTHORIZATION_REJECTED` when the server
is not authorized. -/
@[req "REQ-29561-17.2.2-001" "REQ-29561-17.2.2-002" "REQ-29561-17.2.2-003"
  "REQ-29561-17.1.2-009"]
def onNssaaAbort (c : ServerConfig) (snssai : Nat × Option Nat) (server : Nat)
    (gpsi : String) : ServerOutcome :=
  if c.authorized snssai server then ⟨some gpsi, "ASA", none, true⟩
  else ⟨none, "ASA", some 5003, false⟩

/-- A Diameter RAR: checked the same way; when allowed, the AMF is notified and answered with
RAA. The text answers an unauthorized RAR with ASA (AMB-2956103). -/
@[req "REQ-29561-17.2.3-001" "REQ-29561-17.2.3-002" "REQ-29561-17.2.3-003"
  "REQ-29561-17.1.2-010"]
def onNssaaReauth (c : ServerConfig) (snssai : Nat × Option Nat) (server : Nat)
    (gpsi : String) : ServerOutcome :=
  if c.authorized snssai server then ⟨some gpsi, "RAA", none, false⟩
  else ⟨none, "ASA", some 5003, false⟩

/-- **An unauthorized server cannot revoke or re-authenticate**: nothing is released and no
AMF is told. -/
theorem unauthorized_cannot_revoke (c : ServerConfig) (n : Nat × Option Nat) (s : Nat)
    (g : String) (r : Bool) (h : c.authorized n s = false) :
    (onNssaaDisconnect c n s g r).released = false ∧ (onNssaaAbort c n s g).released = false ∧
    (onNssaaDisconnect c n s g r).notifyAmf = none ∧ (onNssaaAbort c n s g).notifyAmf = none ∧
    (onNssaaReauth c n s g).notifyAmf = none := by
  simp [onNssaaDisconnect, onNssaaAbort, onNssaaReauth, h]

/-- After the NSSAAF answered the notification, the AMF runs the authentication of clause
17.2.1 again. -/
@[req "REQ-29561-17.2.3-004"]
def afterNotify (o : ServerOutcome) (askIdentity : Bool) : List NssaaStep :=
  if o.notifyAmf.isSome then nssaaStart askIdentity else []

end FiveGLean.TS29561
