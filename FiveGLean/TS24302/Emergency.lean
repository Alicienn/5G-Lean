/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24302.Tunnel
import FiveGLean.TS24302.Rejection

/-!
# TS 24.302 clauses 7.2.5, 7.2.6, 7.4.4 and 7.4.5: emergency sessions and equipment identity

The UE's choice of an ePDG for an emergency session and its IKE_AUTH request, the ePDG's
classification of the request and its acceptance of unauthenticated UEs, and the Mobile
Equipment Identity signalling over IKEv2.
-/

namespace FiveGLean.TS24302.Emergency

open FiveGLean.Spec FiveGLean.TS24302 FiveGLean.TS24302.Tunnel

/-! ## The UE (7.2.5) -/

/-- The UE's current tunnel, if any. -/
structure Current where
  epdg : String
  /-- The ePDG indicated EMERGENCY_SUPPORT. -/
  supportsEmergency : Bool
  sameCountry : Bool
  /-- It was selected by the emergency procedure of 7.2.1A. -/
  selectedForEmergency : Bool
  emergencyPdnActive : Bool
  deriving DecidableEq, Repr

/-- The UE's plan. -/
inductive Plan where
  /-- Already attached for emergency bearer services: no further tunnel. -/
  | alreadyAttached
  /-- A tunnel to the current ePDG. -/
  | reuse (epdg : String)
  /-- Disconnect the current tunnel, then select an ePDG that supports emergency services. -/
  | disconnectAndSelect
  | select
  | none_
  deriving DecidableEq, Repr

/-- The choice of an ePDG for an emergency session. -/
@[req "REQ-24302-7.2.5-001" "REQ-24302-7.2.5-002" "REQ-24302-7.2.5-003" "REQ-24302-7.2.5-016"]
def plan : Option Current → Plan
  | none => .select
  | some c =>
    if c.selectedForEmergency then .alreadyAttached
    else if c.emergencyPdnActive then .none_
    else if c.supportsEmergency && c.sameCountry then .reuse c.epdg
    else .disconnectAndSelect

/-- An ePDG that does not support emergency, or is in another country, is left. -/
@[req "REQ-24302-7.2.5-015"]
theorem already_attached_no_tunnel (c : Current) (h : c.selectedForEmergency = true) :
    plan (some c) = .alreadyAttached := by simp [plan, h]

theorem reuse_only_supported (c : Current) (e : String) (h : plan (some c) = .reuse e) :
    c.supportsEmergency = true ∧ c.sameCountry = true ∧ e = c.epdg := by
  unfold plan at h
  dsimp only at h
  repeat' split at h
  all_goals first | (injection h with h; subst h; simp_all) | cases h

/-- The IKE_AUTH request of an emergency session: "EMERGENCY" in capital letters, ID_FQDN, a
new session with empty address attributes, a handover with the previous addresses. -/
@[req "REQ-24302-7.2.5-004" "REQ-24302-7.2.5-005" "REQ-24302-7.2.5-006" "REQ-24302-7.2.5-007"]
def request (handover : Option HomeAddress) (nai : String) : Tunnel.Request :=
  { apn := none, emergency := true, wantsIp4 := true, wantsIp6 := false, handover := handover,
    preservation := true, from5gs := false, wantsDns := false, wantsPcscf := false,
    dsmipv6 := false, livenessSupport := false, nai := nai, rootCertificate := false,
    highPriority := false, mobike := false }

theorem request_idr (h : Option HomeAddress) (n : String) :
    (authRequest (request h n)).idr = some (idrType, "EMERGENCY") := rfl

@[req "REQ-24302-7.2.5-008" "REQ-24302-7.2.5-009" "REQ-24302-7.2.5-010"]
theorem handover_request_addresses (a : HomeAddress) (n : String) :
    (authRequest (request (some a) n)).cfg.ip4 = a.ipv4.map some ∧
      (authRequest (request (some a) n)).cfg.ip6 = a.ipv6Prefix.map some :=
  handover_carries_address _ a rfl rfl

/-- A new emergency session has a zero length IPv4 attribute. -/
theorem new_session_empty (n : String) : (authRequest (request none n)).cfg.ip4 = some none := rfl

/-- Without response to IKE_SA_INIT, or after "unauthenticated emergency not supported", the UE
picks another ePDG, excluding those that failed, and gives up if it finds none. -/
@[req "REQ-24302-7.2.5-011" "REQ-24302-7.2.5-012" "REQ-24302-7.2.5-013"]
def nextEpdg (failed available : List String) : Option String :=
  available.find? (!failed.contains ·)

theorem nextEpdg_new (f a : List String) (e : String) (h : nextEpdg f a = some e) :
    e ∈ a ∧ e ∉ f :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem all_failed_stops (f a : List String) (h : ∀ e ∈ a, e ∈ f) : nextEpdg f a = none := by
  rw [nextEpdg, List.find?_eq_none]
  intro e he
  simp [h e he]

/-- IMEI_NOT_ACCEPTED bars the PLMN until switch off or a UICC change. -/
@[req "REQ-24302-7.2.5-014"]
def onImeiNotAccepted (p : FiveGLean.TS23003.PlmnId) : List Restriction := [⟨.plmn p, none⟩]

theorem imei_refusal_lasts (p : FiveGLean.TS23003.PlmnId) (now : Nat) :
    allowed (afterLift (onImeiNotAccepted p) (.time now))
      ⟨none, p, none, none⟩ = false :=
  blocked_time _ ⟨.plmn p, none⟩ (by simp [onImeiNotAccepted]) rfl now _ (by simp [Scope.covers])

/-! ## The ePDG (7.4.4) -/

/-- What the CFG_REQUEST says, for "EMERGENCY". -/
inductive Kind where
  | newSession | handover | unclear
  deriving DecidableEq, Repr

/-- Zero length attributes are a new session, non-zero ones a handover. -/
@[req "REQ-24302-7.4.4-002" "REQ-24302-7.4.4-003" "REQ-24302-7.4.4-004"]
def classify (ip4 : Option (Option UInt32)) (ip6 : Option (Option UInt64)) : Kind :=
  match ip4, ip6 with
  | some (some _), _ => .handover
  | _, some (some _) => .handover
  | some none, _ => .newSession
  | _, some none => .newSession
  | none, none => .unclear

/-- The ePDG classifies the request of the UE as it was meant. -/
@[req "REQ-24302-7.4.4-001"]
theorem classify_new (n : String) :
    classify (authRequest (request none n)).cfg.ip4 (authRequest (request none n)).cfg.ip6 =
      .newSession := rfl

theorem classify_handover (a : UInt32) (n : String) :
    classify (authRequest (request (some ⟨some a, none⟩) n)).cfg.ip4
      (authRequest (request (some ⟨some a, none⟩) n)).cfg.ip6 = .handover := rfl

/-- The IDr of the response has no APN for an emergency session. -/
@[req "REQ-24302-7.4.4-005"]
def responseApn (emergency : Bool) (apn : String) : Option String :=
  if emergency then none else some apn

/-- The configuration of an ePDG and local regulation. -/
structure Policy where
  unauthenticatedSupported : Bool
  meiSupported : Bool
  localAllows : Bool
  deriving DecidableEq, Repr

/-- The identity of the UE. -/
inductive UeIdentity where
  /-- An IMSI that the AAA server does not know. -/
  | unknownImsi
  /-- No IMSI: the IMEI is the user identity. -/
  | imei
  deriving DecidableEq, Repr

/-- The ePDG's answer. -/
inductive Verdict where
  | requestImei
  | rejectUnauthenticatedEmergency
  | forwardToAaa
  | rejectImeiNotAccepted
  deriving DecidableEq, Repr

@[req "REQ-24302-7.4.4-006" "REQ-24302-7.4.4-007" "REQ-24302-7.4.4-008" "REQ-24302-7.4.4-010"]
def admit (p : Policy) : UeIdentity → Verdict
  | .unknownImsi =>
    if p.unauthenticatedSupported && p.meiSupported then .requestImei
    else .rejectUnauthenticatedEmergency
  | .imei =>
    if p.unauthenticatedSupported && p.localAllows then .forwardToAaa
    else .rejectImeiNotAccepted

/-- The AAA server then answers USER_UNKNOWN: the ePDG rejects with IMEI_NOT_ACCEPTED. -/
@[req "REQ-24302-7.4.4-009"]
def afterAaa (userUnknown : Bool) : Option Rejection.Notify :=
  if userUnknown then some .imeiNotAccepted else none

/-- A forbidding policy never lets an unauthenticated emergency session through. -/
theorem forbidden_is_rejected (p : Policy) (h : p.unauthenticatedSupported = false) (i : UeIdentity) :
    admit p i = .rejectUnauthenticatedEmergency ∨ admit p i = .rejectImeiNotAccepted := by
  cases i <;> simp [admit, h]

/-! ## Mobile equipment identity (7.2.6 and 7.4.5) -/

/-- The DEVICE_IDENTITY Notify payload: the type and the value, empty in a request. -/
structure DeviceIdentity where
  imeisv : Bool
  value : Option String
  deriving DecidableEq, Repr

/-- The ePDG may ask with an empty value, in the first IKE_AUTH response or later in an
INFORMATIONAL request. -/
inductive Asking where
  | ikeAuthResponse | informationalRequest
  deriving DecidableEq, Repr

@[req "REQ-24302-7.4.5-001" "REQ-24302-7.4.5-002" "REQ-24302-7.4.5-003"]
def ask (imeisv : Bool) (_how : Asking) : DeviceIdentity := ⟨imeisv, none⟩

/-- The UE answers with its IMEISV if it has one, else its IMEI, in a new IKE_AUTH request or
an INFORMATIONAL response according to how it was asked. -/
@[req "REQ-24302-7.2.6-001" "REQ-24302-7.2.6-002" "REQ-24302-7.2.6-003" "REQ-24302-7.2.6-004"]
def answer (imei imeisv : Option String) : Option DeviceIdentity :=
  (imeisv.map fun v => ⟨true, some v⟩).or (imei.map fun v => ⟨false, some v⟩)

@[req "REQ-24302-7.2.6-005" "REQ-24302-7.2.6-006" "REQ-24302-7.2.6-007"]
theorem answer_type (i s : Option String) (d : DeviceIdentity) (h : answer i s = some d) :
    (d.imeisv = true ↔ s.isSome = true) := by
  unfold answer at h
  cases s <;> cases i <;> simp at h <;> subst h <;> simp

/-- A received identity with a value is forwarded to the AAA server and the PDN GW. -/
@[req "REQ-24302-7.4.5-004"]
def forward (d : DeviceIdentity) : Option String := d.value

theorem request_has_nothing_to_forward (b : Bool) (a : Asking) : forward (ask b a) = none := rfl

end FiveGLean.TS24302.Emergency
