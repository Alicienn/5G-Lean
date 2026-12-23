/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24302.Common

/-!
# TS 24.302 clauses 6.4.2.6 and 6.4.2.7: the UE on a trusted WLAN

Single and multi-connection mode (SCM, MCM): the connection mode negotiated in
EAP-Request/AKA'-Challenge, the request of the UE, the reaction to a failure cause with its
back-off timers, emergency sessions, and the equipment identity.
-/

namespace FiveGLean.TS24302.Twan

open FiveGLean.Spec FiveGLean.TS24302
open FiveGLean.TS23003 (PlmnId)

/-! ## Negotiated connection mode (6.4.2.6) -/

/-- CONNECTION_MODE_CAPABILITY of the network. -/
structure Capability where
  tscm : Bool
  scm : Bool
  mcm : Bool
  emergency : Bool
  /-- A SUPPORTED_WLCP_TRANSPORTS item has a transport the UE also supports. -/
  commonWlcpTransport : Bool
  deriving DecidableEq, Repr

/-- What the UE supports and asks for. -/
structure UeRequest where
  scm : Bool
  mcm : Bool
  wantsScm : Bool
  wantsMcm : Bool
  willingTscm : Bool
  emergency : Bool
  deriving DecidableEq, Repr

/-- What the UE does in EAP-Response/AKA'-Challenge or instead of it. -/
inductive Choice where
  | scmRequest | mcmRequest | actAsTscm | clientError
  deriving DecidableEq, Repr

/-- SCM or MCM can be used when the network offers it, the UE asks for it, and, for an
emergency request, emergency services are offered (and, for MCM, a common WLCP transport). -/
def scmUsable (u : UeRequest) (c : Capability) : Bool :=
  u.scm && u.wantsScm && c.scm && (!u.emergency || c.emergency)

def mcmUsable (u : UeRequest) (c : Capability) : Bool :=
  u.mcm && u.wantsMcm && c.mcm && (!u.emergency || c.emergency) && c.commonWlcpTransport

/-- The behaviour on a challenge; `none` is a challenge without AT_TWAN_CONN_MODE. When only
TSCM is left, the UE uses it only for a non-emergency request it is willing to make; otherwise
it sends EAP-Response/AKA'-Client-Error. -/
@[req "REQ-24302-6.4.2.6.4-001" "REQ-24302-6.4.2.6.4-002" "REQ-24302-6.4.2.6.4-003"]
def onChallenge (u : UeRequest) (c : Option Capability) : Choice :=
  let fallback : Choice := if !u.emergency && u.willingTscm then .actAsTscm else .clientError
  match c with
  | none => fallback
  | some c =>
    if u.emergency && !c.emergency then .clientError
    else if scmUsable u c then .scmRequest
    else if mcmUsable u c then .mcmRequest
    else fallback

/-- An emergency request never falls back to TSCM. -/
theorem emergency_never_tscm (u : UeRequest) (c : Option Capability) (h : u.emergency = true) :
    onChallenge u c ≠ .actAsTscm := by
  unfold onChallenge
  cases c with
  | none => simp [h]
  | some c =>
    simp only [h, Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false]
    repeat' split
    all_goals simp

/-- SCM or MCM is only requested from a network that offers it. -/
theorem request_only_offered (u : UeRequest) (c : Option Capability) :
    (onChallenge u c = .scmRequest → ∃ k, c = some k ∧ k.scm = true) ∧
      (onChallenge u c = .mcmRequest → ∃ k, c = some k ∧ k.mcm = true) := by
  cases c with
  | none =>
    unfold onChallenge
    refine ⟨fun h => ?_, fun h => ?_⟩ <;> dsimp only at h <;> split at h <;> cases h
  | some k =>
    unfold onChallenge scmUsable mcmUsable
    refine ⟨fun h => ⟨k, rfl, ?_⟩, fun h => ⟨k, rfl, ?_⟩⟩ <;> dsimp only at h <;>
      (repeat' split at h) <;> simp_all

/-! ## The request (6.4.2.6.2, 6.4.2.6.3) -/

/-- Connectivity requested. -/
inductive Connectivity where
  | pdn | nswo
  deriving DecidableEq, Repr

/-- ATTACHMENT_TYPE. -/
inductive Attachment where
  | initial | handover | emergencyAttach | emergencyHandover
  deriving DecidableEq, Repr

def Attachment.isEmergency : Attachment → Bool
  | .emergencyAttach | .emergencyHandover => true
  | _ => false

def Attachment.isHandover : Attachment → Bool
  | .handover | .emergencyHandover => true
  | _ => false

/-- What the UE wants to connect. -/
structure Wish where
  connectivity : Connectivity
  attach : Attachment
  /-- `none` for the default APN. -/
  apn : Option String
  requestedPdnType : Nat
  /-- The PDN type of the connection to hand over. -/
  handedOverPdnType : Nat
  pco : Option (List UInt8)
  deriving DecidableEq, Repr

/-- The SCM_REQUEST message of AT_TWAN_CONN_MODE and the AT_RESULT_IND flag. -/
structure ScmRequest where
  connectivity : Connectivity
  attach : Option Attachment
  apn : Option String
  pdnType : Option Nat
  pco : Option (List UInt8)
  resultInd : Bool
  deriving DecidableEq, Repr

/-- The items of an SCM_REQUEST: for a PDN connection the attach type, the APN (other than
the default one, not for emergency), the PDN type (requested, or of the connection handed over)
and the PCO; with AT_RESULT_IND. -/
@[req "REQ-24302-6.4.2.6.2-001" "REQ-24302-6.4.2.6.2-003" "REQ-24302-6.4.2.6.2-004"]
def scmRequest (w : Wish) : ScmRequest :=
  match w.connectivity with
  | .nswo => ⟨.nswo, none, none, none, none, false⟩
  | .pdn =>
    ⟨.pdn, some w.attach,
      if w.attach.isEmergency then none else w.apn,
      some (if w.attach.isHandover then w.handedOverPdnType else w.requestedPdnType),
      w.pco, true⟩

/-- An NSWO request carries no PDN items; an emergency request names no APN. -/
@[req "REQ-24302-6.4.2.6.2-039" "REQ-24302-6.4.2.6.2-040"]
theorem nswo_no_pdn_items (w : Wish) (h : w.connectivity = .nswo) :
    (scmRequest w).attach = none ∧ (scmRequest w).pdnType = none := by
  simp [scmRequest, h]

theorem emergency_no_apn (w : Wish) (h : w.attach.isEmergency = true) :
    (scmRequest w).apn = none := by
  cases hw : w.connectivity <;> simp [scmRequest, hw, h]

/-- The MCM_REQUEST items: the attach type only for emergency, AT_RESULT_IND always. -/
structure McmRequest where
  attach : Option Attachment
  resultInd : Bool
  deriving DecidableEq, Repr

@[req "REQ-24302-6.4.2.6.3-001" "REQ-24302-6.4.2.6.3-002" "REQ-24302-6.4.2.6.3-003"
  "REQ-24302-6.4.2.6.3-004"]
def mcmRequest (w : Wish) : McmRequest :=
  ⟨if w.attach.isEmergency then some w.attach else none, true⟩

theorem mcm_attach_iff_emergency (w : Wish) :
    (mcmRequest w).attach.isSome = w.attach.isEmergency := by
  unfold mcmRequest
  dsimp only
  cases h : w.attach.isEmergency <;> simp

/-! ## A successful response -/

/-- The items of an SCM_RESPONSE of success. -/
structure ScmResponse where
  connectivity : Connectivity
  apn : Option String
  pdnType : Nat
  pco : Option (List UInt8)
  ipv4 : Option UInt32
  ipv6Iid : Option UInt64
  twagMac : Option (List UInt8)
  deriving DecidableEq, Repr

/-- What the UE takes from the response. -/
structure ScmOutcome where
  apn : Option String
  pdnType : Nat
  pco : Option (List UInt8)
  ipv4 : Option UInt32
  ipv6LinkLocal : Option (UInt64 × UInt64)
  twagMac : Option (List UInt8)
  deriving DecidableEq, Repr

/-- The IPv6 link local address built from the interface identifier. -/
def linkLocal (iid : UInt64) : UInt64 × UInt64 := (0xFE80000000000000, iid)

/-- For an authorized PDN connection: the APN (initial and handover attach), PDN type, PCO,
addresses and TWAG MAC address, the latter used to encapsulate user plane packets. -/
@[req "REQ-24302-6.4.2.6.2-005" "REQ-24302-6.4.2.6.2-006" "REQ-24302-6.4.2.6.2-007"
  "REQ-24302-6.4.2.6.2-008"]
def onScmSuccess (a : Attachment) (r : ScmResponse) : Option ScmOutcome :=
  match r.connectivity with
  | .nswo => none
  | .pdn => some ⟨if a.isEmergency then none else r.apn, r.pdnType, r.pco, r.ipv4,
      r.ipv6Iid.map linkLocal, r.twagMac⟩

@[req "REQ-24302-6.4.2.6.2-009" "REQ-24302-6.4.2.6.2-010" "REQ-24302-6.4.2.6.2-011"]
theorem onScmSuccess_addresses (a : Attachment) (r : ScmResponse) (o : ScmOutcome)
    (h : onScmSuccess a r = some o) :
    o.ipv4 = r.ipv4 ∧ o.ipv6LinkLocal = r.ipv6Iid.map linkLocal ∧ o.twagMac = r.twagMac := by
  unfold onScmSuccess at h
  split at h
  · cases h
  · injection h with h; subst h; exact ⟨rfl, rfl, rfl⟩

/-! ## A failed response (6.4.2.6.2 b and c) -/

/-- The causes of the ACCESS_CAUSE and CAUSE items the UE reacts to. -/
inductive Cause where
  | accessNotAllowed      -- #2
  | ratTypeNotAllowed     -- #3
  | illegalMe             -- #6
  | plmnNotAllowed        -- #11
  | insufficientResources -- #26
  | unknownApn            -- #27
  | networkFailure        -- #38
  deriving DecidableEq, Repr

/-- The context of the attempt that failed. -/
structure Failed where
  wlan : String
  plmn : PlmnId
  apn : String
  attach : Attachment
  now : Nat
  deriving DecidableEq, Repr

def Failed.initialOrHandover (f : Failed) : Bool :=
  f.attach == .initial || f.attach == .handover

/-- The expiry of a timer started now; a UE without a value starts an implementation specific
back-off timer. -/
def expiry (f : Failed) (seconds : Nat) : Option Nat := some (f.now + seconds)

/-- The restrictions that follow the cause. `tw1` is the Tw1 item, `backoff` the
implementation specific back-off timer in seconds. -/
@[req "REQ-24302-6.4.2.6.2-013" "REQ-24302-6.4.2.6.2-014" "REQ-24302-6.4.2.6.2-015"
  "REQ-24302-6.4.2.6.2-016"]
def restrictions (f : Failed) (tw1 : Option TimerValue) (backoff : Option Nat) :
    Cause → List Restriction
  | .accessNotAllowed | .ratTypeNotAllowed =>
    if f.initialOrHandover then [⟨.anyWlan, none⟩] else []
  | .plmnNotAllowed => [⟨.plmn f.plmn, none⟩]
  | .illegalMe => [⟨.plmn f.plmn, none⟩]
  | .insufficientResources => match tw1 with
    | some (.seconds s) => [⟨.apn f.apn, expiry f s⟩]
    | some .deactivated => [⟨.apn f.apn, none⟩]
    | some .zero | none => []
  | .networkFailure =>
    if f.initialOrHandover then match tw1 with
      | some (.seconds s) => [⟨.all, expiry f s⟩]
      | some .deactivated => [⟨.all, none⟩]
      | some .zero => []
      | none => [⟨.all, expiry f (backoff.getD 0)⟩]
    else []
  | .unknownApn =>
    if f.initialOrHandover then match tw1 with
      | some (.seconds s) => [⟨.plmnApn f.plmn f.apn, expiry f s⟩]
      | some .deactivated => [⟨.plmnApn f.plmn f.apn, none⟩]
      | some .zero => []
      | none => [⟨.wlanPlmnApn f.wlan f.plmn f.apn, backoff.map (f.now + ·)⟩]
    else []

/-- "Non-3GPP access to EPC not allowed" and "RAT type not allowed" block every WLAN until
switch off or USIM removal. -/
theorem barred_until_reset (f : Failed) (c : Cause) (t : Option TimerValue) (b : Option Nat)
    (h : c = .accessNotAllowed ∨ c = .ratTypeNotAllowed) (hf : f.initialOrHandover = true)
    (a : Attempt) (ha : a.wlan.isSome = true) (now : Nat) :
    allowed (afterLift (restrictions f t b c) (.time now)) a = false := by
  refine blocked_time _ ⟨.anyWlan, none⟩ ?_ rfl now a ha
  rcases h with rfl | rfl <;> simp [restrictions, hf]

/-- With a Tw1 value of zero the UE may try again. -/
@[req "REQ-24302-6.4.2.6.2-019" "REQ-24302-6.4.2.6.2-022" "REQ-24302-6.4.2.6.2-031"
  "REQ-24302-6.4.2.6.2-036"]
theorem zero_allows_retry (f : Failed) (b : Option Nat) (c : Cause)
    (h : c = .insufficientResources ∨ c = .networkFailure ∨ c = .unknownApn) :
    restrictions f (some .zero) b c = [] := by
  rcases h with rfl | rfl | rfl <;> simp [restrictions]

/-- A deactivated timer blocks until switch off or USIM removal. -/
@[req "REQ-24302-6.4.2.6.2-021" "REQ-24302-6.4.2.6.2-030" "REQ-24302-6.4.2.6.2-035"]
theorem deactivated_no_expiry (f : Failed) (b : Option Nat) (c : Cause)
    (h : c = .insufficientResources ∨ c = .networkFailure ∨ c = .unknownApn)
    (r : Restriction) (hr : r ∈ restrictions f (some .deactivated) b c) : r.until_ = none := by
  rcases h with rfl | rfl | rfl <;> simp only [restrictions] at hr <;>
    (repeat' split at hr) <;> simp_all

/-- A running value blocks the matching attempts until it expires. -/
@[req "REQ-24302-6.4.2.6.2-020" "REQ-24302-6.4.2.6.2-029" "REQ-24302-6.4.2.6.2-034"]
theorem running_blocks (f : Failed) (b : Option Nat) (s : Nat) (a : Attempt) (now : Nat)
    (hn : now < f.now + s) (ha : a.apn = some f.apn) :
    allowed (afterLift (restrictions f (some (.seconds s)) b .insufficientResources)
      (.time now)) a = false := by
  have hle : ¬ f.now + s ≤ now := by omega
  simp [restrictions, expiry, afterLift, Restriction.liftedBy, allowed, Scope.covers, hle, ha]

/-- Without Tw1 an insufficient resources failure leaves the UE free to try again; a network
failure starts an implementation specific timer; an unknown APN without back-off timer
blocks until reset. -/
@[req "REQ-24302-6.4.2.6.2-027" "REQ-24302-6.4.2.6.2-032" "REQ-24302-6.4.2.6.2-037"
  "REQ-24302-6.4.2.6.2-038"]
theorem without_tw1 (f : Failed) (hf : f.initialOrHandover = true) (b : Nat) :
    restrictions f none (some b) .insufficientResources = [] ∧
      restrictions f none (some b) .networkFailure = [⟨.all, some (f.now + b)⟩] ∧
      restrictions f none none .unknownApn = [⟨.wlanPlmnApn f.wlan f.plmn f.apn, none⟩] := by
  simp [restrictions, hf, expiry]

/-- Whatever the cause, switching off or removing the UICC lifts the restrictions. -/
theorem reset_lifts (f : Failed) (t : Option TimerValue) (b : Option Nat) (c : Cause) :
    afterLift (restrictions f t b c) .switchOff = [] ∧
      afterLift (restrictions f t b c) .uiccRemoval = [] :=
  ⟨afterLift_switchOff _, afterLift_uicc _⟩

/-! ## Timer Tw1 across a disabled WLAN radio -/

/-- On enabling the radio again: `t1` is the time that remained and `t` the time since it
was disabled, `none` when the UE cannot determine it. The result is the value the timer is
restarted with, or `none` when it need not be restarted. -/
@[req "REQ-24302-6.4.2.6.2-023" "REQ-24302-6.4.2.6.2-024" "REQ-24302-6.4.2.6.2-025"
  "REQ-24302-6.4.2.6.2-026"]
def restartTw1 (t1 : Nat) (t : Option Nat) : Option Nat :=
  match t with
  | some t => if t < t1 then some (t1 - t) else none
  | none => some t1

@[req "REQ-24302-6.4.2.6.2-041"]
theorem restart_expired (t1 t : Nat) (h : t1 ≤ t) : restartTw1 t1 (some t) = none := by
  simp [restartTw1, Nat.not_lt.2 h]

/-- The restart keeps the absolute expiry time of the timer. -/
theorem restart_keeps_expiry (start t1 t : Nat) (h : t < t1) :
    (restartTw1 t1 (some t)).map (fun v => start + t + v) = some (start + t1) := by
  simp [restartTw1, h]
  omega

/-! ## Emergency sessions on trusted WLAN (6.4.2.6.2A, 6.4.2.6.3A) -/

/-- The UE's state when it needs an emergency session. -/
structure EmergencyContext where
  activePdn : Bool
  /-- Connected to a TWAN that supports emergency services. -/
  twanSupportsEmergency : Bool
  usesMcm : Bool
  deriving DecidableEq, Repr

/-- The steps the UE takes. -/
inductive EmergencyStep where
  | detach | initialAttach | pdnConnectivity | selectEmergencyWlan
  deriving DecidableEq, Repr

/-- SCM: detach first when a PDN connection is active, then initial attach. MCM: add a PDN
connection when the TWAN supports emergency, otherwise detach and reselect a WLAN. -/
@[req "REQ-24302-6.4.2.6.2A-001" "REQ-24302-6.4.2.6.2A-002" "REQ-24302-6.4.2.6.2A-003"
  "REQ-24302-6.4.2.6.3A-001"]
def emergencyPlan (c : EmergencyContext) : List EmergencyStep :=
  if c.usesMcm then
    if c.activePdn then
      if c.twanSupportsEmergency then [.pdnConnectivity]
      else [.detach, .selectEmergencyWlan, .initialAttach]
    else [.initialAttach]
  else if c.activePdn then [.detach, .initialAttach]
  else [.initialAttach]

/-- The plan always ends in an attach or a new connection, detaching only when a connection is
active. -/
@[req "REQ-24302-6.4.2.6.3A-002" "REQ-24302-6.4.2.6.3A-003" "REQ-24302-6.4.2.6.3A-004"]
theorem emergencyPlan_shape (c : EmergencyContext) :
    (.detach ∈ emergencyPlan c → c.activePdn = true) ∧
      ((emergencyPlan c).getLast? = some .initialAttach ∨
        (emergencyPlan c).getLast? = some .pdnConnectivity) := by
  obtain ⟨a, b, m⟩ := c
  cases a <;> cases b <;> cases m <;> simp [emergencyPlan]

/-- The response to a challenge when an emergency attach is wanted: the attach type, or a
client error when the network offers no emergency services. -/
@[req "REQ-24302-6.4.2.6.2A-005" "REQ-24302-6.4.2.6.2A-006" "REQ-24302-6.4.2.6.3A-006"
  "REQ-24302-6.4.2.6.3A-007"]
def emergencyResponse (networkEmergency handover : Bool) : Option Attachment :=
  if networkEmergency then
    some (if handover then .emergencyHandover else .emergencyAttach)
  else none

theorem emergencyResponse_isEmergency (n h : Bool) (a : Attachment)
    (e : emergencyResponse n h = some a) : a.isEmergency = true := by
  unfold emergencyResponse at e
  split at e
  · injection e with e; subst e; cases h <;> rfl
  · cases e

/-- After the client error, or a failure notification for an emergency attach, the UE picks
another WLAN that supports emergency and attaches again. -/
@[req "REQ-24302-6.4.2.6.2A-007" "REQ-24302-6.4.2.6.2A-013" "REQ-24302-6.4.2.6.3A-008"
  "REQ-24302-6.4.2.6.3A-016"]
def afterEmergencyFailure (tried : List String) (emergencyWlans : List String) : Option String :=
  emergencyWlans.find? (!tried.contains ·)

theorem afterEmergencyFailure_new (tried ws : List String) (w : String)
    (h : afterEmergencyFailure tried ws = some w) : w ∉ tried ∧ w ∈ ws := by
  refine ⟨?_, List.mem_of_find?_eq_some h⟩
  have := List.find?_some h
  simpa using this

/-! ## Unauthenticated UE: the 3GPP-LimitedService exchange -/

/-- The unauthenticated emergency request with 3GPP-LimitedService. -/
structure LimitedRequest where
  attach : Attachment
  pdnType : Option Nat
  pco : Option (List UInt8)
  deriving DecidableEq, Repr

/-- The items of the SCM_REQUEST in EAP-Response/3GPP-LimitedService-Init-Info: an emergency
attach or handover, the PDN type and the PCO. -/
@[req "REQ-24302-6.4.2.6.2A-008" "REQ-24302-6.4.2.6.2A-009" "REQ-24302-6.4.2.6.2A-011"
  "REQ-24302-6.4.2.6.2A-012"]
def limitedScmRequest (handover : Bool) (pdnType : Nat) (pco : Option (List UInt8)) :
    LimitedRequest :=
  ⟨if handover then .emergencyHandover else .emergencyAttach, some pdnType, pco⟩

theorem limited_is_emergency (h : Bool) (p : Nat) (c : Option (List UInt8)) :
    (limitedScmRequest h p c).attach.isEmergency = true := by
  cases h <;> rfl

/-- The MCM version of the response needs a transport for WLCP both sides support. -/
@[req "REQ-24302-6.4.2.6.3A-009" "REQ-24302-6.4.2.6.3A-010" "REQ-24302-6.4.2.6.3A-011"
  "REQ-24302-6.4.2.6.3A-012"]
def limitedMcmPossible (supportedByNetwork supportedByUe : List Nat) : Bool :=
  supportedByNetwork.any (supportedByUe.contains ·)

theorem limitedMcm_iff (n u : List Nat) :
    limitedMcmPossible n u = true ↔ ∃ t ∈ n, t ∈ u := by
  simp [limitedMcmPossible, List.any_eq_true]

/-! ## Mobile equipment identity (6.4.2.7) -/

/-- The equipment identities the UE has. -/
structure Equipment where
  imei : Option String
  imeisv : Option String
  deriving DecidableEq, Repr

/-- The content of an AT_DEVICE_IDENTITY response: the identity type and value. -/
inductive DeviceIdentity where
  | imei (v : String)
  | imeisv (v : String)
  deriving DecidableEq, Repr

/-- IMEISV when available, else IMEI. The identity type says which. -/
@[req "REQ-24302-6.4.2.7-004" "REQ-24302-6.4.2.7-005" "REQ-24302-6.4.2.7-006"
  "REQ-24302-6.4.2.7-007"]
def deviceIdentity (e : Equipment) : Option DeviceIdentity :=
  (e.imeisv.map .imeisv).or (e.imei.map .imei)

theorem deviceIdentity_prefers_imeisv (i : Option String) (v : String) :
    deviceIdentity ⟨i, some v⟩ = some (.imeisv v) := rfl

/-- The attribute is answered in the challenge or in the limited service message, and goes
encrypted in AT_ENCR_DATA. -/
structure IdentityAttribute where
  value : DeviceIdentity
  encrypted : Bool
  deriving DecidableEq, Repr

/-- The request has an empty identity value field. -/
@[req "REQ-24302-6.4.2.7-001" "REQ-24302-6.4.2.7-002" "REQ-24302-6.4.2.7-003"
  "REQ-24302-6.4.2.7-008"]
def answerIdentityRequest (requestValueEmpty : Bool) (e : Equipment) : Option IdentityAttribute :=
  if requestValueEmpty then (deviceIdentity e).map fun v => ⟨v, true⟩ else none

theorem identity_always_encrypted (r : Bool) (e : Equipment) (a : IdentityAttribute)
    (h : answerIdentityRequest r e = some a) : a.encrypted = true := by
  unfold answerIdentityRequest at h
  split at h
  · obtain ⟨v, _, rfl⟩ := Option.map_eq_some_iff.1 h; rfl
  · cases h

end FiveGLean.TS24302.Twan
