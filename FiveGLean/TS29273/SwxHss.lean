/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29273.Base

/-!
# TS 29.273 clause 8: the SWx reference point, HSS side

The HSS record of a non-3GPP user and the processing of the authentication request (MAR), of the
registration and profile requests (SAR), of the network initiated de-registration (RTR) and of the
restoration after a restart, with the invariant that the registered 3GPP AAA Server is replaced
only on an explicit failure indication.
-/

namespace FiveGLean.TS29273.Swx

open FiveGLean.Spec FiveGLean.TS29273

/-- Authentication methods of SWx. -/
inductive Method where
  | eapAka | eapAkaPrime
  deriving DecidableEq, Repr

/-- The user status of the HSS for non-3GPP access. -/
inductive Status where
  | registered | notRegistered
  deriving DecidableEq, Repr

/-- The PDN GW stored for an APN. -/
structure PgwBinding where
  apnContext : Nat
  pgw : String
  plmn : Option String
  deriving DecidableEq, Repr

/-- The subscription of a user. -/
structure Subscription where
  non3gpp : Bool
  allowedInEpc : Bool
  roamingAllowed : List String
  /-- Access types (RAT-Type values) the user may not use. -/
  barredRats : List Nat
  trustedBarred : Bool
  untrustedBarred : Bool
  /-- Context identifiers of the APN configurations. -/
  apns : List Nat
  wildcardApn : Bool
  staticPgw : Bool
  deriving DecidableEq, Repr

/-- The HSS record of a user. -/
structure HssUser where
  sub : Subscription
  aaaServer : Option String := none
  status : Status := .notRegistered
  bindings : List PgwBinding := []
  emergencyPgw : Option String := none
  deriving DecidableEq, Repr

/-! ## Authentication procedure (clause 8.1.2.1.2) -/

/-- A Multimedia-Auth-Request as the HSS sees it. -/
structure AuthRequest where
  origin : String
  visited : Option String
  rat : Nat
  /-- Trust-Relationship-Indicator: `true` for trusted. -/
  trust : Option Bool
  aaaFailure : Bool
  /-- AUTS after a synchronisation failure. -/
  auts : Option (List UInt8)
  method : Method
  items : Nat
  deriving DecidableEq, Repr

/-- What the HSS answers. -/
structure AuthAnswer where
  result : Result
  /-- The number of authentication vectors returned. -/
  vectors : Nat
  /-- The registered 3GPP AAA Server, returned on an identity-already-registered error. -/
  oldServer : Option String
  /-- Whether the HSS tries to tell the replaced server, reason NEW_SERVER_ASSIGNED. -/
  notifyOld : Option String
  deriving DecidableEq, Repr

def AuthAnswer.error (r : Result) : AuthAnswer := ⟨r, 0, none, none⟩

/-- The subscription checks of the HSS, in the order of the clause; the first failing one
determines the error. -/
def authError (s : Subscription) (q : AuthRequest) : Option Result :=
  if !(s.non3gpp && s.allowedInEpc) then some .noNon3gppSubscription
  else if q.visited.any (fun v => !s.roamingAllowed.contains v) then some .roamingNotAllowed
  else if s.barredRats.contains q.rat then some .ratTypeNotAllowed
  else if q.trust == some true && s.trustedBarred then some .trustedNotAllowed
  else if q.trust == some false && s.untrustedBarred then some .untrustedNotAllowed
  else none

/-- The HSS processing of an authentication request; `u` is `none` for an unknown user. -/
def mar (u : Option HssUser) (q : AuthRequest) : Option HssUser × AuthAnswer :=
  match u with
  | none => (none, .error .userUnknown)
  | some r =>
    match authError r.sub q with
    | some e => (some r, .error e)
    | none =>
      match r.aaaServer with
      | some old =>
        if old == q.origin then
          (some r, ⟨.success, q.items, none, none⟩)
        else if q.aaaFailure then
          (some { r with aaaServer := some q.origin },
            ⟨.success, q.items, none, some old⟩)
        else (some r, ⟨.identityAlreadyRegistered, 0, some old, none⟩)
      | none => (some { r with aaaServer := some q.origin }, ⟨.success, q.items, none, none⟩)

/-- An unknown user gets DIAMETER_ERROR_USER_UNKNOWN and no vectors. -/
@[req "REQ-29273-8.1.2.1.2-001" "REQ-29273-8.1.2.1.2-002" "REQ-29273-8.1.2.1.2-003"]
theorem mar_unknown (q : AuthRequest) : mar none q = (none, .error .userUnknown) := rfl

@[req "REQ-29273-8.1.2.1.2-004" "REQ-29273-8.1.2.1.2-005"
  "REQ-29273-8.1.2.1.2-023" "REQ-29273-8.1.2.1.2-024"]
theorem mar_no_subscription (r : HssUser) (q : AuthRequest)
    (h : r.sub.non3gpp = false ∨ r.sub.allowedInEpc = false) :
    mar (some r) q = (some r, .error .noNon3gppSubscription) := by
  have : authError r.sub q = some .noNon3gppSubscription := by
    rcases h with h | h <;> simp [authError, h]
  simp [mar, this]

@[req "REQ-29273-8.1.2.1.2-006" "REQ-29273-8.1.2.1.2-007"]
theorem mar_roaming (s : Subscription) (q : AuthRequest) (v : String)
    (h1 : s.non3gpp = true) (h2 : s.allowedInEpc = true) (hv : q.visited = some v)
    (h : s.roamingAllowed.contains v = false) :
    authError s q = some .roamingNotAllowed := by
  simp only [authError, h1, h2, hv, Bool.and_self, Bool.not_true, Bool.false_eq_true,
    ite_false, Option.any_some, h, Bool.not_false, ite_true]

@[req "REQ-29273-8.1.2.1.2-008" "REQ-29273-8.1.2.1.2-009"]
theorem authError_none_iff (s : Subscription) (q : AuthRequest) :
    authError s q = none ↔ s.non3gpp = true ∧ s.allowedInEpc = true ∧
      q.visited.any (fun v => !s.roamingAllowed.contains v) = false ∧
      s.barredRats.contains q.rat = false ∧ ¬ (q.trust = some true ∧ s.trustedBarred = true) ∧
      ¬ (q.trust = some false ∧ s.untrustedBarred = true) := by
  have e1 : (q.trust = some true ∧ s.trustedBarred = true) ↔
      (q.trust == some true && s.trustedBarred) = true := by simp
  have e2 : (q.trust = some false ∧ s.untrustedBarred = true) ↔
      (q.trust == some false && s.untrustedBarred) = true := by simp
  have e3 : ∀ P : Prop, (s.non3gpp = true ∧ s.allowedInEpc = true ∧ P) ↔
      ((s.non3gpp && s.allowedInEpc) = true ∧ P) := by
    intro P; simp [and_assoc]
  rw [e1, e2, e3]
  unfold authError
  generalize (s.non3gpp && s.allowedInEpc) = a
  generalize q.visited.any (fun v => !s.roamingAllowed.contains v) = b
  generalize s.barredRats.contains q.rat = c
  generalize (q.trust == some true && s.trustedBarred) = d
  generalize (q.trust == some false && s.untrustedBarred) = e
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> simp

/-- The subscription checks never yield success. -/
theorem authError_ne_success (s : Subscription) (q : AuthRequest) (e : Result)
    (h : authError s q = some e) : e ≠ .success := by
  unfold authError at h
  repeat' split at h
  all_goals first | (injection h with h; subst h; decide) | exact absurd h (by simp)

/-- A second 3GPP AAA Server is refused unless it reports the failure of the first one; then it
replaces it and the old one is to be told. -/
@[req "REQ-29273-8.1.2.1.2-010" "REQ-29273-8.1.2.1.2-011"
  "REQ-29273-8.1.2.1.2-012" "REQ-29273-8.1.2.1.2-013"]
theorem mar_replace (r : HssUser) (q : AuthRequest) (old : String)
    (ha : authError r.sub q = none) (hs : r.aaaServer = some old) (hne : old ≠ q.origin)
    (hf : q.aaaFailure = true) :
    mar (some r) q =
      (some { r with aaaServer := some q.origin }, ⟨.success, q.items, none, some old⟩) := by
  simp [mar, ha, hs, hf, hne]

@[req "REQ-29273-8.1.2.1.2-014" "REQ-29273-8.1.2.1.2-015"]
theorem mar_already_registered (r : HssUser) (q : AuthRequest) (old : String)
    (ha : authError r.sub q = none) (hs : r.aaaServer = some old) (hne : old ≠ q.origin)
    (hf : q.aaaFailure = false) :
    (mar (some r) q).2 = ⟨.identityAlreadyRegistered, 0, some old, none⟩ ∧
      (mar (some r) q).1 = some r := by
  simp [mar, ha, hs, hf, hne]

/-- Success returns at most the number of vectors requested, and stores the server name when
there was none. -/
@[req "REQ-29273-8.1.2.1.2-018" "REQ-29273-8.1.2.1.2-019"
  "REQ-29273-8.1.2.1.2-020" "REQ-29273-8.1.2.1.2-021"]
theorem mar_vectors_bounded (u : Option HssUser) (q : AuthRequest) :
    (mar u q).2.vectors ≤ q.items ∧
      ((mar u q).2.result = .success → (mar u q).2.vectors = q.items) := by
  unfold mar
  cases u with
  | none => simp [AuthAnswer.error]
  | some r =>
    simp only
    cases h : authError r.sub q with
    | some e =>
      have := authError_ne_success _ _ _ h
      simp [AuthAnswer.error, this]
    | none =>
      cases hs : r.aaaServer with
      | none => simp
      | some old =>
        simp only
        split <;> (try split) <;> simp

@[req "REQ-29273-8.1.2.1.2-022" "REQ-29273-8.1.2.1.2-025"]
theorem mar_stores_server (r : HssUser) (q : AuthRequest) (ha : authError r.sub q = none)
    (hs : r.aaaServer = none) :
    (mar (some r) q).1 = some { r with aaaServer := some q.origin } ∧
      (mar (some r) q).2.result = .success := by
  simp [mar, ha, hs]

/-- On a synchronisation failure the HSS resynchronises with AUTS before generating vectors; the
request type decides between that and a plain authentication. -/
inductive AuthKind where
  | resynchronisation | authentication
  deriving DecidableEq, Repr

def authKind (q : AuthRequest) : AuthKind :=
  if q.auts.isSome then .resynchronisation else .authentication

@[req "REQ-29273-8.1.2.1.2-016" "REQ-29273-8.1.2.1.2-017"]
theorem authKind_iff (q : AuthRequest) :
    authKind q = .resynchronisation ↔ q.auts.isSome = true := by
  unfold authKind
  split <;> simp_all

/-- The registered server is only changed by a failure indication. -/
theorem mar_keeps_server (r : HssUser) (q : AuthRequest) (old : String)
    (hs : r.aaaServer = some old) (hf : q.aaaFailure = false) (r' : HssUser)
    (h : (mar (some r) q).1 = some r') : r'.aaaServer = some old := by
  unfold mar at h
  simp only at h
  split at h
  · simp_all
  · simp only [hs, hf] at h
    split at h <;> simp_all

/-! ## Server assignment (clause 8.1.2.2.2.2) -/

/-- Server-Assignment-Type values used on SWx. -/
inductive Sat where
  | registration | userDeregistration | adminDeregistration | authFailure | authTimeout
  | userDataRequest | pgwUpdate | restoration | other (v : Nat)
  deriving DecidableEq, Repr

/-- The information of a PGW update. -/
structure PgwUpdate where
  apnContext : Option Nat
  pgw : String
  plmn : Option String
  emergency : Bool
  deriving DecidableEq, Repr

structure AssignRequest where
  origin : String
  sat : Sat
  pgw : Option PgwUpdate := none
  deriving DecidableEq, Repr

structure AssignAnswer where
  result : Result
  /-- Whether the user profile is returned. -/
  profile : Bool := false
  deriving DecidableEq, Repr

def AssignAnswer.error (r : Result) : AssignAnswer := ⟨r, false⟩

/-- Replace the binding of an APN context. -/
def setBinding (b : PgwBinding) (l : List PgwBinding) : List PgwBinding :=
  b :: l.filter (·.apnContext ≠ b.apnContext)

/-- The handling of a PGW_UPDATE of a registered user. -/
def pgwUpdate (r : HssUser) (u : PgwUpdate) : HssUser × AssignAnswer :=
  if u.emergency then ({ r with emergencyPgw := some u.pgw }, ⟨.success, false⟩)
  else if r.sub.staticPgw then (r, .error .unableToComply)
  else
    match u.apnContext with
    | none => (r, .error .unableToComply)
    | some c =>
      if r.sub.apns.contains c || r.sub.wildcardApn then
        ({ r with bindings := setBinding ⟨c, u.pgw, u.plmn⟩ r.bindings }, ⟨.success, false⟩)
      else (r, .error .unableToComply)

/-- De-registration: the server name is removed and the user is not registered; the stored PGW
bindings are kept. -/
def deregister (r : HssUser) : HssUser := { r with aaaServer := none, status := .notRegistered }

/-- The HSS processing of a server assignment request. -/
def sar (u : Option HssUser) (q : AssignRequest) : Option HssUser × AssignAnswer :=
  match u with
  | none => (none, .error .userUnknown)
  | some r =>
    if !(r.sub.non3gpp && r.sub.allowedInEpc) then (some r, .error .noNon3gppSubscription)
    else
      match r.aaaServer with
      | none => (some r, .error .unableToComply)
      | some s =>
        if s ≠ q.origin then (some r, .error .identityAlreadyRegistered)
        else if r.sub.apns = [] then
          (some (deregister r), .error .noNon3gppSubscription)
        else
          match q.sat with
          | .registration => (some { r with status := .registered }, ⟨.success, true⟩)
          | .userDeregistration | .adminDeregistration | .authFailure | .authTimeout =>
            (some (deregister r), ⟨.success, false⟩)
          | .userDataRequest => (some r, ⟨.success, true⟩)
          | .pgwUpdate =>
            if r.status = .registered then
              match q.pgw with
              | some p => (some (pgwUpdate r p).1, (pgwUpdate r p).2)
              | none => (some r, .error .unableToComply)
            else (some r, .error .identityNotRegistered)
          | _ => (some r, .error .unableToComply)

/-- An unknown user and a user without subscription are refused before anything else. -/
@[req "REQ-29273-8.1.2.2.2.2-001" "REQ-29273-8.1.2.2.2.2-002"
  "REQ-29273-8.1.2.2.2.2-003" "REQ-29273-8.1.2.2.2.2-004"]
theorem sar_unknown (q : AssignRequest) (r : HssUser) (h : r.sub.non3gpp = false) :
    sar none q = (none, .error .userUnknown) ∧
      sar (some r) q = (some r, .error .noNon3gppSubscription) := by
  refine ⟨rfl, ?_⟩
  simp [sar, h]

@[req "REQ-29273-8.1.2.2.2.2-005" "REQ-29273-8.1.2.2.2.2-006"
  "REQ-29273-8.1.2.2.2.2-007" "REQ-29273-8.1.2.2.2.2-009"]
theorem sar_server_check (r : HssUser) (q : AssignRequest)
    (hs : (r.sub.non3gpp && r.sub.allowedInEpc) = true) :
    (r.aaaServer = none → sar (some r) q = (some r, .error .unableToComply)) ∧
      (∀ s, r.aaaServer = some s → s ≠ q.origin →
        sar (some r) q = (some r, .error .identityAlreadyRegistered)) := by
  refine ⟨fun h => ?_, fun s h hne => ?_⟩
  · simp [sar, hs, h]
  · simp [sar, hs, h, hne]

/-- A registered server with no APN configuration loses the registration. -/
@[req "REQ-29273-8.1.2.2.2.2-008" "REQ-29273-8.1.2.2.2.2-010"]
theorem sar_no_apn (r : HssUser) (q : AssignRequest)
    (hs : (r.sub.non3gpp && r.sub.allowedInEpc) = true) (h : r.aaaServer = some q.origin)
    (hn : r.sub.apns = []) :
    sar (some r) q = (some (deregister r), .error .noNon3gppSubscription) := by
  simp [sar, hs, h, hn]

/-- The request is processed only from the registered server. -/
def Accepted (r : HssUser) (q : AssignRequest) : Prop :=
  (r.sub.non3gpp && r.sub.allowedInEpc) = true ∧ r.aaaServer = some q.origin ∧ r.sub.apns ≠ []

@[req "REQ-29273-8.1.2.2.2.2-011" "REQ-29273-8.1.2.2.2.2-020" "REQ-29273-8.1.2.2.2.2-025"]
theorem sar_registration (r : HssUser) (q : AssignRequest) (h : Accepted r q)
    (ht : q.sat = .registration) :
    sar (some r) q = (some { r with status := .registered }, ⟨.success, true⟩) := by
  obtain ⟨h1, h2, h3⟩ := h
  simp [sar, h1, h2, h3, ht]

/-- The wildcard APN authorisations are part of the returned profile with the specific APN
name. -/
def specificApnInfo (wildcard : Bool) (authorised : List (String × String)) :
    List (String × String) := if wildcard then authorised else []

@[req "REQ-29273-8.1.2.2.2.2-012"]
theorem specificApnInfo_wildcard (a : List (String × String)) :
    specificApnInfo true a = a ∧ specificApnInfo false a = [] := ⟨rfl, rfl⟩

/-- De-registration removes the server name and the registration but never the stored dynamic
PGW bindings. -/
@[req "REQ-29273-8.1.2.2.2.2-013" "REQ-29273-8.1.2.2.2.2-014"]
theorem sar_deregistration (r : HssUser) (q : AssignRequest) (h : Accepted r q)
    (ht : q.sat = .userDeregistration ∨ q.sat = .adminDeregistration ∨ q.sat = .authFailure ∨
      q.sat = .authTimeout) :
    ∃ r', sar (some r) q = (some r', ⟨.success, false⟩) ∧ r'.aaaServer = none ∧
      r'.status = .notRegistered ∧ r'.bindings = r.bindings := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨deregister r, ?_, rfl, rfl, rfl⟩
  rcases ht with ht | ht | ht | ht <;> simp [sar, h1, h2, h3, ht]

@[req "REQ-29273-8.1.2.2.2.2-015"]
theorem sar_userData (r : HssUser) (q : AssignRequest) (h : Accepted r q)
    (ht : q.sat = .userDataRequest) : sar (some r) q = (some r, ⟨.success, true⟩) := by
  obtain ⟨h1, h2, h3⟩ := h
  simp [sar, h1, h2, h3, ht]

/-- A PGW_UPDATE needs a registered user. -/
@[req "REQ-29273-8.1.2.2.2.2-016" "REQ-29273-8.1.2.2.2.2-023"]
theorem sar_pgw_not_registered (r : HssUser) (q : AssignRequest) (h : Accepted r q)
    (ht : q.sat = .pgwUpdate) (hr : r.status = .notRegistered) :
    sar (some r) q = (some r, .error .identityNotRegistered) := by
  obtain ⟨h1, h2, h3⟩ := h
  simp [sar, h1, h2, h3, ht, hr]

/-- An emergency PGW update stores the emergency PDN GW and leaves the APN bindings alone. -/
@[req "REQ-29273-8.1.2.2.2.2-017"]
theorem pgwUpdate_emergency (r : HssUser) (u : PgwUpdate) (h : u.emergency = true) :
    (pgwUpdate r u).1.emergencyPgw = some u.pgw ∧ (pgwUpdate r u).1.bindings = r.bindings := by
  simp [pgwUpdate, h]

/-- With a static PDN GW the stored PGW is neither updated nor deleted. -/
@[req "REQ-29273-8.1.2.2.2.2-018"]
theorem pgwUpdate_static (r : HssUser) (u : PgwUpdate) (h : u.emergency = false)
    (hs : r.sub.staticPgw = true) :
    pgwUpdate r u = (r, .error .unableToComply) := by
  simp [pgwUpdate, h, hs]

/-- A dynamic update is stored for an APN that is subscribed, or covered by the wildcard. -/
@[req "REQ-29273-8.1.2.2.2.2-019" "REQ-29273-8.1.2.2.2.2-021" "REQ-29273-8.1.2.2.2.2-022"]
theorem pgwUpdate_apn (r : HssUser) (u : PgwUpdate) (c : Nat) (h : u.emergency = false)
    (hs : r.sub.staticPgw = false) (hc : u.apnContext = some c) :
    pgwUpdate r u =
      if r.sub.apns.contains c || r.sub.wildcardApn then
        ({ r with bindings := setBinding ⟨c, u.pgw, u.plmn⟩ r.bindings }, ⟨.success, false⟩)
      else (r, .error .unableToComply) := by
  simp [pgwUpdate, h, hs, hc]

/-- Any other assignment type is an error and changes neither the registration nor the
profile. -/
@[req "REQ-29273-8.1.2.2.2.2-024"]
theorem sar_other (r : HssUser) (q : AssignRequest) (h : Accepted r q) (v : Nat)
    (ht : q.sat = .other v) : sar (some r) q = (some r, .error .unableToComply) := by
  obtain ⟨h1, h2, h3⟩ := h
  simp [sar, h1, h2, h3, ht]

/-- Only the registered server changes the record. -/
theorem sar_other_server_unchanged (r : HssUser) (q : AssignRequest) (s : String)
    (hs : r.aaaServer = some s) (hne : s ≠ q.origin) : (sar (some r) q).1 = some r := by
  unfold sar
  simp only
  split
  · rfl
  · simp [hs, hne]

/-! ## What the AAA Server does with the answer -/

/-- The APN data that the AAA Server holds for an authorised session. -/
structure ApnData where
  apn : String
  fromWildcard : Bool
  sessions : Nat
  deriving DecidableEq, Repr

/-- After a disconnection, data learnt from the wildcard APN is deleted when no session of the
UE uses it any longer. -/
def afterDisconnect (apn : String) (l : List ApnData) : List ApnData :=
  (l.map fun d => if d.apn = apn then { d with sessions := d.sessions - 1 } else d).filter
    fun d => !(d.fromWildcard && d.sessions == 0)

@[req "REQ-29273-8.1.2.2.2.2-026"]
theorem afterDisconnect_no_stale (apn : String) (l : List ApnData) :
    ∀ d ∈ afterDisconnect apn l, d.fromWildcard = true → d.sessions ≠ 0 := by
  intro d hd hw
  have := (List.mem_filter.mp hd).2
  simp [hw] at this
  exact this

/-- Where the PGW PLMN ID comes from when the PGW identity is an FQDN. -/
def pgwPlmnSource (identityIsFqdn : Bool) : Option String :=
  if identityIsFqdn then some "MIP-Home-Agent-Host in MIP6-Agent-Info" else none

@[req "REQ-29273-8.1.2.2.2.2-027"]
theorem pgwPlmnSource_fqdn :
    pgwPlmnSource true = some "MIP-Home-Agent-Host in MIP6-Agent-Info" := rfl

/-- In transparent single-connection mode, local policy may skip the PGW update for the
default APN. -/
def reportsPgw (transparentSingle defaultApn policySkips : Bool) : Bool :=
  !(transparentSingle && defaultApn && policySkips)

@[req "REQ-29273-8.1.2.2.2.2-028"]
theorem reportsPgw_skip (d p : Bool) :
    reportsPgw true d p = !(d && p) := by
  cases d <;> cases p <;> rfl

/-! ## Network initiated de-registration (clause 8.1.2.2.3) -/

/-- The reasons the HSS gives for de-registering, TS 29.229. -/
inductive Reason where
  | permanentTermination | newServerAssigned | serverChange | removeSCscf
  deriving DecidableEq, Repr

structure Deregistration where
  reason : Reason
  /-- The text meant for the user. -/
  message : Option String
  deriving DecidableEq, Repr

/-- The HSS de-registers: the identity is cleared and the status set, and the AAA Server is
told. -/
def hssDeregister (r : HssUser) (d : Deregistration) : HssUser × Option (String × Deregistration) :=
  (deregister r, r.aaaServer.map (·, d))

@[req "REQ-29273-8.1.2.2.3.2-001" "REQ-29273-8.1.2.2.3.2-002" "REQ-29273-8.1.2.2.3.2-003"]
theorem hssDeregister_clears (r : HssUser) (d : Deregistration) :
    (hssDeregister r d).1.aaaServer = none ∧ (hssDeregister r d).1.status = .notRegistered ∧
      (hssDeregister r d).2 = r.aaaServer.map (·, d) := ⟨rfl, rfl, rfl⟩

/-- The data of a user at the AAA Server. -/
structure AaaUser where
  profile : Option (List String) := none
  sessions : List Nat := []
  deriving DecidableEq, Repr

/-- The AAA Server's handling of a de-registration request: the data and sessions are removed;
it starts its own de-registration towards the user unless the reason is that another server was
assigned. -/
def aaaOnDeregistration (u : AaaUser) (d : Deregistration) : AaaUser × List Nat :=
  ({}, if d.reason = .newServerAssigned then [] else u.sessions)

@[req "REQ-29273-8.1.2.2.3.2-004" "REQ-29273-8.1.2.2.3.2-005" "REQ-29273-8.1.2.2.3.2-006"]
theorem aaaOnDeregistration_spec (u : AaaUser) (d : Deregistration) :
    (aaaOnDeregistration u d).1.profile = none ∧ (aaaOnDeregistration u d).1.sessions = [] ∧
      (d.reason = .newServerAssigned → (aaaOnDeregistration u d).2 = []) ∧
      (d.reason ≠ .newServerAssigned → (aaaOnDeregistration u d).2 = u.sessions) := by
  refine ⟨rfl, rfl, fun h => ?_, fun h => ?_⟩ <;> simp [aaaOnDeregistration, h]

end FiveGLean.TS29273.Swx
