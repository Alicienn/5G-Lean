/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29503.Common
import FiveGLean.TS29503.Protocol
import FiveGLean.TS29503.OpsUeau
import FiveGLean.TS29509.UeAuth
import FiveGLean.TS33501.Privacy
import FiveGLean.TS33501.SuciCompute

/-!
# TS 29.503 clauses 5.4 and 6.3.6: the `Nudm_UEAuthentication` service

An executable UDM/ARPF. It identifies the UE (SUPI, SUCI with the real SIDF of
TS 33.501, anonymous SUCI), authorizes it, selects the authentication method and
builds the authentication vector with the TS 33.501 derivations. The quintet
generator of the ARPF (the long-term key and MILENAGE or TUAK) is a parameter.
Confirmations are kept as `AuthEvent` resources, one per UE and serving network:
`Events.Unique` is preserved by every operation, and a vector is only ever returned
for a known and authorized subscriber (`vector_only_for_authorized`).
-/

namespace FiveGLean.TS29503.Ueau

open FiveGLean.Spec FiveGLean.TS29500 FiveGLean.TS29518.Api
open FiveGLean.TS29509 (AuthType)
open FiveGLean.TS33501 (Octets HeAv AvPrime EapKeys SuciFields udmHeAv udmAvPrime sidfDeconceal)
open FiveGLean.TS29571 (SupportedFeatures)

/-! ## Data types (clause 6.3.6) -/

/-- `AuthType`: the methods of the AUSF plus `NONE` (no EAP method signalled). -/
inductive Method where
  | method (a : AuthType)
  | none
  deriving DecidableEq, Repr

def Method.wire : Method → String
  | .method a => a.wire
  | .none => "NONE"

/-- How the UE is named in the request URI. -/
inductive UeIdentity where
  | supi (s : String)
  | suci (f : SuciFields)
  /-- A SUCI that conceals an anonymous SUPI; the realm may be missing. -/
  | anonymousSuci (realm : Option String)

/-- Whether the request URI carried a SUCI (anonymous ones included). -/
def UeIdentity.isSuci : UeIdentity → Bool
  | .supi _ => false
  | _ => true

/-- `ResynchronizationInfo`: the RAND and AUTS of a synchronisation failure. -/
structure Resync where
  rand : Octets
  auts : Octets
  deriving DecidableEq, Repr

/-- `AuthenticationInfoRequest`. The indicators default to false. -/
structure AuthInfoRequest where
  servingNetworkName : String
  resynchronizationInfo : Option Resync := Option.none
  ausfInstanceId : String
  /-- The CAG identifiers of the cell; absent when not sent. -/
  cellCagInfo : Option (List String) := Option.none
  n5gcInd : Bool := false
  nswoInd : Bool := false
  disasterRoamingInd : Bool := false
  aun3Ind : Bool := false
  supportedFeatures : Option SupportedFeatures := Option.none

/-- The authentication vector returned (`AuthenticationVector` alternatives). -/
inductive Vector where
  | heAka (av : HeAv)
  | eapAkaPrime (av : AvPrime)
  deriving DecidableEq

/-- `AuthenticationInfoResult`. -/
structure AuthInfoResult where
  authType : Method
  authenticationVector : Option Vector := Option.none
  supi : Option String := Option.none
  akmaInd : Bool := false
  authAaa : Bool := false
  routingId : Option String := Option.none
  pvsInfo : List String := []
  mskInd : Bool := false

/-- An error answer: status and application cause (`ProblemDetails`). -/
structure Failure where
  status : Nat
  cause : String
  deriving DecidableEq, Repr

abbrev Reply (α : Type) := Except Failure α

def rejected : Failure := ⟨403, "AUTHENTICATION_REJECTED"⟩
def userNotFound : Failure := ⟨404, "USER_NOT_FOUND"⟩

/-! ## The subscriber data and the ARPF -/

/-- The authentication subscription of one UE, read from the UDR. -/
structure AuthSub where
  supi : String
  method : Method
  barred : Bool := false
  /-- Serving networks in which access is allowed; `none` means no roaming restriction. -/
  allowedNetworks : Option (List String) := Option.none
  /-- CAG identifiers subscribed and acknowledged by the UE. -/
  allowedCags : List String := []
  cagOnly : Bool := false
  akmaNeeded : Bool := false
  /-- Primary authentication by an AAA server of a Credentials Holder. -/
  aaaAuth : Bool := false
  aun3NoHierarchy : Bool := false
  pvsInfo : List String := []
  routingIndicator : String := "0"
  /-- FN-RG: the W-AGF authentication is accepted for this subscriber. -/
  wagfAccepted : Bool := false
  /-- Non-Seamless WLAN Offload is allowed by the subscription data. -/
  nswoAllowed : Bool := true

/-- The quintet of the ARPF: RAND, AUTN, XRES, CK, IK. -/
structure Quintet where
  rand : Octets
  autn : Octets
  xres : Octets
  ck : Octets
  ik : Octets

/-- Why a SUCI cannot be de-concealed (the causes of Table 6.3.7.3-1). -/
inductive DeconcealError where
  | unsupportedScheme
  | invalidKeyId
  | invalidOutput
  deriving DecidableEq, Repr

def DeconcealError.failure : DeconcealError → Failure
  | .unsupportedScheme => ⟨501, "UNSUPPORTED_PROTECTION_SCHEME"⟩
  | .invalidKeyId => ⟨403, "INVALID_HN_PUBLIC_KEY_IDENTIFIER"⟩
  | .invalidOutput => ⟨403, "INVALID_SCHEME_OUTPUT"⟩

/-- The SIDF of the UDM: the private keys are indexed by the key identifier and
`supiOf` rebuilds the SUPI from the clear fields and the de-concealed bytes. -/
def sidf (keys : List (Nat × Octets)) (supiOf : SuciFields → Octets → Option String)
    (f : SuciFields) : Except DeconcealError String :=
  if 2 < f.scheme.val then .error .unsupportedScheme
  else
    let priv := if f.scheme.val = 0 then some [] else keys.lookup f.keyId.val
    match priv with
    | Option.none => .error .invalidKeyId
    | some k =>
      match sidfDeconceal f.scheme k f.schemeOutput with
      | Option.none => .error .invalidOutput
      | some bytes =>
        match supiOf f bytes with
        | Option.none => .error .invalidOutput
        | some s => .ok s

/-- A SUCI with a proprietary scheme is answered `UNSUPPORTED_PROTECTION_SCHEME`. -/
theorem sidf_unsupported (keys : List (Nat × Octets)) (supiOf : SuciFields → Octets → Option String)
    (f : SuciFields) (h : 2 < f.scheme.val) : sidf keys supiOf f = .error .unsupportedScheme := by
  simp [sidf, h]

/-- What the UDM knows: the subscriber data, the SIDF and the ARPF. -/
structure Env where
  subs : List AuthSub
  deconceal : SuciFields → Except DeconcealError String
  /-- The ARPF: a quintet for the UE, resynchronising the SQN from AUTS if given;
  `none` when AUTS does not verify. The last argument numbers the vectors of one
  request. -/
  arpf : String → Option Resync → Nat → Option Quintet
  eapKeys : EapKeys
  /-- The realms for which an anonymous SUCI is authorized. -/
  realmAllowed : String → Bool

def Env.find (e : Env) (supi : String) : Option AuthSub := e.subs.find? (·.supi == supi)

/-! ## Authorization and method selection (clause 5.4.2.2) -/

/-- The CAG check of a CAG cell. Without the cell CAG list the UDM does not assume
the UE is accessing from the PLMN, so it cannot stop the authentication of a UE
that is allowed through CAG cells only. -/
@[req "REQ-29503-5.4.2.2.2-006" "REQ-29503-6.3.6.2.2-001"]
def cagOk (s : AuthSub) : Option (List String) → Bool
  | Option.none => true
  | some cell => !s.cagOnly && cell.isEmpty || cell.any (s.allowedCags.contains ·)

theorem cag_absent_never_rejects (s : AuthSub) : cagOk s Option.none = true := rfl

/-- Roaming restrictions on the serving network of the request. -/
def roamingOk (s : AuthSub) (snn : String) : Bool :=
  match s.allowedNetworks with
  | Option.none => true
  | some nets => nets.contains snn

/-- The UE can be authenticated: not barred, roaming and CAG allow it, and NSWO
is allowed by the subscription when the request asks for it. -/
def authorized (s : AuthSub) (q : AuthInfoRequest) : Bool :=
  !s.barred && roamingOk s q.servingNetworkName && cagOk s q.cellCagInfo &&
    (!q.nswoInd || s.nswoAllowed)

/-- The method actually used. NSWO and AUN3 devices are authenticated with
EAP-AKA' (TS 33.501 clauses S.2 and 7B.7.1) and an N5GC device behind a cable RG
with an EAP method; a subscriber provisioned with another key generating EAP
method keeps it. -/
@[req "REQ-29503-5.4.2.1-001"]
def selectMethod (s : AuthSub) (q : AuthInfoRequest) : Method :=
  if q.nswoInd || q.aun3Ind then
    match s.method with
    | .method .fiveGAka => .method .eapAkaPrime
    | m => m
  else if q.n5gcInd then
    match s.method with
    | .method .fiveGAka => .method .eapTls
    | .none => .method .eapTls
    | m => m
  else s.method

theorem n5gc_is_eap (s : AuthSub) (q : AuthInfoRequest) (h : q.n5gcInd = true)
    (hn : q.nswoInd = false) (ha : q.aun3Ind = false) :
    selectMethod s q ≠ .method .fiveGAka ∧ selectMethod s q ≠ .none := by
  unfold selectMethod
  cases hm : s.method with
  | none => simp [h, hn, ha]
  | method a => cases a <;> simp [h, hn, ha]

/-- NSWO and AUN3 never use 5G AKA. -/
theorem wlan_not_5g_aka (s : AuthSub) (q : AuthInfoRequest)
    (h : q.nswoInd = true ∨ q.aun3Ind = true) : selectMethod s q ≠ .method .fiveGAka := by
  have h' : (q.nswoInd || q.aun3Ind) = true := by
    cases h with
    | inl h => simp [h]
    | inr h => simp [h]
  unfold selectMethod
  cases hm : s.method with
  | none => simp [h']
  | method a => cases a <;> simp [h']

/-- The result built for an authorized subscriber. `routing` is the routing
indicator of the SUCI, else the stored one. -/
@[req "REQ-29503-6.3.6.2.3-003" "REQ-29503-6.3.6.2.3-004" "REQ-29503-6.3.6.2.3-005" "REQ-29503-6.3.6.2.3-007"]
def resultFor (s : AuthSub) (m : Method) (v : Option Vector) (id : UeIdentity) (routing : String) :
    AuthInfoResult :=
  { authType := m, authenticationVector := v, supi := if id.isSuci then some s.supi else Option.none,
    akmaInd := s.akmaNeeded, authAaa := s.aaaAuth,
    routingId := if s.akmaNeeded then some routing else Option.none,
    pvsInfo := s.pvsInfo, mskInd := s.aun3NoHierarchy }

/-- The routing indicator of the SUCI, else of the subscription. -/
@[req "REQ-29503-6.3.6.2.3-006"]
def routingOf (s : AuthSub) : UeIdentity → String
  | .suci f => String.ofList f.routingIndicator.toChars
  | _ => s.routingIndicator

/-- The answer for an authorized subscriber. `authAaa` sends the AUSF to the AAA
server: no EAP method is signalled (`NONE`, NOTE 2 of Table 6.3.6.3.3-1) and no
vector is produced. A subscriber without a method, or with one that the ARPF
cannot serve, is `AUTHENTICATION_REJECTED`. -/
def authorizedResult (e : Env) (snnBytes : String → Octets) (s : AuthSub) (id : UeIdentity)
    (q : AuthInfoRequest) : Reply AuthInfoResult :=
  if s.aaaAuth then
    .ok (resultFor s .none Option.none id (routingOf s id))
  else
    match selectMethod s q with
    | .none => .error rejected
    | .method .fiveGAka =>
      match e.arpf s.supi q.resynchronizationInfo 0 with
      | Option.none => .error rejected
      | some x =>
        .ok (resultFor s (.method .fiveGAka)
          (some (.heAka (udmHeAv x.rand x.autn x.xres x.ck x.ik (snnBytes q.servingNetworkName))))
          id (routingOf s id))
    | .method .eapAkaPrime =>
      match e.arpf s.supi q.resynchronizationInfo 0 with
      | Option.none => .error rejected
      | some x =>
        match udmAvPrime e.eapKeys x.rand x.autn x.xres x.ck x.ik (snnBytes q.servingNetworkName) with
        | Option.none => .error rejected
        | some av => .ok (resultFor s (.method .eapAkaPrime) (some (.eapAkaPrime av)) id (routingOf s id))
    | .method m => .ok (resultFor s (.method m) Option.none id (routingOf s id))

/-- The SUPI of the request URI. -/
def resolve (e : Env) : UeIdentity → Reply String
  | .supi s => .ok s
  | .suci f =>
    match e.deconceal f with
    | .ok s => .ok s
    | .error d => .error d.failure
  | .anonymousSuci Option.none => .error rejected
  | .anonymousSuci (some realm) => .ok ("anonymous@" ++ realm)

/-- The `generate-auth-data` custom operation. An anonymous SUCI with an
authorized realm is answered with an anonymous SUPI and AAA authentication. -/
@[req "REQ-29503-5.4.2.2.2-001" "REQ-29503-5.4.2.2.2-004" "REQ-29503-5.4.2.2.2-005" "REQ-29503-5.4.2.2.2-007"]
def generateAuthData (e : Env) (snnBytes : String → Octets) (id : UeIdentity)
    (q : AuthInfoRequest) : Reply AuthInfoResult :=
  match resolve e id with
  | .error f => .error f
  | .ok supi =>
    match id with
    | .anonymousSuci realm =>
      if realm.all e.realmAllowed then
        .ok { authType := .none, authAaa := true, supi := some supi }
      else .error rejected
    | _ =>
      match e.find supi with
      | Option.none => .error userNotFound
      | some s => if authorized s q then authorizedResult e snnBytes s id q else .error rejected

/-- An unknown user is answered `404 USER_NOT_FOUND`. -/
theorem unknown_user (e : Env) (f : String → Octets) (s : String) (q : AuthInfoRequest)
    (h : e.find s = Option.none) : generateAuthData e f (.supi s) q = .error userNotFound := by
  simp [generateAuthData, resolve, h]

/-- A barred UE never gets an authentication vector. -/
theorem barred_rejected (e : Env) (f : String → Octets) (s : String) (q : AuthInfoRequest)
    (u : AuthSub) (hf : e.find s = some u) (hb : u.barred = true) :
    generateAuthData e f (.supi s) q = .error rejected := by
  simp [generateAuthData, resolve, hf, authorized, hb]

/-- The answer to a SUCI carries the SUPI, the answer to a SUPI does not. -/
@[req "REQ-29503-6.3.6.2.3-001" "REQ-29503-6.3.6.2.3-002"]
theorem resultFor_supi (s : AuthSub) (m : Method) (v : Option Vector) (id : UeIdentity)
    (r : String) : (resultFor s m v id r).supi.isSome = id.isSuci := by
  unfold resultFor
  cases id <;> simp [UeIdentity.isSuci]

/-- With `akmaInd` true the routing identifier is present. -/
theorem resultFor_routing (s : AuthSub) (m : Method) (v : Option Vector) (id : UeIdentity)
    (r : String) (h : (resultFor s m v id r).akmaInd = true) :
    (resultFor s m v id r).routingId = some r := by
  unfold resultFor at h ⊢
  simp_all

/-- What every successful answer for an authorized subscriber looks like: a vector
is present exactly for 5G AKA and EAP-AKA', it is of that kind, an EAP-AKA' one has
the AMF separation bit set, and AAA authentication signals no method. -/
theorem authorizedResult_shape (e : Env) (f : String → Octets) (s : AuthSub) (id : UeIdentity)
    (q : AuthInfoRequest) (r : AuthInfoResult) (h : authorizedResult e f s id q = .ok r) :
    (r.authAaa = true → r.authType = .none ∧ r.authenticationVector = Option.none) ∧
      (r.authAaa = false → r.authType ≠ .none) ∧
      (r.authenticationVector.isSome = true ↔
        r.authType = .method .fiveGAka ∨ r.authType = .method .eapAkaPrime) ∧
      (r.authenticationVector.isSome = true → r.authAaa = false) := by
  unfold authorizedResult at h
  split at h
  · rename_i ha
    cases h
    simp [resultFor, ha]
  · rename_i ha
    split at h
    · cases h
    · split at h
      · cases h
      · cases h
        simp [resultFor, ha]
    · split at h
      · cases h
      · split at h
        · cases h
        · cases h
          simp [resultFor, ha]
    · rename_i m h1 h2 _
      cases h
      refine ⟨by simp [resultFor, ha], by simp [resultFor], ?_, by simp [resultFor]⟩
      have n1 : m ≠ .fiveGAka := fun k => h1 (by rw [k])
      have n2 : m ≠ .eapAkaPrime := fun k => h2 (by rw [k])
      simp [resultFor, n1, n2]

/-- A vector is only returned for a subscriber that exists, is authorized for the
request and is not authenticated by an AAA server, whatever the identity used. -/
theorem vector_only_for_authorized (e : Env) (f : String → Octets) (id : UeIdentity)
    (q : AuthInfoRequest) (r : AuthInfoResult) (h : generateAuthData e f id q = .ok r)
    (hv : r.authenticationVector.isSome = true) :
    ∃ supi s, resolve e id = .ok supi ∧ e.find supi = some s ∧ authorized s q = true ∧
      s.aaaAuth = false := by
  unfold generateAuthData at h
  split at h
  · cases h
  · rename_i supi hr
    split at h
    · split at h
      · cases h
        cases hv
      · cases h
    · split at h
      · cases h
      · rename_i s hs
        split at h
        · rename_i hz
          refine ⟨supi, s, hr, hs, hz, ?_⟩
          cases ha : s.aaaAuth with
          | false => rfl
          | true =>
            simp only [authorizedResult, ha, ite_true, Except.ok.injEq] at h
            subst h
            cases hv
        · cases h

/-- A barred subscriber never gets a vector, with a SUPI or a SUCI. -/
theorem barred_never_vector (e : Env) (f : String → Octets) (id : UeIdentity)
    (q : AuthInfoRequest) (r : AuthInfoResult) (h : generateAuthData e f id q = .ok r)
    (supi : String) (u : AuthSub) (hr : resolve e id = .ok supi) (hf : e.find supi = some u)
    (hb : u.barred = true) : r.authenticationVector.isSome = false := by
  cases hv : r.authenticationVector.isSome with
  | false => rfl
  | true =>
    obtain ⟨supi', s, hr', hs, hz, _⟩ := vector_only_for_authorized e f id q r h hv
    rw [hr] at hr'
    cases hr'
    rw [hf] at hs
    cases hs
    simp [authorized, hb] at hz

/-- An EAP-AKA' answer is built from an ARPF vector with the AMF separation bit. -/
theorem eap_vector_separation (e : Env) (f : String → Octets) (s : AuthSub) (id : UeIdentity)
    (q : AuthInfoRequest) (r : AuthInfoResult) (h : authorizedResult e f s id q = .ok r)
    (hm : r.authType = .method .eapAkaPrime) :
    ∃ x, e.arpf s.supi q.resynchronizationInfo 0 = some x ∧ FiveGLean.TS33501.separationBit x.autn = true := by
  unfold authorizedResult at h
  split at h
  · cases h
    cases hm
  · split at h
    · cases h
    · split at h
      · cases h
      · cases h
        cases hm
    · split at h
      · cases h
      · rename_i x hx
        split at h
        · cases h
        · rename_i av hav
          exact ⟨x, hx, FiveGLean.TS33501.avPrime_separation_bit _ _ _ _ _ _ _ _ hav⟩
    · rename_i m _ h2 _
      cases h
      simp only [resultFor, Method.method.injEq] at hm
      exact absurd (by rw [hm]) h2

/-! ## What the AUSF does with the answer (clause 5.4.2.2.2) -/

/-- The AUSF keeps the authentication data for the confirmation. -/
@[req "REQ-29503-5.4.2.2.2-002"]
def ausfStores (he : HeAv) (snn supi : Octets) (fromSuci : Bool) :
    FiveGLean.TS33501.AusfPending :=
  (FiveGLean.TS33501.ausfChallenge he snn supi fromSuci).2

theorem ausfStores_kausf (he : HeAv) (snn supi : Octets) (b : Bool) :
    (ausfStores he snn supi b).kausf = he.kausf := rfl

/-- After a successful authentication the AUSF keeps K_AUSF with the SUPI if it
is configured to. -/
@[req "REQ-29503-5.4.2.2.2-003"]
def ausfPreserves (configured success : Bool) (p : FiveGLean.TS33501.AusfPending) :
    Option (Octets × Octets) :=
  if configured && success then some (p.supi, p.kausf) else Option.none

theorem preserved_after_success (p : FiveGLean.TS33501.AusfPending) :
    ausfPreserves true true p = some (p.supi, p.kausf) := rfl

/-- The AUSF authenticates through the AAA server exactly when the UDM asks. -/
def throughAaa (r : AuthInfoResult) : Bool := r.authAaa

/-! ## Authentication events (clauses 5.4.2.3 and 6.3.6.2.7) -/

/-- `AuthEvent`. -/
structure AuthEvent where
  nfInstanceId : String
  success : Bool
  timeStamp : Nat
  authType : Method
  servingNetworkName : String
  authRemovalInd : Bool := false
  nfSetId : Option String := Option.none
  resetIds : List String := []
  dataRestorationCallbackUri : Option String := Option.none
  udrRestartInd : Bool := false
  lastSynchronizationTime : Option Nat := Option.none
  nswoInd : Bool := false
  deriving DecidableEq, Repr

/-- A stored event resource `auth-events/{id}` of a UE. -/
structure EventRes where
  id : Nat
  supi : String
  event : AuthEvent
  deriving DecidableEq, Repr

structure Events where
  next : Nat := 0
  items : List EventRes := []

/-- One event per UE and serving network. -/
def sameKey (supi snn : String) (r : EventRes) : Bool :=
  r.supi == supi && r.event.servingNetworkName == snn

/-- `POST /{supi}/auth-events`: create the event, replacing an earlier one of the
same UE and serving network. The answer is `201 Created` with the resource URI
in `Location`; an unknown user is `404 USER_NOT_FOUND`. -/
@[req "REQ-29503-5.4.2.3.2-001" "REQ-29503-5.4.2.3.2-002" "REQ-29503-5.4.2.3.2-003"]
def confirm (e : Env) (root supi : String) (ev : AuthEvent) (s : Events) :
    Events × Reply (Nat × String) :=
  if (e.find supi).isNone then (s, .error userNotFound)
  else
    let r : EventRes := ⟨s.next, supi, ev⟩
    ({ next := s.next + 1,
       items := r :: s.items.filter (fun x => !sameKey supi ev.servingNetworkName x) },
      .ok (201, root ++ "/nudm-ueau/v1/" ++ supi ++ "/auth-events/" ++ toString s.next))

/-- After a confirmation there is exactly one event of the UE for that serving
network, the new one. -/
theorem confirm_unique (e : Env) (root supi : String) (ev : AuthEvent) (s : Events)
    (h : (e.find supi).isSome = true) :
    (confirm e root supi ev s).1.items.filter (sameKey supi ev.servingNetworkName) =
      [⟨s.next, supi, ev⟩] := by
  have hn : (e.find supi).isNone = false := by
    cases hf : e.find supi with
    | none => simp [hf] at h
    | some _ => rfl
  simp [confirm, hn, sameKey, List.filter_filter]

/-- `PUT /{supi}/auth-events/{id}` with `authRemovalInd`: the individual resource
is replaced completely; an unknown identifier is `404 DATA_NOT_FOUND`. The
replacement must ask for the removal and keep the serving network of the event,
which identifies it (AMB-2950306). -/
@[req "REQ-29503-5.4.2.3.3-001" "REQ-29503-5.4.2.3.3-002" "REQ-29503-5.4.2.3.3-003" "REQ-29503-5.4.2.3.3-004"]
def remove (supi : String) (id : Nat) (ev : AuthEvent) (s : Events) : Events × Reply Nat :=
  let target (r : EventRes) : Bool := r.supi == supi && r.id == id
  if !s.items.any target then (s, .error ⟨404, "DATA_NOT_FOUND"⟩)
  else if !ev.authRemovalInd ||
      !s.items.all (fun r => !target r || r.event.servingNetworkName == ev.servingNetworkName) then
    (s, .error ⟨400, "MANDATORY_IE_INCORRECT"⟩)
  else
    ({ s with items := s.items.map fun r => if target r then ⟨id, supi, ev⟩ else r }, .ok 204)

theorem remove_missing (supi : String) (id : Nat) (ev : AuthEvent) :
    (remove supi id ev ({ next := 0, items := [] } : Events)).2 = .error ⟨404, "DATA_NOT_FOUND"⟩ := rfl

/-- There is only one `AuthEvent` per UE and serving network. -/
def Events.Unique (s : Events) : Prop :=
  (s.items.map fun r => (r.supi, r.event.servingNetworkName)).Nodup

theorem confirm_preserves_unique (e : Env) (root supi : String) (ev : AuthEvent) (s : Events)
    (h : s.Unique) : (confirm e root supi ev s).1.Unique := by
  unfold confirm
  split
  · exact h
  · unfold Events.Unique at h ⊢
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, List.Nodup.sublist (List.filter_sublist.map _) h⟩
    simp only [List.mem_map, List.mem_filter, not_exists, not_and, and_imp]
    intro x _ hk hx
    simp only [sameKey, Bool.not_eq_true', Bool.and_eq_false_imp, beq_iff_eq, beq_eq_false_iff_ne] at hk
    simp only [Prod.mk.injEq] at hx
    exact hk hx.1 hx.2

theorem remove_preserves_unique (supi : String) (id : Nat) (ev : AuthEvent) (s : Events)
    (h : s.Unique) : (remove supi id ev s).1.Unique := by
  unfold remove
  simp only
  split
  · exact h
  split
  · exact h
  · rename_i hc
    have key : (s.items.map fun r => if (r.supi == supi && r.id == id) = true then
          (⟨id, supi, ev⟩ : EventRes) else r).map (fun r => (r.supi, r.event.servingNetworkName)) =
        s.items.map fun r => (r.supi, r.event.servingNetworkName) := by
      rw [List.map_map]
      refine List.map_congr_left fun r hr => ?_
      simp only [Function.comp_apply]
      split
      · rename_i ht
        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true', Bool.not_eq_false,
          List.all_eq_true] at hc
        have hs := hc.2 r hr
        rw [ht] at hs
        simp only [Bool.true_eq_false, false_or, beq_iff_eq] at hs
        simp only [Bool.and_eq_true, beq_iff_eq] at ht
        simp [ht.1, hs]
      · rfl
    unfold Events.Unique at h ⊢
    rw [key]
    exact h

/-- The content of a removal request. -/
@[req "REQ-29503-6.3.6.2.7-001" "REQ-29503-6.3.6.2.7-002" "REQ-29503-6.3.6.2.7-003" "REQ-29503-6.3.6.2.7-004"]
def removalRequest (ev : AuthEvent) : AuthEvent :=
  { ev with authRemovalInd := true, success := false }

theorem removal_not_success (ev : AuthEvent) :
    (removalRequest ev).success = false ∧ (removalRequest ev).authRemovalInd = true := ⟨rfl, rfl⟩

/-- The reset identifiers are assigned by the UDR and echoed in the answer. -/
@[req "REQ-29503-6.3.6.2.7-005"]
def answerResetIds (ev : AuthEvent) (assigned : List String) : AuthEvent :=
  { ev with resetIds := assigned }

/-- An AUSF may confirm again after a data restoration notification that names one
of its reset identifiers. -/
@[req "REQ-29503-6.3.6.2.7-006"]
def mayReconfirm (notified : List String) (ev : AuthEvent) : Bool :=
  ev.resetIds.any (notified.contains ·)

/-- The data restoration callback URI, when present, is where the UDM notifies;
`udrRestartInd` marks a request caused by such a notification, and only then may
`lastSynchronizationTime` be included. -/
@[req "REQ-29503-6.3.6.2.7-007" "REQ-29503-6.3.6.2.7-008" "REQ-29503-6.3.6.2.7-009" "REQ-29503-6.3.6.2.7-010"]
def eventWellFormed (onNudm : Bool) (ev : AuthEvent) : Bool :=
  (onNudm || ev.lastSynchronizationTime.isNone && !ev.udrRestartInd) &&
    (ev.udrRestartInd || ev.lastSynchronizationTime.isNone) &&
    (!ev.authRemovalInd || !ev.success)

theorem lastSync_needs_restart (b : Bool) (ev : AuthEvent)
    (h : eventWellFormed b ev = true) (hs : ev.lastSynchronizationTime.isSome = true) :
    ev.udrRestartInd = true := by
  unfold eventWellFormed at h
  cases hr : ev.udrRestartInd <;> simp_all

/-! ## Failures and request indicators -/

/-- The answer of a failed operation: the status and a `ProblemDetails` body that
carries the application cause. -/
structure ErrorBody where
  status : Nat
  cause : String
  deriving DecidableEq, Repr

/-- On failure the status code of the error is returned with the error in the
response body; an operation that cannot be authorized is `403`. -/
@[req "REQ-29503-5.4.2.2.3-001" "REQ-29503-5.4.2.2.3-002" "REQ-29503-5.4.2.3.2-004" "REQ-29503-5.4.2.3.3-005"]
def errorBody (f : Failure) : ErrorBody := ⟨f.status, f.cause⟩

theorem unauthorized_body : errorBody rejected = ⟨403, "AUTHENTICATION_REJECTED"⟩ := rfl

/-- The services that the indicators of the request ask for; an absent indicator
means that the service is not applied. -/
@[req "REQ-29503-6.3.6.2.2-002" "REQ-29503-6.3.6.2.2-003" "REQ-29503-6.3.6.2.2-004"]
def requestedServices (q : AuthInfoRequest) : List String :=
  (if q.nswoInd then ["nswo"] else []) ++ (if q.disasterRoamingInd then ["disasterRoaming"] else []) ++
    (if q.aun3Ind then ["aun3"] else [])

theorem no_indicator_no_service (snn ausf : String) :
    requestedServices { servingNetworkName := snn, ausfInstanceId := ausf } = [] := rfl

/-- `mskInd` is set for an AUN3 device that does not support the 5G key hierarchy. -/
@[req "REQ-29503-6.3.6.2.3-008"]
theorem mskInd_of_subscription (s : AuthSub) (m : Method) (v : Option Vector) (id : UeIdentity)
    (r : String) : (resultFor s m v id r).mskInd = s.aun3NoHierarchy := rfl

/-- With `SUBDMIG` the restoration notification may carry the subscriber data
migration attributes. -/
@[req "REQ-29503-6.3.8-002"]
def migrationAttributesAllowed (udmSupports consumerSupports : Bool) : Bool :=
  udmSupports && consumerSupports

/-! ## FN-RG (clause 5.4.2.4) -/

/-- `RgAuthCtx`: `authInd` true means authentication is not required. -/
structure RgAuthCtx where
  authInd : Bool
  supi : Option String := Option.none
  deriving DecidableEq, Repr

/-- `GET /{supiOrSuci}/security-information-rg`: the W-AGF has authenticated the
UE (`authenticatedInd`); `plmn-id` selects the PLMN, else the HPLMN. -/
@[req "REQ-29503-5.4.2.4.2-001" "REQ-29503-5.4.2.4.2-002" "REQ-29503-5.4.2.4.2-003" "REQ-29503-5.4.2.4.2-004"]
def getRg (e : Env) (id : UeIdentity) (authenticatedInd : Bool) : Reply RgAuthCtx :=
  match resolve e id with
  | .error f => .error f
  | .ok supi =>
    match e.find supi with
    | Option.none => .error userNotFound
    | some s =>
      if s.barred then .error rejected
      else .ok { authInd := authenticatedInd && s.wagfAccepted,
                 supi := if id.isSuci then some s.supi else Option.none }

/-- Authentication data of an FN-RG is that of the requested PLMN, else of the HPLMN. -/
@[req "REQ-29503-6.3.3.4.3.1-002" "REQ-29503-6.3.3.4.3.1-003"]
def rgPlmn (hplmn : String) (plmnId : Option String) : String := plmnId.getD hplmn

theorem rg_supi (e : Env) (id : UeIdentity) (b : Bool) (c : RgAuthCtx)
    (h : getRg e id b = .ok c) : c.supi.isSome = id.isSuci := by
  unfold getRg at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · split at h
      · simp at h
      · simp only [Except.ok.injEq] at h
        subst h
        cases id <;> rfl

/-- `RgAuthCtx.authInd` and `supi` as in the table. -/
@[req "REQ-29503-6.3.6.2.9-001" "REQ-29503-6.3.6.2.9-002"]
def rgCtxWellFormed (id : UeIdentity) (authNotRequired : Bool) (c : RgAuthCtx) : Bool :=
  c.authInd == authNotRequired && c.supi.isSome == id.isSuci

/-! ## HSS, GBA and ProSe vectors (clauses 5.4.2.5 and 5.4.2.6) -/

/-- Between one and five vectors may be requested (`NumOfRequestedVectors`). -/
def numVectorsOk (n : Nat) : Bool := 1 ≤ n && n ≤ 5

/-- `generate-av` for the HSS or the GBA function: up to `n` quintets of a
subscriber, one ARPF call each, resynchronised if AUTS is present. Unknown users
are `404`. -/
@[req "REQ-29503-5.4.2.5.2-001" "REQ-29503-5.4.2.5.2-002" "REQ-29503-5.4.2.5.2-003" "REQ-29503-5.4.2.5.2-004"]
def generateHssAv (e : Env) (supi : String) (n : Nat) (resync : Option Resync) :
    Reply (List Quintet) :=
  match e.find supi with
  | Option.none => .error userNotFound
  | some s =>
    if s.barred || !numVectorsOk n then .error rejected
    else
      let vectors := (List.range n).filterMap (e.arpf supi resync)
      if vectors.isEmpty then .error rejected else .ok vectors

/-- One vector of `AvImsGbaEapAka` (Table 6.3.6.2.14-1): the type of the vector and the
quintet of the ARPF. -/
structure HssAka where
  avType : String
  rand : Octets
  autn : Octets
  xres : Octets
  ck : Octets
  ik : Octets

/-- The requested authentication types answered with `AvImsGbaEapAka`; the vector carries the
same type. "EPS_AKA" and "EAP_AKA_PRIME" have vectors of other types. -/
def hssAkaType (authType : String) : Option String :=
  if ["IMS_AKA", "GBA_AKA", "EAP_AKA", "UMTS_AKA"].contains authType then some authType else none

/-- The response vectors of `generate-av` for an AKA authentication type. -/
@[req "REQ-29503-5.4.2.5.2-001"]
def hssAkaVectors (authType : String) (l : List Quintet) : Option (List HssAka) :=
  (hssAkaType authType).map fun t => l.map fun q => ⟨t, q.rand, q.autn, q.xres, q.ck, q.ik⟩

theorem hssAkaVectors_avType (a : String) (l : List Quintet) (vs : List HssAka)
    (h : hssAkaVectors a l = some vs) : vs.length = l.length ∧ ∀ v ∈ vs, v.avType = a := by
  unfold hssAkaVectors hssAkaType at h
  split at h
  · simp only [Option.map_some, Option.some.injEq] at h
    subst h
    refine ⟨List.length_map _, fun v hv => ?_⟩
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hv
    rfl
  · simp at h

theorem hss_count (e : Env) (supi : String) (n : Nat) (r : Option Resync) (l : List Quintet)
    (h : generateHssAv e supi n r = .ok l) : 1 ≤ l.length ∧ l.length ≤ n ∧ n ≤ 5 := by
  unfold generateHssAv at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i hc
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true', Bool.not_eq_false, numVectorsOk,
        Bool.and_eq_true, decide_eq_true_eq] at hc
      dsimp only at h
      split at h
      · cases h
      · rename_i hne
        cases h
        refine ⟨?_, ?_, hc.2.2⟩
        · exact List.length_pos_iff.mpr fun k => hne (by simp [k])
        · exact Nat.le_trans (List.length_filterMap_le _ _) (by simp)

/-- `ProSeAuthenticationInfoResult`: the vectors of a ProSe UE-to-network relay. -/
structure ProSeResult where
  authType : Method
  vectors : List AvPrime
  supi : Option String := Option.none
  deriving DecidableEq

/-- `prose-security-information/generate-av` for a relay service code: exactly one
EAP-AKA' vector, the SUPI if the request used a SUCI. -/
@[req "REQ-29503-5.4.2.6.2-001" "REQ-29503-5.4.2.6.2-002" "REQ-29503-5.4.2.6.2-005"]
def generateProSeAv (e : Env) (snn : Octets) (id : UeIdentity) (resync : Option Resync) :
    Reply ProSeResult :=
  match resolve e id with
  | .error f => .error f
  | .ok supi =>
    match e.find supi with
    | Option.none => .error userNotFound
    | some s =>
      if s.barred then .error rejected
      else
        match e.arpf supi resync 0 with
        | Option.none => .error rejected
        | some x =>
          match udmAvPrime e.eapKeys x.rand x.autn x.xres x.ck x.ik snn with
          | Option.none => .error rejected
          | some av => .ok { authType := .method .eapAkaPrime, vectors := [av],
                             supi := if id.isSuci then some s.supi else Option.none }

theorem prose_one_vector (e : Env) (snn : Octets) (id : UeIdentity) (r : Option Resync)
    (p : ProSeResult) (h : generateProSeAv e snn id r = .ok p) : p.vectors.length = 1 := by
  unfold generateProSeAv at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · split at h
      · simp at h
      · split at h
        · simp at h
        · split at h
          · simp at h
          · simp only [Except.ok.injEq] at h
            subst h
            rfl

/-- The vectors are present for a ProSe AUSF, and the SUPI with a SUCI. -/
@[req "REQ-29503-6.3.6.2.18-001" "REQ-29503-6.3.6.2.18-002" "REQ-29503-6.3.6.2.18-003"]
def proSeResultWellFormed (retrievesVectors : Bool) (id : UeIdentity) (p : ProSeResult) : Bool :=
  (!retrievesVectors || !p.vectors.isEmpty) && p.supi.isSome == id.isSuci

/-- Unknown users and unauthorized ProSe requests are answered as for UE
authentication. -/
@[req "REQ-29503-5.4.2.6.2-003" "REQ-29503-5.4.2.6.2-004"]
theorem prose_unknown (e : Env) (snn : Octets) (s : String) (r : Option Resync)
    (h : e.find s = Option.none) : generateProSeAv e snn (.supi s) r = .error userNotFound := by
  simp [generateProSeAv, resolve, h]

/-! ## Data restoration notification (clauses 5.4.2.7 and 6.3.5) -/

/-- Where the notification is sent: the callback given at confirmation, else the
one discovered in the NRF profile of the consumer. -/
@[req "REQ-29503-5.4.2.7.2-001" "REQ-29503-6.3.5.2-001"]
def restorationTarget (ev : AuthEvent) (fromNrfProfile : Option String) : Option String :=
  ev.dataRestorationCallbackUri.orElse fun _ => fromNrfProfile

/-- Status codes of the notification answer, and whether a `ProblemDetails` body
may accompany them. -/
@[req "REQ-29503-5.4.2.7.2-002" "REQ-29503-5.4.2.7.2-003"]
def restorationAnswerOk (status : Nat) (hasProblemBody : Bool) : Bool :=
  Ueau.c6_3_5_2.responses.any (·.2 == status) && (!hasProblemBody || 400 ≤ status)

/-! ## Simple data types (clause 6.3.6.3.2) -/

/-- A hexadecimal string of a given length. -/
def hexOk (len : Nat) (s : String) : Bool :=
  s.length == len && s.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F'))

/-- The patterns of AUTN, AUTS, RAND, CK', IK', K_AUSF and XRES*; XRES is eight to
thirty-two hexadecimal digits. -/
@[req "REQ-29503-6.3.6.3.2-001"]
def simpleTypeOk (name : String) (s : String) : Bool :=
  match name with
  | "Autn" | "CkPrime" | "IkPrime" | "Rand" | "XresStar" => hexOk 32 s
  | "Auts" => hexOk 28 s
  | "Kausf" => hexOk 64 s
  | "Xres" => hexOk s.length s && 8 ≤ s.length && s.length ≤ 32
  | _ => false

#guard simpleTypeOk "Auts" "000102030405060708090a0b0c0d"
#guard !simpleTypeOk "Rand" "00"

end FiveGLean.TS29503.Ueau
