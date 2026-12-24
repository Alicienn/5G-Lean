/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33501.AsUpSecurity

/-!
# TS 33.501 clause 6.8: security handling in state transitions

What UE and network keep or delete when the registration, connection and RRC
states change, which uplink NAS COUNT is the freshness parameter of K_gNB, and
the key handling of RRC_INACTIVE.
-/

namespace FiveGLean.TS33501

open FiveGLean.TS24501.Security FiveGLean.Crypto.Kdf

/-! ## RM-DEREGISTERED (clause 6.8.1.1.1) -/

/-- The AMF keeps one registration state per access type. -/
structure RegistrationStates where
  threeGpp : Bool
  nonThreeGpp : Bool
  deriving DecidableEq, Repr

/-- The 5G security parameters held by the UE or the AMF. -/
structure RmStore where
  current : Option SecCtx := none
  nonCurrent : Option SecCtx := none
  deriving DecidableEq, Repr

/-- Why the state is left. -/
inductive DeregReason where
  | registrationReject
  | switchOff
  | notSwitchOff
  | explicitReregistrationRequired
  | implicit
  | subscriptionWithdrawn
  deriving DecidableEq, Repr

/-- A current mapped context gives way to a full non-current native one, then
mapped and partial contexts are deleted. -/
@[req "REQ-33501-6.8.1.1.1-003"]
def RmStore.promoteNative (s : RmStore) : RmStore :=
  match s.current, s.nonCurrent with
  | some c, some n =>
    if c.isMapped && n.isNative && n.isFull then { current := some n, nonCurrent := none } else s
  | _, _ => s

def keepable (c : SecCtx) : Bool := c.isNative && c.isFull

def RmStore.dropMappedAndPartial (s : RmStore) : RmStore :=
  { current := s.current.filter keepable, nonCurrent := s.nonCurrent.filter keepable }

def rmDeregisterCommon (s : RmStore) : RmStore := s.promoteNative.dropMappedAndPartial

/-- On transitioning to RM-DEREGISTERED every mapped context and every partial context is
deleted: a context still held afterwards is a native and full one. -/
@[req "REQ-33501-6.8.1.1.1-004"]
theorem deregister_deletes_mapped_and_partial (s : RmStore) (c : SecCtx)
    (h : (rmDeregisterCommon s).current = some c ∨ (rmDeregisterCommon s).nonCurrent = some c) :
    c.isNative = true ∧ c.isFull = true := by
  have hk : keepable c = true := by
    rcases h with h | h
    all_goals
      simp only [rmDeregisterCommon, RmStore.dropMappedAndPartial, Option.filter_eq_some_iff] at h
      exact h.2
  simpa [keepable] using hk

/-- Per reason: reject and subscription withdrawn remove everything, switch off
keeps only the current native context, the other reasons keep everything. -/
@[req "REQ-33501-6.8.1.1.1-002" "REQ-33501-6.8.1.1.1-005" "REQ-33501-6.8.1.1.1-006"
  "REQ-33501-6.8.1.1.1-007"]
def rmDeregister (r : DeregReason) (s : RmStore) : RmStore :=
  let t := rmDeregisterCommon s
  match r with
  | .registrationReject | .subscriptionWithdrawn => {}
  | .switchOff => { current := t.current, nonCurrent := none }
  | .notSwitchOff | .explicitReregistrationRequired | .implicit => t

/-- Item 3 of the clause says that the action for a REGISTRATION REJECT is the one
of TS 24.501 (per 5GMM cause), whereas item 1 removes all remaining parameters.
`per24501` is that action, applied after the common steps; without it the model
follows item 1 (see finding F33501-N1-02). -/
def rmRegistrationReject (per24501 : Option (RmStore → RmStore)) (s : RmStore) : RmStore :=
  match per24501 with
  | none => {}
  | some f => f (rmDeregisterCommon s)

@[req "REQ-33501-6.8.1.1.1-010"]
theorem subscription_withdrawn_removes_all (s : RmStore) :
    rmDeregister .subscriptionWithdrawn s = {} :=
  rfl

theorem rmRegistrationReject_item1 (s : RmStore) :
    rmRegistrationReject none s = rmDeregister .registrationReject s := rfl

/-- The two readings agree exactly when the TS 24.501 action also removes
everything. -/
theorem rmRegistrationReject_agree (f : RmStore → RmStore) (s : RmStore) :
    rmRegistrationReject (some f) s = rmRegistrationReject none s ↔
      f (rmDeregisterCommon s) = {} := Iff.rfl

/-- "Re-registration required" and implicit de-registration keep all remaining
parameters. -/
@[req "REQ-33501-6.8.1.1.1-008" "REQ-33501-6.8.1.1.1-009"]
theorem rereg_and_implicit_keep (s : RmStore) :
    rmDeregister .explicitReregistrationRequired s = rmDeregisterCommon s ∧
      rmDeregister .implicit s = rmDeregisterCommon s := ⟨rfl, rfl⟩

/-- Whatever the reason, only full native contexts survive. -/
theorem only_full_native_survive (r : DeregReason) (s : RmStore) (c : SecCtx)
    (h : (rmDeregister r s).current = some c ∨ (rmDeregister r s).nonCurrent = some c) :
    c.isNative = true ∧ c.isFull = true := by
  have hk : keepable c = true := by
    cases r <;> simp [rmDeregister, rmDeregisterCommon, RmStore.dropMappedAndPartial,
      Option.filter_eq_some_iff] at h
    all_goals first
      | exact h.2
      | exact h.elim (·.2) (·.2)
  simpa [keepable] using hk

/-! ## Storage in the ME (clauses 6.8.1.1.1 and 6.8.1.1.2.1) -/

/-- A stored native context with its validity mark. -/
structure StoredContext where
  ctx : SecCtx
  place : Storage
  valid : Bool
  /-- The NAS connection identifier stored with the NAS COUNTs. -/
  connection : Option (Fin 32) := none
  deriving DecidableEq, Repr

/-- On entering RM-DEREGISTERED the ME stores the full native context (not the
NAS keys) on the USIM when it can, else in non-volatile memory, marked valid;
with no such context an old stored one is invalidated. -/
@[req "REQ-33501-6.8.1.1.1-012"]
def meStoreOnDeregister (usimRm : Bool) (volatileNative : Option SecCtx)
    (stored : Option StoredContext) : Option StoredContext :=
  match volatileNative.filter keepable with
  | some c => some { ctx := c, place := keyStorage usimRm, valid := true }
  | none => stored.map ({ · with valid := false })

theorem stale_context_invalidated (u : Bool) (s : StoredContext) :
    (meStoreOnDeregister u none (some s)).map (·.valid) = some false := rfl

/-- The copies of the native context the ME can hold: on the USIM and in the non-volatile
part of its own memory. `SecCtx` holds neither K_NASint nor K_NASenc. -/
structure MeNativeStores where
  usim : Option StoredContext := none
  nonVolatile : Option StoredContext := none
  deriving DecidableEq, Repr

/-- On entering RM-DEREGISTERED the ME stores its full native context. When the USIM supports
RM parameters storage it goes on the USIM, marked valid, and no copy stays in the non-volatile
memory of the ME; else it goes in that non-volatile memory, marked valid. -/
@[req "REQ-33501-6.8.1.1.1-013" "REQ-33501-6.8.1.1.1-014"]
def meStoreFullNative (usimRm : Bool) (volatile : SecCtx) (stores : MeNativeStores) :
    MeNativeStores :=
  if volatile.isNative && volatile.isFull then
    if usimRm then
      { usim := some { ctx := volatile, place := .usim, valid := true }, nonVolatile := none }
    else
      { stores with
        nonVolatile := some { ctx := volatile, place := .nonVolatileMe, valid := true } }
  else stores

/-- Leaving RM-DEREGISTERED the ME retrieves a valid stored context when it has no
current one, and invalidates the stored copy. -/
def meRetrieve (current : Option SecCtx) (stored : Option StoredContext) :
    Option SecCtx × Option StoredContext :=
  let got := match current with
    | some c => some c
    | none => (stored.filter (·.valid)).map (·.ctx)
  (got, stored.map ({ · with valid := false }))

/-- Leaving RM-DEREGISTERED without a current context, the ME takes the valid native context
stored on the USIM when the USIM supports RM parameters storage, else the valid one stored in
its non-volatile memory. -/
@[req "REQ-33501-6.8.1.1.2.1-001" "REQ-33501-6.8.1.1.2.1-002"]
def meRetrieveNative (usimRm : Bool) (current : Option SecCtx) (stores : MeNativeStores) :
    Option SecCtx :=
  match current with
  | some c => some c
  | none =>
    if usimRm then (stores.usim.filter (·.valid)).map (·.ctx)
    else (stores.nonVolatile.filter (·.valid)).map (·.ctx)

/-- Leaving RM-DEREGISTERED the ME marks the stored context invalid: the one on the USIM when
the USIM supports RM parameters storage, else the one in its non-volatile memory. -/
@[req "REQ-33501-6.8.1.1.2.1-005" "REQ-33501-6.8.1.1.2.1-006"]
def meInvalidateStored (usimRm : Bool) (stores : MeNativeStores) : MeNativeStores :=
  if usimRm then { stores with usim := stores.usim.map ({ · with valid := false }) }
  else { stores with nonVolatile := stores.nonVolatile.map ({ · with valid := false }) }

/-- The stored copy can be used only once. -/
theorem retrieved_once (c : Option SecCtx) (s : Option StoredContext) :
    (meRetrieve none (meRetrieve c s).2).1 = none := by
  cases s <;> simp [meRetrieve, Option.filter]

/-- A retrieved context becomes the current one. -/
theorem retrieved_becomes_current (s : StoredContext) (h : s.valid = true) :
    (meRetrieve none (some s)).1 = some s.ctx := by
  simp [meRetrieve, h, Option.filter]

/-- NAS keys of the retrieved context are derived from its K_AMF. -/
@[req "REQ-33501-6.8.1.1.2.1-003"]
def nasKeysAfterRetrieve (c : SecCtx) (integrity ciphering : UInt8) : Octets × Octets :=
  amfNasKeys c.kamf integrity ciphering

/-- The current 5G NAS security context of the ME with its NAS keys. -/
structure CurrentNasSecurityContext where
  context : SecCtx
  kNasInt : Octets
  kNasEnc : Octets
  deriving DecidableEq, Repr

/-- The retrieved native context, with the K_NASint and K_NASenc derived from its K_AMF,
becomes the current one. -/
@[req "REQ-33501-6.8.1.1.2.1-004"]
def meMakeRetrievedCurrent (retrieved : SecCtx) (integrity ciphering : UInt8) :
    CurrentNasSecurityContext :=
  let keys := amfNasKeys retrieved.kamf integrity ciphering
  { context := retrieved, kNasInt := keys.1, kNasEnc := keys.2 }

/-- A failed attempt to leave RM-DEREGISTERED stores the updated context again,
valid. -/
@[req "REQ-33501-6.8.1.1.2.1-007"]
def meStoreAfterFailure (usimRm : Bool) (updated : SecCtx) (a : Access) : StoredContext :=
  { ctx := updated, place := keyStorage usimRm, valid := true,
    connection := some (nasConnectionId a) }

/-! ## K_gNB freshness (clauses 6.8.1.1.2 and 6.8.1.2.2) -/

/-- The NAS events that set the uplink NAS COUNT used for K_gNB. -/
structure NasHistory where
  /-- Count of the message that triggered the transition. -/
  triggering : UInt32
  /-- Count of the most recent NAS Security Mode Complete after it, if any. -/
  securityModeComplete : Option UInt32 := none
  deriving DecidableEq, Repr

/-- The freshness parameter: the latest Security Mode Complete if there was one,
else the message that triggered the transition (the Registration Request with
PDU sessions to re-activate, or the Service Request). -/
def kgnbCount (h : NasHistory) : UInt32 := h.securityModeComplete.getD h.triggering

/-- K_gNB from K_AMF of the current context (Annex A.9), at UE and AMF. -/
@[req "REQ-33501-6.8.1.2.2-006" "REQ-33501-6.8.1.2.2-009"]
def initialKgnb (kamf : Octets) (h : NasHistory) : Octets :=
  kgnb kamf (kgnbCount h) .threeGpp

/-- Without a NAS SMC, the AMF before INITIAL CONTEXT SETUP, and the UE, derive K_gNB from the
K_AMF of the current context with the uplink NAS COUNT of the NAS message that initiated the
transition from CM-IDLE to CM-CONNECTED. -/
@[req "REQ-33501-6.8.1.2.2-002" "REQ-33501-6.8.1.2.2-004"]
def kgnbWithoutNasSmc (currentKamf : Octets) (h : NasHistory) : Octets :=
  kgnb currentKamf h.triggering .threeGpp

/-- K_gNB, or K_eNB, after a transition from CM-IDLE started by a Registration Request, a
Service Request or a Control Plane Service Request: the freshness parameter is the uplink NAS
COUNT of that message, unless a NAS Security Mode Complete followed, then the count of the
latest one; the key is derived from the K_AMF of the current context. -/
@[req "REQ-33501-6.8.1.2.2-005" "REQ-33501-6.8.1.2.2-008" "REQ-33501-6.8.1.2.2-010"]
def kgnbOfTransition (currentKamf : Octets) (h : NasHistory) : Octets :=
  match h.securityModeComplete with
  | some latestSmcCompleteCount => kgnb currentKamf latestSmcCompleteCount .threeGpp
  | none => kgnb currentKamf h.triggering .threeGpp

/-- The initial K_gNB of a UE that receives an AS SMC after its Registration Request: with no
NAS Security Mode Command in between, the freshness parameter is the uplink NAS COUNT of that
Registration Request, else the one of the NAS Security Mode Complete. -/
@[req "REQ-33501-6.8.1.1.2.2-005"]
def ueKgnbOnAsSmcAfterRegistration (kamf : Octets) (nasSmcCompleteCount : Option UInt32)
    (registrationRequestCount : UInt32) : Octets :=
  match nasSmcCompleteCount with
  | none => kgnb kamf registrationRequestCount .threeGpp
  | some count => kgnb kamf count .threeGpp

/-- The uplink NAS COUNT of the most recent NAS Security Mode Complete on each access. -/
structure LastSmcCompleteCounts where
  threeGpp : UInt32
  nonThreeGpp : UInt32
  deriving DecidableEq, Repr

/-- After a NAS Security Mode Command, K_gNB comes from the related K_AMF and the count of
the 3GPP access. -/
@[req "REQ-33501-6.8.1.3-007"]
def kgnbAfterSmc (kamf : Octets) (c : LastSmcCompleteCounts) : Octets :=
  kgnb kamf c.threeGpp .threeGpp

/-- K_N3IWF comes from the count of the non-3GPP access. -/
@[req "REQ-33501-6.8.1.3-008"]
def kn3iwfAfterSmc (kamf : Octets) (c : LastSmcCompleteCounts) : Octets :=
  kgnb kamf c.nonThreeGpp .nonThreeGpp

/-- The NAS COUNTs after a primary authentication: those of a new K_AMF. -/
def countsAfterAuthentication (before : NasCountPairs) : NasCountPairs :=
  countsAfter (.reset .newPartialNativeContext) before

/-- After a primary authentication the uplink and downlink NAS COUNTs are at their start
value, zero, whatever they were before. -/
@[req "REQ-33501-6.8.1.2.2-007"]
theorem authentication_resets_counts (before : NasCountPairs) :
    countsAfterAuthentication before = {} := rfl

/-- The uplink NAS COUNT of the NAS Security Mode Complete that follows a primary
authentication. -/
def smcCompleteCount (before : NasCountPairs) : UInt32 :=
  UInt32.ofNat (countsAfterAuthentication before).threeGpp.1

/-- The NAS Security Mode Complete carries the start value of the uplink NAS COUNT, and that
value is the freshness parameter of K_gNB. -/
theorem smc_complete_carries_start_value (before : NasCountPairs)
    (triggering : UInt32) :
    smcCompleteCount before = 0 ∧
      kgnbCount { triggering, securityModeComplete := some (smcCompleteCount before) } = 0 :=
  ⟨rfl, rfl⟩

/-- After a primary authentication K_gNB is derived with the KDF of Annex A from the fresh
K_AMF and the start value of the uplink NAS COUNT, whatever the count of the message that
triggered the transition. -/
@[req "REQ-33501-6.8.1.1.2.3-002" "REQ-33501-6.8.1.1.2.3-003"]
theorem kgnb_after_authentication (kamf : Octets) (before : NasCountPairs)
    (triggering : UInt32) :
    countsAfterAuthentication before = {} ∧
      initialKgnb kamf { triggering, securityModeComplete := some (smcCompleteCount before) } =
        kgnb kamf 0 .threeGpp :=
  ⟨rfl, rfl⟩

/-- The AMF may run a new authentication although a full native context exists. -/
@[req "REQ-33501-6.8.1.1.2.4-002" "REQ-33501-6.8.1.2.1-002"]
def amfRunsAuthentication (policy : Bool) (haveContext : Bool) : Bool := !haveContext || policy

/-- The steps the AMF may add after a Registration Request. -/
inductive AfterRegistrationStep where
  | primaryAuthentication
  | nasSecurityModeCommand (kamf : Octets)
  deriving DecidableEq, Repr

/-- With a full native context at the AMF, its policy may still order a new primary
authentication and then a NAS SMC procedure, which activates the context of the K_AMF derived
from the K_SEAF of that run. -/
@[req "REQ-33501-6.8.1.1.2.3-001"]
def amfAfterRegistrationWithContext (policyReauthenticates : Bool)
    (newKseaf supi abba : Octets) : List AfterRegistrationStep :=
  if policyReauthenticates then
    [.primaryAuthentication,
      .nasSecurityModeCommand (FiveGLean.Crypto.Kdf.kamf newKseaf supi abba)]
  else []

/-- The initial NAS message is protected with the current context when there is
one, using the counts of this access, else the UE says "no key available". -/
structure InitialNas where
  ksi : Option Ksi
  protectedWith : Option Octets
  connection : Fin 32
  deriving DecidableEq, Repr

def initialNas (a : Access) (current : Option SecCtx) : InitialNas :=
  match current with
  | some c => { ksi := some c.ksi, protectedWith := some c.kamf, connection := nasConnectionId a }
  | none => { ksi := none, protectedWith := none, connection := nasConnectionId a }

@[req "REQ-33501-6.8.1.2.1-005"]
theorem no_context_signals_no_key (a : Access) :
    encodeNgKsi (initialNas a none).ksi = (false, 7) := rfl

/-- An initial NAS message protected with a 5G NAS security context. -/
structure ProtectedInitialNas where
  ksi : Ksi
  message : Octets
  mac : BitVec 32
  deriving DecidableEq, Repr

/-- The initial NAS message the ME protects with its current full native 5G NAS security
context: the MAC is computed over the message with the K_NASint of the context, the NAS
connection identifier of this access as BEARER, direction uplink and the uplink NAS COUNT
that the ME keeps for this access (`uplinkCount a`). -/
@[req "REQ-33501-6.8.1.2.1-001" "REQ-33501-6.8.1.2.1-004" "REQ-33501-6.8.1.1.2.4-001"]
def protectInitialNas (A : Algorithms) (mac : NasAlgInput → Octets → BitVec 32)
    (current : SecCtx) (algs : Algs) (uplinkCount : Access → NasCount) (a : Access)
    (message : Octets) : ProtectedInitialNas :=
  { ksi := current.ksi, message,
    mac := mac (nasMacInput A algs current.kamf a .uplink (uplinkCount a)) message }

/-- A Registration Request as the UE sends it: its octets in clear and their MAC. -/
structure SentRegistrationRequest where
  guti : Octets
  ksi : Ksi
  octets : Octets
  mac : BitVec 32
  deriving DecidableEq, Repr

/-- The UE protects the Registration Request with its current 5G security context and the
algorithms of that context, and includes the 5G-GUTI and the ngKSI. The request is integrity
protected only: the MAC is computed over `encoded`, which is sent as it is, not ciphered. -/
@[req "REQ-33501-6.8.1.3-001" "REQ-33501-6.8.1.3-002" "REQ-33501-6.8.1.3-003"]
def ueSendRegistrationRequest (A : Algorithms) (mac : NasAlgInput → Octets → BitVec 32)
    (current : SecCtx) (guti : Octets) (a : Access) (uplinkCount : NasCount)
    (encoded : Octets) : Option SentRegistrationRequest :=
  current.algs.map fun algs =>
    { guti, ksi := current.ksi, octets := encoded,
      mac := mac (nasMacInput A algs current.kamf a .uplink uplinkCount) encoded }

/-- A NAS Security Mode Complete with the NAS COUNT it is sent with. -/
structure CountedSmcComplete where
  uplinkCount : NasCount
  message : Octets
  mac : BitVec 32
  deriving DecidableEq, Repr

/-- The NAS Security Mode Complete after a primary authentication: protected with the keys of
the fresh K_AMF, it carries the start value of the uplink NAS COUNT, the one used as freshness
parameter of K_gNB. -/
@[req "REQ-33501-6.8.1.1.2.3-004"]
def ueSmcCompleteAfterAuthentication (A : Algorithms)
    (mac : NasAlgInput → Octets → BitVec 32) (freshKamf : Octets) (algs : Algs) (a : Access)
    (complete : Octets) : CountedSmcComplete :=
  { uplinkCount := NasCount.zero, message := complete,
    mac := mac (nasMacInput A algs freshKamf a .uplink NasCount.zero) complete }

/-- A UE without a valid K_AMF sends the ngKSI value `111`, and the network may then initiate
(re)authentication, which it does when its operator wishes. -/
@[req "REQ-33501-6.2.3.3-007"]
theorem no_valid_kamf_sends_111 (a : Access) (wishes : Bool)
    (gutiContext : Option SeafUeContext) (suci : Octets) (snId : String) :
    encodeNgKsi (initialNas a none).ksi = (false, 7) ∧
      networkStartsKeySetting true wishes gutiContext suci snId =
        (if wishes then some (seafRequest gutiContext suci snId) else none) := by
  cases wishes <;> exact ⟨rfl, rfl⟩

/-- A Registration Request protected with the current context. -/
structure ProtectedRegistrationRequest where
  guti : Octets
  ksi : Ksi
  algs : Option Algs
  protection : MessageProtection
  deriving DecidableEq, Repr

/-- The UE protects the Registration Request with the current context and its algorithms,
with integrity only, and puts in the 5G-GUTI and ngKSI. -/
@[req "REQ-33501-6.8.1.1.2.2-001"]
def registrationRequestProtected (current : SecCtx) (guti : Octets) :
    ProtectedRegistrationRequest :=
  { guti, ksi := current.ksi, algs := current.algs,
    protection := { integrity := true, ciphered := false } }

/-- The Registration Request is integrity protected only, with the current
context's algorithms; an AMF that sees a context it holds as non-current makes it
current and drops the other. -/
@[req "REQ-33501-6.8.1.3-004" "REQ-33501-6.8.1.1.2.2-002"]
def amfAdoptUsedContext (used : Ksi) (s : RmStore) : RmStore :=
  match s.nonCurrent with
  | some n => if n.ksi = used then { current := some n, nonCurrent := none } else s
  | none => s

theorem used_becomes_current (s : RmStore) (n : SecCtx) (h : s.nonCurrent = some n) :
    (amfAdoptUsedContext n.ksi s).current = some n := by
  simp [amfAdoptUsedContext, h]

/-! ## CM-IDLE (clauses 6.8.1.2.1 and 6.8.1.2.4) -/

/-- Keys held at a node for a UE. -/
structure UeKeys where
  nasContext : Option SecCtx
  asKeys : Option Octets
  radioBearers : List Nat := []
  deriving DecidableEq, Repr

/-- A node that releases the RRC connection drops the AS context and the radio bearers. -/
def releaseToIdle (k : UeKeys) : UeKeys := { k with asKeys := none, radioBearers := [] }

theorem idle_keeps_nas (k : UeKeys) : (releaseToIdle k).nasContext = k.nasContext := rfl

/-- What the UE, the gNB/ng-eNB and the AMF hold for one UE. The base station holds nothing
once the connection is released. -/
structure UeStateAtNodes where
  ue : UeKeys
  baseStation : Option UeKeys
  amfNas : Option SecCtx
  deriving DecidableEq, Repr

/-- The gNB/ng-eNB releases the RRC connection: it and the UE drop their AS keys and radio
bearers. The UE and the AMF keep the NAS context. -/
@[req "REQ-33501-6.8.1.2.1-007" "REQ-33501-6.8.1.2.4-001" "REQ-33501-6.8.1.2.4-002"]
def baseStationReleasesRrc (s : UeStateAtNodes) : UeStateAtNodes :=
  { ue := releaseToIdle s.ue, baseStation := none, amfNas := s.amfNas }

/-! ## RRC_INACTIVE (clause 6.8.2) -/

/-- AS security context of the UE or the gNB around a suspension. -/
structure AsContext where
  kgnb : Option Octets
  ncc : Nat
  krrcInt : Option Octets
  krrcEnc : Option Octets
  kupEnc : Option Octets
  kupInt : Option Octets
  /-- The NH saved with the NCC of the next vertical derivation. -/
  nh : Option Octets := none
  iRnti : Option Nat := none
  deriving DecidableEq, Repr

/-- At suspension both sides delete the RRC ciphering and UP keys, keep K_RRCint,
keep K_gNB only when the sent NCC is that of the current K_gNB, otherwise
replace it by the fresh {NCC, NH} pair, and store the I-RNTI. -/
@[req "REQ-33501-6.8.2.1.2-006" "REQ-33501-6.8.2.1.2-007" "REQ-33501-6.8.2.1.2-008" "REQ-33501-6.8.2.1.2-009"]
def suspendAt (sentNcc iRnti : Nat) (freshNh : Option Octets) (c : AsContext) : AsContext :=
  { kgnb := if sentNcc = c.ncc then c.kgnb else none
    ncc := sentNcc
    nh := if sentNcc = c.ncc then c.nh else freshNh
    krrcInt := c.krrcInt
    krrcEnc := none
    kupEnc := none
    kupInt := none
    iRnti := some iRnti }

/-- The UE does the same after verifying the MAC-I of the RRCRelease. -/
def ueOnRelease (macOk : Bool) (sentNcc iRnti : Nat) (freshNh : Option Octets)
    (c : AsContext) : AsContext :=
  if macOk then suspendAt sentNcc iRnti freshNh c else c

/-- The UE stores the received I-RNTI with the current context. -/
@[req "REQ-33501-6.8.2.1.2-015"]
theorem ue_stores_irnti (sentNcc iRnti : Nat) (freshNh : Option Octets) (c : AsContext) :
    (ueOnRelease true sentNcc iRnti freshNh c).iRnti = some iRnti :=
  rfl

theorem suspend_drops_ciphering_keys (n r : Nat) (h : Option Octets) (c : AsContext) :
    let s := suspendAt n r h c
    s.krrcEnc = none ∧ s.kupEnc = none ∧ s.kupInt = none ∧ s.krrcInt = c.krrcInt := by
  simp [suspendAt]

/-- The keys K_gNB survives exactly when the NCC is unchanged. -/
@[req "REQ-33501-6.8.2.1.2-014"]
theorem kgnb_kept_iff (n r : Nat) (nh : Option Octets) (c : AsContext) (k : Octets)
    (h : c.kgnb = some k) : (suspendAt n r nh c).kgnb = some k ↔ n = c.ncc := by
  by_cases e : n = c.ncc <;> simp [suspendAt, h, e]

/-- With a new NCC the pair {NCC, NH} is saved in place of K_gNB. -/
@[req "REQ-33501-6.8.2.1.2-007"]
theorem fresh_pair_saved (n r : Nat) (nh : Option Octets) (c : AsContext) (h : n ≠ c.ncc) :
    (suspendAt n r nh c).kgnb = none ∧ (suspendAt n r nh c).nh = nh ∧
      (suspendAt n r nh c).ncc = n := by
  simp [suspendAt, h]

/-- The same NCC keeps K_gNB, NCC and the saved NH. -/
theorem same_ncc_keeps_all (r : Nat) (nh : Option Octets) (c : AsContext) :
    (suspendAt c.ncc r nh c).kgnb = c.kgnb ∧ (suspendAt c.ncc r nh c).nh = c.nh := by
  simp [suspendAt]

/-- The gNB uses a fresh unused {NCC, NH} pair if it has one, else the current
NCC. -/
@[req "REQ-33501-6.8.2.1.2-004" "REQ-33501-6.8.2.1.2-005"]
def releaseNcc (freshPair : Option Nat) (current : Nat) : Nat := freshPair.getD current

/-- The contents of an RRCRelease with suspendConfig. -/
structure SuspendRelease where
  iRnti : Nat
  ncc : Nat
  deriving DecidableEq, Repr

/-- The UE on an RRCRelease with suspendConfig. It checks the PDCP MAC-I with K_RRCint
(`macI`). On success it stores the received NCC and I-RNTI, deletes K_RRCenc, K_UPenc and
K_UPint, keeps K_RRCint, and keeps K_gNB only when the received NCC is the one of the current
K_gNB. A message that fails the check changes nothing. -/
@[req "REQ-33501-6.8.2.1.2-010" "REQ-33501-6.8.2.1.2-011" "REQ-33501-6.8.2.1.2-012"
  "REQ-33501-6.8.2.1.2-013"]
def ueOnVerifiedSuspendRelease (macI : Octets → Octets → BitVec 32) (message : Octets)
    (receivedMacI : BitVec 32) (release : SuspendRelease) (freshNh : Option Octets)
    (c : AsContext) : AsContext :=
  if c.krrcInt.map (fun kRrcInt => macI kRrcInt message) = some receivedMacI then
    { kgnb := if release.ncc = c.ncc then c.kgnb else none
      ncc := release.ncc
      nh := if release.ncc = c.ncc then c.nh else freshNh
      krrcInt := c.krrcInt
      krrcEnc := none
      kupEnc := none
      kupInt := none
      iRnti := some release.iRnti }
  else c

/-- The UE ID part of the I-RNTI differs between consecutive suspensions. -/
@[req "REQ-33501-6.8.2.1.2-003"]
def nextIRnti (previous candidate other : Nat) : Nat :=
  if candidate ≠ previous then candidate
  else if other ≠ previous then other
  else previous + 1

theorem iRnti_changes (p c o : Nat) : nextIRnti p c o ≠ p := by
  unfold nextIRnti
  split
  · assumption
  · split
    · assumption
    · omega

/-- The gNB/ng-eNB sends a fresh I-RNTI and an NCC in the RRCRelease. -/
@[req "REQ-33501-6.8.2.1.2-002"]
def rrcReleaseSuspend (freshPair : Option Nat) (currentNcc previousIRnti candidate other : Nat) :
    SuspendRelease :=
  { iRnti := nextIRnti previousIRnti candidate other, ncc := releaseNcc freshPair currentNcc }

/-- Inputs of the ResumeMAC-I: K_RRCint with BEARER, COUNT all ones and
DIRECTION 1. -/
structure ResumeMacInput where
  key : Octets
  bearer : BitVec 5
  direction : Bool
  count : BitVec 32
  message : Octets
  deriving DecidableEq, Repr

@[req "REQ-33501-6.8.2.1.3-004" "REQ-33501-6.8.2.1.3-005" "REQ-33501-6.8.2.1.3-006" "REQ-33501-6.8.2.1.3-007"]
def resumeMacInput (krrcInt message : Octets) : ResumeMacInput :=
  { key := krrcInt, bearer := BitVec.allOnes 5, direction := true, count := BitVec.allOnes 32,
    message }

/-- Keys the UE derives from the new K_NG-RAN* for the resumption, tentative until
the RRCResume verifies. -/
structure ResumeState where
  old : AsContext
  fresh : Option AsContext
  deriving DecidableEq, Repr

inductive ResumeReply where
  | resumeVerified
  | resumeNotVerified
  | reject
  deriving DecidableEq, Repr

/-- A verified RRCResume installs the new keys; RRCReject discards them and keeps
K_RRCint and K_gNB/NH. -/
@[req "REQ-33501-6.8.2.1.3-021" "REQ-33501-6.8.2.1.3-024"]
def ueOnResumeReply (r : ResumeReply) (s : ResumeState) : ResumeState :=
  match r, s.fresh with
  | .resumeVerified, some f => { old := f, fresh := none }
  | .reject, _ => { s with fresh := none }
  | _, _ => s

theorem reject_keeps_old_context (s : ResumeState) : (ueOnResumeReply .reject s).old = s.old := by
  cases h : s.fresh <;> simp [ueOnResumeReply]

/-- The UE decrypts the RRCResume message with the new K_RRCenc. -/
def ueDecryptResume (decrypt : Octets → Octets → Octets) (s : ResumeState) (message : Octets) :
    Option Octets :=
  s.fresh.bind fun f => f.krrcEnc.map fun k => decrypt k message

@[req "REQ-33501-6.8.2.1.3-020"]
theorem resume_decrypted_with_new_key (decrypt : Octets → Octets → Octets) (old new : AsContext)
    (k message : Octets) (h : new.krrcEnc = some k) :
    ueDecryptResume decrypt ⟨old, some new⟩ message = some (decrypt k message) := by
  simp [ueDecryptResume, h]

/-- The target node answers with RRCResume only when it keeps the algorithms and
can apply the UP security activation; otherwise the UE starts over. -/
@[req "REQ-33501-6.8.2.1.3-013" "REQ-33501-6.8.2.1.3-014" "REQ-33501-6.8.2.1.3-019"]
def targetResumeFull (c : NodeConfig) (r : RetrieveContextResponse) (upSupported : Bool) :
    ResumeDecision :=
  if upSupported then targetResume c r else .rrcSetupFallback

theorem no_up_support_no_resume (c : NodeConfig) (r : RetrieveContextResponse) :
    targetResumeFull c r false = .rrcSetupFallback := rfl

/-- On resumption the PDCP COUNTs restart at 0 and the UP activations of the last
cell are kept. -/
structure ResumedBearers where
  pdcpCount : Nat
  activation : UpActivation
  /-- The AS keys in use in PDCP. -/
  pdcpKeys : AsContext
  deriving DecidableEq, Repr

@[req "REQ-33501-6.8.2.1.3-016" "REQ-33501-6.8.2.1.3-018" "REQ-33501-6.8.2.1.3-023"]
def resumedBearers (before : UpActivation) (newKeys : AsContext) : ResumedBearers :=
  { pdcpCount := 0, activation := before, pdcpKeys := newKeys }

/-- What the target does in a RAN notification area update that sends the UE straight back
to RRC_INACTIVE. -/
inductive RanuStep where
  | pathSwitchRequest
  | rrcRelease (ncc : Fin 8)
  deriving DecidableEq, Repr

/-- A Path Switch gets a fresh {NCC, NH} before the RRCRelease, which carries that NCC. -/
@[req "REQ-33501-6.8.2.2.2-004" "REQ-33501-6.8.2.2.2-005"]
def ranuSendBack (pathSwitchPair : Octets × Fin 8) : List RanuStep :=
  [.pathSwitchRequest, .rrcRelease pathSwitchPair.2]

end FiveGLean.TS33501
