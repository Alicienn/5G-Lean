/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33501.N2Mobility

/-!
# TS 33.501 clauses 6.9.3 to 6.9.6: registration with AMF change, key re-keying
and refresh, context synchronization and NAS reroute
-/

namespace FiveGLean.TS33501

open FiveGLean.Crypto.Kdf FiveGLean.TS24501.Security

/-! ## Mobility registration update (clause 6.9.3) -/

/-- What the source AMF holds. -/
structure HeldContext where
  supi : Octets
  current : Option SecCtx
  nonCurrent : Option SecCtx
  deriving DecidableEq, Repr

/-- The source AMF's answer to the context request. -/
inductive ContextResponse where
  | notRetrievable
  | current (supi : Octets) (ctx : Option SecCtx) (nonCurrent : Option SecCtx)
  /-- The response after a horizontal derivation; it stands for keyAmfHDerivationInd. -/
  | derived (supi : Octets) (kamf : Octets) (ksi : Ksi) (caps : UeSecurityCapabilities)
  deriving DecidableEq, Repr

/-- Whether the response indicates a horizontal K_AMF derivation (keyAmfHDerivationInd). -/
def ContextResponse.keyAmfHDerivationInd : ContextResponse → Bool
  | .derived _ _ _ _ => true
  | _ => false

/-- Invoked by the target AMF for a 5G-GUTI registration: a found UE whose request
passes the integrity check gets its SUPI and either the current context or,
under the horizontal policy, only the new K_AMF, the new ngKSI and the
capabilities, never the old K_AMF or a non-current context. -/
@[req "REQ-33501-6.9.3-012"]
def sourceContextRequest (found : Option HeldContext) (integrityOk horizontal : Bool)
    (ulCount : UInt32) (newKsi : Ksi) (caps : UeSecurityCapabilities) : ContextResponse :=
  match found with
  | none => .notRetrievable
  | some h =>
    if !integrityOk then .notRetrievable
    else if horizontal then
      match h.current with
      | some c => .derived h.supi (kamfPrime c.kamf (.idle ulCount)) newKsi caps
      | none => .current h.supi none h.nonCurrent
    else .current h.supi h.current h.nonCurrent

/-- A UE that the source AMF cannot identify, or whose request fails the integrity check,
gets the answer that its 5G-GUTI cannot be retrieved. -/
theorem unidentified_or_tampered (h : Option HeldContext) (integrityOk hz : Bool) (u : UInt32)
    (k : Ksi) (c : UeSecurityCapabilities) (hf : h = none ∨ integrityOk = false) :
    sourceContextRequest h integrityOk hz u k c = .notRetrievable := by
  rcases hf with rfl | rfl
  · rfl
  · cases h <;> rfl

/-- With a horizontal derivation nothing of the old context travels. -/
theorem horizontal_sends_only_new (h : HeldContext) (x : SecCtx) (u : UInt32) (k : Ksi)
    (c : UeSecurityCapabilities) (hc : h.current = some x) :
    sourceContextRequest (some h) true true u k c =
      .derived h.supi (kamfPrime x.kamf (.idle u)) k c := by
  simp [sourceContextRequest, hc]

/-- A found UE whose request passes the integrity check, with a local policy that changes
K_AMF: the response carries a K_AMF derived from the current one and the uplink NAS COUNT of
the Registration Request. -/
@[req "REQ-33501-6.9.3-013"]
theorem horizontal_policy_derives_new_kamf (h : HeldContext) (x : SecCtx) (ulCount : UInt32)
    (k : Ksi) (c : UeSecurityCapabilities) (hc : h.current = some x) :
    sourceContextRequest (some h) (integrityOk := true) (horizontal := true) ulCount k c =
      .derived h.supi (kamfPrime x.kamf (.idle ulCount)) k c := by
  simp [sourceContextRequest, hc]

/-- The local policy of the source AMF determines whether a horizontal derivation is
performed. -/
@[req "REQ-33501-6.9.3-011"]
theorem source_amf_local_policy_decides (h : HeldContext) (x : SecCtx) (ulCount : UInt32)
    (k : Ksi) (c : UeSecurityCapabilities) (hc : h.current = some x)
    (localPolicyHorizontal : Bool) :
    sourceContextRequest (some h) true (horizontal := localPolicyHorizontal) ulCount k c =
      if localPolicyHorizontal then .derived h.supi (kamfPrime x.kamf (.idle ulCount)) k c
      else .current h.supi h.current h.nonCurrent := by
  cases localPolicyHorizontal <;> simp [sourceContextRequest, hc]

/-- With a horizontal derivation the source AMF transfers the new K_AMF, the new ngKSI, the
UE security capabilities and the keyAmfHDerivationInd. -/
@[req "REQ-33501-6.9.3-014"]
theorem horizontal_transfer_carries_indication (h : HeldContext) (x : SecCtx)
    (ulCount : UInt32) (newKsi : Ksi) (caps : UeSecurityCapabilities)
    (hc : h.current = some x) :
    let response := sourceContextRequest (some h) true (horizontal := true) ulCount newKsi caps
    response = .derived h.supi (kamfPrime x.kamf (.idle ulCount)) newKsi caps ∧
      response.keyAmfHDerivationInd = true := by
  simp [sourceContextRequest, hc, ContextResponse.keyAmfHDerivationInd]

/-- The local policy of the source AMF decides between a horizontal derivation and the
transfer of the current context. -/
theorem local_policy_decides_horizontal (h : HeldContext) (x : SecCtx) (u : UInt32) (k : Ksi)
    (c : UeSecurityCapabilities) (hc : h.current = some x) :
    sourceContextRequest (some h) true true u k c =
        .derived h.supi (kamfPrime x.kamf (.idle u)) k c ∧
      sourceContextRequest (some h) true false u k c = .current h.supi h.current h.nonCurrent := by
  simp [sourceContextRequest, hc]

/-- The source AMF of an N2 handover builds the request from its current context; it reads
nothing of an older context. -/
def sourceRequestOfHeld (h : HeldContext) (s : SourceAmf) (horizontal : Bool) :
    Option CreateUeContext :=
  h.current.map fun c =>
    (sourceHandoverRequired { s with kamf := c.kamf, ngKsi := c.ksi } horizontal).1

/-- The request contains no data about an old security context: two source AMFs that differ
only in the old context send the same request. -/
@[req "REQ-33501-6.9.2.3.3-011"]
theorem no_old_context_in_request (h h' : HeldContext) (hc : h.current = h'.current)
    (s : SourceAmf) (horizontal : Bool) :
    sourceRequestOfHeld h s horizontal = sourceRequestOfHeld h' s horizontal := by
  simp [sourceRequestOfHeld, hc]

/-- What the source AMF keeps after answering: after a horizontal derivation it deletes its
non-current context. -/
def sourceAfterResponse (h : HeldContext) (horizontal : Bool) : HeldContext :=
  if horizontal then { h with nonCurrent := none } else h

/-- A horizontal derivation sends neither the old K_AMF nor a non-current context, and the
source AMF deletes its non-current context. -/
@[req "REQ-33501-6.9.3-015"]
theorem old_context_not_transferred (h : HeldContext) (x : SecCtx) (u : UInt32) (k : Ksi)
    (c : UeSecurityCapabilities) (hc : h.current = some x) :
    sourceContextRequest (some h) true true u k c =
        .derived h.supi (kamfPrime x.kamf (.idle u)) k c ∧
      (sourceAfterResponse h true).nonCurrent = none :=
  ⟨by simp [sourceContextRequest, hc], rfl⟩

/-- What the target AMF does with the answer. -/
inductive TargetStep where
  | identifyUser
  | storeContext
  /-- Use the derived K_AMF without authenticating: send a Security Mode Command
  with the change flag, new counts and new NAS keys. -/
  | smcWithKamfChange
  | authenticate
  /-- Use the received security context and protect the NAS messages, authentication
  included, with it. -/
  | useReceivedContext
  deriving DecidableEq, Repr

@[req "REQ-33501-6.9.3-010" "REQ-33501-6.9.3-016"]
def targetOnContext (useDerived : Bool) : ContextResponse → TargetStep
  | .notRetrievable => .identifyUser
  | .current _ _ _ => .storeContext
  | .derived _ _ _ _ => if useDerived then .smcWithKamfChange else .authenticate

/-- The security context that the target AMF received. -/
inductive ReceivedContext where
  | current (ctx nonCurrent : Option SecCtx)
  | derived (kamf : Octets) (ksi : Ksi) (caps : UeSecurityCapabilities)
  deriving DecidableEq, Repr

/-- The entry that the target AMF creates for the UE. -/
structure TargetEntry where
  supi : Octets
  context : ReceivedContext
  deriving DecidableEq, Repr

/-- A response with a SUPI makes the target AMF create an entry with the SUPI and store the
security context that was received. -/
@[req "REQ-33501-6.9.3-009"]
def targetCreateEntry : ContextResponse → Option TargetEntry
  | .notRetrievable => none
  | .current supi ctx nonCurrent => some ⟨supi, .current ctx nonCurrent⟩
  | .derived supi kamf ksi caps => some ⟨supi, .derived kamf ksi caps⟩

/-- The NAS Security Mode Command of a K_AMF change without authentication. -/
structure KamfChangeSmc where
  kamfChangeFlag : Bool
  replayedCapabilities : UeSecurityCapabilities
  algs : ChosenAlgs
  ksi : Ksi
  deriving DecidableEq, Repr

/-- The target AMF that uses the received K_AMF sends the change flag set, with the replayed
UE security capabilities, the selected algorithms and the ngKSI of the new K_AMF. -/
@[req "REQ-33501-6.9.3-017"]
def targetSmcWithKamfChange (caps : UeSecurityCapabilities) (algs : ChosenAlgs) (ksi : Ksi) :
    KamfChangeSmc :=
  { kamfChangeFlag := true, replayedCapabilities := caps, algs, ksi }

/-- The target resets the NAS COUNTs, derives new NAS keys and integrity
protects the command with the new K_NASint. -/
structure NewNasKeys where
  kNasInt : Octets
  kNasEnc : Octets
  counts : NasCountPairs
  deriving DecidableEq, Repr

def targetNewNasKeys (kamf : Octets) (a : ChosenAlgs) : NewNasKeys :=
  let k := amfNasKeys kamf (UInt8.ofNat a.integrity.val) (UInt8.ofNat a.ciphering.val)
  { kNasInt := k.1, kNasEnc := k.2, counts := {} }

/-- The target AMF resets the NAS COUNTs to zero and derives K_NASint and K_NASenc from the new
K_AMF with the selected algorithm identifiers. -/
@[req "REQ-33501-6.9.3-018"]
theorem target_resets_counts_and_derives_keys (kamf : Octets) (a : ChosenAlgs) :
    (targetNewNasKeys kamf a).counts = { threeGpp := (0, 0), nonThreeGpp := (0, 0) } ∧
      (targetNewNasKeys kamf a).kNasInt =
        algKey kamf .nasInt (UInt8.ofNat a.integrity.val) 128 ∧
      (targetNewNasKeys kamf a).kNasEnc =
        algKey kamf .nasEnc (UInt8.ofNat a.ciphering.val) 128 := ⟨rfl, rfl, rfl⟩

/-- Horizontal K_AMF derivation at the AMF, at a mobility registration update or a multiple
registration in the same PLMN: K_AMF' with the uplink NAS COUNT of the Registration Request,
new NAS keys with both NAS COUNTs at zero, and a NAS Security Mode Command that carries
K_AMF_change_flag. -/
@[req "REQ-33501-6.7.2-004"]
def amfHorizontalKamfSmc (kamf : Octets) (regCount : UInt32) (l : AlgorithmLists)
    (nullAllowed : Bool) (caps : UeSecurityCapabilities) (ksi : Ksi) (n26 : Bool)
    (eps : ChosenAlgs) : Option (NewNasKeys × NasSmcCommand) :=
  let k := kamfPrime kamf (.idle regCount)
  (amfSmcCommand l nullAllowed caps ksi n26 eps true).map fun c =>
    ({ targetNewNasKeys k c.algs with counts := {} }, { c with kamfChangeFlag := true })

/-- When it derives K_AMF horizontally, the AMF sets the uplink and downlink NAS COUNTs of
both accesses to zero. -/
@[req "REQ-33501-6.7.2-013"]
theorem horizontal_derivation_zeroes_counts (kamf : Octets) (regCount : UInt32)
    (l : AlgorithmLists) (nullAllowed : Bool) (caps : UeSecurityCapabilities) (ksi : Ksi)
    (n26 : Bool) (eps : ChosenAlgs) (keys : NewNasKeys) (cmd : NasSmcCommand)
    (h : amfHorizontalKamfSmc kamf regCount l nullAllowed caps ksi n26 eps = some (keys, cmd)) :
    keys.counts = { threeGpp := (0, 0), nonThreeGpp := (0, 0) } := by
  simp only [amfHorizontalKamfSmc, Option.map_eq_some_iff] at h
  obtain ⟨c, _, hc⟩ := h
  cases hc
  rfl

/-- The target AMF sends the NAS Security Mode Command with its MAC under the new
K_NASint. -/
@[req "REQ-33501-6.9.3-019"]
def targetProtectSmc (mac : Octets → Octets → BitVec 32) (kamf : Octets) (a : ChosenAlgs)
    (smc : Octets) : Octets × BitVec 32 :=
  (smc, mac (targetNewNasKeys kamf a).kNasInt smc)

/-- The UE on the change flag: derives K_AMF' with the uplink COUNT of its Registration
Request, the NAS keys, and a new initial K_gNB with NCC 0. K_gNB takes the uplink NAS COUNT
of the NAS Security Mode Complete (clause 6.8), which is 0 for the new K_AMF. -/
structure UeRekeyed where
  kamf : Octets
  ksi : Ksi
  nas : NewNasKeys
  as : Chain
  deriving DecidableEq, Repr

@[req "REQ-33501-6.9.3-023"]
def ueOnSmcWithChange (kamf : Octets) (ksi : Ksi) (regCount : UInt32) (a : ChosenAlgs) : UeRekeyed :=
  let k := kamfPrime kamf (.idle regCount)
  { kamf := k, ksi, nas := targetNewNasKeys k a,
    as := initialChain (kgnb k 0 .threeGpp) }

/-- UE and source AMF obtain the same new K_AMF. -/
theorem ue_rekey_matches (h : HeldContext) (x : SecCtx) (u : UInt32) (k k' : Ksi)
    (c : UeSecurityCapabilities) (a : ChosenAlgs) (hc : h.current = some x) :
    sourceContextRequest (some h) true true u k c =
      .derived h.supi (ueOnSmcWithChange x.kamf k' u a).kamf k c := by
  simp [sourceContextRequest, hc, ueOnSmcWithChange]

/-- The UE associates the new initial K_gNB with NCC 0 and resets the NAS COUNTs. -/
theorem ue_rekey_resets (kamf : Octets) (ksi : Ksi) (u : UInt32) (a : ChosenAlgs) :
    (ueOnSmcWithChange kamf ksi u a).as.ncc = 0 ∧
      (ueOnSmcWithChange kamf ksi u a).nas.counts = {} :=
  ⟨rfl, rfl⟩

/-- The UE associates the new initial K_gNB with an NCC of zero and resets the uplink and
downlink NAS COUNTs of both connections to zero. -/
@[req "REQ-33501-6.9.3-024"]
theorem ue_rekey_resets_to_zero (kamf : Octets) (ksi : Ksi) (u : UInt32) (a : ChosenAlgs) :
    (ueOnSmcWithChange kamf ksi u a).as.ncc = 0 ∧
      (ueOnSmcWithChange kamf ksi u a).nas.counts =
        { threeGpp := (0, 0), nonThreeGpp := (0, 0) } := ⟨rfl, rfl⟩

/-- The UE derives the new K_AMF and NAS keys and checks the MAC of the command with the new
K_NASint; it goes on only when the check succeeds. -/
def ueCheckSmc (mac : Octets → Octets → BitVec 32) (kamf : Octets) (ksi : Ksi)
    (regCount : UInt32) (a : ChosenAlgs) (msg : Octets × BitVec 32) : Option UeRekeyed :=
  let u := ueOnSmcWithChange kamf ksi regCount a
  if mac u.nas.kNasInt msg.1 = msg.2 then some u else none

/-- On a NAS Security Mode Command with K_AMF_change_flag set to 1 the UE takes the current K_AMF
identified by the received ngKSI and derives K_AMF' from it with the uplink NAS COUNT that it sent
in the Registration Request. It assigns the received ngKSI to K_AMF', derives the new K_NASint and
K_NASenc from it and checks the command with the new K_NASint. -/
@[req "REQ-33501-6.9.3-020" "REQ-33501-6.9.3-021" "REQ-33501-6.9.3-022"]
def ueOnKamfChangeCommand (mac : Octets → Octets → BitVec 32) (currentKamf : Ksi → Option Octets)
    (regCount : UInt32) (smc : KamfChangeSmc) (msg : Octets × BitVec 32) : Option UeRekeyed :=
  if smc.kamfChangeFlag then
    (currentKamf smc.ksi).bind fun kamf =>
      let k := kamfPrime kamf (.idle regCount)
      let kNasInt := algKey k .nasInt (UInt8.ofNat smc.algs.integrity.val) 128
      let kNasEnc := algKey k .nasEnc (UInt8.ofNat smc.algs.ciphering.val) 128
      if mac kNasInt msg.1 = msg.2 then
        some { kamf := k, ksi := smc.ksi, nas := { kNasInt, kNasEnc, counts := {} },
               as := { key := kgnb k 0 .threeGpp, ncc := 0 } }
      else none
  else none

/-- The UE accepts the command that the target AMF protected. -/
theorem ue_accepts_target_smc (mac : Octets → Octets → BitVec 32) (kamf smc : Octets)
    (ksi : Ksi) (u : UInt32) (a : ChosenAlgs) :
    ueCheckSmc mac kamf ksi u a (targetProtectSmc mac (kamfPrime kamf (.idle u)) a smc) =
      some (ueOnSmcWithChange kamf ksi u a) :=
  ite_eq_left rfl

/-- K_AMF and ngKSI as stored on the USIM and in the ME. -/
structure MeStores where
  usim : Octets × Ksi
  me : Octets × Ksi
  deriving DecidableEq, Repr

/-- After a successful registration the ME replaces K_AMF and ngKSI on both USIM and ME. -/
@[req "REQ-33501-6.9.3-025"]
def meReplaceStored (success : Bool) (new : Octets × Ksi) (s : MeStores) : MeStores :=
  if success then { usim := new, me := new } else s

/-! ## Re-keying and refresh (clause 6.9.4) -/

/-- The AS key changes on the fly. -/
inductive AsKeyChange where
  | pdcpCountWrap
  | newAka
  | handoverSync
  | nativeContextAfterEutran
  | newKgnbFromKamf
  deriving DecidableEq, Repr

/-- The gNB refreshes K_gNB and the AS keys below it when a PDCP COUNT is about to be re-used
with the same radio bearer identity and K_gNB. -/
@[req "REQ-33501-6.9.4.1-001"]
def gnbKeyRefresh (count limit : Nat) (kgnbKey : Octets) (cell : TargetCell) (enc int : UInt8) :
    Option (Octets × AsKeys) :=
  if limit ≤ count then some (kngStar kgnbKey cell, gnbAsKeys (kngStar kgnbKey cell) enc int)
  else none

/-- The AMF re-keys the AS when a security context other than the active one is to be
activated, by sending a fresh K_gNB from it. -/
@[req "REQ-33501-6.9.4.1-003"]
def amfAsRekey (activeKamf newKamf : Octets) (ulCount : UInt32) : Option InitialContextSetupKey :=
  if newKamf = activeKamf then none else some (amfSendKgnb newKamf ulCount)

/-- The K_gNB of the re-keying and the K_RRCenc, K_RRCint, K_UPenc and K_UPint that the gNB
derives from it for the chosen algorithms. -/
@[req "REQ-33501-6.9.4.1-002"]
def asRekeyedKeys (activeKamf newKamf : Octets) (ulCount : UInt32) (ciphering integrity : UInt8) :
    Option (Octets × AsKeys) :=
  (amfAsRekey activeKamf newKamf ulCount).map fun setup =>
    (setup.kgnb,
      { rrcEnc := algKey setup.kgnb .rrcEnc ciphering 128
        rrcInt := algKey setup.kgnb .rrcInt integrity 128
        upEnc := algKey setup.kgnb .upEnc ciphering 128
        upInt := algKey setup.kgnb .upInt integrity 128 })

/-- The AMF re-keys K_NASint and K_NASenc when a NAS security context (K_AMF and algorithms)
other than the active one is to be activated. -/
def amfNasKeyChange (active new : Octets × ChosenAlgs) : Option NewNasKeys :=
  if new = active then none else some (targetNewNasKeys new.1 new.2)

@[req "REQ-33501-6.9.4.1-006"]
theorem nas_rekey_on_new_context (active new : Octets × ChosenAlgs) (h : new ≠ active) :
    amfNasKeyChange active new = some (targetNewNasKeys new.1 new.2) := by
  simp [amfNasKeyChange, h]

/-- A new NAS security context re-keys K_NASenc and K_NASint. -/
@[req "REQ-33501-6.9.4.1-005"]
theorem nas_rekey_renews_knas_keys (active : Octets × ChosenAlgs) (kamf : Octets)
    (a : ChosenAlgs) (h : (kamf, a) ≠ active) :
    ∃ keys, amfNasKeyChange active (kamf, a) = some keys ∧
      keys.kNasEnc = algKey kamf .nasEnc (UInt8.ofNat a.ciphering.val) 128 ∧
      keys.kNasInt = algKey kamf .nasInt (UInt8.ofNat a.integrity.val) 128 := by
  refine ⟨_, nas_rekey_on_new_context active (kamf, a) h, rfl, rfl⟩

/-- After a primary authentication the new NAS keys come from the new K_AMF (Annex A.8). -/
@[req "REQ-33501-6.9.4.2-001"]
theorem new_nas_keys_from_new_kamf (active : Octets × ChosenAlgs) (kamf : Octets)
    (a : ChosenAlgs) (h : (kamf, a) ≠ active) :
    ∃ keys, amfNasKeyChange active (kamf, a) = some keys ∧
      keys.kNasInt = algKey kamf .nasInt (UInt8.ofNat a.integrity.val) 128 ∧
      keys.kNasEnc = algKey kamf .nasEnc (UInt8.ofNat a.ciphering.val) 128 := by
  refine ⟨_, nas_rekey_on_new_context active (kamf, a) h, rfl, rfl⟩

/-- The keys below a new K_AMF while the hierarchy is re-keyed one step after another. -/
structure HierarchyRekey where
  kamf : Octets
  nas : Option NewNasKeys := none
  kgnb : Option InitialContextSetupKey := none
  deriving DecidableEq, Repr

/-- The first step re-keys K_AMF. -/
def rekeyKamf (newKamf : Octets) : HierarchyRekey := { kamf := newKamf }

/-- The second step takes new NAS keys from it into use, with a NAS SMC. -/
def rekeyNas (a : ChosenAlgs) (h : HierarchyRekey) : HierarchyRekey :=
  { h with nas := some (targetNewNasKeys h.kamf a) }

/-- The last step re-keys K_gNB, with the uplink NAS COUNT of that NAS SMC; it is not open
before the NAS keys are in use. -/
def rekeyAccess (smcCount : UInt32) (h : HierarchyRekey) : Option HierarchyRekey :=
  h.nas.map fun _ => { h with kgnb := some (amfSendKgnb h.kamf smcCount) }

/-- The whole hierarchy is re-keyed in the order K_AMF, NAS keys, K_gNB. -/
@[req "REQ-33501-6.9.4.1-007"]
theorem hierarchy_rekey_order (newKamf : Octets) (a : ChosenAlgs) (smcCount : UInt32) :
    rekeyAccess smcCount (rekeyKamf newKamf) = none ∧
      rekeyAccess smcCount (rekeyNas a (rekeyKamf newKamf)) =
        some { kamf := newKamf, nas := some (targetNewNasKeys newKamf a),
               kgnb := some (amfSendKgnb newKamf smcCount) } :=
  ⟨rfl, rfl⟩

/-- NAS keys must change before the COUNT wraps; the AMF can authenticate, take a
native context with low counts, or derive horizontally. -/
inductive NasRekeyAction where
  | authenticate
  /-- Horizontal derivation with this uplink NAS COUNT of an initial NAS message. -/
  | horizontalKamf (ulCount : UInt32)
  | useNativeContext
  deriving DecidableEq, Repr

/-- The ways to fresh NAS keys that are open to the AMF when the COUNTs are about to wrap or
its local policy asks a refresh: a primary authentication, a horizontal derivation with the
uplink NAS COUNT of a received initial NAS message (`initialMessage`), or a native context with
low COUNTs when it holds one. The local policy picks one of them. -/
@[req "REQ-33501-6.9.4.3-001"]
def amfNasRekeyOptions (aboutToWrap policyRefresh nativeLowCount : Bool)
    (initialMessage : Option UInt32) : List NasRekeyAction :=
  if !(aboutToWrap || policyRefresh) then []
  else .authenticate :: (initialMessage.map .horizontalKamf).toList ++
    (if nativeLowCount then [.useNativeContext] else [])

/-- Before the uplink or the downlink NAS COUNT of the current security context wraps around,
that is once one of them reaches `threshold`, the AMF activates fresh NAS keys: those of a native
context that it holds with both NAS COUNTs still below the threshold, else those of a primary
authentication run. -/
@[req "REQ-33501-6.9.4.2-002"]
def amfActivatesBeforeWrap (ulCount dlCount threshold : Nat) (nativeCounts : Option (Nat × Nat)) :
    Option NasRekeyAction :=
  if threshold ≤ ulCount ∨ threshold ≤ dlCount then
    match nativeCounts with
    | some (ul, dl) =>
      if ul < threshold ∧ dl < threshold then some .useNativeContext else some .authenticate
    | none => some .authenticate
  else none

theorem rekey_before_wrap (p n : Bool) (m : Option UInt32) :
    NasRekeyAction.authenticate ∈ amfNasRekeyOptions true p n m := by
  simp [amfNasRekeyOptions]

/-- After a horizontal refresh both sides derive K_AMF' with the uplink NAS COUNT of the
initial NAS message and new NAS keys for the algorithms in use with zero COUNTs, and with AS
security in place a new initial K_gNB with NCC 0. K_gNB takes the uplink NAS COUNT of the NAS
Security Mode Complete that activates the new K_AMF (clauses 6.8 and 6.9.4.4), which is 0. -/
@[req "REQ-33501-6.9.4.3-003" "REQ-33501-6.9.4.3-004"]
def refreshKamf (kamf : Octets) (ulCount : UInt32) (a : ChosenAlgs) (asActive : Bool) :
    NewNasKeys × Option Chain :=
  let k := kamfPrime kamf (.idle ulCount)
  ({ targetNewNasKeys k a with counts := {} },
    if asActive then some { key := kgnb k 0 .threeGpp, ncc := 0 } else none)

/-- In a horizontal refresh the UE derives K_AMF' with the uplink NAS COUNT that it sent in the
initial NAS message, derives the new NAS keys from K_AMF' and the algorithms in use, and sets
the uplink and downlink NAS COUNTs of both accesses to zero. -/
@[req "REQ-33501-6.9.4.3-002"]
theorem refresh_from_sent_count (kamf : Octets) (sentUlCount : UInt32) (a : ChosenAlgs)
    (asActive : Bool) :
    (refreshKamf kamf sentUlCount a asActive).1 =
      { kNasInt := algKey (kamfPrime kamf (.idle sentUlCount)) .nasInt
          (UInt8.ofNat a.integrity.val) 128
        kNasEnc := algKey (kamfPrime kamf (.idle sentUlCount)) .nasEnc
          (UInt8.ofNat a.ciphering.val) 128
        counts := { threeGpp := (0, 0), nonThreeGpp := (0, 0) } } := by
  simp only [refreshKamf, targetNewNasKeys, amfNasKeys]

/-- On a key change on the fly the UE derives a temporary K_gNB from K_AMF and the uplink
NAS COUNT of the last Security Mode Complete, then K_NG-RAN* from it; the gNB uses the same
K_gNB received from the AMF. -/
@[req "REQ-33501-6.9.4.4-010" "REQ-33501-6.9.4.4-011"]
def onTheFlyKey (kamf : Octets) (smcCount : UInt32) (t : TargetCell) : Octets :=
  kngStar (kgnb kamf smcCount .threeGpp) t

/-- The K_gNB that the gNB received from the AMF is the basis of its K_NG-RAN* derivations,
and it gives the key that the UE derives from its temporary K_gNB. -/
@[req "REQ-33501-6.9.4.4-012"]
theorem gnb_basis_is_received_kgnb (kamf : Octets) (smcCount : UInt32) (t : TargetCell) :
    kngStar (amfSendKgnb kamf smcCount).kgnb t = onTheFlyKey kamf smcCount t :=
  rfl

/-- A new K_gNB from the current K_AMF needs a fresh uplink NAS COUNT, from a NAS SMC run
first (`freshSmcCount`). -/
@[req "REQ-33501-6.9.4.4-005"]
def amfKgnbFromCurrentKamf (kamf : Octets) (freshSmcCount : Option UInt32) :
    Option InitialContextSetupKey :=
  freshSmcCount.map (amfSendKgnb kamf)

/-- What the AMF does next to create a new K_gNB from the current K_AMF. -/
inductive KgnbRenewalStep where
  | runNasSecurityModeProcedure
  | modifyUeContext (message : InitialContextSetupKey)
  deriving DecidableEq, Repr

/-- To create a new K_gNB from the current K_AMF, the AMF first runs a NAS security mode
command procedure when that has not yet given it a fresh uplink NAS COUNT, and only then sends
the new key. -/
@[req "REQ-33501-6.9.4.4-006"]
def amfRenewKgnb (kamf : Octets) (freshSmcCount : Option UInt32) : KgnbRenewalStep :=
  match amfKgnbFromCurrentKamf kamf freshSmcCount with
  | some message => .modifyUeContext message
  | none => .runNasSecurityModeProcedure

/-- The temporary K_gNB of the UE after a handover with a NASC is processed as in a key
change on the fly. -/
@[req "REQ-33501-6.9.2.3.4-015"]
theorem temporary_kgnb_processed (s old : UeNas) (kamfChangeFlag : Bool) (c : UInt32)
    (t : TargetCell) :
    (ueTemporaryKgnb (some s) old true kamfChangeFlag c).2.map (kngStar · t) =
      some (onTheFlyKey s.kamf (if kamfChangeFlag then reservedCount else c) t) :=
  rfl

/-- The command of the intra-cell handover that changes the current K_gNB. -/
structure IntraCellHandover where
  keyChange : Bool
  cell : TargetCell
  deriving DecidableEq, Repr

/-- The gNB indicates the key change on the fly and runs an intra-cell handover, with the
same K_NG-RAN* derivation as any handover, on the current cell. -/
@[req "REQ-33501-6.9.4.4-007" "REQ-33501-6.9.4.4-009" "REQ-33501-6.9.4.5-001"]
def onTheFlyHandover (kgnbTemp : Octets) (current : TargetCell) : IntraCellHandover × Octets :=
  ({ keyChange := true, cell := current }, kngStar kgnbTemp current)

@[req "REQ-33501-6.9.4.4-008"]
theorem on_the_fly_is_normal_derivation (kgnbTemp : Octets) (current : TargetCell) :
    (onTheFlyHandover kgnbTemp current).2 =
      (sourceDerive (initialChain kgnbTemp) none current).key :=
  rfl

/-- The conditions for an AS re-keying, and a failed one requiring another NAS SMC first. -/
structure RekeyState where
  needsNasSmc : Bool := false
  deriving DecidableEq, Repr

def mayRekeyAs : AsKeyChange → Bool
  | .pdcpCountWrap => false
  | _ => true

/-- K_gNB re-keying may be used after a successful AKA run, to synchronize the NAS and AS
contexts in a handover, and to re-activate a non-current native context after a handover from
E-UTRAN. -/
@[req "REQ-33501-6.9.4.4-001" "REQ-33501-6.9.4.4-002" "REQ-33501-6.9.4.4-003"
  "REQ-33501-6.9.4.4-004"]
theorem as_rekey_conditions :
    mayRekeyAs .newAka = true ∧ mayRekeyAs .handoverSync = true ∧
      mayRekeyAs .nativeContextAfterEutran = true := ⟨rfl, rfl, rfl⟩

/-- The three changes on the fly are performed: a local refresh when the PDCP COUNT is about
to wrap, and a re-keying from a K_AMF other than the active one, as it comes from an AKA run or
from a native context after a handover from E-UTRAN. -/
@[req "REQ-33501-6.9.4.1-004"]
theorem on_the_fly_changes_possible (count limit : Nat) (hw : limit ≤ count) (kg : Octets)
    (cell : TargetCell) (enc int : UInt8) (activeKamf kamfOfAkaRun nativeKamfAfterEutran : Octets)
    (ha : kamfOfAkaRun ≠ activeKamf) (hn : nativeKamfAfterEutran ≠ activeKamf)
    (ulCount : UInt32) :
    (gnbKeyRefresh count limit kg cell enc int).isSome = true ∧
      amfAsRekey activeKamf kamfOfAkaRun ulCount = some (amfSendKgnb kamfOfAkaRun ulCount) ∧
      amfAsRekey activeKamf nativeKamfAfterEutran ulCount =
        some (amfSendKgnb nativeKamfAfterEutran ulCount) := by
  simp [gnbKeyRefresh, amfAsRekey, hw, ha, hn]

def afterAsRekey (succeeded : Bool) : RekeyState := { needsNasSmc := !succeeded }

def afterNasSmc (_ : RekeyState) : RekeyState := { needsNasSmc := false }

def amfMayStartAsRekey (s : RekeyState) : Bool := !s.needsNasSmc

/-- After a failed AS re-keying the AMF completes another NAS SMC before the next one. -/
theorem rekey_after_failure_needs_smc :
    amfMayStartAsRekey (afterAsRekey false) = false ∧
      amfMayStartAsRekey (afterNasSmc (afterAsRekey false)) = true :=
  ⟨rfl, rfl⟩

/-- The NH chain after a context modification: it starts again at the new K_gNB, and the
next NH comes from the K_AMF of the current NAS context. -/
def afterContextModification (kamfCurrent newKgnb : Octets) (_old : Chain) : Chain × Chain :=
  (initialChain newKgnb, (initialChain newKgnb).next kamfCurrent)

/-- No old NH survives the context modification. -/
@[req "REQ-33501-6.9.4.4-015"]
theorem old_nh_deleted (kamfCurrent newKgnb : Octets) (old old' : Chain) :
    afterContextModification kamfCurrent newKgnb old =
      afterContextModification kamfCurrent newKgnb old' :=
  rfl

@[req "REQ-33501-6.9.4.4-016"]
theorem fresh_nh_from_current_kamf (kamfCurrent newKgnb : Octets) (old : Chain) :
    (afterContextModification kamfCurrent newKgnb old).2.key = nextHop kamfCurrent newKgnb :=
  rfl

/-- The AS re-keying that the AMF initiates, with the key it would send: none while a NAS SMC
is still needed. -/
def amfInitiateAsRekey (s : RekeyState) (key : InitialContextSetupKey) :
    Option InitialContextSetupKey :=
  if amfMayStartAsRekey s then some key else none

/-- After a failed AS re-keying the AMF initiates no new one until another NAS security mode
procedure is complete. -/
@[req "REQ-33501-6.9.4.4-013"]
theorem failed_rekey_waits_for_nas_smc (key : InitialContextSetupKey) :
    amfInitiateAsRekey (afterAsRekey (succeeded := false)) key = none ∧
      amfInitiateAsRekey (afterNasSmc (afterAsRekey (succeeded := false))) key = some key :=
  ⟨rfl, rfl⟩

/-! ## Synchronization of security procedures (clause 6.9.5) -/

/-- The procedures running between AMF and UE. -/
structure Ongoing where
  nasSmc : Bool := false
  /-- An N2 procedure carrying a new key (or a UE context modification). -/
  n2NewKey : Bool := false
  /-- A handover to another AMF or to an MME has been started. -/
  interAmfHandover : Bool := false
  authentication : Bool := false
  deriving DecidableEq, Repr

/-- The actions an AMF may want to start. -/
inductive AmfAction where
  | nasSecurityModeCommand
  | n2NewKeyProcedure
  /-- An inter-AMF or inter-system handover, with or without a change of K_AMF. -/
  | interAmfHandover (kamfChange : Bool)
  | downlinkNas
  | contextTransfer
  | primaryAuthentication
  deriving DecidableEq, Repr

/-- The collision rules, for one NAS connection. -/
def mayStart (o : Ongoing) : AmfAction → Bool
  | .n2NewKeyProcedure => !o.nasSmc
  | .nasSecurityModeCommand => !o.n2NewKey && !o.authentication && !o.nasSmc
  | .interAmfHandover kamfChange => !o.nasSmc && (kamfChange || !o.n2NewKey)
  | .downlinkNas => !o.interAmfHandover
  | .contextTransfer => !o.nasSmc
  | .primaryAuthentication => !o.nasSmc && !o.authentication

/-- What the AMF initiates: an action that collides with an ongoing procedure is not
initiated. -/
def amfInitiate (o : Ongoing) (action : AmfAction) : Option AmfAction :=
  if mayStart o action then some action else none

/-- No N2 procedure with a new key while a NAS Security Mode Command procedure is ongoing. -/
@[req "REQ-33501-6.9.5.1-003"]
theorem no_n2_new_key_during_nas_smc (o : Ongoing) (h : o.nasSmc = true) :
    amfInitiate o .n2NewKeyProcedure = none := by
  simp [amfInitiate, mayStart, h]

/-- No NAS Security Mode Command while an N2 procedure with a new key is ongoing. -/
@[req "REQ-33501-6.9.5.1-004"]
theorem no_nas_smc_during_n2_new_key (o : Ongoing) (h : o.n2NewKey = true) :
    amfInitiate o .nasSecurityModeCommand = none := by
  simp [amfInitiate, mayStart, h]

/-- An inter-AMF or inter-RAT handover waits for the completion of the NAS SMC procedure. -/
@[req "REQ-33501-6.9.5.1-005"]
theorem handover_waits_for_nas_smc (o : Ongoing) (h : o.nasSmc = true) (kamfChange : Bool) :
    amfInitiate o (.interAmfHandover kamfChange) = none ∧
      amfInitiate { o with nasSmc := false } (.interAmfHandover (kamfChange := true)) =
        some (.interAmfHandover true) := by
  simp [amfInitiate, mayStart, h]

/-- An inter-AMF handover that keeps K_AMF waits for the completion of the UE Context
Modification that takes a new K_gNB into use. -/
@[req "REQ-33501-6.9.5.1-006"]
theorem handover_waits_for_context_modification (o : Ongoing) (h : o.n2NewKey = true)
    (idle : o.nasSmc = false) :
    amfInitiate o (.interAmfHandover (kamfChange := false)) = none ∧
      amfInitiate { o with n2NewKey := false } (.interAmfHandover (kamfChange := false)) =
        some (.interAmfHandover false) := by
  simp [amfInitiate, mayStart, h, idle]

/-- The context of a UE is not transferred while a NAS SMC procedure is running. -/
@[req "REQ-33501-6.9.5.2-004"]
theorem context_transfer_waits_for_nas_smc (o : Ongoing) (h : o.nasSmc = true) :
    amfInitiate o .contextTransfer = none := by
  simp [amfInitiate, mayStart, h]

/-- How an inter-AMF or inter-system handover that does not complete ends. -/
inductive HandoverAbort where
  | failed
  | cancelled
  deriving DecidableEq, Repr

/-- The source AMF learns that the handover has failed or has been cancelled. -/
def onHandoverAbort (o : Ongoing) (_end : HandoverAbort) : Ongoing :=
  { o with interAmfHandover := false }

@[req "REQ-33501-6.9.5.1-007"]
theorem no_downlink_during_handover (o : Ongoing) (h : o.interAmfHandover = true)
    (e : HandoverAbort) :
    mayStart o .downlinkNas = false ∧ mayStart (onHandoverAbort o e) .downlinkNas = true := by
  simp [mayStart, onHandoverAbort, h]

/-- The context of a UE is not transferred while a NAS SMC is running. -/
theorem no_transfer_during_smc (o : Ongoing) (h : o.nasSmc = true) :
    mayStart o .contextTransfer = false := by
  simp [mayStart, h]

/-- Never a NAS SMC and a new-key N2 procedure at once. -/
theorem smc_and_n2_exclusive (o : Ongoing) :
    (o.n2NewKey = true → mayStart o .nasSecurityModeCommand = false) ∧
      (o.nasSmc = true → mayStart o .n2NewKeyProcedure = false) := by
  constructor <;> intro h <;> simp [mayStart, h]

/-- With two NAS connections, the AMF starts authentication or a NAS SMC on one only when
neither runs on the other. -/
def mayStartOnSecondConnection (first : Ongoing) : Bool := !first.authentication && !first.nasSmc

/-- What the AMF initiates on the second NAS connection: no primary authentication and no NAS
SMC while one of them runs on the first. -/
def amfInitiateOnSecondConnection (first : Ongoing) (action : AmfAction) : Option AmfAction :=
  match action with
  | .primaryAuthentication | .nasSecurityModeCommand =>
    if mayStartOnSecondConnection first then some action else none
  | _ => some action

/-- Primary authentication and the NAS SMC that takes the new context into use run on one NAS
signalling connection at a time. -/
@[req "REQ-33501-6.9.5.2-002" "REQ-33501-6.9.5.2-003"]
theorem one_connection_at_a_time (first : Ongoing)
    (h : first.authentication = true ∨ first.nasSmc = true) :
    amfInitiateOnSecondConnection first .primaryAuthentication = none ∧
      amfInitiateOnSecondConnection first .nasSecurityModeCommand = none := by
  rcases h with h | h <;>
    simp [amfInitiateOnSecondConnection, mayStartOnSecondConnection, h]

/-- How far the primary authentication on the first NAS connection went. -/
inductive FirstAuthentication where
  | notStarted
  | ongoing
  | complete
  deriving DecidableEq, Repr

/-- The UE's NAS registration over a second NAS connection, to an AMF of network `network`.
`first` is the network of the first NAS connection and how far its primary authentication went.
While that authentication is not complete the UE does not initiate a registration to an AMF of
the same network. -/
@[req "REQ-33501-6.9.5.2-005"]
def ueInitiatesSecondRegistration (first : Octets × FirstAuthentication) (network : Octets)
    (registrationRequest : Octets) : Option Octets :=
  if network = first.1 ∧ first.2 ≠ .complete then none else some registrationRequest

/-! ## AMF re-allocation by NAS reroute (clause 6.9.6) -/

/-- What the initial AMF hands to the target AMF. -/
structure Reroute where
  registrationRequest : Octets
  context : ContextResponse
  deriving DecidableEq, Repr

@[req "REQ-33501-6.9.6-001" "REQ-33501-6.9.6-002"]
def initialAmfReroute (clearRequest : Octets) (h : HeldContext) (horizontal : Bool)
    (ulCount : UInt32) (ksi : Ksi) (caps : UeSecurityCapabilities) : Reroute :=
  { registrationRequest := clearRequest,
    context := sourceContextRequest (some h) true horizontal ulCount ksi caps }

/-- With a horizontal derivation the target runs a NAS SMC; otherwise it uses the
received context for protected messages, authentication included. -/
def targetAfterReroute : ContextResponse → TargetStep
  | .derived _ _ _ _ => .smcWithKamfChange
  | .current _ _ _ => .useReceivedContext
  | .notRetrievable => .identifyUser

/-- The initial AMF sends the current context when it keeps K_AMF, else the derived context
with the keyAmfHDerivationInd. -/
@[req "REQ-33501-6.9.6-003"]
theorem initial_amf_sends_current_or_derived (clearRequest : Octets) (h : HeldContext)
    (x : SecCtx) (ulCount : UInt32) (ksi : Ksi) (caps : UeSecurityCapabilities)
    (hc : h.current = some x) :
    (initialAmfReroute clearRequest h (horizontal := false) ulCount ksi caps).context =
        .current h.supi h.current h.nonCurrent ∧
      (initialAmfReroute clearRequest h (horizontal := true) ulCount ksi caps).context =
        .derived h.supi (kamfPrime x.kamf (.idle ulCount)) ksi caps ∧
      (initialAmfReroute clearRequest h (horizontal := true) ulCount ksi
        caps).context.keyAmfHDerivationInd = true := by
  simp [initialAmfReroute, sourceContextRequest, hc, ContextResponse.keyAmfHDerivationInd]

/-- A response with the keyAmfHDerivationInd makes the target AMF initiate a NAS SMC. -/
@[req "REQ-33501-6.9.6-004"]
theorem derivation_indication_starts_nas_smc (response : ContextResponse)
    (h : response.keyAmfHDerivationInd = true) :
    targetAfterReroute response = .smcWithKamfChange := by
  cases response <;> simp_all [ContextResponse.keyAmfHDerivationInd, targetAfterReroute]

/-- Without keyAmfHDerivationInd the target AMF uses the received security context: the NAS
message it sends, an authentication request when authentication is needed, is protected with
K_NASint of that context. -/
@[req "REQ-33501-6.9.6-005"]
def targetRerouteMessage (mac : Octets → Octets → BitVec 32) (needsAuthentication : Bool)
    (authenticationRequest other : Octets) : ContextResponse → Option (Octets × BitVec 32)
  | .current _ (some ctx) _ =>
    ctx.algs.map fun a =>
      let message := if needsAuthentication then authenticationRequest else other
      (message, mac (algKey ctx.kamf .nasInt (UInt8.ofNat a.integrity.val) 128) message)
  | _ => none

/-! ## Context modification and handover (clause 6.9.2) -/

/-- The message that modifies the security context in the gNB, with the fresh K_gNB. -/
structure UeContextModification where
  kgnb : Octets
  deriving DecidableEq, Repr

/-- The AMF computes a fresh K_gNB from K_AMF (Annex A.9) and transfers it to the gNB. -/
@[req "REQ-33501-6.9.2.2-001"]
def amfContextModification (kamf : Octets) (count : UInt32) : UeContextModification :=
  ⟨kgnb kamf count .threeGpp⟩

/-- The gNB and the UE compute K_NG-RAN* from the fresh K_gNB and use it as their K_gNB. -/
def useFreshKgnb (m : UeContextModification) (cell : TargetCell) : Octets := kngStar m.kgnb cell

/-- The K_gNB that the gNB and the UE use after a context modification. -/
structure FreshKgnbInUse where
  gnbKgnb : Octets
  ueKgnb : Octets
  deriving DecidableEq, Repr

/-- The gNB computes K_NG-RAN* for the cell from the fresh K_gNB it received, the UE from the
fresh K_gNB it derives itself (Annex A.11 or A.12, by the kind of cell). Both then use the
computed K_NG-RAN* as their K_gNB/K_eNB. -/
@[req "REQ-33501-6.9.2.2-003"]
def useFreshKngRanAsKgnb (received : UeContextModification) (kamfUe : Octets) (count : UInt32)
    (cell : TargetCell) : FreshKgnbInUse :=
  { gnbKgnb := kngStar received.kgnb cell
    ueKgnb := kngStar (kgnb kamfUe count .threeGpp) cell }

/-- AMF and ME compute the same fresh K_gNB from K_AMF as in Annex A.9. -/
@[req "REQ-33501-6.9.2.2-002"]
theorem amf_and_me_compute_fresh_kgnb (kamf : Octets) (count : UInt32)
    (integrity ciphering : UInt8) :
    (amfContextModification kamf count).kgnb = kgnb kamf count .threeGpp ∧
      (meSubkeys kamf integrity ciphering count).kgnb = kgnb kamf count .threeGpp :=
  ⟨rfl, rfl⟩

theorem gnb_and_ue_use_fresh_kng_ran (kamf : Octets) (count : UInt32) (cell : TargetCell) :
    useFreshKgnb (amfContextModification kamf count) cell = onTheFlyKey kamf count cell :=
  rfl

/-- In a conditional handover the UE derives with the parameters of the cell it selects, and
processes a NASC of the Handover Command to update its NAS security context. -/
@[req "REQ-33501-6.9.2.3.4-002"]
def conditionalHandoverKey (valid : Octets → Nasc → Bool) (key : Octets)
    (selected : TargetCell) (nasc : Option Nasc) (s : UeNas) : Octets × Option UeNas :=
  (kngStar key selected,
    match nasc with
    | none => some s
    | some n => ueOnNasc valid n s)

/-- At mobility registration update the target AMF sends a NAS SMC when K_AMF changed or it
uses other NAS algorithms than the source AMF. -/
def targetRegistrationSmc (kamfChanged : Bool) (source target : ChosenAlgs)
    (caps : UeSecurityCapabilities) (ksi : Ksi) : Option KamfChangeSmc :=
  if kamfChanged || source != target then
    some { kamfChangeFlag := kamfChanged, replayedCapabilities := caps, algs := target, ksi }
  else none

/-- A changed K_AMF or changed algorithms reach the UE in a NASC at N2 handover and in a NAS
SMC at mobility registration update. -/
@[req "REQ-33501-6.9.2.1.2-001"]
theorem changed_context_reaches_ue (m : CreateUeContext) (source target : ChosenAlgs)
    (nia : NascMacInput → BitVec 32) (enc : Bool → UInt32 → Ksi → ChosenAlgs → Octets)
    (h : (m.keyAmfHDerivationInd || source != target) = true)
    (caps : UeSecurityCapabilities) (k : Ksi) :
    (buildNasc m target (source != target) nia enc).isSome = true ∧
      (targetRegistrationSmc m.keyAmfHDerivationInd source target caps k).isSome = true := by
  unfold buildNasc targetRegistrationSmc
  rw [h]
  exact ⟨rfl, rfl⟩

end FiveGLean.TS33501
