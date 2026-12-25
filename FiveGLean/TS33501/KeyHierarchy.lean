/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33501.Initiation
import FiveGLean.TS24501.Security.Context

/-!
# TS 33.501 clause 6.2: the 5G key hierarchy

The keys, where each one is derived from, which entity holds it, and the rules
for storing, replacing and deleting them. The derivation functions themselves
are Annex A (`FiveGLean.Crypto.Kdf`).
-/

namespace FiveGLean.TS33501

open FiveGLean.TS24501.Security FiveGLean.Crypto.Kdf

/-- The keys of Figure 6.2.1-1. -/
inductive KeyName where
  | k | ck | ik | ckPrime | ikPrime
  | kausf | kseaf | kamf
  | knasInt | knasEnc | kgnb | kn3iwf | nh | kngranStar
  | krrcInt | krrcEnc | kupInt | kupEnc
  deriving DecidableEq, Repr

/-- The keys a key is derived from (K_AUSF comes from CK, IK with 5G AKA and
from CK', IK' with EAP-AKA'). NH and K_NG-RAN* are intermediate keys. -/
def KeyName.parents : KeyName → List KeyName
  | .k => []
  | .ck | .ik => [.k]
  | .ckPrime | .ikPrime => [.ck, .ik]
  | .kausf => [.ck, .ik, .ckPrime, .ikPrime]
  | .kseaf => [.kausf]
  | .kamf => [.kseaf, .kamf]
  | .knasInt | .knasEnc | .kgnb | .kn3iwf => [.kamf]
  | .nh => [.kamf]
  | .kngranStar => [.kgnb, .nh]
  | .krrcInt | .krrcEnc | .kupInt | .kupEnc => [.kgnb]

/-- Protection a leaf key serves: exactly one algorithm kind on one plane. -/
inductive Purpose where
  | nasIntegrity | nasCiphering | rrcIntegrity | rrcCiphering | upIntegrity | upCiphering
  deriving DecidableEq, Repr

def KeyName.nasPurpose : KeyName → Option Purpose
  | .knasInt => some .nasIntegrity
  | .knasEnc => some .nasCiphering
  | _ => none

def KeyName.upPurpose : KeyName → Option Purpose
  | .kupInt => some .upIntegrity
  | .kupEnc => some .upCiphering
  | _ => none

def KeyName.rrcPurpose : KeyName → Option Purpose
  | .krrcInt => some .rrcIntegrity
  | .krrcEnc => some .rrcCiphering
  | _ => none

/-- A leaf key has at most one purpose. -/
def KeyName.purpose (n : KeyName) : Option Purpose :=
  (n.nasPurpose.or n.upPurpose).or n.rrcPurpose

/-- Two different keys never serve the same purpose. -/
theorem KeyName.purpose_injective (a b : KeyName) (p : Purpose)
    (ha : a.purpose = some p) (hb : b.purpose = some p) : a = b := by
  cases a <;> cases b <;> simp_all [KeyName.purpose, KeyName.nasPurpose, KeyName.upPurpose,
    KeyName.rrcPurpose] <;> subst ha <;> simp at hb

/-- Network entities and UE parts holding keys. -/
inductive Entity where
  | usim | me | arpf | ausf | seaf | amf | gnb | n3iwf
  deriving DecidableEq, Repr

/-- Long-term key length: 128 or 256 bits. -/
def validLongTermKey (k : Octets) : Bool := k.length == 16 || k.length == 32

/-- The ARPF takes a subscriber key only if it is 128 or 256 bits long. -/
def arpfProvisionKey (k : Octets) : Option Octets :=
  if validLongTermKey k then some k else none

/-- The ARPF holds a long-term key K exactly when it is 16 or 32 octets (128 or 256 bits)
long. -/
@[req "REQ-33501-6.2.2.1-002"]
theorem arpf_key_is_128_or_256_bits (k : Octets) :
    arpfProvisionKey k = some k ↔ k.length = 16 ∨ k.length = 32 := by
  unfold arpfProvisionKey validLongTermKey
  by_cases h16 : k.length = 16 <;> by_cases h32 : k.length = 32 <;> simp [h16, h32]

/-- The keys that cross from one entity to another. -/
structure Transfer where
  source : Entity
  target : Entity
  key : KeyName
  deriving DecidableEq, Repr

/-- Which key transfers the hierarchy performs: the ARPF forwards derived keys
(never K) to the AUSF, the AUSF gives K_SEAF to the SEAF, the SEAF gives K_AMF
to the AMF, the AMF gives K_gNB, NH and K_N3IWF to the access network. -/
def transferAllowed (t : Transfer) : Bool :=
  match t.source, t.target, t.key with
  | .arpf, .ausf, .kausf | .arpf, .ausf, .ckPrime | .arpf, .ausf, .ikPrime => true
  | .ausf, .seaf, .kseaf => true
  | .seaf, .amf, .kamf => true
  | .amf, .gnb, .kgnb | .amf, .gnb, .nh => true
  | .amf, .n3iwf, .kn3iwf => true
  | .amf, .amf, .kamf | .amf, .amf, .nh => true
  | _, _, _ => false

/-- K never leaves the ARPF. -/
theorem long_term_key_stays (t : Transfer) (h : t.key = .k) : transferAllowed t = false := by
  obtain ⟨s, d, key⟩ := t; subst h
  cases s <;> cases d <;> rfl

/-- A transfer of a key by the SEAF: it refuses what the key hierarchy does not allow. -/
def seafTransfer (target : Entity) (key : KeyName) : Option Transfer :=
  let t : Transfer := { source := .seaf, target, key }
  if transferAllowed t then some t else none

/-- The SEAF never gives K_SEAF to another entity: asked to, it sends nothing. -/
@[req "REQ-33501-6.2.2.1-011"]
theorem seaf_never_sends_kseaf (target : Entity) : seafTransfer target .kseaf = none := by
  cases target <;> rfl

/-- The SEAF derives K_AMF immediately after authentication and then deletes
K_SEAF. -/
structure SeafKeys where
  kseaf : Option Octets := none
  kamf : Option Octets := none
  deriving DecidableEq, Repr

@[req "REQ-33501-6.2.2.1-012"]
def seafDeriveKamf (kseaf supi abba : Octets) : SeafKeys :=
  { kseaf := none, kamf := some (ueKamf kseaf supi abba) }

theorem kseaf_deleted (a b c : Octets) : (seafDeriveKamf a b c).kseaf = none := rfl

/-- The AUSF may keep K_AUSF between two authentications (`keeps` is its choice); when it
does, it holds the latest one of a successful authentication. -/
@[req "REQ-33501-6.2.2.1-007" "REQ-33501-6.2.2.1-008"]
def ausfStoreKausf (keeps success : Bool) (new : Octets) (stored : Option Octets) :
    Option Octets :=
  if !keeps then none else if success then some new else stored

theorem ausfStore_failure (n : Octets) (s : Option Octets) :
    ausfStoreKausf true false n s = s := rfl

/-- What tells the AUSF how a run ended: with 5G AKA the RES* and the XRES* it compares, with
EAP-AKA' whether it sent an EAP-Success to the SEAF. -/
inductive AusfRun where
  | fiveGAka (resStar xresStar : Octets)
  | eapAkaPrime (eapSuccessSent : Bool)
  deriving DecidableEq, Repr

def AusfRun.succeeded : AusfRun → Bool
  | .fiveGAka resStar xresStar => resStar == xresStar
  | .eapAkaPrime sent => sent

/-- The AUSF replaces its K_AUSF with the new one when RES* equals XRES* with 5G AKA, or when
it sends EAP-Success with EAP-AKA', if it stores K_AUSF at all. -/
@[req "REQ-33501-6.2.2.1-009"]
def ausfKausfAfterRun (run : AusfRun) (new : Octets) (stored : Option Octets) : Option Octets :=
  ausfStoreKausf true run.succeeded new stored

/-- What the UE does with the keys of a successful primary authentication: with
5G AKA it waits for the NAS Security Mode Command, with a key generating EAP
method the EAP-Success suffices. -/
inductive AuthEvent where
  | eapSuccess
  | securityModeCommand (valid : Bool)
  deriving DecidableEq, Repr

@[req "REQ-33501-6.2.2.2-006"]
def ueCommitKausf (method : AuthMethod) (ev : AuthEvent) (s : UeKausf) : UeKausf :=
  match method, ev with
  | .eapAkaPrime, .eapSuccess => s.onSecurityModeCommand true
  | .fiveGAka, .securityModeCommand v => s.onSecurityModeCommand v
  | _, _ => s

/-- With any key generating EAP method, EAP-Success makes the newly generated K_AUSF the
latest one. -/
@[req "REQ-33501-6.2.2.2-010"]
def ueOnEapSuccess (s : UeKausf) : UeKausf :=
  match s.pending with
  | some k => { latest := some k, pending := none }
  | none => s

/-- Where the ME keeps K_AUSF, K_SEAF and K_AMF. -/
inductive Storage where
  | usim
  | nonVolatileMe
  deriving DecidableEq, Repr

def keyStorage (usimSupports5gParameters : Bool) : Storage :=
  if usimSupports5gParameters then .usim else .nonVolatileMe

/-- State of the USIM slot as the ME sees it. -/
inductive UsimState where
  | removedWhilePoweredOn
  | differentAtPowerUp
  | absentAtPowerUp
  | unchanged
  deriving DecidableEq, Repr

/-- The 5G security data stored at the ME. -/
structure MeStoredSecurity where
  context : Option Octets
  kausf : Option Octets
  kseaf : Option Octets
  deriving DecidableEq, Repr

/-- The stored 5G security context, K_AUSF and K_SEAF are deleted from the ME when the USIM
is removed while powered on, or is different or absent at power up. -/
@[req "REQ-33501-6.2.2.2-018" "REQ-33501-6.2.2.2-019"]
def meOnUsimState (u : UsimState) (s : MeStoredSecurity) : MeStoredSecurity :=
  match u with
  | .unchanged => s
  | .removedWhilePoweredOn | .differentAtPowerUp | .absentAtPowerUp =>
    { context := none, kausf := none, kseaf := none }

/-- At power up the ME compares the USIM it finds with the one that was used to create the
stored 5G security context: with no USIM, or with another one, it deletes the context,
K_AUSF and K_SEAF. -/
@[req "REQ-33501-6.2.2.2-020" "REQ-33501-6.2.2.2-021"]
def meOnPowerUp (createdWith : Octets) (found : Option Octets) (s : MeStoredSecurity) :
    MeStoredSecurity :=
  match found with
  | none => { context := none, kausf := none, kseaf := none }
  | some usim =>
    if usim = createdWith then s else { context := none, kausf := none, kseaf := none }

/-- The ngKSI: a type field (native or mapped) and a value field of three bits
whose value `111` means that no K_AMF is available. -/
def encodeNgKsi : Option Ksi → Bool × Fin 8
  | none => (false, 7)
  | some x => (x.tsc == .mapped, ⟨x.value.val, by omega⟩)

def decodeNgKsi : Bool × Fin 8 → Option Ksi
  | (mapped, v) =>
    if h : v.val < 7 then
      some { tsc := if mapped then .mapped else .native, value := ⟨v.val, h⟩ }
    else none

@[req "REQ-33501-6.2.3.2-003" "REQ-33501-6.2.3.2-004"]
theorem decode_encode_ngKsi (ks : Option Ksi) : decodeNgKsi (encodeNgKsi ks) = ks := by
  cases ks with
  | none => rfl
  | some x =>
    obtain ⟨t, v⟩ := x
    cases t <;> simp [encodeNgKsi, decodeNgKsi]

/-- Events that create a new K_AMF. -/
inductive KamfCause where
  | primaryAuthentication
  | nasKeyRekeying
  | nasKeyRefresh
  | epsInterworking
  deriving DecidableEq, Repr

def createdKeys : KamfCause → List KeyName
  | .primaryAuthentication => [.kausf, .kseaf, .kamf]
  | .nasKeyRekeying | .nasKeyRefresh | .epsInterworking => [.kamf]

/-- Only a primary authentication creates K_AUSF and K_SEAF. -/
theorem kausf_only_from_primary (c : KamfCause) :
    KeyName.kausf ∈ createdKeys c ↔ c = .primaryAuthentication := by
  cases c <;> simp [createdKeys]

/-- What a new K_AMF is derived from in each of the cases that create one. A NAS key
re-keying takes into use the K_AMF of a new primary authentication (clause 6.9.4.2), a NAS
key refresh derives it from the old K_AMF (clause 6.9.4.3), and interworking with EPS
derives it from K_ASME. -/
inductive NewKamf where
  | primaryAuthentication (kseafKey supi abba : Octets)
  | nasKeyRekeying (newKseafKey supi abba : Octets)
  | nasKeyRefresh (oldKamf : Octets) (ulCount : UInt32)
  | epsIdleMobility (kasme ulCount : Octets)
  | epsHandover (kasme nh : Octets)

/-- The K_AMF that is created in each case. -/
@[req "REQ-33501-6.2.3.3-002" "REQ-33501-6.2.3.3-003" "REQ-33501-6.2.3.3-004"
  "REQ-33501-6.2.3.3-005"]
def createKamf : NewKamf → Octets
  | .primaryAuthentication k supi abba => kamf k supi abba
  | .nasKeyRekeying k supi abba => kamf k supi abba
  | .nasKeyRefresh k count => kamfPrime k (.idle count)
  | .epsIdleMobility k count => kamfFromKasmeIdle k count
  | .epsHandover k nh => kamfFromKasmeHo k nh

/-- Interworking with EPS creates K_AMF from K_ASME, in idle mode and at handover. -/
@[req "REQ-33501-6.2.3.3-006"]
theorem interworking_creates_kamf (kasme count nh : Octets) :
    createKamf (.epsIdleMobility kasme count) = kamfFromKasmeIdle kasme count ∧
      createKamf (.epsHandover kasme nh) = kamfFromKasmeHo kasme nh :=
  ⟨rfl, rfl⟩

/-- A successful primary authentication creates K_AUSF and, from it, K_SEAF. -/
@[req "REQ-33501-6.2.3.3-001"]
theorem successful_authentication_creates_kausf_kseaf (usim : Usim)
    (rand autn snn res ck ik : Octets) (hu : usim rand autn = .ok res ck ik)
    (hb : separationBit autn = true) :
    ueAuthenticate usim rand autn snn =
      .response (resStar ck ik snn rand res) (kausf ck ik snn (sqnXorAk autn))
        (kseaf (kausf ck ik snn (sqnXorAk autn)) snn) := by
  simp [ueAuthenticate, hu, hb]

/-- The access stratum keys below K_gNB. -/
structure AsKeys where
  rrcEnc : Octets
  rrcInt : Octets
  upEnc : Octets
  upInt : Octets
  deriving DecidableEq, Repr

/-- The gNB derives all access stratum keys from the K_gNB it holds, for the chosen
ciphering and integrity algorithms (Annex A.8). -/
def gnbAsKeys (kgnbKey : Octets) (ciphering integrity : UInt8) : AsKeys :=
  { rrcEnc := algKey kgnbKey .rrcEnc ciphering 128
    rrcInt := algKey kgnbKey .rrcInt integrity 128
    upEnc := algKey kgnbKey .upEnc ciphering 128
    upInt := algKey kgnbKey .upInt integrity 128 }

/-- The ME derives the same keys from its own K_gNB (Annex A.8). -/
def meAsKeys (kgnbKey : Octets) (ciphering integrity : UInt8) : AsKeys :=
  { rrcEnc := algKey kgnbKey .rrcEnc ciphering 128
    rrcInt := algKey kgnbKey .rrcInt integrity 128
    upEnc := algKey kgnbKey .upEnc ciphering 128
    upInt := algKey kgnbKey .upInt integrity 128 }

/-- ME and gNB derive K_UPenc and K_UPint from K_gNB, and each serves one kind of user plane
protection. -/
@[req "REQ-33501-6.2.1-003" "REQ-33501-6.2.1-004"]
theorem up_keys_from_kgnb (k : Octets) (c i : UInt8) :
    (gnbAsKeys k c i).upEnc = algKey k .upEnc c 128 ∧
      (gnbAsKeys k c i).upInt = algKey k .upInt i 128 ∧
      (meAsKeys k c i).upEnc = algKey k .upEnc c 128 ∧
      (meAsKeys k c i).upInt = algKey k .upInt i 128 ∧
      KeyName.parents .kupEnc = [.kgnb] ∧ KeyName.parents .kupInt = [.kgnb] ∧
      KeyName.kupEnc.purpose = some .upCiphering ∧ KeyName.kupInt.purpose = some .upIntegrity :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- ME and gNB derive K_RRCint and K_RRCenc from K_gNB, and each serves one kind of RRC
protection. -/
@[req "REQ-33501-6.2.1-005" "REQ-33501-6.2.1-006"]
theorem rrc_keys_from_kgnb (k : Octets) (c i : UInt8) :
    (gnbAsKeys k c i).rrcInt = algKey k .rrcInt i 128 ∧
      (gnbAsKeys k c i).rrcEnc = algKey k .rrcEnc c 128 ∧
      (meAsKeys k c i).rrcInt = algKey k .rrcInt i 128 ∧
      (meAsKeys k c i).rrcEnc = algKey k .rrcEnc c 128 ∧
      KeyName.parents .krrcInt = [.kgnb] ∧ KeyName.parents .krrcEnc = [.kgnb] ∧
      KeyName.krrcInt.purpose = some .rrcIntegrity ∧ KeyName.krrcEnc.purpose = some .rrcCiphering :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The network starts authentication and key setting on an active NAS connection, however
often its operator wishes: each time it builds a new authentication request, and without an
active NAS connection it builds none. -/
@[req "REQ-33501-6.2.3.1-001"]
def networkStartsKeySetting (nasConnectionActive operatorWishes : Bool)
    (gutiContext : Option SeafUeContext) (suci : Octets) (snId : String) :
    Option AuthRequest :=
  if nasConnectionActive && operatorWishes then some (seafRequest gutiContext suci snId)
  else none

end FiveGLean.TS33501
