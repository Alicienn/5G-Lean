/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33501.Initiation
import FiveGLean.TS33501.StateTransitions

/-!
# TS 33.501 clauses 6.4 and 6.8: message protection and key steps

The protection each message of the initial NAS and resumption exchanges gets, and
the keys derived along the way.
-/

namespace FiveGLean.TS33501

open FiveGLean.TS24501.Security FiveGLean.Crypto.Kdf

/-- The Security Mode Command is integrity protected, not ciphered. -/
def nasSmcProtection : MessageProtection := { integrity := true, ciphered := false }

/-- It is what the activation order of clause 6.7.2 gives (`NasActivation.lean`). -/
theorem nasSmcProtection_eq : nasSmcProtection = (amfEmitCommand {}).2 := rfl

/-- The integrity key of the Security Mode Command: K_NASint from the K_AMF that the ngKSI
of the command indicates. -/
def nasSmcIntegrityKey (contexts : List (Ksi × Octets)) (c : NasSmcCommand) (alg : UInt8) :
    Option Octets :=
  (contexts.lookup c.ngKsi).map fun kamf => algKey kamf .nasInt alg 128

/-- The command is integrity protected but not ciphered, with the NAS integrity key of the
K_AMF that its ngKSI indicates. -/
theorem nas_smc_protected (contexts : List (Ksi × Octets)) (c : NasSmcCommand) (alg : UInt8)
    (kamf : Octets) (h : contexts.lookup c.ngKsi = some kamf) :
    (amfEmitCommand {}).2 = { integrity := true, ciphered := false } ∧
      nasSmcIntegrityKey contexts c alg = some (algKey kamf .nasInt alg 128) := by
  refine ⟨rfl, ?_⟩
  simp [nasSmcIntegrityKey, h]

/-- The AMF protects the command: a MAC over its octets with K_NASint of the K_AMF that its
ngKSI indicates, for the selected integrity algorithm; the octets are sent unciphered. -/
@[req "REQ-33501-6.7.2-005"]
def amfProtectSmc (mac : Octets → Octets → BitVec 32) (contexts : List (Ksi × Octets))
    (c : NasSmcCommand) (encoded : Octets) : Option (Octets × BitVec 32) :=
  (nasSmcIntegrityKey contexts c (UInt8.ofNat c.algs.integrity.val)).map fun key =>
    (encoded, mac key encoded)

/-- The UE verifies a received command: it computes the MAC with K_NASint of the K_AMF that
the ngKSI indicates, derived anew first when the change flag is set (clause 6.9.3), compares
it with the received one, and checks the replayed capabilities and the integrity
algorithm. -/
@[req "REQ-33501-6.7.2-009"]
def ueVerifiesProtectedCommand (mac : Octets → Octets → BitVec 32)
    (contexts : List (Ksi × Octets)) (regCount : UInt32) (stored : UeSecurityCapabilities)
    (nullAllowed : Bool) (c : NasSmcCommand) (msg : Octets × BitVec 32) : Bool :=
  match contexts.lookup c.ngKsi with
  | some kamf =>
    let key := algKey (ueSmcIntegrityKamf c.kamfChangeFlag regCount kamf) .nasInt
      (UInt8.ofNat c.algs.integrity.val) 128
    ueVerifiesCommand stored (mac key msg.1 == msg.2) nullAllowed c
  | none => false

/-- Without a key change, the UE accepts the command the AMF protected. -/
theorem ue_accepts_protected_smc (mac : Octets → Octets → BitVec 32)
    (contexts : List (Ksi × Octets)) (u : UInt32) (c : NasSmcCommand) (encoded : Octets)
    (msg : Octets × BitVec 32) (hi : c.algs.integrity ≠ 0) (hf : c.kamfChangeFlag = false)
    (h : amfProtectSmc mac contexts c encoded = some msg) :
    ueVerifiesProtectedCommand mac contexts u c.replayedCaps false c msg = true := by
  cases hk : contexts.lookup c.ngKsi with
  | none => simp [amfProtectSmc, nasSmcIntegrityKey, hk] at h
  | some kamf =>
    simp [amfProtectSmc, nasSmcIntegrityKey, hk] at h
    subst h
    simp [ueVerifiesProtectedCommand, hk, ueVerifiesCommand, ueSmcIntegrityKamf, hf, hi]

/-- Whether a received NAS message passes the integrity and replay check of a context. -/
def initialCheckPasses (A : Algorithms) (context : SecCtx) (bearer : Fin 32)
    (guaranteed : Bool) (choice : Estimate) (received : Sealed) : Bool :=
  match check A context bearer .uplink guaranteed choice received with
  | .ok .. => true
  | .fail => false

/-- Step 2: when the AMF finds no security context, neither its own nor one from the last
visited AMF, or the integrity check of the received message with it fails, it initiates
authentication: the SEAF sends its request to the AUSF. -/
@[req "REQ-33501-6.4.6-009"]
def amfStep2 (A : Algorithms) (localContext fromLastAmf : Option SecCtx) (bearer : Fin 32)
    (guaranteed : Bool) (choice : Estimate) (received : Sealed)
    (gutiContext : Option SeafUeContext) (suci : Octets) (snId : String) : Option AuthRequest :=
  let context := localContext.or fromLastAmf
  seafInitiate (amfNeedsAuthentication context.isSome
      (context.any fun c => initialCheckPasses A c bearer guaranteed choice received))
    (seafRequest gutiContext suci snId)

/-- Step 3: after a successful authentication the AMF sends the NAS Security Mode Command. It
sets the flag that asks for the complete initial NAS message when that message was protected and
either did not pass the integrity check (`integrity` is `none` when the AMF found no context and
`some false` on a MAC failure) or its NAS container was not decrypted. -/
@[req "REQ-33501-6.4.6-012"]
def amfStep3 (authenticationSuccessful : Bool) (command : NasSmcCommand) (initialProtected : Bool)
    (integrity : Option Bool) (decrypted : Option Octets) : Option NasSmcCommand :=
  if authenticationSuccessful then
    some { command with requestInitialMessage :=
      amfRequestsInitialMessage initialProtected (integrity == some true) decrypted.isSome }
  else none

/-- With a protected initial message, the command of step 3 asks for the complete initial
message when the AMF found no context, when the message fails the integrity check with the
context found, or when its NAS container was not decrypted. -/
@[req "REQ-33501-6.4.6-013"]
theorem amf_requests_initial_message (A : Algorithms) (command : NasSmcCommand)
    (context : Option SecCtx) (bearer : Fin 32) (guaranteed : Bool) (choice : Estimate)
    (received : Sealed) (decrypted : Option Octets)
    (failed : context = none ∨
      (∃ c, context = some c ∧ check A c bearer .uplink guaranteed choice received = .fail) ∨
      decrypted = none) :
    ∃ sent, amfStep3 true command true
        (context.map fun c => initialCheckPasses A c bearer guaranteed choice received)
        decrypted = some sent ∧ sent.requestInitialMessage = true := by
  refine ⟨_, rfl, ?_⟩
  rcases failed with rfl | ⟨c, rfl, h⟩ | rfl
  · simp [amfRequestsInitialMessage]
  · simp [amfRequestsInitialMessage, initialCheckPasses, h]
  · simp [amfRequestsInitialMessage]

/-- The AMF's response to the initial NAS message. -/
structure InitialNasResponse where
  answersTo : Octets
  protection : MessageProtection
  deriving DecidableEq, Repr

/-- Step 5: after the security mode procedure, or directly when steps 2 to 4 were omitted,
the AMF sends its response to the complete initial NAS message, ciphered and integrity
protected. -/
@[req "REQ-33501-6.4.6-018"]
def amfStep5 (initialMessage : Octets) : InitialNasResponse :=
  { answersTo := initialMessage, protection := { integrity := true, ciphered := true } }

/-- The response of step 5 as it is sent, with the current context of the AMF. `encode` is the
NAS encoding of the response. -/
def amfSendStep5 (A : Algorithms) (context : SecCtx) (bearer : Fin 32)
    (encode : InitialNasResponse → Octets) (initialMessage : Octets) : ProtectResult :=
  protect A context bearer .downlink .integrityCiphered (encode (amfStep5 initialMessage))

/-- That response leaves ciphered and under a NAS-MAC. -/
@[req "REQ-33501-6.4.6-019"]
theorem step5_response_protected (A : Algorithms) (context context' : SecCtx) (bearer : Fin 32)
    (encode : InitialNasResponse → Octets) (initialMessage : Octets) (s : Sealed)
    (h : amfSendStep5 A context bearer encode initialMessage = .ok s context') :
    ∃ algs count, context.algs = some algs ∧
      s.body = applyCipher A algs context.kamf count bearer .downlink
        (encode (amfStep5 initialMessage)) ∧
      s.mac = computeMac A algs context.kamf count bearer .downlink count.sqn s.body := by
  unfold amfSendStep5 protect at h
  split at h
  · cases h
  · rename_i algs ha
    split at h
    · cases h
    · rename_i count tx' _
      cases h
      exact ⟨algs, count, ha, rfl, rfl⟩

/-- The steps of the initial NAS message procedure that the AMF may omit: 2b is the
authentication, 3 and 4 the security mode command and complete. -/
inductive InitialNasStep where
  | authentication2b
  | securityModeCommand3
  | securityModeComplete4
  deriving DecidableEq, Repr

/-- What the last visited AMF hands over: a K_AMF, and whether it is a new one derived there
(keyAmfHDerivationInd). -/
structure FetchedContext where
  kamf : Octets
  keyAmfHDerivationInd : Bool

/-- The steps the new AMF may omit. With the old context fetched, if the NAS container deciphers
with it (`decipher` takes the K_AMF and the container), steps 2b to 4; with a new K_AMF
received, step 2b. -/
@[req "REQ-33501-6.4.6-010" "REQ-33501-6.4.6-011"]
def amfOmissibleSteps (fetched : Option FetchedContext) (container : Octets)
    (decipher : Octets → Octets → Option Octets) : List InitialNasStep :=
  match fetched with
  | none => []
  | some t =>
    if t.keyAmfHDerivationInd then [.authentication2b]
    else if (decipher t.kamf container).isSome then
      [.authentication2b, .securityModeCommand3, .securityModeComplete4]
    else []

/-- The keys below K_gNB, and K_NASint for checking the NAS SMC. -/
structure ReactivationKeys where
  kgnbKey : Octets
  kRrcInt : Octets
  kRrcEnc : Octets
  kUpInt : Octets
  kUpEnc : Octets
  kNasInt : Octets
  deriving DecidableEq, Repr

/-- A Registration Request that asks to re-activate PDU sessions, with no NAS
SMC before the AS SMC: its uplink NAS COUNT is the freshness parameter of K_gNB,
from which the RRC and UP keys are derived. -/
@[req "REQ-33501-6.8.1.1.2.2-003" "REQ-33501-6.8.1.1.2.2-006"]
def reactivationKeys (kamf : Octets) (registrationCount : UInt32)
    (smcIntegrity rrcInt rrcEnc upInt upEnc : UInt8) : ReactivationKeys :=
  let kg := initialKgnb kamf { triggering := registrationCount }
  { kgnbKey := kg
    kRrcInt := algKey kg .rrcInt rrcInt 128
    kRrcEnc := algKey kg .rrcEnc rrcEnc 128
    kUpInt := algKey kg .upInt upInt 128
    kUpEnc := algKey kg .upEnc upEnc 128
    kNasInt := algKey kamf .nasInt smcIntegrity 128 }

/-- The K_NASint with which the UE checks the integrity of a NAS Security Mode Command: it
is derived with the integrity algorithm identity that the command itself names. -/
@[req "REQ-33501-6.8.1.1.2.2-007"]
def ueSmcVerificationKey (kamf : Octets) (c : NasSmcCommand) : Octets :=
  algKey kamf .nasInt (UInt8.ofNat c.algs.integrity.val) 128

/-- An AMF for which the UE uses a non-current context makes it current, and the
gNB then activates AS security with an AS SMC. -/
def amfReactivation (used : Ksi) (s : RmStore) (reactivate : Bool) : RmStore × Bool :=
  (amfAdoptUsedContext used s, reactivate)

/-- What the gNB/ng-eNB does after the AMF asked for PDU sessions to be re-activated. -/
inductive GnbReactivationStep where
  | asSecurityModeCommand (kgnbKey : Octets)
  | rrcReconfiguration
  deriving DecidableEq, Repr

@[req "REQ-33501-6.8.1.1.2.2-004"]
def gnbAfterReactivation (kgnbKey : Octets) : List GnbReactivationStep :=
  [.asSecurityModeCommand kgnbKey, .rrcReconfiguration]

/-- K_AMF may come from an authentication on either access or from another AMF;
RRC and UP keys are generated once bearers are protected. -/
inductive KamfOrigin where
  | authenticationThisAccess
  | authenticationOtherAccess
  | transferFromAmf
  deriving DecidableEq, Repr

@[req "REQ-33501-6.8.1.2.1-003"]
def asKeysWhenProtected (_ : KamfOrigin) (kamf : Octets) (count : UInt32)
    (rrcInt rrcEnc upInt upEnc : UInt8) (bearersProtected : Bool) :
    Option (Octets × Octets × Octets × Octets) :=
  let kg := kgnb kamf count .threeGpp
  if bearersProtected then
    some (algKey kg .rrcInt rrcInt 128, algKey kg .rrcEnc rrcEnc 128,
      algKey kg .upInt upInt 128, algKey kg .upEnc upEnc 128)
  else none

/-- The AMF may set up radio bearer protection for pending downlink data or
signalling when no PDU session re-activation was requested, sending K_gNB in
INITIAL CONTEXT SETUP. -/
def amfInitialContextSetup (reactivationRequested pendingData : Bool) (kgnbKey : Octets) :
    Option Octets :=
  if reactivationRequested || pendingData then some kgnbKey else none

/-- The AMF sets up radio bearer protection, sending K_gNB in INITIAL CONTEXT SETUP, when the
Registration Request asks to re-activate PDU sessions; when it does not and downlink UP data
or downlink signalling is pending, the AMF may choose to do so (`amfChooses`). -/
@[req "REQ-33501-6.8.1.2.2-001"]
def amfInitiatesRadioProtection (reactivationRequested pendingUpData pendingSignalling
    amfChooses : Bool) (kgnbKey : Octets) : Option Octets :=
  if reactivationRequested || ((pendingUpData || pendingSignalling) && amfChooses) then
    some kgnbKey
  else none

/-- The RRCResumeRequest carries the I-RNTI received at suspension and a 16-bit
ResumeMAC-I computed with the stored integrity algorithm `mac`. -/
structure ResumeRequest where
  iRnti : Nat
  resumeMacI : BitVec 16
  deriving DecidableEq, Repr

@[req "REQ-33501-6.8.2.1.3-001" "REQ-33501-6.8.2.1.3-002"]
def ueResumeRequest (mac : ResumeMacInput → BitVec 16) (stored : AsContext)
    (varResumeMacInput : Octets) : Option ResumeRequest := do
  let k ← stored.krrcInt
  let i ← stored.iRnti
  pure { iRnti := i, resumeMacI := mac (resumeMacInput k varResumeMacInput) }

/-- The AS security context an inactive UE stores: its keys and the algorithms negotiated with
the source gNB or ng-eNB. -/
structure InactiveAsContext where
  keys : AsContext
  algorithms : ChosenAlgs
  deriving Repr

/-- The 16-bit ResumeMAC-I or shortResumeMAC-I: the UE computes it with the integrity algorithm
(NIA or EIA) of the stored AS security context and its current K_RRCint. `nia` applies the
algorithm that the identity names. -/
@[req "REQ-33501-6.8.2.1.3-003"]
def ueResumeMacI (nia : AlgId → ResumeMacInput → BitVec 16) (stored : InactiveAsContext)
    (varResumeMacInput : Octets) : Option (BitVec 16) :=
  stored.keys.krrcInt.map fun kRrcInt =>
    nia stored.algorithms.integrity (resumeMacInput kRrcInt varResumeMacInput)

/-- The inputs of VarResumeMAC-Input (VarShortInactiveMAC-Input at an ng-eNB). -/
structure VarResumeMacInput where
  sourcePci : Octets
  targetCellId : Octets
  sourceCRnti : Octets
  deriving DecidableEq, Repr

/-- The ResumeMAC-I of the UE: the MESSAGE input is VarResumeMAC-Input with the source PCI,
the target Cell-ID and the source C-RNTI; `encode` is its encoding of TS 38.331 or
TS 36.331. -/
@[req "REQ-33501-6.8.2.1.3-008"]
def ueResumeRequestFor (mac : ResumeMacInput → BitVec 16) (encode : VarResumeMacInput → Octets)
    (stored : AsContext) (sourcePci targetCellId sourceCRnti : Octets) : Option ResumeRequest :=
  ueResumeRequest mac stored (encode { sourcePci, targetCellId, sourceCRnti })

/-- K_NG-RAN* for the target cell and the AS keys below it. -/
structure ResumptionKeys where
  kNgRanStar : Octets
  kRrcInt : Octets
  kRrcEnc : Octets
  kUpInt : Octets
  kUpEnc : Octets
  deriving DecidableEq, Repr

/-- The AS keys below a K_NG-RAN*, for the algorithms of the source cell. -/
def keysBelow (k : Octets) (algs : ChosenAlgs) : ResumptionKeys :=
  { kNgRanStar := k
    kRrcInt := algKey k .rrcInt (UInt8.ofNat algs.integrity.val) 128
    kRrcEnc := algKey k .rrcEnc (UInt8.ofNat algs.ciphering.val) 128
    kUpInt := algKey k .upInt (UInt8.ofNat algs.integrity.val) 128
    kUpEnc := algKey k .upEnc (UInt8.ofNat algs.ciphering.val) 128 }

/-- A target that accepts the resumption derives the AS keys from the received K_NG-RAN*
with the algorithms the UE used with the source cell. -/
def targetResumptionKeys (c : NodeConfig) (r : RetrieveContextResponse) (kNgRanStar : Octets) :
    Option ResumptionKeys :=
  match targetResume c r with
  | .resume a => some (keysBelow kNgRanStar a)
  | .rrcSetupFallback => none

theorem target_keys_with_source_algs (c : NodeConfig) (r : RetrieveContextResponse)
    (k : Octets) (h : nodeChooseAs c r.caps = some r.used) :
    targetResumptionKeys c r k = some (keysBelow k r.used) := by
  simp [targetResumptionKeys, targetResume, h]

/-- The context the source gNB returns to the target: the new K_NG-RAN*, its NCC,
the UE capabilities, the UP policy and activation status and the used
algorithms. -/
structure RetrievedAsContext where
  kngranStar : Octets
  ncc : Nat
  caps : UeSecurityCapabilities
  upPolicy : List SessionPolicy
  upActivation : List (Nat × UpActivation)
  algorithms : ChosenAlgs
  deriving Repr

/-- A target that supports the algorithms the UE used with the source cell, and chooses them
itself, derives new AS keys with them from the K_NG-RAN* received from the source. -/
@[req "REQ-33501-6.8.2.1.3-015"]
def targetDerivesResumeKeys (supported : AlgorithmLists) (c : NodeConfig)
    (received : RetrievedAsContext) : Option ResumptionKeys :=
  let used := received.algorithms
  let k := received.kngranStar
  if used.ciphering ∈ supported.ciphering ∧ used.integrity ∈ supported.integrity ∧
      nodeChooseAs c received.caps = some used then
    some { kNgRanStar := k
           kRrcInt := algKey k .rrcInt (UInt8.ofNat used.integrity.val) 128
           kRrcEnc := algKey k .rrcEnc (UInt8.ofNat used.ciphering.val) 128
           kUpInt := algKey k .upInt (UInt8.ofNat used.integrity.val) 128
           kUpEnc := algKey k .upEnc (UInt8.ofNat used.ciphering.val) 128 }
  else none

/-- A PDCP entity of the target node for a resumed radio bearer. -/
structure PdcpEntity where
  bearer : Nat
  uplinkCount : Nat
  downlinkCount : Nat
  keys : Option ResumptionKeys
  deriving DecidableEq, Repr

/-- The target node resets every PDCP COUNT, uplink and downlink of each radio bearer, to 0
and activates the new keys in each PDCP entity. -/
@[req "REQ-33501-6.8.2.1.3-016"]
def targetResetsPdcp (entities : List PdcpEntity) (newKeys : ResumptionKeys) : List PdcpEntity :=
  entities.map fun e => { e with uplinkCount := 0, downlinkCount := 0, keys := some newKeys }

/-- What the target node does with the UP security activation of the last source cell. -/
inductive ResumeUpDecision where
  | useActivations (perSession : List (Nat × UpActivation))
  | rrcSetup
  deriving DecidableEq, Repr

/-- When the target node can support the UP security activation of every PDU session, it uses
the activations the UE used at the last source cell. Otherwise it answers with RRC Setup, which
establishes a new RRC connection. -/
@[req "REQ-33501-6.8.2.1.3-018" "REQ-33501-6.8.2.1.3-019"]
def targetKeepsUpActivations (target : UpCapability) (used : List (Nat × UpActivation)) :
    ResumeUpDecision :=
  if used.all fun s => (!s.2.integrity || target.integrity) &&
      (!s.2.confidentiality || target.confidentiality) then
    .useActivations used
  else .rrcSetup

/-- A message on SRB1 with the keys that protect it. -/
structure Srb1Pdu where
  message : Octets
  integrityKey : Option Octets
  cipheringKey : Option Octets
  deriving DecidableEq, Repr

/-- A message sent on SRB1 after the re-establishment: integrity protected with the new
K_RRCint and ciphered with the new K_RRCenc. -/
def srb1Pdu (keys : Octets × Octets) (message : Octets) : Srb1Pdu :=
  { message, integrityKey := some keys.1, cipheringKey := some keys.2 }

/-- The target answers an accepted resumption with RRCResume on SRB1, integrity protected
and ciphered with the new RRC keys. -/
@[req "REQ-33501-6.8.2.1.3-017"]
def targetResumeMessage (c : NodeConfig) (r : RetrieveContextResponse) (kNgRanStar : Octets)
    (rrcResume : Octets) : Option Srb1Pdu :=
  (targetResumptionKeys c r kNgRanStar).map fun k => srb1Pdu (k.kRrcInt, k.kRrcEnc) rrcResume

/-- A target that selects the algorithms the UE used with the source cell derives the RRC
integrity and encryption keys with them from K_NG-RAN*, protects RRCResume with these keys and
sends it on SRB1. -/
@[req "REQ-33501-6.7.3.4-003"]
def targetProtectsResume (c : NodeConfig) (r : RetrieveContextResponse)
    (kNgRanStar rrcResume : Octets) : Option Srb1Pdu :=
  if nodeChooseAs c r.caps = some r.used then
    some { message := rrcResume
           integrityKey := some (algKey kNgRanStar .rrcInt (UInt8.ofNat r.used.integrity.val) 128)
           cipheringKey := some (algKey kNgRanStar .rrcEnc (UInt8.ofNat r.used.ciphering.val) 128) }
  else none

/-- After a verified RRCResume the UE sends RRCResumeComplete on SRB1, integrity protected
and ciphered with the K_RRCint and K_RRCenc it has just taken into use. -/
@[req "REQ-33501-6.8.2.1.3-022"]
def ueSendsResumeComplete (reply : ResumeReply) (s : ResumeState) (complete : Octets) :
    Option Srb1Pdu :=
  match reply with
  | .resumeVerified =>
    let c := (ueOnResumeReply reply s).old
    s.fresh.map fun _ => { message := complete, integrityKey := c.krrcInt, cipheringKey := c.krrcEnc }
  | _ => none

/-- The target runs a Path Switch, where AMF and SMF check capabilities and UP
policy. -/
@[req "REQ-33501-6.8.2.1.3-026"]
def pathSwitchChecks (storedCaps sentCaps : UeSecurityCapabilities) (storedPolicy sentPolicy : UpPolicy) :
    PathSwitchAck × SmfVerdict :=
  (amfPathSwitch storedCaps sentCaps, smfVerifyPolicy storedPolicy sentPolicy)

/-- After a successful resumption the target performs the Path Switch procedure with the
AMF; after a fallback to RRCSetup there is none. -/
@[req "REQ-33501-6.8.2.1.3-025"]
def targetPathSwitchAfterResume (d : ResumeDecision)
    (storedCaps sentCaps : UeSecurityCapabilities) (storedPolicy sentPolicy : UpPolicy) :
    Option (PathSwitchAck × SmfVerdict) :=
  match d with
  | .resume _ => some (pathSwitchChecks storedCaps sentCaps storedPolicy sentPolicy)
  | .rrcSetupFallback => none

/-- The target node of a RAN notification area update checks that it supports the algorithms
the UE used with the last source cell, then whether it prefers them. Without support, or with
another preference, it sends RRCSetup on SRB0 and the UE proceeds as from RRC_IDLE. -/
@[req "REQ-33501-6.8.2.2.2-002" "REQ-33501-6.8.2.2.2-003"]
def ranuAtTarget (supported : AlgorithmLists) (c : NodeConfig) (received : RetrievedAsContext) :
    ResumeFirstMessage :=
  let used := received.algorithms
  if used.ciphering ∈ supported.ciphering ∧ used.integrity ∈ supported.integrity then
    if nodeChooseAs c received.caps = some used then .rrcResumeOnSrb1 used else .rrcSetupOnSrb0
  else .rrcSetupOnSrb0

end FiveGLean.TS33501
