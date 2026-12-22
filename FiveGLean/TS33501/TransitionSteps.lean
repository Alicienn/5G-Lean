/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33501.StateTransitions

/-!
# TS 33.501 clauses 6.4 and 6.8: message protection and key steps

The protection each message of the initial NAS and resumption exchanges gets, and
the keys derived along the way.
-/

namespace FiveGLean.TS33501

open FiveGLean.TS24501.Security FiveGLean.Crypto.Kdf

/-- The Security Mode Command is integrity protected, not ciphered. -/
@[req "REQ-33501-6.7.2-005"]
def nasSmcProtection : MessageProtection := { integrity := true, ciphered := false }

/-- It is what the activation order of clause 6.7.2 gives (`NasActivation.lean`). -/
theorem nasSmcProtection_eq : nasSmcProtection = (amfEmitCommand {}).2 := rfl

/-- After a successful authentication the AMF sends the Security Mode Command;
its response to the initial message is ciphered and integrity protected. -/
@[req "REQ-33501-6.4.6-012" "REQ-33501-6.4.6-018" "REQ-33501-6.4.6-019"]
def amfInitialResponseProtection (authenticated : Bool) : Option MessageProtection :=
  if authenticated then some { integrity := true, ciphered := true } else none

/-- The first message of an initial NAS exchange is the initial NAS message,
protected when the UE has a context. -/
@[req "REQ-33501-6.4.6-004" "REQ-33501-6.4.6-007"]
def initialMessageProtection (ctx : Option SecCtx) : MessageProtection :=
  { integrity := ctx.isSome, ciphered := false }

/-- What an AMF that got the context from the last visited AMF still has to do:
with the old context it deciphers the container itself. -/
@[req "REQ-33501-6.4.6-010" "REQ-33501-6.4.6-011"]
def amfSkipsAuthentication (oldContextFetched newKamfReceived : Bool) : Bool :=
  oldContextFetched || newKamfReceived

/-- A Registration Request that asks to re-activate PDU sessions, with no NAS
SMC before the AS SMC: its uplink NAS COUNT is the freshness parameter of K_gNB,
from which the RRC and UP keys are derived; the NAS keys checking a NAS SMC use
the algorithm identity that SMC names. -/
@[req "REQ-33501-6.8.1.1.2.2-001" "REQ-33501-6.8.1.1.2.2-003" "REQ-33501-6.8.1.1.2.2-006" "REQ-33501-6.8.1.1.2.2-007"]
def reactivationKeys (kamf : Octets) (registrationCount : UInt32) (smcIntegrity : UInt8)
    (rrcIntegrity : UInt8) : Octets × Octets × Octets :=
  let kg := initialKgnb kamf { triggering := registrationCount }
  (kg, algKey kg .rrcInt rrcIntegrity 128, algKey kamf .nasInt smcIntegrity 128)

/-- An AMF for which the UE uses a non-current context makes it current, and the
gNB then activates AS security with an AS SMC. -/
@[req "REQ-33501-6.8.1.1.2.2-002" "REQ-33501-6.8.1.1.2.2-004"]
def amfReactivation (used : Ksi) (s : RmStore) (reactivate : Bool) : RmStore × Bool :=
  (amfAdoptUsedContext used s, reactivate)

/-- K_AMF may come from an authentication on either access or from another AMF;
RRC and UP keys are generated once bearers are protected. -/
inductive KamfOrigin where
  | authenticationThisAccess
  | authenticationOtherAccess
  | transferFromAmf
  deriving DecidableEq, Repr

@[req "REQ-33501-6.8.1.2.1-003" "REQ-33501-6.8.1.2.1-006"]
def asKeysWhenProtected (_ : KamfOrigin) (kamf : Octets) (count : UInt32)
    (bearersProtected : Bool) : Option Octets :=
  if bearersProtected then some (kgnb kamf count .threeGpp) else none

/-- The AMF may set up radio bearer protection for pending downlink data or
signalling when no PDU session re-activation was requested, sending K_gNB in
INITIAL CONTEXT SETUP. -/
@[req "REQ-33501-6.8.1.2.2-001" "REQ-33501-6.8.1.2.2-003"]
def amfInitialContextSetup (reactivationRequested pendingData : Bool) (kgnbKey : Octets) :
    Option Octets :=
  if reactivationRequested || pendingData then some kgnbKey else none

/-- The RRCResumeRequest carries the I-RNTI received at suspension and a 16-bit
ResumeMAC-I computed with the stored integrity algorithm `mac`. -/
structure ResumeRequest where
  iRnti : Nat
  resumeMacI : BitVec 16
  deriving DecidableEq, Repr

@[req "REQ-33501-6.8.2.1.3-001" "REQ-33501-6.8.2.1.3-002" "REQ-33501-6.8.2.1.3-003" "REQ-33501-6.8.2.1.3-008"]
def ueResumeRequest (mac : ResumeMacInput → BitVec 16) (krrcInt varResumeMacInput : Octets)
    (iRnti : Nat) : ResumeRequest :=
  { iRnti, resumeMacI := mac (resumeMacInput krrcInt varResumeMacInput) }

/-- K_NG-RAN* for the target cell, derived from K_gNB (horizontal) or NH
(vertical), and the AS keys below it. -/
@[req "REQ-33501-6.8.2.1.3-009" "REQ-33501-6.8.2.1.3-010"]
def resumptionKeys (kgnbOrNh pci arfcnDl : Octets) (enc int : UInt8) :
    Octets × Octets × Octets :=
  let k := kngranStarNr kgnbOrNh pci arfcnDl
  (k, algKey k .rrcInt int 128, algKey k .rrcEnc enc 128)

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

@[req "REQ-33501-6.8.2.1.3-011" "REQ-33501-6.8.2.1.3-012"]
def sourceRetrieveResponse (k : Octets) (ncc : Nat) (caps : UeSecurityCapabilities)
    (pol : List SessionPolicy) (act : List (Nat × UpActivation)) (algs : ChosenAlgs) :
    RetrievedAsContext :=
  { kngranStar := k, ncc, caps, upPolicy := pol, upActivation := act, algorithms := algs }

/-- RRCResume and RRCResumeComplete are both protected with the new keys; then
the target runs a Path Switch, where AMF and SMF check capabilities and UP
policy. -/
@[req "REQ-33501-6.8.2.1.3-017" "REQ-33501-6.8.2.1.3-022"]
def resumeProtection : MessageProtection := { integrity := true, ciphered := true }

@[req "REQ-33501-6.8.2.1.3-025" "REQ-33501-6.8.2.1.3-026"]
def pathSwitchChecks (storedCaps sentCaps : UeSecurityCapabilities) (storedPolicy sentPolicy : UpPolicy) :
    PathSwitchAck × SmfVerdict :=
  (amfPathSwitch storedCaps sentCaps, smfVerifyPolicy storedPolicy sentPolicy)

/-- A RAN notification area update to a new gNB follows the resumption rules; the
old gNB may also keep the UE context. -/
@[req "REQ-33501-6.8.2.2.2-002" "REQ-33501-6.8.2.2.2-003" "REQ-33501-6.8.2.2.2-006"]
def ranuAtTarget (c : NodeConfig) (r : RetrieveContextResponse) (sourceRelocates : Bool) :
    Option ResumeDecision :=
  if sourceRelocates then some (targetResume c r) else none

end FiveGLean.TS33501
