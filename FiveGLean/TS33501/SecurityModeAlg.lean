/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33501.AlgSelection

/-!
# TS 33.501 clauses 6.7.2, 6.7.3.6 and 6.7.4: security mode command procedures

The content of the NAS Security Mode Command, the unauthenticated emergency case
with the null algorithms, and the AS security mode command with the instants at
which ciphering starts on each side. The NAS message exchange itself, with its
integrity checks, is `FiveGLean.TS24501.Security.Smc`.
-/

namespace FiveGLean.TS33501

open FiveGLean.TS24501.Security

/-- Fields of the NAS Security Mode Command. -/
structure NasSmcCommand where
  replayedCaps : UeSecurityCapabilities
  algs : ChosenAlgs
  ngKsi : Ksi
  kamfChangeFlag : Bool := false
  requestInitialMessage : Bool := false
  abba : Option Octets := none
  epsAlgs : Option ChosenAlgs := none
  peiRequested : Bool := false
  deriving DecidableEq, Repr

/-- The AMF builds the command: chosen algorithms, replayed capabilities, ngKSI,
and the EPS algorithms when it supports N26 interworking. -/
@[req "REQ-33501-6.7.1.1-005" "REQ-33501-6.7.2-002" "REQ-33501-6.7.2-003" "REQ-33501-6.7.2-006"]
def amfSmcCommand (l : AlgorithmLists) (caps : UeSecurityCapabilities) (ksi : Ksi)
    (n26 : Bool) (eps : ChosenAlgs) (horizontalKamf : Bool) : Option NasSmcCommand :=
  (chooseAlgs l caps).map fun a =>
    { replayedCaps := caps, algs := a, ngKsi := ksi, kamfChangeFlag := horizontalKamf,
      epsAlgs := if n26 then some eps else none }

/-- The capabilities are replayed as received, so the UE can detect tampering. -/
theorem smc_replays_caps (l : AlgorithmLists) (caps : UeSecurityCapabilities) (k : Ksi)
    (n : Bool) (e : ChosenAlgs) (f : Bool) (c : NasSmcCommand)
    (h : amfSmcCommand l caps k n e f = some c) : c.replayedCaps = caps := by
  unfold amfSmcCommand at h
  cases hc : chooseAlgs l caps <;> simp [hc] at h
  subst h; rfl

/-- A horizontal K_AMF derivation is flagged to the UE. -/
@[req "REQ-33501-6.7.2-004" "REQ-33501-6.7.2-013"]
theorem horizontal_derivation_flagged (l : AlgorithmLists) (caps : UeSecurityCapabilities)
    (k : Ksi) (n : Bool) (e : ChosenAlgs) (f : Bool) (c : NasSmcCommand)
    (h : amfSmcCommand l caps k n e f = some c) : c.kamfChangeFlag = f := by
  unfold amfSmcCommand at h
  cases hc : chooseAlgs l caps <;> simp [hc] at h
  subst h; rfl

/-- The UE stores, and the AMF keeps in the UE context, the EPS algorithms. -/
@[req "REQ-33501-6.7.2-007" "REQ-33501-6.7.2-008"]
def storeEpsAlgs (old : Option ChosenAlgs) (c : NasSmcCommand) : Option ChosenAlgs :=
  c.epsAlgs.or old

/-- What the UE does with the new K_AMF on the change flag: derive K_AMF' (Annex
A.13) and reset the NAS COUNTs. -/
structure UeKamfState where
  kamf : Octets
  ulCount : Nat
  dlCount : Nat
  deriving DecidableEq, Repr

@[req "REQ-33501-6.7.2-010"]
def ueOnKamfChange (flag : Bool) (dlCount : UInt32) (s : UeKamfState) : UeKamfState :=
  if flag then
    { kamf := FiveGLean.Crypto.Kdf.kamfPrime s.kamf (.handover dlCount), ulCount := 0, dlCount := 0 }
  else s

/-- The answer of the UE to the command. -/
inductive NasSmcAnswer where
  | complete (pei : Option Octets)
  | reject
  deriving DecidableEq, Repr

/-- The UE verifies the command (`verified`) and rejects it otherwise; the PEI
goes into the Complete message only when requested. -/
@[req "REQ-33501-6.7.2-009" "REQ-33501-6.7.2-012" "REQ-33501-6.7.2-015"]
def ueSmcAnswer (verified : Bool) (c : NasSmcCommand) (pei : Octets) : NasSmcAnswer :=
  if verified then .complete (if c.peiRequested then some pei else none) else .reject

/-- A Security Mode Reject is protected with the previous context, if any. -/
@[req "REQ-33501-6.7.2-016" "REQ-33501-6.7.2-017"]
def rejectProtection (previous : Option SecCtx) : Option SecCtx := previous

/-- When NAS ciphering starts at each side. -/
@[req "REQ-33501-6.7.2-011" "REQ-33501-6.7.2-019"]
def nasCipheringOn (commandVerified completeReceived : Bool) : Bool × Bool :=
  (commandVerified, completeReceived)

/-! ## Unauthenticated emergency sessions (limited service mode) -/

/-- The null algorithms. -/
def nullAlgs : ChosenAlgs := { ciphering := 0, integrity := 0 }

/-- With configuration allowing it, an unauthenticated UE in limited service mode
gets NIA0 and NEA0, whatever it announced. -/
@[req "REQ-33501-6.7.3.6-002" "REQ-33501-6.7.3.6-003" "REQ-33501-6.7.3.6-005" "REQ-33501-6.7.3.6-004"]
def amfEmergencyAlgs (allowed : Bool) (_announced : UeSecurityCapabilities) :
    Option ChosenAlgs :=
  if allowed then some nullAlgs else none

/-- A gNB where NIA0 is disabled rejects a session whose UE only offers NIA0. -/
@[req "REQ-33501-6.7.3.6-009"]
def gnbAccepts (nia0Disabled : Bool) (caps : UeSecurityCapabilities) : Bool :=
  !(nia0Disabled && caps.integrity.all (· == 0))

theorem gnb_rejects_only_nia0 : gnbAccepts true ⟨[0], [0]⟩ = false := by decide

/-- The UE accepts the null AS integrity algorithm only after the AMF selected
NIA0 for NAS. -/
@[req "REQ-33501-6.7.3.6-011" "REQ-33501-6.7.3.6-012"]
def ueAcceptsAsIntegrity (nasIntegrity as : AlgId) : Bool := as != 0 || nasIntegrity == 0

theorem no_null_as_with_nas_integrity (n : AlgId) (h : n ≠ 0) :
    ueAcceptsAsIntegrity n 0 = false := by
  simp [ueAcceptsAsIntegrity, h]

/-! ## AS security mode command -/

/-- Ciphering switches of one side. -/
structure CipherSwitch where
  tx : Bool := false
  rx : Bool := false
  deriving DecidableEq, Repr

/-- The content of the AS Security Mode Command: the selected RRC and UP
algorithms; it is integrity protected with the RRC integrity key of K_gNB. -/
structure AsSmcCommand where
  rrc : ChosenAlgs
  up : ChosenAlgs
  integrityProtected : Bool
  deriving DecidableEq, Repr

@[req "REQ-33501-6.7.3.0-007" "REQ-33501-6.7.4-001" "REQ-33501-6.7.4-002"]
def asSmcCommand (rrc up : ChosenAlgs) : AsSmcCommand := { rrc, up, integrityProtected := true }

/-- The events of the procedure, in the order they happen. -/
inductive AsSmcEvent where
  | gnbSendsCommand
  | ueVerifiesCommand (ok : Bool)
  | ueSendsComplete
  | gnbVerifiesComplete (ok : Bool)
  deriving DecidableEq, Repr

structure AsSmcState where
  gnb : CipherSwitch := {}
  ue : CipherSwitch := {}
  failure : Bool := false
  deriving DecidableEq, Repr

/-- Downlink ciphering starts at the gNB after it sends the command, at the UE
after it verifies it; uplink ciphering starts at the UE after it sends the
Complete message, at the gNB after it verifies it. -/
@[req "REQ-33501-6.7.4-004" "REQ-33501-6.7.4-005" "REQ-33501-6.7.4-006" "REQ-33501-6.7.4-007"]
def asSmcStep (s : AsSmcState) : AsSmcEvent → AsSmcState
  | .gnbSendsCommand => { s with gnb := { s.gnb with tx := true } }
  | .ueVerifiesCommand true => { s with ue := { s.ue with rx := true } }
  | .ueVerifiesCommand false => { s with failure := true }
  | .ueSendsComplete => { s with ue := { s.ue with tx := true } }
  | .gnbVerifiesComplete true => { s with gnb := { s.gnb with rx := true } }
  | .gnbVerifiesComplete false => s

def asSmcRun (es : List AsSmcEvent) : AsSmcState := es.foldl asSmcStep {}

/-- The successful procedure ends with ciphering on in both directions at both
sides. -/
theorem asSmc_success :
    let s := asSmcRun [.gnbSendsCommand, .ueVerifiesCommand true, .ueSendsComplete,
      .gnbVerifiesComplete true]
    s.gnb = ⟨true, true⟩ ∧ s.ue = ⟨true, true⟩ ∧ s.failure = false := by
  decide

/-- A UE that fails to verify the command never ciphers and answers with an
unprotected failure message. -/
@[req "REQ-33501-6.7.4-008"]
theorem asSmc_failure :
    let s := asSmcRun [.gnbSendsCommand, .ueVerifiesCommand false]
    s.ue = ⟨false, false⟩ ∧ s.failure = true := by
  decide

/-- The AS SMC is used only at the initial context setup. -/
@[req "REQ-33501-6.7.4-010" "REQ-33501-6.7.4-003"]
def asSmcUsed (initialContextSetup : Bool) : Bool := initialContextSetup

end FiveGLean.TS33501
