/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33501.NasActivation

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
@[req "REQ-33501-6.7.2-003"]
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

/-- The operator's lists without the null integrity algorithm, unless the AMF is
certain that no NAS security context can be established (clause 6.7.3.6 and
clause 10), when NIA0 is allowed. -/
def AlgorithmLists.withoutNullUnless (l : AlgorithmLists) (nullAllowed : Bool) : AlgorithmLists :=
  if nullAllowed then l else { l with integrity := l.integrity.filter (· != 0) }

/-- The AMF builds the command: chosen algorithms, replayed capabilities, ngKSI,
and the EPS algorithms when it supports N26 interworking. It never selects NIA0
unless `nullAllowed`. -/
@[req "REQ-33501-6.7.1.1-005" "REQ-33501-6.7.2-002" "REQ-33501-6.7.2-006"]
def amfSmcCommand (l : AlgorithmLists) (nullAllowed : Bool) (caps : UeSecurityCapabilities)
    (ksi : Ksi) (n26 : Bool) (eps : ChosenAlgs) (horizontalKamf : Bool) : Option NasSmcCommand :=
  (chooseAlgs (l.withoutNullUnless nullAllowed) caps).map fun a =>
    { replayedCaps := caps, algs := a, ngKsi := ksi, kamfChangeFlag := horizontalKamf,
      epsAlgs := if n26 then some eps else none }

/-- After the authentication the AMF initiates the NAS security mode command procedure: on the
context that the SEAF handed over it builds the command, with the ngKSI of that context. -/
def amfInitiatesSmc (context : Option AmfContext) (l : AlgorithmLists) (nullAllowed : Bool)
    (caps : UeSecurityCapabilities) (ksiOf : Nat → Ksi) (n26 : Bool) (eps : ChosenAlgs)
    (horizontalKamf : Bool) : Option NasSmcCommand :=
  context.bind fun x => amfSmcCommand l nullAllowed caps (ksiOf x.ngKsi) n26 eps horizontalKamf

/-- Upon a successful 5G AKA the AMF initiates the procedure with the UE, and it does not
after a failed one. -/
@[req "REQ-33501-6.1.1.1-006" "REQ-33501-6.1.3.2.0-037"]
theorem smc_initiated_after_aka (ksi : Nat) (abba : Octets) (known : Option Octets)
    (kseaf supi : Octets) (l : AlgorithmLists) (nullAllowed : Bool)
    (caps : UeSecurityCapabilities) (ksiOf : Nat → Ksi) (n26 : Bool) (eps a : ChosenAlgs)
    (horizontalKamf : Bool)
    (h : chooseAlgs (l.withoutNullUnless nullAllowed) caps = some a) :
    (∃ cmd, amfInitiatesSmc (seafHandOver ksi abba known (.success kseaf (some supi))) l
        nullAllowed caps ksiOf n26 eps horizontalKamf = some cmd ∧ cmd.algs = a) ∧
      amfInitiatesSmc (seafHandOver ksi abba known .failure) l nullAllowed caps ksiOf n26 eps
        horizontalKamf = none := by
  refine ⟨?_, rfl⟩
  simp [amfInitiatesSmc, seafHandOver, amfSmcCommand, h]

/-- The capabilities are replayed as received, so the UE can detect tampering. -/
theorem smc_replays_caps (l : AlgorithmLists) (na : Bool) (caps : UeSecurityCapabilities)
    (k : Ksi) (n : Bool) (e : ChosenAlgs) (f : Bool) (c : NasSmcCommand)
    (h : amfSmcCommand l na caps k n e f = some c) : c.replayedCaps = caps := by
  unfold amfSmcCommand at h
  cases hc : chooseAlgs (l.withoutNullUnless na) caps <;> simp [hc] at h
  subst h; rfl

/-- Without the permission of clause 10 the AMF never selects the null integrity
algorithm, whatever the operator lists and the UE announce. -/
theorem amfSmcCommand_no_nia0 (l : AlgorithmLists) (caps : UeSecurityCapabilities)
    (k : Ksi) (n : Bool) (e : ChosenAlgs) (f : Bool) (c : NasSmcCommand)
    (h : amfSmcCommand l false caps k n e f = some c) : c.algs.integrity ≠ 0 := by
  unfold amfSmcCommand at h
  cases hc : chooseAlgs (l.withoutNullUnless false) caps with
  | none => simp [hc] at h
  | some a =>
    simp only [hc, Option.map_some, Option.some.injEq] at h
    subst h
    have hm := (chooseAlgs_allowed hc).2
    simp [AlgorithmLists.withoutNullUnless] at hm
    intro e0
    exact hm.2 e0

/-- The selected algorithms are supported by the UE and allowed by the operator
(never an unsupported algorithm). -/
theorem amfSmcCommand_supported (l : AlgorithmLists) (na : Bool) (caps : UeSecurityCapabilities)
    (k : Ksi) (n : Bool) (e : ChosenAlgs) (f : Bool) (c : NasSmcCommand)
    (h : amfSmcCommand l na caps k n e f = some c) :
    c.algs.ciphering ∈ caps.ciphering ∧ c.algs.integrity ∈ caps.integrity := by
  unfold amfSmcCommand at h
  cases hc : chooseAlgs (l.withoutNullUnless na) caps with
  | none => simp [hc] at h
  | some a =>
    simp only [hc, Option.map_some, Option.some.injEq] at h
    subst h
    exact chooseAlgs_supported hc

/-- A horizontal K_AMF derivation is flagged to the UE. -/
theorem horizontal_derivation_flagged (l : AlgorithmLists) (na : Bool)
    (caps : UeSecurityCapabilities)
    (k : Ksi) (n : Bool) (e : ChosenAlgs) (f : Bool) (c : NasSmcCommand)
    (h : amfSmcCommand l na caps k n e f = some c) : c.kamfChangeFlag = f := by
  unfold amfSmcCommand at h
  cases hc : chooseAlgs (l.withoutNullUnless na) caps <;> simp [hc] at h
  subst h; rfl

/-- The EPS algorithms to keep after a command: those it carries, else the ones kept
before. -/
def storeEpsAlgs (old : Option ChosenAlgs) (c : NasSmcCommand) : Option ChosenAlgs :=
  c.epsAlgs.or old

/-- What concerns EPS interworking in the UE security context at the AMF. -/
structure UeSecurityContextAtAmf where
  ksi : Ksi
  epsAlgs : Option ChosenAlgs := none
  deriving DecidableEq, Repr

/-- The AMF builds the command and keeps the EPS algorithms it selected in the UE security
context. -/
@[req "REQ-33501-6.7.2-008"]
def amfSmcKeepingEpsAlgs (ctx : UeSecurityContextAtAmf) (l : AlgorithmLists)
    (nullAllowed : Bool) (caps : UeSecurityCapabilities) (n26 : Bool) (eps : ChosenAlgs)
    (horizontalKamf : Bool) : Option (UeSecurityContextAtAmf × NasSmcCommand) :=
  (amfSmcCommand l nullAllowed caps ctx.ksi n26 eps horizontalKamf).map fun c =>
    ({ ctx with epsAlgs := storeEpsAlgs ctx.epsAlgs c }, c)

/-- What the UE does with the new K_AMF on the change flag: derive K_AMF' (Annex
A.13) and reset the NAS COUNTs. -/
structure UeKamfState where
  kamf : Octets
  ulCount : Nat
  dlCount : Nat
  deriving DecidableEq, Repr

/-- On the change flag of a NAS Security Mode Command the UE derives K_AMF' (Annex A.13)
with the uplink NAS COUNT it sent in the Registration Request, and sets the NAS COUNTs to
zero. -/
@[req "REQ-33501-6.7.2-010"]
def ueOnKamfChange (flag : Bool) (regCount : UInt32) (s : UeKamfState) : UeKamfState :=
  if flag then
    { kamf := FiveGLean.Crypto.Kdf.kamfPrime s.kamf (.idle regCount), ulCount := 0, dlCount := 0 }
  else s

/-- The answer of the UE to the command. -/
inductive NasSmcAnswer where
  | complete (pei : Option Octets)
  | reject
  deriving DecidableEq, Repr

/-- The UE verifies the command (`verified`) and rejects it otherwise; the PEI
goes into the Complete message only when requested. -/
@[req "REQ-33501-6.7.2-012" "REQ-33501-6.7.2-015" "REQ-33501-6.4.6-014"]
def ueSmcAnswer (verified : Bool) (c : NasSmcCommand) (pei : Octets) : NasSmcAnswer :=
  if verified then .complete (if c.peiRequested then some pei else none) else .reject

/-- The UE's verification of the command (clause 6.7.2, step 2a): the replayed
capabilities equal the ones the UE sent (so that a modification by an attacker is
detected, which is the protection against bidding down), the integrity check
passes, and the null integrity algorithm is accepted only when clause 10 allows
it. -/
def ueVerifiesCommand (stored : UeSecurityCapabilities) (macOk nullAllowed : Bool)
    (c : NasSmcCommand) : Bool :=
  decide (c.replayedCaps = stored) && macOk && (c.algs.integrity != 0 || nullAllowed)

/-- On a NAS Security Mode Command the UE takes the new K_AUSF as its latest one, that is, it
considers the primary authentication successful, only if the command passes its checks. -/
def ueOnSecurityModeCommand (stored : UeSecurityCapabilities) (macOk nullAllowed : Bool)
    (command : NasSmcCommand) (s : UeKausf) : UeKausf :=
  s.onSecurityModeCommand (ueVerifiesCommand stored macOk nullAllowed command)

/-- A verified NAS Security Mode Command ends the pending authentication successfully: the UE
stores its newly generated K_AUSF as the latest one. -/
@[req "REQ-33501-6.1.3.2.0-038" "REQ-33501-6.2.2.2-009"]
theorem valid_command_makes_new_kausf_latest (stored : UeSecurityCapabilities)
    (macOk nullAllowed : Bool) (command : NasSmcCommand) (s : UeKausf) (newKausf : Octets)
    (valid : ueVerifiesCommand stored macOk nullAllowed command = true)
    (hp : s.pending = some newKausf) :
    ueOnSecurityModeCommand stored macOk nullAllowed command s =
      { latest := some newKausf, pending := none } := by
  simp [ueOnSecurityModeCommand, UeKausf.onSecurityModeCommand, valid, hp]

/-- A command whose replayed capabilities differ from the UE's own is not
verified. -/
@[req "REQ-33501-5.11.2-005"]
theorem ueVerifies_rejects_modified_caps (stored : UeSecurityCapabilities) (m n : Bool)
    (c : NasSmcCommand) (h : c.replayedCaps ≠ stored) :
    ueVerifiesCommand stored m n c = false := by
  simp [ueVerifiesCommand, h]

/-- A bidding down attempt is caught whichever side it misleads: a command that replays other
capabilities than the UE sent (the network was misled), or whose integrity check fails (the
choice of the network was changed on the way to the UE), is not accepted. -/
@[req "REQ-33501-5.1.1-001"]
theorem bidding_down_detected (stored : UeSecurityCapabilities) (macOk nullAllowed : Bool)
    (c : NasSmcCommand) (h : c.replayedCaps ≠ stored ∨ macOk = false) :
    ueVerifiesCommand stored macOk nullAllowed c = false := by
  rcases h with h | h <;> simp [ueVerifiesCommand, h]

/-- A command that selects NIA0 is not verified unless clause 10 allows it. -/
theorem ueVerifies_rejects_null (stored : UeSecurityCapabilities) (m : Bool)
    (c : NasSmcCommand) (h : c.algs.integrity = 0) :
    ueVerifiesCommand stored m false c = false := by
  simp [ueVerifiesCommand, h]

/-- A genuine command (capabilities as sent, valid MAC, a non-null integrity
algorithm) is verified. -/
theorem ueVerifies_genuine (stored : UeSecurityCapabilities) (n : Bool)
    (c : NasSmcCommand) (h : c.replayedCaps = stored) (hn : c.algs.integrity ≠ 0) :
    ueVerifiesCommand stored true n c = true := by
  simp [ueVerifiesCommand, h, hn]

/-- Protection against bidding down: if an attacker changed the capabilities the
AMF received from the UE, the AMF replays what it received, the UE sees that they
differ from what it sent, and answers with a reject instead of a Complete. -/
theorem bidding_down_rejected (l : AlgorithmLists) (na : Bool)
    (stored received : UeSecurityCapabilities) (k : Ksi) (n : Bool) (e : ChosenAlgs) (f : Bool)
    (c : NasSmcCommand) (h : amfSmcCommand l na received k n e f = some c)
    (hne : received ≠ stored) (m nu : Bool) (pei : Octets) :
    ueSmcAnswer (ueVerifiesCommand stored m nu c) c pei = .reject := by
  have hc := smc_replays_caps l na received k n e f c h
  rw [ueVerifies_rejects_modified_caps stored m nu c (by rw [hc]; exact hne)]
  simp [ueSmcAnswer]

/-- A rejected command activates nothing at the UE. -/
theorem rejected_command_activates_nothing (f : EndFlags) :
    ueStep f .commandBad = f := rfl

/-- The key the UE checks the command's MAC with: with the K_AMF change flag the
UE first derives K'_AMF (Annex A.13, clause 6.9.3) and takes the NAS keys from it. -/
def ueSmcIntegrityKamf (flag : Bool) (regCount : UInt32) (kamf : Octets) : Octets :=
  if flag then FiveGLean.Crypto.Kdf.kamfPrime kamf (.idle regCount) else kamf

/-- What the UE takes into use after verifying the command: all four NAS protections, with
the security context indicated by the ngKSI of the command. -/
def ueActivateContext (contexts : List (Ksi × SecCtx)) (verified : Bool) (c : NasSmcCommand) :
    EndFlags × Option SecCtx :=
  if verified then (ueStep {} .commandOk, contexts.lookup c.ngKsi) else ({}, none)

@[req "REQ-33501-6.7.2-011"]
theorem verified_command_starts_protection (contexts : List (Ksi × SecCtx))
    (c : NasSmcCommand) :
    ueActivateContext contexts true c =
      (⟨true, true, true, true⟩, contexts.lookup c.ngKsi) :=
  rfl

/-- The NAS security context in use after a Security Mode Command: the new one once the
command was verified, else the one used before it. -/
def contextAfterSmc (previous : Option SecCtx) (new : SecCtx) (verified : Bool) :
    Option SecCtx :=
  if verified then some new else previous

/-- How a NAS message is protected. -/
inductive NasProtectedWith where
  | context (c : SecCtx)
  | unprotected
  deriving Repr

/-- A message is protected with the context in use, if there is one. -/
def protectionOf : Option SecCtx → NasProtectedWith
  | some c => .context c
  | none => .unprotected

/-- The Security Mode Reject and the messages the UE sends after it: each is protected with
the context used before the failed command, and is sent unprotected when there was none. -/
@[req "REQ-33501-6.7.2-016" "REQ-33501-6.7.2-017"]
def sendAfterRejectedSmc (previous : Option SecCtx) (reject : Octets)
    (subsequent : List Octets) : List (Octets × NasProtectedWith) :=
  (reject :: subsequent).map fun message =>
    (message, match previous with
      | some context => .context context
      | none => .unprotected)

/-- A failed command leaves the context used before it in place. -/
theorem rejected_command_keeps_previous (previous : Option SecCtx) (new : SecCtx) :
    contextAfterSmc previous new false = previous :=
  rfl

/-- Without a context before the command, the reject stays unprotected. -/
theorem reject_without_context_unprotected (new : SecCtx) :
    protectionOf (contextAfterSmc none new false) = .unprotected :=
  rfl

/-- When NAS ciphering starts at each side: at the UE once it verified the
command, at the AMF (downlink) only after it received the Complete message. The
values come from the activation model of `NasActivation.lean`. -/
def nasCipheringOn (commandVerified completeReceived : Bool) : Bool × Bool :=
  ((if commandVerified then ueStep {} .commandOk else ueStep {} .commandBad).cipherTx,
    (amfRun (if completeReceived then [.sendCommand, .completeOk] else [.sendCommand])).cipherTx)

theorem nasCipheringOn_spec (a b : Bool) : nasCipheringOn a b = (a, b) := by
  cases a <;> cases b <;> decide

/-! ## Unauthenticated emergency sessions (limited service mode) -/

/-- The null algorithms. -/
def nullAlgs : ChosenAlgs := { ciphering := 0, integrity := 0 }

/-- With configuration allowing it, an unauthenticated UE in limited service mode
gets NIA0 and NEA0, whatever it announced. -/
@[req "REQ-33501-6.7.3.6-002" "REQ-33501-6.7.3.6-003"]
def amfEmergencyAlgs (allowed : Bool) (_announced : UeSecurityCapabilities) :
    Option ChosenAlgs :=
  if allowed then some nullAlgs else none

/-- The Security Mode Command of an unauthenticated emergency session, when allowed. -/
def amfEmergencySmc (allowed : Bool) (caps : UeSecurityCapabilities) (ksi : Ksi) :
    Option NasSmcCommand :=
  (amfEmergencyAlgs allowed caps).map fun a => { replayedCaps := caps, algs := a, ngKsi := ksi }

/-- The AMF selects NIA0 and NEA0 whatever the UE announced and signals them to the UE in
the NAS Security Mode Command. -/
@[req "REQ-33501-6.7.3.6-005"]
theorem emergency_smc_signals_null (caps : UeSecurityCapabilities) (ksi : Ksi) :
    amfEmergencySmc true caps ksi =
      some { replayedCaps := caps, algs := nullAlgs, ngKsi := ksi } :=
  rfl

/-- The UE security capabilities the AMF sends to the gNB or ng-eNB for an
unauthenticated emergency UE: only the null algorithms (EIA0, EEA0, NIA0, NEA0;
the model has one list per kind, and 0 is the null algorithm). -/
def emergencyCapsToRan : UeSecurityCapabilities := ⟨[0], [0]⟩

/-- What the AMF does for an unauthenticated emergency UE it allows: it selects NIA0 and
NEA0 whatever the UE announced, signals them in the NAS Security Mode Command, and gives the
gNB or ng-eNB capabilities that only hold the null algorithms. -/
@[req "REQ-33501-6.7.3.6-004"]
def amfEmergencyActions (allowed : Bool) (announced : UeSecurityCapabilities) (ksi : Ksi) :
    Option (NasSmcCommand × UeSecurityCapabilities) :=
  (amfEmergencySmc allowed announced ksi).map fun c => (c, emergencyCapsToRan)

/-- A node that selects from these capabilities can only select the null
algorithms, so the AS integrity algorithm is null too. -/
theorem emergency_ran_only_null (l : AlgorithmLists) (r : ChosenAlgs)
    (h : chooseAlgs l emergencyCapsToRan = some r) : r.ciphering = 0 ∧ r.integrity = 0 := by
  have hs := chooseAlgs_supported h
  simpa [emergencyCapsToRan] using hs

/-- A gNB where NIA0 is disabled rejects a session whose UE only offers NIA0. -/
def gnbAccepts (nia0Disabled : Bool) (caps : UeSecurityCapabilities) : Bool :=
  !(nia0Disabled && !caps.integrity.isEmpty && caps.integrity.all (· == 0))

theorem gnb_rejects_only_nia0 : gnbAccepts true ⟨[0], [0]⟩ = false := by decide

/-- What the gNB does with the session of a message that carries the UE security
capabilities. -/
inductive GnbSessionAnswer where
  | acceptSession
  | rejectSession
  deriving DecidableEq, Repr

/-- The gNB on the capabilities of an Initial Context Setup, a UE Context Modification or a
Handover Request: with NIA0 disabled for regulatory requirements, it rejects the session when
the only integrity algorithm they hold is NIA0. -/
@[req "REQ-33501-6.7.3.6-009"]
def gnbOnCapabilities (nia0Disabled : Bool) (message : CapsFromAmf) : GnbSessionAnswer :=
  if nia0Disabled && !message.caps.integrity.isEmpty && message.caps.integrity.all (· == 0) then
    .rejectSession
  else .acceptSession

#guard gnbOnCapabilities true ⟨emergencyCapsToRan⟩ == .rejectSession

/-- The UE accepts the null AS integrity algorithm only after the AMF selected
NIA0 for NAS. -/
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

/-- The content of the AS Security Mode Command: the selected RRC and UP algorithms, and the
message authentication code over them. -/
structure AsSmcCommand where
  rrc : ChosenAlgs
  up : ChosenAlgs
  mac : BitVec 32
  deriving DecidableEq, Repr

/-- The gNB or ng-eNB integrity protects the command with the RRC integrity key derived from
the current K_gNB; `nia` is the selected integrity algorithm and `encode` the RRC encoding of
TS 38.331. -/
@[req "REQ-33501-6.7.3.0-007" "REQ-33501-6.7.4-001" "REQ-33501-6.7.4-002"]
def asSmcCommand (rrc up : ChosenAlgs) (kgnbKey : Octets) (nia : Octets → Octets → BitVec 32)
    (encode : ChosenAlgs → ChosenAlgs → Octets) : AsSmcCommand :=
  { rrc, up
    mac := nia (FiveGLean.Crypto.Kdf.algKey kgnbKey .rrcInt (UInt8.ofNat rrc.integrity.val) 128)
      (encode rrc up) }

/-- The UE accepts an AS Security Mode Command only with the MAC that the RRC integrity key and
the indicated integrity algorithm give over the indicated algorithms. -/
def ueVerifiesAsSmc (cmd : AsSmcCommand) (kgnbKey : Octets) (nia : Octets → Octets → BitVec 32)
    (encode : ChosenAlgs → ChosenAlgs → Octets) : Bool :=
  cmd.mac == nia (FiveGLean.Crypto.Kdf.algKey kgnbKey .rrcInt
    (UInt8.ofNat cmd.rrc.integrity.val) 128) (encode cmd.rrc cmd.up)

/-- The answer of the UE to the AS Security Mode Command; the failure carries no message
authentication code. -/
inductive AsSmcReply where
  | complete (mac : BitVec 32)
  | failure
  deriving DecidableEq, Repr

def ueAsSmcReply (controlsOk : Bool) (mac : BitVec 32) : AsSmcReply :=
  if controlsOk then .complete mac else .failure

/-- The AS Security Mode Complete: integrity protected with the RRC integrity algorithm that the
command selected, under the RRC integrity key of the current K_gNB. `encoded` is the RRC
encoding of the message. -/
@[req "REQ-33501-6.7.4-003"]
def ueAsSmcComplete (cmd : AsSmcCommand) (kgnbKey encoded : Octets)
    (nia : Octets → Octets → BitVec 32) : AsSmcReply :=
  .complete (nia (FiveGLean.Crypto.Kdf.algKey kgnbKey .rrcInt
    (UInt8.ofNat cmd.rrc.integrity.val) 128) encoded)

/-- The controls of the UE on an AS Security Mode Command: the MAC verifies, and the null
integrity algorithm, for RRC or UP, is accepted only when the AMF selected NIA0 for NAS
(`nasIntegrity`). When they pass the UE answers Complete, else with the unprotected failure. -/
@[req "REQ-33501-6.7.3.6-011" "REQ-33501-6.7.3.6-012"]
def ueOnAsSmc (nasIntegrity : AlgId) (cmd : AsSmcCommand) (kgnbKey encoded : Octets)
    (nia : Octets → Octets → BitVec 32) (encode : ChosenAlgs → ChosenAlgs → Octets) :
    AsSmcReply :=
  if ueVerifiesAsSmc cmd kgnbKey nia encode &&
      (nasIntegrity == 0 || (cmd.rrc.integrity != 0 && cmd.up.integrity != 0)) then
    ueAsSmcComplete cmd kgnbKey encoded nia
  else .failure

/-- The algorithms the UE takes from a handover command: a selection of the null integrity
algorithm is refused unless the AMF selected NIA0 for NAS. -/
@[req "REQ-33501-6.7.3.6-012"]
def ueOnHandoverSelection (nasIntegrity : AlgId) (selected : ChosenAlgs) : Option ChosenAlgs :=
  if selected.integrity = 0 ∧ nasIntegrity ≠ 0 then none else some selected

/-- A UE for which a control of the command fails replies with an unprotected failure. -/
@[req "REQ-33501-6.7.4-008"]
theorem failed_controls_unprotected_reply (mac : BitVec 32) :
    ueAsSmcReply false mac = .failure :=
  rfl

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
theorem asSmc_failure :
    let s := asSmcRun [.gnbSendsCommand, .ueVerifiesCommand false]
    s.ue = ⟨false, false⟩ ∧ s.failure = true := by
  decide

/-- The RRC procedures that install or change K_gNB. -/
inductive AsKeyProcedure where
  | initialContextSetup
  | handover
  | resume
  | reestablishment
  deriving DecidableEq, Repr

/-- The AS SMC activates an initial K_gNB at the initial context setup only. -/
def usesAsSmc : AsKeyProcedure → Bool
  | .initialContextSetup => true
  | _ => false

/-- The AS Security Mode Command of a procedure that installs K_gNB: only the initial context
setup, which takes the UE from RRC_IDLE to RRC_CONNECTED and activates the initial K_gNB,
has one. -/
@[req "REQ-33501-6.7.4-010"]
def gnbAsSmcFor (procedure : AsKeyProcedure) (rrc up : ChosenAlgs) (kgnbKey : Octets)
    (nia : Octets → Octets → BitVec 32) (encode : ChosenAlgs → ChosenAlgs → Octets) :
    Option AsSmcCommand :=
  match procedure with
  | .initialContextSetup => some (asSmcCommand rrc up kgnbKey nia encode)
  | .handover | .resume | .reestablishment => none

end FiveGLean.TS33501
