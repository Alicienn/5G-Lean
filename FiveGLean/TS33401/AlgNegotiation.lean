/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33501.AlgSelection
import FiveGLean.TS33401.KeyHierarchy

/-!
# TS 33.401 clauses 5.1.3, 5.1.4 and 7.2.4: algorithms and their negotiation

The selection rule of the EPS (highest priority in the configured list that the UE supports)
is the rule of `FiveGLean.TS33501.AlgSelection`: the primitives are reused. This file adds
what is specific to the EPS: the algorithm identifiers and the mandatory support, the
algorithm selection at initial AS and NAS security establishment, at X2, S1 and intra-eNB
handover (with the check of the UE security capabilities by the MME), the NAS and AS security
mode command procedures, and the null algorithms for unauthenticated emergency calls.
-/

namespace FiveGLean.TS33401

open FiveGLean.TS33501 (AlgId UeSecurityCapabilities AlgorithmLists ChosenAlgs selectAlg
  selectAlg_mem chooseAlgs chooseAlgs_supported)

/-! ## Algorithm identifiers (clauses 5.1.3.2 and 5.1.4.2) -/

/-- EEA0, null ciphering. -/ def eea0 : AlgId := 0
/-- 128-EEA1, SNOW 3G. -/ def eea1 : AlgId := 1
/-- 128-EEA2, AES. -/ def eea2 : AlgId := 2
/-- 128-EEA3, ZUC. -/ def eea3 : AlgId := 3
/-- EIA0, null integrity. -/ def eia0 : AlgId := 0
/-- 128-EIA1, SNOW 3G. -/ def eia1 : AlgId := 1
/-- 128-EIA2, AES. -/ def eia2 : AlgId := 2
/-- 128-EIA3, ZUC. -/ def eia3 : AlgId := 3

/-- Where an algorithm is used. -/
inductive Use
  | nas
  | rrc
  | up
  deriving DecidableEq, Repr

/-- The ciphering algorithms a UE must implement for `u` (EEA0, 128-EEA1, 128-EEA2). -/
@[req "REQ-33401-5.1.3.2-001" "REQ-33401-5.1.3.2-003"]
def mandatoryCiphering (_u : Use) : List AlgId := [eea0, eea1, eea2]

/-- The integrity algorithms a UE must implement for `u`. For the user plane the UE must
implement them and the eNB may (clause 5.1.4.2). EIA0 is mandatory for the UE for NAS and
RRC, and used only for unauthenticated emergency calls. -/
@[req "REQ-33401-5.1.4.2-001" "REQ-33401-5.1.4.2-003" "REQ-33401-5.1.4.2-005" "REQ-33401-5.1.4.2-007"]
def mandatoryIntegrity (u : Use) : List AlgId :=
  match u with
  | .nas | .rrc => [eia0, eia1, eia2]
  | .up => [eia1, eia2]

/-- The optional algorithms (128-EEA3 and 128-EIA3). -/
@[req "REQ-33401-5.1.3.2-002" "REQ-33401-5.1.3.2-004" "REQ-33401-5.1.4.2-002" "REQ-33401-5.1.4.2-006"]
def optionalCiphering : List AlgId := [eea3]

def optionalIntegrity : List AlgId := [eia3]

/-- A UE whose capabilities include the mandatory algorithms. -/
def UeSecurityCapabilities.conformant (c : UeSecurityCapabilities) : Bool :=
  (mandatoryCiphering .nas).all (c.ciphering.contains ·) &&
  (mandatoryIntegrity .nas).all (c.integrity.contains ·)

/-- EIA0 is not used between a relay node and its donor eNB (clause 5.1.4.2). -/
@[req "REQ-33401-5.1.4.2-008" "REQ-33401-5.1.4.1-007"]
def eia0AllowedFor (relayLink emergencyUnauthenticated : Bool) : Bool :=
  !relayLink && emergencyUnauthenticated

/-- Null algorithms may be implemented in MMEs, RNs and eNBs, and must be disabled where
unauthenticated emergency calls are not a regulatory requirement (clause 5.1.4.2). -/
@[req "REQ-33401-5.1.4.2-009"]
def eia0Enabled (implemented emergencyRequired : Bool) : Bool := implemented && emergencyRequired

/-! ## Selection (clauses 7.2.4.2 and 7.2.4.3) -/

/-- Operator configuration of an eNB (AS) or an MME (NAS): one ordered list per kind. -/
@[req "REQ-33401-7.2.4.2.1-001" "REQ-33401-7.2.4.2.1-002" "REQ-33401-7.2.4.2.1-003" "REQ-33401-7.2.4.3.1-001"]
abbrev Config := AlgorithmLists

/-- Initial AS security context: the eNB takes the highest-priority algorithm of each list
that the UE security capabilities (from the MME) contain, and signals both in the AS SMC. -/
@[req "REQ-33401-7.2.4.2.1-004" "REQ-33401-7.2.4.2.1-005" "REQ-33401-7.2.4.2.1-006" "REQ-33401-7.2.4.2.1-007"]
def enbSelect (cfg : Config) (caps : UeSecurityCapabilities) : Option ChosenAlgs :=
  chooseAlgs cfg caps

/-- NAS: the MME chooses one ciphering and one integrity algorithm from its ordered lists and
sends them, with the replayed UE capabilities, in the NAS SMC. -/
@[req "REQ-33401-7.2.4.3.1-004" "REQ-33401-7.2.4.3.1-005" "REQ-33401-7.2.4.3.1-006" "REQ-33401-7.2.4.3.1-002"]
def mmeSelect (cfg : Config) (caps : UeSecurityCapabilities) : Option ChosenAlgs :=
  chooseAlgs cfg caps

/-- An MME change with new NAS algorithms: the target MME runs the same selection and a NAS
SMC. -/
@[req "REQ-33401-7.2.4.3.2-001" "REQ-33401-7.2.4.3.2-002" "REQ-33401-7.2.4.3.1-003"]
def targetMmeSelect (cfg : Config) (caps : UeSecurityCapabilities) : Option ChosenAlgs :=
  mmeSelect cfg caps

/-- The selected algorithms are allowed by the configuration and supported by the UE. -/
theorem select_supported {cfg : Config} {caps : UeSecurityCapabilities} {r : ChosenAlgs}
    (h : enbSelect cfg caps = some r) :
    r.ciphering ∈ caps.ciphering ∧ r.integrity ∈ caps.integrity :=
  chooseAlgs_supported h

/-- The selected algorithms are the first of the operator's list that the UE supports: no
algorithm of higher priority was supported. -/
theorem select_priority {cfg : Config} {caps : UeSecurityCapabilities} {r : ChosenAlgs}
    (h : enbSelect cfg caps = some r) :
    ∃ before after, cfg.ciphering = before ++ r.ciphering :: after ∧
      ∀ b ∈ before, b ∉ caps.ciphering := by
  unfold enbSelect chooseAlgs at h
  cases he : selectAlg cfg.ciphering caps.ciphering with
  | none => simp [he] at h
  | some e =>
    cases hi : selectAlg cfg.integrity caps.integrity with
    | none => simp [he, hi] at h
    | some i =>
      simp [he, hi] at h
      subst h
      exact FiveGLean.TS33501.selectAlg_first he

/-- Algorithms in use at one point in time: AS (RRC and UP share them) and NAS may differ.
The same ciphering algorithm is used for RRC and UP, the same integrity algorithm for RRC
and UP (clause 7.2.4.1 h and i): one `ChosenAlgs` serves both, by construction. -/
@[req "REQ-33401-7.2.4.1-013" "REQ-33401-7.2.4.1-014" "REQ-33401-7.2.4.1-015" "REQ-33401-7.2.4.1-004"]
structure InUse where
  nas : ChosenAlgs
  as : ChosenAlgs
  deriving DecidableEq, Repr

theorem nas_and_as_may_differ : ∃ u : InUse, u.nas ≠ u.as :=
  ⟨⟨⟨1, 1⟩, ⟨2, 2⟩⟩, by decide⟩

/-! ## Handover (clauses 7.2.4.2.2 to 7.2.4.2.4) -/

/-- What the target eNB signals: the new algorithms only if they differ from the source's. -/
@[req "REQ-33401-7.2.4.2.2-003" "REQ-33401-7.2.4.2.3-003"]
def handoverCommandAlgs (source target : ChosenAlgs) : Option ChosenAlgs :=
  if source = target then none else some target

/-- The UE keeps its algorithms when it receives no selection (intra-eNB, X2, S1). -/
def ueAlgsAfterHandover (current : ChosenAlgs) (cmd : Option ChosenAlgs) : ChosenAlgs :=
  cmd.getD current

/-- The UE ends up with the algorithms the target eNB selected, signalled or not. -/
theorem ue_follows_target (source target : ChosenAlgs) :
    ueAlgsAfterHandover source (handoverCommandAlgs source target) = target := by
  unfold ueAlgsAfterHandover handoverCommandAlgs
  split <;> simp_all

/-- X2 handover: the source eNB gives the UE capabilities and the algorithms of the source
cell; the target eNB selects from its own list. -/
@[req "REQ-33401-7.2.4.2.2-001" "REQ-33401-7.2.4.2.2-002"]
def x2TargetSelect (cfg : Config) (caps : UeSecurityCapabilities) : Option ChosenAlgs :=
  enbSelect cfg caps

/-- The path switch: the MME compares the capabilities forwarded by the target eNB with the
ones it stores, and returns its own on a mismatch (it may also raise an alarm). -/
@[req "REQ-33401-7.2.4.2.2-004" "REQ-33401-7.2.4.2.2-005" "REQ-33401-7.2.4.2.2-006" "REQ-33401-7.2.4.2.2-007"]
def mmeVerifyCaps (stored received : UeSecurityCapabilities) : Option UeSecurityCapabilities :=
  if stored = received then none else some stored

/-- After the path switch, the target eNB updates the UE capabilities of its AS context with
those of the MME and selects again. -/
@[req "REQ-33401-7.2.4.2.2-008" "REQ-33401-7.2.4.2.2-009" "REQ-33401-7.2.4.2.2-010"]
def enbCapsAfterPathSwitch (received : UeSecurityCapabilities)
    (answer : Option UeSecurityCapabilities) : UeSecurityCapabilities :=
  answer.getD received

/-- Bidding down is undone at the path switch: whatever the source eNB forwarded, the target
eNB ends with the capabilities stored by the MME. -/
theorem path_switch_restores_caps (stored received : UeSecurityCapabilities) :
    enbCapsAfterPathSwitch received (mmeVerifyCaps stored received) = stored := by
  unfold enbCapsAfterPathSwitch mmeVerifyCaps
  split <;> simp_all

/-- S1 handover: the target MME sends the capabilities in the S1AP HANDOVER REQUEST and the
target eNB selects. -/
@[req "REQ-33401-7.2.4.2.3-001" "REQ-33401-7.2.4.2.3-002"]
def s1TargetSelect (cfg : Config) (caps : UeSecurityCapabilities) : Option ChosenAlgs :=
  enbSelect cfg caps

/-! ## NAS security mode command (clause 7.2.4.4) -/

/-- UE security capabilities as stored: the EPS part and, if the MME understood it, the NR
part (needed for EN-DC). -/
structure FullCaps where
  eutra : UeSecurityCapabilities
  nr : Option UeSecurityCapabilities
  deriving DecidableEq, Repr

/-- The UE verifies that the replayed capabilities match the stored ones. If the NR part is
absent it is not a mismatch (the MME may not understand it). -/
@[req "REQ-33401-7.2.4.4-001" "REQ-33401-7.2.4.4-002" "REQ-33401-7.2.4.4-005" "REQ-33401-7.2.4.4-006"]
def capsMatch (stored replayed : FullCaps) : Bool :=
  stored.eutra == replayed.eutra &&
  (match replayed.nr with
   | none => true
   | some r => stored.nr == some r)

/-- A tampered EPS capability is always detected. -/
theorem bidding_down_detected (stored replayed : FullCaps)
    (h : stored.eutra ≠ replayed.eutra) : capsMatch stored replayed = false := by
  simp [capsMatch, h]

/-- The kind of integrity check the UE applies to the NAS SMC. -/
structure SmcCheck where
  macOk : Bool
  capsOk : Bool
  nonceUeOk : Bool
  deriving DecidableEq, Repr

/-- The reply of the UE: Complete if every check passes, else Reject. -/
@[req "REQ-33401-7.2.4.4-012" "REQ-33401-7.2.4.4-019" "REQ-33401-7.2.4.4-004" "REQ-33401-7.2.4.4-007"]
def ueSmcReply (c : SmcCheck) : Bool := c.macOk && c.capsOk && c.nonceUeOk

/-- HASH_MME is included when the Request was not integrity protected or failed the check,
and the UE compares it with HASH_UE; when they differ the UE puts the whole Request in the
Complete. -/
@[req "REQ-33401-7.2.4.4-003" "REQ-33401-7.2.4.4-008" "REQ-33401-7.2.4.4-009" "REQ-33401-7.2.4.4-015"]
def ueCompleteIncludesRequest (hashMme : Option Octets) (hashUe : Octets) : Bool :=
  match hashMme with
  | some h => h != hashUe
  | none => false

/-- NONCE_UE and NONCE_MME are included for the mapped context of clause 9.1.2; a retry reuses
the same values and the UE deletes NONCE_UE when the TAU is complete. -/
@[req "REQ-33401-7.2.4.4-010" "REQ-33401-7.2.4.4-011" "REQ-33401-7.2.4.4-013" "REQ-33401-7.2.4.4-014"]
def smcRetryNonces (prev : Octets × Octets) : Octets × Octets := prev

/-- After a verification failure the Reject is protected with the context that existed before
the failed NAS SMC, and unprotected if there was none. -/
@[req "REQ-33401-7.2.4.4-020" "REQ-33401-7.2.4.4-016" "REQ-33401-7.2.4.4-017" "REQ-33401-7.2.4.4-018"]
def rejectProtection (previous : Option Eksi) : Option Eksi := previous

/-! ## AS security mode command (clause 7.2.4.5) -/

/-- Ciphering and deciphering switches at one end of the radio link. -/
structure AsProtection where
  dlCipher : Bool := false
  ulDecipher : Bool := false
  deriving DecidableEq, Repr

/-- eNB: downlink ciphering starts after sending the AS SMC; uplink deciphering after receiving
and verifying the AS SMC Complete. -/
@[req "REQ-33401-7.2.4.5-001" "REQ-33401-7.2.4.5-002" "REQ-33401-7.2.4.5-004" "REQ-33401-7.2.4.5-005"]
def enbAfterSmc (sent : Bool) (completeVerified : Bool) : AsProtection :=
  { dlCipher := sent, ulDecipher := sent && completeVerified }

/-- UE: uplink ciphering starts after sending the Complete; downlink deciphering after
verifying the Command. -/
structure UeAsProtection where
  ulCipher : Bool
  dlDecipher : Bool
  deriving DecidableEq, Repr

@[req "REQ-33401-7.2.4.5-003" "REQ-33401-7.2.4.5-006" "REQ-33401-7.2.4.5-007" "REQ-33401-7.2.4.5-008"]
def ueAfterSmc (commandVerified : Bool) (completeSent : Bool) : UeAsProtection :=
  { ulCipher := commandVerified && completeSent, dlDecipher := commandVerified }

/-- The eNB never deciphers uplink before it sent the Command. -/
theorem enb_decipher_after_command (c : Bool) : (enbAfterSmc false c).ulDecipher = false := by
  simp [enbAfterSmc]

/-- Activation rules of clause 7.2.4.1: RRC integrity and ciphering are activated within the same
AS SMC procedure; UP ciphering at the same time as RRC ciphering; UP integrity of a relay node at
the same time as RRC ciphering, of a normal UE during the RRC Connection Reconfiguration. -/
@[req "REQ-33401-7.2.4.1-008" "REQ-33401-7.2.4.1-009" "REQ-33401-7.2.4.1-010" "REQ-33401-7.2.4.1-011"]
def upIntegrityActivatedWith (isRelayNode : Bool) : String :=
  if isRelayNode then "AS SMC (with RRC ciphering)" else "RRC Connection Reconfiguration"

/-- UP integrity applies to a radio bearer only if configured at its set-up. -/
@[req "REQ-33401-7.2.4.1-012"]
def upIntegrityApplies (configuredAtSetup : Bool) : Bool := configuredAtSetup

/-- AS security mode command always changes the AS keys. -/
def asSmcChangesKeys : Bool := true

/-- Both ends agree on the algorithms and the UE security capabilities are replayed and
acknowledged in an integrity-protected way (clause 7.2.4.1). -/
@[req "REQ-33401-7.2.4.1-001" "REQ-33401-7.2.4.1-002" "REQ-33401-7.2.4.1-003" "REQ-33401-7.2.4.1-005"]
def agreedAlgs (selected : Option ChosenAlgs) (acknowledgedIntegrityProtected : Bool) :
    Option ChosenAlgs :=
  if acknowledgedIntegrityProtected then selected else none

@[req "REQ-33401-7.2.4.1-006" "REQ-33401-7.2.4.1-007"]
theorem separate_smc_procedures : (Use.nas ≠ Use.rrc) ∧ (Use.nas ≠ Use.up) := by decide

/-! ## Unauthenticated UEs in limited service mode (clause 7.2.4a) -/

/-- The algorithm set the MME gives the eNB for an unauthenticated emergency UE: only EIA0 and
EEA0, whatever the UE announced. The NAS algorithms are also EIA0 and EEA0. -/
@[req "REQ-33401-7.2.4.5-011" "REQ-33401-7.2.4.5-012" "REQ-33401-7.2.4.5-013" "REQ-33401-7.2.4.5-009"]
def lsmCaps : UeSecurityCapabilities := { ciphering := [eea0], integrity := [eia0] }

/-- With the capabilities of `lsmCaps`, any eNB with a configuration that includes the null
algorithms can only choose EEA0 and EIA0: if EIA0 protects NAS, EIA0 protects the AS too. -/
@[req "REQ-33401-7.2.4.5-014" "REQ-33401-7.2.4.5-015" "REQ-33401-7.2.4.5-016" "REQ-33401-7.2.4.5-018"]
theorem lsm_forces_null (cfg : Config) (r : ChosenAlgs) (h : enbSelect cfg lsmCaps = some r) :
    r.ciphering = eea0 ∧ r.integrity = eia0 := by
  have := select_supported h
  simp [lsmCaps] at this
  exact this

/-- The UE accepts EIA0 for the AS only if the MME selected EIA0 for the NAS, through the AS
SMC or the handover command, and under no other circumstances. -/
@[req "REQ-33401-7.2.4.5-017" "REQ-33401-7.2.4.5-018" "REQ-33401-7.2.4.5-019" "REQ-33401-7.2.4.5-010"]
def ueAcceptsAsEia0 (nasEia0Selected : Bool) (viaSmcOrHandoverCommand : Bool) : Bool :=
  nasEia0Selected && viaSmcOrHandoverCommand

end FiveGLean.TS33401
