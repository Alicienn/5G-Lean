/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33501.NasProtection
import FiveGLean.TS38323.Security
import FiveGLean.TS24501.IE.Mm2D

/-!
# TS 33.501 clauses 6.5 and 6.6: RRC and user plane security

RRC integrity, the UP security policy of a PDU session, its application by the
gNB/ng-eNB at set-up, handover and path switch, and the per-DRB activation.
PDCP itself is `FiveGLean.TS38323`.
-/

namespace FiveGLean.TS33501

/-- Requirement of a UP protection in the policy of the SMF. -/
inductive UpRequirement where
  | required
  | preferred
  | notNeeded
  deriving DecidableEq, Repr

/-- The UP security policy of a PDU session. -/
structure UpPolicy where
  integrity : UpRequirement
  confidentiality : UpRequirement
  deriving DecidableEq, Repr

/-- What a node can do. -/
structure UpCapability where
  integrity : Bool
  confidentiality : Bool
  deriving DecidableEq, Repr

/-- The activation decided for the DRBs of a session. -/
structure UpActivation where
  integrity : Bool
  confidentiality : Bool
  deriving DecidableEq, Repr

/-- One protection: "Required" is on (impossible if the node cannot), "Not
needed" is off, "Preferred" is the node's choice. -/
@[req "REQ-33501-6.6.1-005"]
def activate (r : UpRequirement) (capable choosesPreferred : Bool) : Option Bool :=
  match r with
  | .required => if capable then some true else none
  | .notNeeded => some false
  | .preferred => some (capable && choosesPreferred)

/-- Accept the PDU session with its activation, or refuse it. -/
def admitSession (p : UpPolicy) (c : UpCapability) (preferI preferC : Bool) :
    Option UpActivation := do
  let i ← activate p.integrity c.integrity preferI
  let conf ← activate p.confidentiality c.confidentiality preferC
  pure { integrity := i, confidentiality := conf }

/-- A required protection is always on in an accepted session. -/
theorem required_is_on (p : UpPolicy) (c : UpCapability) (i j : Bool) (a : UpActivation)
    (h : admitSession p c i j = some a) :
    (p.integrity = .required → a.integrity = true) ∧
      (p.confidentiality = .required → a.confidentiality = true) := by
  unfold admitSession at h
  cases hi : activate p.integrity c.integrity i with
  | none => simp [hi] at h
  | some x =>
    cases hj : activate p.confidentiality c.confidentiality j with
    | none => simp [hi, hj] at h
    | some y =>
      simp [hi, hj] at h; subst h
      constructor
      · intro e; rw [e] at hi; unfold activate at hi; split at hi <;> simp_all
      · intro e; rw [e] at hj; unfold activate at hj; split at hj <;> simp_all

/-- A protection that is not needed is off. -/
theorem notNeeded_is_off (p : UpPolicy) (c : UpCapability) (i j : Bool) (a : UpActivation)
    (h : admitSession p c i j = some a) :
    (p.integrity = .notNeeded → a.integrity = false) ∧
      (p.confidentiality = .notNeeded → a.confidentiality = false) := by
  unfold admitSession at h
  cases hi : activate p.integrity c.integrity i with
  | none => simp [hi] at h
  | some x =>
    cases hj : activate p.confidentiality c.confidentiality j with
    | none => simp [hi, hj] at h
    | some y =>
      simp [hi, hj] at h; subst h
      constructor
      · intro e; rw [e] at hi; simpa [activate] using hi.symm
      · intro e; rw [e] at hj; simpa [activate] using hj.symm

/-- The activation each DRB of the session gets, as indicated in the RRC Connection
Reconfiguration message. -/
def activateDrbs (a : UpActivation) (drbs : List Nat) : List (Nat × UpActivation) :=
  drbs.map (·, a)

/-- The RRC Connection Reconfiguration that activates UP security: one indication per DRB. -/
structure UpActivationReconfiguration where
  indications : List (Nat × UpActivation)
  deriving DecidableEq, Repr

/-- The gNB/ng-eNB activates UP protection on each DRB as the received UP security policy
says, and tells the UE with RRC signalling; a session it cannot protect as required gets no
such message. -/
@[req "REQ-33501-6.6.1-004" "REQ-33501-6.6.2-004"]
def gnbUpActivation (p : UpPolicy) (c : UpCapability) (preferI preferC : Bool)
    (drbs : List Nat) : Option UpActivationReconfiguration :=
  (admitSession p c preferI preferC).map fun a => ⟨activateDrbs a drbs⟩

/-- The policy decides for all DRBs of the session: a required protection is on in each of
them and one that is not needed is off in each. -/
@[req "REQ-33501-6.6.1-002" "REQ-33501-6.6.1-003" "REQ-33501-5.3.2-002" "REQ-33501-5.3.3-002"]
theorem drbs_follow_policy (p : UpPolicy) (c : UpCapability) (i j : Bool) (a : UpActivation)
    (h : admitSession p c i j = some a) (drbs : List Nat) (d : Nat × UpActivation)
    (hd : d ∈ activateDrbs a drbs) :
    (p.integrity = .required → d.2.integrity = true) ∧
      (p.confidentiality = .required → d.2.confidentiality = true) ∧
      (p.integrity = .notNeeded → d.2.integrity = false) ∧
      (p.confidentiality = .notNeeded → d.2.confidentiality = false) := by
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hd
  exact ⟨(required_is_on p c i j a h).1, (required_is_on p c i j a h).2,
    (notNeeded_is_off p c i j a h).1, (notNeeded_is_off p c i j a h).2⟩

/-- Why a node refuses user plane resources. -/
inductive UpRejectCause where
  | upProtectionNotPossible
  deriving DecidableEq, Repr

/-- The answer of the node to the SMF at PDU session establishment. -/
@[req "REQ-33501-6.6.1-006"]
def establishUp (p : UpPolicy) (c : UpCapability) (preferI preferC : Bool) :
    Except UpRejectCause UpActivation :=
  match admitSession p c preferI preferC with
  | some a => .ok a
  | none => .error .upProtectionNotPossible

/-- A policy of "Not needed" lets the establishment proceed without UP protection. -/
@[req "REQ-33501-6.6.1-007"]
theorem not_needed_proceeds (c : UpCapability) (i j : Bool) :
    establishUp ⟨.notNeeded, .notNeeded⟩ c i j = .ok ⟨false, false⟩ :=
  rfl

/-- The policy of one PDU session. -/
structure SessionPolicy where
  id : Nat
  policy : UpPolicy
  deriving DecidableEq, Repr

/-- The SMF's message to the node at PDU session establishment, with the UP security
policy. -/
@[req "REQ-33501-6.6.1-001" "REQ-33501-6.6.2-002"]
def smfSetupRequest (sessionId : Nat) (policy : UpPolicy) : SessionPolicy :=
  { id := sessionId, policy }

/-- A PDU session as the source node holds it. -/
structure NodeSession where
  id : Nat
  policy : UpPolicy
  activation : UpActivation
  deriving DecidableEq, Repr

/-- Xn handover: the HANDOVER REQUEST carries the UP security policy of every session. -/
@[req "REQ-33501-6.6.1-008"]
def sourceUpHandoverRequest (sessions : List NodeSession) : List SessionPolicy :=
  sessions.map fun s => { id := s.id, policy := s.policy }

/-- N2 handover: the SMF sends, via the target AMF, the policies it stores for the sessions
that are handed over. -/
@[req "REQ-33501-6.6.1-019"]
def smfHandoverPolicies (stored : List SessionPolicy) (handedOver : List Nat) :
    List SessionPolicy :=
  stored.filter fun s => handedOver.contains s.id

structure HandoverResult where
  accepted : List (Nat × UpActivation)
  rejected : List (Nat × UpRejectCause)
  deriving DecidableEq, Repr

/-- At Xn and N2 handover the target admits each session by its policy. -/
@[req "REQ-33501-6.6.1-009" "REQ-33501-6.6.1-020"]
def targetAdmits (c : UpCapability) (preferI preferC : Bool) (l : List SessionPolicy) :
    HandoverResult :=
  { accepted := l.filterMap fun s => (admitSession s.policy c preferI preferC).map (s.id, ·),
    rejected := (l.filter fun s => (admitSession s.policy c preferI preferC).isNone).map
      fun s => (s.id, .upProtectionNotPossible) }

/-- Every session is accepted or rejected with a cause. -/
theorem admits_or_rejects (c : UpCapability) (i j : Bool) (l : List SessionPolicy)
    (s : SessionPolicy) (h : s ∈ l) :
    (s.id, .upProtectionNotPossible) ∈ (targetAdmits c i j l).rejected ∨
      ∃ a, (s.id, a) ∈ (targetAdmits c i j l).accepted := by
  cases e : admitSession s.policy c i j with
  | none =>
    left
    exact List.mem_map.mpr ⟨s, List.mem_filter.mpr ⟨h, by simp [e]⟩, rfl⟩
  | some a =>
    right
    exact ⟨a, List.mem_filterMap.mpr ⟨s, h, by simp [e]⟩⟩

/-- The HANDOVER COMMAND the source sends on: which sessions are protected, and how. -/
structure UpHandoverCommand where
  sessions : List (Nat × UpActivation)
  deriving DecidableEq, Repr

def upHandoverCommand (r : HandoverResult) : UpHandoverCommand := { sessions := r.accepted }

/-- The command indicates, for every accepted session and for no other, the activation that
the target decided from the received policy. -/
theorem handover_command_follows_policy (c : UpCapability) (i j : Bool)
    (l : List SessionPolicy) (id : Nat) (a : UpActivation) :
    (id, a) ∈ (upHandoverCommand (targetAdmits c i j l)).sessions ↔
      ∃ s ∈ l, s.id = id ∧ admitSession s.policy c i j = some a := by
  simp only [upHandoverCommand, targetAdmits, List.mem_filterMap, Option.map_eq_some_iff,
    Prod.mk.injEq]
  constructor
  · rintro ⟨s, hs, x, hx, rfl, rfl⟩
    exact ⟨s, hs, rfl, hx⟩
  · rintro ⟨s, hs, rfl, hx⟩
    exact ⟨s, hs, a, hx, rfl, rfl⟩

/-- The HANDOVER COMMAND the source sends to the UE, with the indication the target made, from
the received policy, for each DRB of each accepted session. `drbsOf` gives the DRBs of a
session. At N2 handover the target decides the same way. -/
@[req "REQ-33501-6.6.1-010" "REQ-33501-6.6.1-021"]
def drbHandoverCommand (c : UpCapability) (preferI preferC : Bool) (drbsOf : Nat → List Nat)
    (l : List SessionPolicy) : UpActivationReconfiguration :=
  ⟨(upHandoverCommand (targetAdmits c preferI preferC l)).sessions.flatMap fun s =>
    activateDrbs s.2 (drbsOf s.1)⟩

/-- The UP keys a side holds for a session. -/
structure UpKeys where
  kUpInt : Option (List UInt8)
  kUpEnc : Option (List UInt8)
  deriving DecidableEq, Repr

/-- The UP keys, derived from K_gNB, for the protections that are activated. -/
def upKeys (kgnb : List UInt8) (a : UpActivation) (algs : ChosenAlgs) : UpKeys :=
  { kUpInt := if a.integrity then
      some (FiveGLean.Crypto.Kdf.algKey kgnb .upInt (UInt8.ofNat algs.integrity.val) 128)
      else none
    kUpEnc := if a.confidentiality then
      some (FiveGLean.Crypto.Kdf.algKey kgnb .upEnc (UInt8.ofNat algs.ciphering.val) 128)
      else none }

/-- A UE told in the Handover Command that a protection is enabled generates the key from
the target's K_NG-RAN* and activates it. -/
@[req "REQ-33501-6.6.1-011"]
def ueOnHandoverCommand (kNgRanStar : List UInt8) (a : UpActivation) (algs : ChosenAlgs) :
    UpActivation × UpKeys :=
  (a, upKeys kNgRanStar a algs)

/-- The Path Switch message of the target: for the sessions it accepted, the PDU session ID
and the policy as received from the source. -/
@[req "REQ-33501-6.6.1-012"]
def targetPathSwitchPolicies (received : List SessionPolicy) (r : HandoverResult) :
    List SessionPolicy :=
  received.filter fun s => r.accepted.any (·.1 == s.id)

/-- The SMF verifies the policy the target node reports in the Path Switch, keeps
its own and sends it back on mismatch, logging the event. -/
structure SmfVerdict where
  correction : Option UpPolicy
  logMismatch : Bool
  deriving DecidableEq, Repr

@[req "REQ-33501-6.6.1-013" "REQ-33501-6.6.1-014"]
def smfVerifyPolicy (stored reported : UpPolicy) : SmfVerdict :=
  if reported = stored then { correction := none, logMismatch := false }
  else { correction := some stored, logMismatch := true }

/-- A mismatch between the policy the SMF stores and the one the target reports. -/
structure PolicyMismatch where
  stored : UpPolicy
  reported : UpPolicy
  deriving DecidableEq, Repr

/-- The SMF's log of those events: a mismatch adds an entry. -/
@[req "REQ-33501-6.6.1-015"]
def smfLogMismatch (log : List PolicyMismatch) (stored reported : UpPolicy) :
    List PolicyMismatch :=
  if reported = stored then log else log ++ [⟨stored, reported⟩]

/-- The target replaces its UP security policy by the one the SMF sent in the Path Switch
Acknowledge. -/
@[req "REQ-33501-6.6.1-016"]
def targetOnPolicyAck (policy : UpPolicy) (v : SmfVerdict) : UpPolicy :=
  v.correction.getD policy

/-- Whether a policy requirement allows a protection to be on (`true`) or off. -/
def UpRequirement.allows : UpRequirement → Bool → Bool
  | .required, active => active
  | .notNeeded, active => !active
  | .preferred, _ => true

/-- When the current activation of a session is not one that the received policy allows, the
target starts an intra-cell handover whose RRC Connection Reconfiguration switches each DRB
to the activation that the policy gives. A node that cannot give a required protection sends
no such message and rejects the session (`establishUp`). -/
@[req "REQ-33501-6.6.1-017"]
def targetReconfigureUp (c : UpCapability) (preferI preferC : Bool) (current : UpActivation)
    (policy : UpPolicy) (drbs : List Nat) : Option UpActivationReconfiguration :=
  if policy.integrity.allows current.integrity &&
      policy.confidentiality.allows current.confidentiality then none
  else gnbUpActivation policy c preferI preferC drbs

/-- The UP keys of the intra-cell handover: derived, by the UE and by the node, from the
fresh K_NG-RAN* of that handover. -/
def intraCellUpKeys (kgnb pci arfcn : List UInt8) (a : UpActivation) (algs : ChosenAlgs) :
    UpKeys :=
  upKeys (FiveGLean.Crypto.Kdf.kngranStarNr kgnb pci arfcn) a algs

/-- Whatever the target reports, the policy in force afterwards is the SMF's. -/
theorem policy_restored (stored reported : UpPolicy) :
    targetOnPolicyAck reported (smfVerifyPolicy stored reported) = stored := by
  unfold targetOnPolicyAck smfVerifyPolicy
  split <;> rename_i h <;> simp [h]

/-- The ng-eNB activates UP integrity according to the policy and whether the UE
indicates support (EIA7). -/
@[req "REQ-33501-6.6.1-022"]
def ngEnbIntegrity (r : UpRequirement) (ueSupportsEia7 prefer : Bool) : Option Bool :=
  activate r ueSupportsEia7 prefer

/-- The DRBs of a handover to an ng-eNB: each is accepted with its integrity activation or
rejected with a cause, which goes to the source MME via the target AMF. -/
@[req "REQ-33501-6.6.1-023" "REQ-33501-6.6.1-024"]
def ngEnbAdmitDrbs (drbs : List (Nat × UpRequirement)) (ueSupportsEia7 prefer : Bool) :
    List (Nat × Bool) × List (Nat × UpRejectCause) :=
  (drbs.filterMap fun d => (ngEnbIntegrity d.2 ueSupportsEia7 prefer).map (d.1, ·),
    (drbs.filter fun d => (ngEnbIntegrity d.2 ueSupportsEia7 prefer).isNone).map
      fun d => (d.1, .upProtectionNotPossible))

/-- The ng-eNB supports integrity protection with the UE: a DRB that requires it, for a UE
that indicates its support, is admitted with integrity protection on. -/
@[req "REQ-33501-5.4-001"]
theorem ng_enb_protects_integrity (drbs : List (Nat × UpRequirement)) (prefer : Bool)
    (id : Nat) (h : (id, UpRequirement.required) ∈ drbs) :
    (id, true) ∈ (ngEnbAdmitDrbs drbs true prefer).1 := by
  simp only [ngEnbAdmitDrbs, List.mem_filterMap]
  exact ⟨(id, .required), h, rfl⟩

/-- The EPS integrity algorithm bits a UE puts in its 5G UE Security Capability. -/
def ueEpsIntegrityBits (supported : List AlgId) (eutraTo5gc : Bool) : List AlgId :=
  if eutraTo5gc then 7 :: supported else supported

/-- A UE that supports E-UTRA connected to 5GC sets the EIA7 bit. -/
@[req "REQ-33501-5.2.1-002"]
theorem eutra_ue_indicates_eia7 (supported : List AlgId) :
    (7 : AlgId) ∈ ueEpsIntegrityBits supported true :=
  List.mem_cons_self

/-- The 5G UE Security Capability IE (TS 24.501 clause 9.11.3.54) a UE sends: a UE that
supports E-UTRA connected to 5GC includes the EPS algorithm octets with the EIA7 bit set, the
lowest bit of the EPS integrity octet. -/
@[req "REQ-33501-6.6.4.3-001"]
def indicateEia7 (eutraTo5gc : Bool) (c : FiveGLean.TS24501.IE.Mm2.UeSecurityCapability) :
    FiveGLean.TS24501.IE.Mm2.UeSecurityCapability :=
  if eutraTo5gc then
    { c with eps := some ((c.eps.getD (0, 0)).1, (c.eps.getD (0, 0)).2 ||| 0x01) }
  else c

#guard (indicateEia7 true ⟨0xE0, 0xE0, some (0xE0, 0xE0), []⟩).eps == some (0xE0, 0xE1)

/-! ## Activation by RRC (clause 6.6.2) -/

/-- Keys a side has, and protection per DRB. -/
structure DrbSecurity where
  hasKupInt : Bool
  hasKupEnc : Bool
  integrity : Bool
  ciphering : Bool
  deriving DecidableEq, Repr

/-- Adding DRBs with RRC Connection Reconfiguration: keys are generated when
missing and needed, at the node and at the UE. -/
def configureDrb (a : UpActivation) (hasKupInt hasKupEnc : Bool) : DrbSecurity :=
  { hasKupInt := hasKupInt || a.integrity, hasKupEnc := hasKupEnc || a.confidentiality,
    integrity := a.integrity, ciphering := a.confidentiality }

theorem protection_has_key (a : UpActivation) (i e : Bool) :
    let d := configureDrb a i e
    (d.integrity = true → d.hasKupInt = true) ∧ (d.ciphering = true → d.hasKupEnc = true) := by
  simp +contextual [configureDrb]

/-- The UE, like the node, switches ciphering and integrity of a DRB on as the
node indicates. -/
@[req "REQ-33501-5.2.2-002" "REQ-33501-5.2.3-003"]
theorem ue_activates_as_indicated (a : UpActivation) (hasKupInt hasKupEnc : Bool) :
    (configureDrb a hasKupInt hasKupEnc).ciphering = a.confidentiality ∧
      (configureDrb a hasKupInt hasKupEnc).integrity = a.integrity := ⟨rfl, rfl⟩

/-- DRB addition with its UP security activation, possible only once RRC security is
activated. -/
def addDrb (rrcSecurityActivated : Bool) (a : UpActivation) (hasKupInt hasKupEnc : Bool) :
    Option DrbSecurity :=
  if rrcSecurityActivated then some (configureDrb a hasKupInt hasKupEnc) else none

/-- DRB addition by RRC Connection Reconfiguration: the DRB is added with the UP protection
that the message indicates for it. Without RRC security, or without an indication for the DRB,
it is not added. -/
@[req "REQ-33501-6.6.2-001"]
def addDrbByReconfiguration (rrcSecurityActivated : Bool) (msg : UpActivationReconfiguration)
    (drb : Nat) (hasKupInt hasKupEnc : Bool) : Option DrbSecurity :=
  (msg.indications.lookup drb).bind fun a => addDrb rrcSecurityActivated a hasKupInt hasKupEnc

@[req "REQ-33501-6.6.2-003"]
theorem no_drb_before_rrc_security (a : UpActivation) (i e : Bool) :
    addDrb false a i e = none :=
  rfl

/-- A DRB without UP integrity protection gets no MAC-I from PDCP. -/
@[req "REQ-33501-6.6.2-011"]
theorem no_integrity_no_mac (cfg : FiveGLean.TS38323.PdcpConfig)
    (sec : FiveGLean.TS38323.SecurityConfig) (dir : FiveGLean.TS38323.Direction)
    (count sduType knrp : Nat) (sdu : List UInt8) (am : Bool) (hk : cfg.kind = .drb am)
    (h : cfg.integrityProtection = false) :
    (FiveGLean.TS38323.protect cfg sec dir count sduType knrp sdu).pdu.macI = none := by
  simp [FiveGLean.TS38323.protect, FiveGLean.TS38323.PdcpConfig.macIPresent, hk, h]

/-- The PDCP security of a DRB follows its activation: an algorithm is configured only for
an activated protection. -/
def drbSecurityConfig (a : UpActivation) (cipher : FiveGLean.TS38323.CipherAlg)
    (integrity : FiveGLean.TS38323.IntegAlg) (kUpEnc kUpInt : List UInt8) (bearer : Nat) :
    FiveGLean.TS38323.SecurityConfig :=
  { cipher := if a.confidentiality then some cipher else none, cipherKey := kUpEnc,
    integrity := if a.integrity then some integrity else none, integrityKey := kUpInt, bearer }

/-- On an RRC Connection Reconfiguration that activates UP protection for a DRB, an end, UE or
gNB/ng-eNB, generates from K_gNB the UP keys that the activated protections need and that it does
not hold. It returns the keys it then holds and the PDCP security that starts for the DRB. -/
@[req "REQ-33501-6.6.2-005" "REQ-33501-6.6.2-006" "REQ-33501-6.6.2-008"
  "REQ-33501-6.6.2-009"]
def startUpSecurity (kgnb : List UInt8) (algs : ChosenAlgs) (a : UpActivation) (held : UpKeys)
    (cipher : FiveGLean.TS38323.CipherAlg) (integrity : FiveGLean.TS38323.IntegAlg)
    (bearer : Nat) : UpKeys × FiveGLean.TS38323.SecurityConfig :=
  let new := upKeys kgnb a algs
  let keys : UpKeys :=
    { kUpInt := held.kUpInt.or new.kUpInt, kUpEnc := held.kUpEnc.or new.kUpEnc }
  (keys,
    drbSecurityConfig a cipher integrity (keys.kUpEnc.getD []) (keys.kUpInt.getD []) bearer)

/-- On a DRB whose UP ciphering is not activated, the sender, UE or gNB/ng-eNB, puts the
SDU in the PDCP PDU as it is. -/
@[req "REQ-33501-6.6.2-012"]
theorem no_ciphering_clear (a : UpActivation) (h : a.confidentiality = false)
    (cfg : FiveGLean.TS38323.PdcpConfig) (cipher : FiveGLean.TS38323.CipherAlg)
    (integrity : FiveGLean.TS38323.IntegAlg) (kUpEnc kUpInt : List UInt8) (bearer : Nat)
    (dir : FiveGLean.TS38323.Direction) (count sduType knrp : Nat) (sdu : List UInt8) :
    (FiveGLean.TS38323.protect cfg
        (drbSecurityConfig a cipher integrity kUpEnc kUpInt bearer) dir count sduType knrp
        sdu).pdu.data = sdu := by
  simp [FiveGLean.TS38323.protect, FiveGLean.TS38323.SecurityConfig.encipher,
    drbSecurityConfig, h]

/-- What the UE does with an RRC Connection Reconfiguration that activates UP security. -/
inductive DrbReconfigurationAnswer where
  | complete
  | discard
  deriving DecidableEq, Repr

/-- The UE verifies the MAC-I of the message (`mac` received, `expected` computed by the UE)
and answers with RRC Connection Reconfiguration Complete only when it verifies. -/
@[req "REQ-33501-6.6.2-007" "REQ-33501-6.6.2-010"]
def ueOnDrbReconfiguration (mac expected : BitVec 32) : DrbReconfigurationAnswer :=
  if mac = expected then .complete else .discard

/-! ## PDCP as the protecting layer -/

/-- UP (and RRC) confidentiality is applied by PDCP: with ciphering configured and active,
the data and MAC-I of the PDU are the enciphering of the PDCP plaintext. -/
theorem pdcp_provides_confidentiality (cfg : FiveGLean.TS38323.PdcpConfig)
    (sec : FiveGLean.TS38323.SecurityConfig) (dir : FiveGLean.TS38323.Direction)
    (count sduType knrp : Nat) (sdu : List UInt8) (ha : cfg.kind.cipheringApplicable = true)
    (hs : sec.active = true) :
    let r := FiveGLean.TS38323.protect cfg sec dir count sduType knrp sdu
    r.pdu.data =
      sdu.take cfg.sdapHeaderLen ++
        (sec.encipher dir count r.plaintext).take (sdu.drop cfg.sdapHeaderLen).length := by
  simp [FiveGLean.TS38323.protect, ha, hs]

/-- The two ends of the access stratum on the Uu interface. -/
inductive AsEnd where
  | ue
  | gnb
  deriving DecidableEq, Repr

/-- The direction in which an end sends. -/
def AsEnd.sends : AsEnd → FiveGLean.TS38323.Direction
  | .ue => .uplink
  | .gnb => .downlink

/-- What an end sends on a radio bearer: the PDCP Data PDU, in its own direction. -/
def AsEnd.protect (node : AsEnd) (cfg : FiveGLean.TS38323.PdcpConfig)
    (sec : FiveGLean.TS38323.SecurityConfig) (count sduType knrp : Nat) (sdu : List UInt8) :
    FiveGLean.TS38323.Protected :=
  FiveGLean.TS38323.protect cfg sec node.sends count sduType knrp sdu

/-- After the intra-cell handover, UE and target node alike protect a DRB with UP keys derived
from the fresh K_NG-RAN* of that handover. -/
@[req "REQ-33501-6.6.1-018"]
def intraCellUpProtect (node : AsEnd) (kgnb pci arfcn : List UInt8) (a : UpActivation)
    (algs : ChosenAlgs) (cipher : FiveGLean.TS38323.CipherAlg)
    (integrity : FiveGLean.TS38323.IntegAlg) (cfg : FiveGLean.TS38323.PdcpConfig)
    (bearer count sduType knrp : Nat) (sdu : List UInt8) : FiveGLean.TS38323.Protected :=
  let keys := intraCellUpKeys kgnb pci arfcn a algs
  node.protect cfg
    (drbSecurityConfig a cipher integrity (keys.kUpEnc.getD []) (keys.kUpInt.getD []) bearer)
    count sduType knrp sdu

/-- The data of a PDU an end sends is the enciphering of its PDCP plaintext. -/
def AsEnd.sendsCiphered (node : AsEnd) (cfg : FiveGLean.TS38323.PdcpConfig)
    (sec : FiveGLean.TS38323.SecurityConfig) (count sduType knrp : Nat) (sdu : List UInt8) :
    Prop :=
  let r := node.protect cfg sec count sduType knrp sdu
  r.pdu.data =
    sdu.take cfg.sdapHeaderLen ++
      (sec.encipher node.sends count r.plaintext).take (sdu.drop cfg.sdapHeaderLen).length

theorem AsEnd.ciphers (node : AsEnd) (cfg : FiveGLean.TS38323.PdcpConfig)
    (sec : FiveGLean.TS38323.SecurityConfig) (count sduType knrp : Nat) (sdu : List UInt8)
    (ha : cfg.kind.cipheringApplicable = true) (hs : sec.active = true) :
    node.sendsCiphered cfg sec count sduType knrp sdu :=
  pdcp_provides_confidentiality cfg sec node.sends count sduType knrp sdu ha hs

/-- PDCP, in the UE as in the NG-RAN, protects the confidentiality of the user data on a
data radio bearer. -/
@[req "REQ-33501-6.6.3-001"]
theorem pdcp_protects_user_plane (node : AsEnd) (cfg : FiveGLean.TS38323.PdcpConfig)
    (sec : FiveGLean.TS38323.SecurityConfig) (count sduType knrp : Nat) (sdu : List UInt8)
    (am : Bool) (hk : cfg.kind = .drb am) (hs : sec.active = true) :
    node.sendsCiphered cfg sec count sduType knrp sdu :=
  node.ciphers cfg sec count sduType knrp sdu (by rw [hk]; rfl) hs

@[req "REQ-33501-5.2.2-001"]
theorem ue_ciphers_user_data (cfg : FiveGLean.TS38323.PdcpConfig)
    (sec : FiveGLean.TS38323.SecurityConfig) (count sduType knrp : Nat) (sdu : List UInt8)
    (am : Bool) (hk : cfg.kind = .drb am) (hs : sec.active = true) :
    AsEnd.ue.sendsCiphered cfg sec count sduType knrp sdu :=
  pdcp_protects_user_plane .ue cfg sec count sduType knrp sdu am hk hs

@[req "REQ-33501-5.3.2-001"]
theorem gnb_ciphers_user_data (cfg : FiveGLean.TS38323.PdcpConfig)
    (sec : FiveGLean.TS38323.SecurityConfig) (count sduType knrp : Nat) (sdu : List UInt8)
    (am : Bool) (hk : cfg.kind = .drb am) (hs : sec.active = true) :
    AsEnd.gnb.sendsCiphered cfg sec count sduType knrp sdu :=
  pdcp_protects_user_plane .gnb cfg sec count sduType knrp sdu am hk hs

@[req "REQ-33501-5.3.2-003"]
theorem gnb_ciphers_rrc_signalling (cfg : FiveGLean.TS38323.PdcpConfig)
    (sec : FiveGLean.TS38323.SecurityConfig) (count sduType knrp : Nat) (sdu : List UInt8)
    (hk : cfg.kind = .srb) (hs : sec.active = true) :
    AsEnd.gnb.sendsCiphered cfg sec count sduType knrp sdu :=
  AsEnd.gnb.ciphers cfg sec count sduType knrp sdu (by rw [hk]; rfl) hs

/-- UP integrity is provided by PDCP: it computes the MAC-I over the PDCP header and the
SDU. -/
@[req "REQ-33501-6.6.4.1-001"]
theorem pdcp_provides_integrity (cfg : FiveGLean.TS38323.PdcpConfig)
    (sec : FiveGLean.TS38323.SecurityConfig) (dir : FiveGLean.TS38323.Direction)
    (count sduType knrp : Nat) (sdu : List UInt8) (hm : cfg.macIPresent = true)
    (hi : cfg.integrityOn = true) (hs : sec.active = true) :
    (FiveGLean.TS38323.protect cfg sec dir count sduType knrp sdu).plaintext =
      sdu.drop cfg.sdapHeaderLen ++
        sec.macI dir count
          (FiveGLean.TS38323.encodeDataHeader
              (FiveGLean.TS38323.DataFormat.ofKind cfg.kind cfg.snLength)
              { sn := FiveGLean.TS38323.snOf cfg.snLength count, sduType, knrpSessId := knrp,
                data := [] } ++ sdu) := by
  simp [FiveGLean.TS38323.protect, hm, hi, hs]

/-- The receiving PDCP entity, in the ME (downlink) as in the gNB (uplink), delivers an SDU
only if the MAC-I of the PDU, deciphered when the bearer is ciphered, verifies over the
header and that SDU. -/
@[req "REQ-33501-6.5.1-004"]
theorem pdcp_checks_integrity (cfg : FiveGLean.TS38323.PdcpConfig)
    (sec : FiveGLean.TS38323.SecurityConfig) (dir : FiveGLean.TS38323.Direction)
    (count : Nat) (header : List UInt8) (p : FiveGLean.TS38323.DataPdu) (sdu : List UInt8)
    (hm : cfg.macIPresent = true) (hi : cfg.integrityOn = true) (hs : sec.active = true)
    (hc : sec.integrity.isSome = true)
    (h : FiveGLean.TS38323.unprotect cfg sec dir count header p = some sdu) :
    sec.macI dir count (header ++ sdu) =
      (if cfg.kind.cipheringApplicable then
          sec.decipher dir count (p.data.drop cfg.sdapHeaderLen ++ p.macI.getD [])
        else p.data.drop cfg.sdapHeaderLen ++ p.macI.getD []).drop
        (p.data.drop cfg.sdapHeaderLen).length := by
  by_cases ha : cfg.kind.cipheringApplicable = true <;>
    simp [FiveGLean.TS38323.unprotect, ha, hm, hi, hs, hc] at h ⊢ <;>
    obtain ⟨e, rfl⟩ := h <;> exact e

/-! ## RRC integrity (clause 6.5) and UP failures -/

/-- A received PDCP PDU on a radio bearer with integrity on. -/
structure PdcpRx where
  macOk : Bool
  count : Nat
  deriving DecidableEq, Repr

/-- COUNT values already accepted; a message with a bad MAC-I is discarded, and
with a non-null algorithm a COUNT is accepted once. -/
@[req "REQ-33501-6.5.1-003" "REQ-33501-6.5.1-005" "REQ-33501-6.6.4.2-001" "REQ-33501-6.6.4.3-002"]
def acceptPdu (alg : AlgId) (seen : List Nat) (m : PdcpRx) : Option (List Nat) :=
  if !m.macOk then none
  else if alg != 0 && seen.contains m.count then none
  else some (m.count :: seen)

theorem replay_rejected (alg : AlgId) (h : alg ≠ 0) (seen : List Nat) (m : PdcpRx)
    (s : List Nat) (hs : acceptPdu alg seen m = some s) : acceptPdu alg s m = none := by
  unfold acceptPdu at hs ⊢
  split at hs
  · simp at hs
  split at hs
  · simp at hs
  simp only [Option.some.injEq] at hs
  subst hs
  simp [h]

/-- Replay protection is on with integrity, except with NIA0. -/
@[req "REQ-33501-D.1-005"]
def rrcReplayProtection (alg : AlgId) : Bool := alg != 0

/-- A bearer with integrity on discards a message with a bad MAC-I and, with a
non-null algorithm, accepts a COUNT only once. -/
@[req "REQ-33501-6.5.1-002"]
theorem integrity_and_replay_protection (alg : AlgId) (h : alg ≠ 0) (seen : List Nat)
    (m : PdcpRx) :
    (m.macOk = false → acceptPdu alg seen m = none) ∧
      ∀ s, acceptPdu alg seen m = some s → acceptPdu alg s m = none := by
  refine ⟨fun hm => ?_, fun s hs => replay_rejected alg h seen m s hs⟩
  simp [acceptPdu, hm]

/-! ## UE capability transfer (clause 6.5.3) -/

/-- How the capabilities in hand were acquired: whether AS security was active when the
network got them (a successful AS SMC came first), and the two exceptions. -/
structure CapabilityTransfer where
  acquiredUnderAsSecurity : Bool
  emergencyUnauthenticated : Bool
  cpCiot : Bool
  deriving DecidableEq, Repr

/-- The two procedures whose order clause 6.5.3 fixes. -/
inductive CapabilityStep where
  | asSecurityMode
  | capabilityTransfer
  deriving DecidableEq, Repr

/-- The network runs the AS SMC before the capability transfer, except for the cases that
cannot have AS security. -/
@[req "REQ-33501-6.5.3-001"]
def capabilityProcedure (emergencyUnauthenticated cpCiot : Bool) : List CapabilityStep :=
  if emergencyUnauthenticated || cpCiot then [.capabilityTransfer]
  else [.asSecurityMode, .capabilityTransfer]

/-- Capabilities may be kept when they were acquired under AS security or for one of the two
exceptions. -/
def mayStoreCapabilities (t : CapabilityTransfer) : Bool :=
  t.acquiredUnderAsSecurity || t.emergencyUnauthenticated || t.cpCiot

/-- What the network does with capabilities in hand: it returns what it then stores for later
use and what it sends to other network entities. Those acquired before AS security, outside the
two exceptions, are neither stored nor sent. -/
def useCapabilities (t : CapabilityTransfer) (capabilities : Octets) (stored : Option Octets) :
    Option Octets × Option Octets :=
  if mayStoreCapabilities t then (some capabilities, some capabilities) else (stored, none)

/-- Outside unauthenticated emergency calls and Control Plane CIoT optimisation, capabilities
acquired before AS security was activated are neither stored nor sent: the stored ones stay as
they were. -/
@[req "REQ-33501-6.5.3-002"]
theorem capabilities_before_as_security_not_kept (t : CapabilityTransfer)
    (capabilities : Octets) (stored : Option Octets)
    (he : t.emergencyUnauthenticated = false) (hc : t.cpCiot = false)
    (hs : t.acquiredUnderAsSecurity = false) :
    useCapabilities t capabilities stored = (stored, none) := by
  simp [useCapabilities, mayStoreCapabilities, he, hc, hs]

/-- After a successful AS SMC the network runs the capability transfer again for capabilities it
could not store. -/
@[req "REQ-33501-6.5.3-003"]
def stepsAfterAsSmc (t : CapabilityTransfer) (asSmcSuccessful : Bool) : List CapabilityStep :=
  if asSmcSuccessful && !mayStoreCapabilities t then [.capabilityTransfer] else []

end FiveGLean.TS33501
