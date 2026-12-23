/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33501.HomeCounters

/-!
# TS 33.501 clauses 6.16 and 6.17: CIoT optimisations and LTM

Message integrity and ciphering are abstract functions; the model records which
message is protected with which context, which keys are kept or deleted on
suspend and resume, and how the keys for LTM candidate cells are refreshed.
-/

namespace FiveGLean.TS33501

open FiveGLean.Crypto.Kdf

/-! ## Control Plane CIoT 5GS optimisation (clause 6.16.1) -/

/-- Messages that carry small data, SMS or NIDD over NAS. -/
inductive SmallDataMessage where
  | controlPlaneServiceRequest
  | ulNasTransport
  | dlNasTransport
  deriving DecidableEq, Repr

/-- What the current NAS security context of that connection does to a message:
the service request is partially ciphered, the transports wholly ciphered; all
are integrity protected. -/
structure NasTreatment where
  integrity : Bool
  wholeCiphered : Bool
  containerCiphered : Bool
  deriving DecidableEq, Repr

@[req "REQ-33501-6.16.1.1-001" "REQ-33501-6.16.1.1-004" "REQ-33501-6.16.1.1-006"]
def smallDataTreatment : SmallDataMessage → NasTreatment
  | .controlPlaneServiceRequest => ⟨true, false, true⟩
  | .ulNasTransport => ⟨true, true, false⟩
  | .dlNasTransport => ⟨true, true, false⟩

theorem smallData_protected (m : SmallDataMessage) :
    (smallDataTreatment m).integrity = true ∧
      ((smallDataTreatment m).wholeCiphered || (smallDataTreatment m).containerCiphered) = true := by
  cases m <;> decide

/-- The receiver verifies integrity and only then deciphers. -/
@[req "REQ-33501-6.16.1.1-002" "REQ-33501-6.16.1.1-005" "REQ-33501-6.16.1.1-007"]
def receiveSmallData (integrityOk : Bool) (decipher : Octets → Octets) (container : Octets) :
    Option Octets :=
  if integrityOk then some (decipher container) else none

/-- The LENGTH input of the ciphering algorithm is that of the container. -/
@[req "REQ-33501-6.16.1.1-003"]
def containerCipherLength (container : Octets) : Nat := container.length

/-- The re-establishment request of a Control Plane optimisation UE. -/
structure CpReestablishRequest where
  truncatedSTmsi : Nat
  countLsb : Nat
  ulNasMac : Octets
  deriving DecidableEq, Repr

/-- The UE may re-establish after a radio link failure; the request carries the
5 low bits of the NAS COUNT used for UL_NAS_MAC. -/
@[req "REQ-33501-6.16.1.2-001" "REQ-33501-6.16.1.2-002"]
def cpReestablishRequest (truncated count : Nat) (ulNasMac : Octets) : CpReestablishRequest :=
  ⟨truncated, count % 32, ulNasMac⟩

/-- The ng-eNB recreates the 5G-S-TMSI and relays the request to the AMF. -/
@[req "REQ-33501-6.16.1.2-003" "REQ-33501-6.16.1.2-004"]
def cpRelocationIndication (recreate : Nat → Nat) (r : CpReestablishRequest) (cellId : Nat) :
    Nat × Nat × Octets × Nat :=
  (recreate r.truncatedSTmsi, r.countLsb, r.ulNasMac, cellId)

/-- DL_NAS_MAC is the last 16 bits of the already computed XNAS-MAC. -/
@[req "REQ-33501-6.16.1.2-005" "REQ-33501-6.16.1.2-006"]
def dlNasMac (xnasMac : Octets) : Octets := lsb 2 xnasMac

/-- The UE completes the re-establishment only when DL_NAS_MAC matches. -/
@[req "REQ-33501-6.16.1.2-007" "REQ-33501-6.16.1.2-008"]
def ueAcceptsCpReestablishment (stored received : Octets) : Bool := stored == received

/-- The 32-bit NAS-MAC splits into UL_NAS_MAC (first 16 bits) and XDL_NAS_MAC (last 16 bits)
(clause 6.16.1.2). -/
@[req "REQ-33501-6.16.1.2-001" "REQ-33501-6.16.1.2-002"]
def nasMacParts (nasMac : Octets) : Octets × Octets := (nasMac.take 2, lsb 2 nasMac)

/-- The AMF compares the received UL_NAS_MAC with the first 16 bits of its own XNAS-MAC. -/
def amfChecksUlNasMac (xnasMac received : Octets) : Bool := xnasMac.take 2 == received

theorem nasMac_parts_cover (m : Octets) (h : m.length = 4) :
    (nasMacParts m).1 ++ (nasMacParts m).2 = m := by
  simp [nasMacParts, lsb, h]

/-- A genuine UE and a genuine AMF that compute the same NAS-MAC (same key, estimated COUNT,
DIRECTION 0 and target Cell-ID) agree on both tokens: the AMF accepts UL_NAS_MAC, and the UE
accepts the returned DL_NAS_MAC. -/
theorem genuine_reestablishment (m : Octets) :
    amfChecksUlNasMac m (nasMacParts m).1 = true ∧
      ueAcceptsCpReestablishment (nasMacParts m).2 (lsb 2 m) = true := by
  simp [amfChecksUlNasMac, nasMacParts, ueAcceptsCpReestablishment]

/-! ## User Plane CIoT optimisation: suspend and resume (clause 6.16.2) -/

/-- Resume may happen in the same or another ng-eNB, with or without early data
transmission. -/
@[req "REQ-33501-6.16.2.1-001" "REQ-33501-6.16.2.1-002"]
inductive ResumeVariant where
  | sameNgEnb (earlyData : Bool)
  | otherNgEnb (earlyData : Bool)
  deriving DecidableEq, Repr

/-- A fresh next hop when local policy asks for one. -/
@[req "REQ-33501-6.16.2.2-001" "REQ-33501-6.16.2.2-002" "REQ-33501-6.16.2.2-003"]
def amfOnSuspend (kamf : Octets) (policyNewNh : Bool) (ncc : Nat) (sync : Octets) :
    Option (Octets × Nat) :=
  if policyNewNh then some (nextHop kamf sync, (ncc + 1) % 8) else none

/-- The same rule applies on resume to the same ng-eNB. -/
@[req "REQ-33501-6.16.2.4-004" "REQ-33501-6.16.2.4-005" "REQ-33501-6.16.2.4-006"]
def amfOnResume (kamf : Octets) (policyNewNh : Bool) (ncc : Nat) (sync : Octets) :
    Option (Octets × Nat) :=
  amfOnSuspend kamf policyNewNh ncc sync

/-- A new {NH, NCC} pair replaces any unused one. -/
@[req "REQ-33501-6.16.2.2-004" "REQ-33501-6.16.2.4-007" "REQ-33501-6.16.2.4-008"]
def ngEnbStorePair (unused fresh : Option (Octets × Nat)) : Option (Octets × Nat) :=
  fresh.or unused

/-- The AS context of a UE at the ng-eNB. -/
structure CiotAsContext where
  kgnb : Option Octets
  krrcInt : Option Octets
  krrcEnc : Option Octets
  kupEnc : Option Octets
  kupInt : Option Octets
  ncc : Nat
  nh : Option (Octets × Nat) := none
  iRnti : Option Nat := none
  deriving DecidableEq, Repr

/-- Suspend: the release carries a fresh I-RNTI and the NCC of the unused pair
when there is one. All keys but K_RRCint are deleted; K_gNB is kept only when the
NCC sent is the current one. -/
@[req "REQ-33501-6.16.2.2-008" "REQ-33501-6.16.2.2-009" "REQ-33501-6.16.2.2-010" "REQ-33501-6.16.2.2-013"]
def suspend (c : CiotAsContext) (iRnti : Nat) : CiotAsContext × Nat :=
  let sent := match c.nh with | some p => p.2 | none => c.ncc
  ({ c with
      krrcEnc := none, kupEnc := none, kupInt := none,
      kgnb := if sent = c.ncc then c.kgnb else none,
      iRnti := some iRnti }, sent)

@[req "REQ-33501-6.16.2.2-011" "REQ-33501-6.16.2.2-012"]
theorem suspend_kgnb (c : CiotAsContext) (i : Nat) :
    (suspend c i).1.kgnb = if (suspend c i).2 = c.ncc then c.kgnb else none := rfl

theorem suspend_keeps_only_rrcInt (c : CiotAsContext) (i : Nat) :
    (suspend c i).1.krrcInt = c.krrcInt ∧ (suspend c i).1.krrcEnc = none ∧
      (suspend c i).1.kupEnc = none ∧ (suspend c i).1.kupInt = none := by
  simp [suspend]

/-- The release is ciphered and integrity protected; the I-RNTI identifies the
context and its UE part differs from the previous one. -/
@[req "REQ-33501-6.16.2.2-005" "REQ-33501-6.16.2.2-006" "REQ-33501-6.16.2.2-007"]
def freshIRnti (previous : Option Nat) (candidate : Nat) : Nat :=
  if previous = some candidate then candidate + 1 else candidate

theorem freshIRnti_differs (p c : Nat) : freshIRnti (some p) c ≠ p := by
  unfold freshIRnti
  split <;> rename_i h
  · simp at h
    omega
  · simp at h
    omega

/-- The UE stores the received NCC only after decryption and integrity check. -/
@[req "REQ-33501-6.16.2.2-014" "REQ-33501-6.16.2.2-015"]
def ueOnSuspendRelease (integrityOk : Bool) (stored received : Nat) : Nat :=
  if integrityOk then received else stored

/-- The inputs of the ShortResumeMAC-I: current K_RRCint, BEARER, DIRECTION and
COUNT all ones, over VarShortResumeMAC-Input. -/
@[req "REQ-33501-6.16.2.3-005" "REQ-33501-6.16.2.3-007"]
structure ShortMacInputs where
  key : Octets
  bearer : Nat := 31
  direction : Nat := 1
  count : Nat := 2 ^ 32 - 1
  message : Octets
  deriving DecidableEq, Repr

@[req "REQ-33501-6.16.2.3-004" "REQ-33501-6.16.2.3-006"]
def shortResumeInputs (krrcInt varInput : Octets) : ShortMacInputs :=
  { key := krrcInt, message := varInput }

/-- The 16-bit token sent with the I-RNTI, computed with the stored EIA. -/
@[req "REQ-33501-6.16.2.3-001" "REQ-33501-6.16.2.3-002" "REQ-33501-6.16.2.3-003" "REQ-33501-6.16.2.3-008"]
def shortResumeMacI (eia : ShortMacInputs → Octets) (iRnti : Nat) (krrcInt varInput : Octets) :
    Nat × Octets :=
  (iRnti, lsb 2 (eia (shortResumeInputs krrcInt varInput)))

/-- The keys for resumption come from a K_NG-RAN* for the target cell, derived
even when the UE resumes in the same cell. -/
@[req "REQ-33501-6.16.2.3-009" "REQ-33501-6.16.2.3-010" "REQ-33501-6.16.2.4-001" "REQ-33501-6.16.2.4-002"]
def resumeKey (kgnbOrNh pci earfcn : Octets) : Octets := kngranStarEutra kgnbOrNh pci earfcn

/-- The source ng-eNB hands over the context; the target uses it only when it
supports and chooses the same algorithms, else it falls back to RRC Setup. -/
inductive TargetAnswer where
  | rrcResume
  | rrcSetupFallback
  deriving DecidableEq, Repr

@[req "REQ-33501-6.16.2.3-013" "REQ-33501-6.16.2.3-014" "REQ-33501-6.16.2.3-011" "REQ-33501-6.16.2.3-012"]
def targetOnContextCiot (supportsSourceAlgs prefersSourceAlgs : Bool) : TargetAnswer :=
  if supportsSourceAlgs && prefersSourceAlgs then .rrcResume else .rrcSetupFallback

/-- On resume the target derives the new keys, resets the PDCP COUNTs, answers
with a protected RRC Resume and keeps the UE's UP security activations. -/
structure ResumePlan where
  pdcpCounts : Nat
  resumeProtected : Bool
  upActivation : Bool × Bool
  deriving DecidableEq, Repr

@[req "REQ-33501-6.16.2.3-015" "REQ-33501-6.16.2.3-016" "REQ-33501-6.16.2.3-017" "REQ-33501-6.16.2.3-018"]
def ciotTargetResume (lastUp : Bool × Bool) : ResumePlan := ⟨0, true, lastUp⟩

/-- UE state during a resume attempt: the stored context and the new keys. -/
structure Resuming where
  current : CiotAsContext
  derived : CiotAsContext
  deriving DecidableEq, Repr

/-- A verified RRC Resume replaces the context; a reject or a failed check
drops the new keys, so the next attempt starts from the same base key. -/
@[req "REQ-33501-6.16.2.3-019" "REQ-33501-6.16.2.3-020" "REQ-33501-6.16.2.3-023" "REQ-33501-6.16.2.3-024"]
def ueResumeOutcome (verified : Bool) (r : Resuming) : CiotAsContext :=
  if verified then r.derived else r.current

theorem reject_keeps_context (r : Resuming) : ueResumeOutcome false r = r.current := rfl

/-- RRC Resume Complete is protected with the new keys, user data follows the
activation status. -/
@[req "REQ-33501-6.16.2.3-021" "REQ-33501-6.16.2.3-022"]
def resumeCompleteProtection (up : Bool × Bool) : Bool × Bool × (Bool × Bool) := (true, true, up)

/-- After a resume, the path is switched as for an Xn handover, where the AMF
checks the security capabilities and the SMF the UP policy. -/
@[req "REQ-33501-6.16.2.3-025" "REQ-33501-6.16.2.3-026" "REQ-33501-6.16.2.4-003"]
def afterResume (sameNgEnb : Bool) : String :=
  if sameNgEnb then "N2 Resume Request" else "Path Switch Request"

/-- With EDT or PUR, uplink data sent with the Resume Request and downlink data
use the newly derived K_UPenc and the UP activations. -/
@[req "REQ-33501-6.16.2.3-027" "REQ-33501-6.16.2.3-028" "REQ-33501-6.16.2.3-029"]
def earlyData (cipher : Octets → Octets → Octets) (newKupEnc : Octets) (cipheringOn : Bool)
    (data : Octets) : Octets :=
  if cipheringOn then cipher newKupEnc data else data

/-- NIDD through the NEF uses the TLS protection of clause 12. -/
@[req "REQ-33501-6.16.3-001" "REQ-33501-6.16.3-002"]
def niddUsesTls : Bool := true

/-- Redirection to EPC by Registration Reject: sent only once NAS security is
established, acted on only when the integrity check succeeds. -/
@[req "REQ-33501-6.16.4-001" "REQ-33501-6.16.4-003"]
def amfMaySendNo5gc (nasSecurity : Bool) : Bool := nasSecurity

@[req "REQ-33501-6.16.4-002" "REQ-33501-6.16.4-004"]
def ueActsOnNo5gc (protectedMsg verified : Bool) : Bool := protectedMsg && verified

/-! ## L1/L2 triggered mobility (clause 6.17) -/

/-- What the serving gNB gives each LTM candidate. -/
structure LtmCandidateRequest where
  keyAndNcc : Octets × Nat
  capabilities : Octets
  servingAlgs : Nat × Nat
  upPolicy : Octets
  deriving DecidableEq, Repr

@[req "REQ-33501-6.17.1-001"]
def ltmPrepare (derive : Nat → Octets) (ncc : Nat) (caps : Octets) (algs : Nat × Nat)
    (policy : Octets) (cells : List Nat) : List LtmCandidateRequest :=
  cells.map fun c => ⟨(derive c, ncc), caps, algs, policy⟩

/-- One request, with its own key, per candidate cell. -/
theorem ltmPrepare_per_cell (d : Nat → Octets) (n : Nat) (c : Octets) (a : Nat × Nat)
    (p : Octets) (cells : List Nat) :
    (ltmPrepare d n c a p cells).map (·.keyAndNcc.1) = cells.map d := by
  simp [ltmPrepare, Function.comp_def]

/-- The candidate answers with the selected algorithms and UP activation status,
which the serving gNB passes to the UE. -/
@[req "REQ-33501-6.17.1-002" "REQ-33501-6.17.1-003"]
def ltmUeConfiguration (candidates : List (Nat × (Nat × Nat) × (Bool × Bool))) :
    List (Nat × (Nat × Nat) × (Bool × Bool)) := candidates

/-- A new K_gNB or an unused {NCC, NH} pair at the serving gNB means the
candidates' keys are derived again and sent in LTM Configuration Update. -/
@[req "REQ-33501-6.17.1-004" "REQ-33501-6.17.1-005"]
def ltmUpdate (newKgnb unusedPair : Bool) (derive : Nat → Octets) (ncc : Nat)
    (cells : List Nat) : Option (List (Nat × Octets × Nat)) :=
  if newKgnb || unusedPair then some (cells.map fun c => (c, derive c, ncc)) else none

/-- After the path switch the target may run an intra-CU handover to apply new
capabilities or UP policy. -/
@[req "REQ-33501-6.17.1-006"]
def ltmNeedsRefresh (capabilitiesChanged policyChanged : Bool) : Bool :=
  capabilitiesChanged || policyChanged

/-- With DC, inter-SN SCG LTM follows the SCPAC rules of clause 6.10.2.4: the UE
derives the SN keys with the existing SN counter and activates them. -/
@[req "REQ-33501-6.17.2-001" "REQ-33501-6.17.2-002" "REQ-33501-6.17.2-003"]
def ltmSnKey (kgnb : Octets) (snCounter : Nat) : Octets := ksn kgnb (natBE 2 snCounter)

/-- The MN delivers K_SN once K_gNB is available; until then the SN defers the
uplink messages. -/
@[req "REQ-33501-6.17.2-004" "REQ-33501-6.17.2-005"]
def snOnUplink (ksnReceived : Option Octets) (deferred : List Octets) (msg : Octets) :
    List Octets × List Octets :=
  match ksnReceived with
  | some _ => ([], deferred ++ [msg])
  | none => (deferred ++ [msg], [])

end FiveGLean.TS33501
