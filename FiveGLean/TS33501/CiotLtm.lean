/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23003.Guti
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

/-- What the NAS security context of a connection does to a message: the service request
is partially ciphered, the transports wholly ciphered; all are integrity protected. -/
structure NasTreatment where
  connection : Nat
  integrity : Bool
  wholeCiphered : Bool
  containerCiphered : Bool
  deriving DecidableEq, Repr

/-- Each message uses the current context of the NAS connection it is sent on. -/
def smallDataTreatment (connection : Nat) : SmallDataMessage → NasTreatment
  | .controlPlaneServiceRequest => ⟨connection, true, false, true⟩
  | .ulNasTransport => ⟨connection, true, true, false⟩
  | .dlNasTransport => ⟨connection, true, true, false⟩

/-- The Control Plane Service Request is integrity protected with the current NAS security
context of its connection and partially ciphered: its container is ciphered, the message as a
whole is not. -/
@[req "REQ-33501-6.16.1.1-001"]
theorem service_request_protection (connection : Nat) :
    let treatment := smallDataTreatment connection .controlPlaneServiceRequest
    treatment.connection = connection ∧ treatment.integrity = true ∧
      treatment.containerCiphered = true ∧ treatment.wholeCiphered = false :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The UL NAS Transport and the DL NAS Transport with small data are ciphered and integrity
protected with the current NAS security context of their connection. -/
@[req "REQ-33501-6.16.1.1-004" "REQ-33501-6.16.1.1-006"]
theorem nas_transports_ciphered_and_integrity_protected (connection : Nat) :
    let uplink := smallDataTreatment connection .ulNasTransport
    let downlink := smallDataTreatment connection .dlNasTransport
    (uplink.connection = connection ∧ uplink.wholeCiphered = true ∧
        uplink.integrity = true) ∧
      downlink.connection = connection ∧ downlink.wholeCiphered = true ∧
        downlink.integrity = true :=
  ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

/-- A NAS Transport message with small data as received: the ciphered payload and the
message authentication code. -/
structure ProtectedNasTransport where
  ciphered : Octets
  mac : Octets
  deriving DecidableEq, Repr

/-- On the UL NAS Transport the AMF verifies the message authentication code with the
integrity algorithm and the K_NASint of the connection, and deciphers with its K_NASenc only
when it matches; the result is the small user data or SMS. -/
@[req "REQ-33501-6.16.1.1-005"]
def amfReceiveUlNasTransport (integrity decipher : Octets → Octets → Octets)
    (knasInt knasEnc : Octets) (ulNasTransport : ProtectedNasTransport) : Option Octets :=
  if integrity knasInt ulNasTransport.ciphered == ulNasTransport.mac then
    some (decipher knasEnc ulNasTransport.ciphered)
  else none

/-- On the DL NAS Transport the UE verifies the message authentication code with the
integrity algorithm and the K_NASint of the connection, and deciphers with its K_NASenc only
when it matches; the result is the small user data or SMS. -/
@[req "REQ-33501-6.16.1.1-007"]
def ueReceiveDlNasTransport (integrity decipher : Octets → Octets → Octets)
    (knasInt knasEnc : Octets) (dlNasTransport : ProtectedNasTransport) : Option Octets :=
  if integrity knasInt dlNasTransport.ciphered == dlNasTransport.mac then
    some (decipher knasEnc dlNasTransport.ciphered)
  else none

/-- A Control Plane Service Request as received: the whole message, with its ciphered
container, and the message authentication code. -/
structure ProtectedCpServiceRequest where
  message : Octets
  mac : Octets
  deriving DecidableEq, Repr

/-- The AMF verifies the message authentication code over the whole Control Plane Service
Request with the K_NASint of the connection. Only when it matches, it deciphers the ciphered
container with its K_NASenc, with a LENGTH, in bits, that is that of the container contents. -/
@[req "REQ-33501-6.16.1.1-002" "REQ-33501-6.16.1.1-003"]
def amfReceiveCpServiceRequest (integrity : Octets → Octets → Octets)
    (decipher : Octets → Nat → Octets → Octets) (containerOf : Octets → Octets)
    (knasInt knasEnc : Octets) (received : ProtectedCpServiceRequest) : Option Octets :=
  if integrity knasInt received.message == received.mac then
    let container := containerOf received.message
    some (decipher knasEnc (8 * container.length) container)
  else none

/-- The re-establishment request of a Control Plane optimisation UE. -/
structure CpReestablishRequest where
  truncatedSTmsi : Nat
  countLsb : Nat
  ulNasMac : Octets
  deriving DecidableEq, Repr

/-- The request carries the truncated 5G-S-TMSI, the 5 low bits of the NAS COUNT used for
UL_NAS_MAC, and UL_NAS_MAC. -/
@[req "REQ-33501-6.16.1.2-002"]
def cpReestablishRequest (truncated count : Nat) (ulNasMac : Octets) : CpReestablishRequest :=
  ⟨truncated, count % 32, ulNasMac⟩

/-- What the ng-eNB is configured with to recreate a 5G-S-TMSI: the sizes of the truncated
parts, and how to recreate the AMF Set ID, the AMF Pointer and the 5G-TMSI from them
(TS 23.003 clause 2.12). -/
structure STmsiRecreation where
  sizes : FiveGLean.TS23003.Guti.TruncConfig
  setId : Nat → FiveGLean.TS23003.Guti.AmfSetId
  pointer : Nat → FiveGLean.TS23003.Guti.AmfPointer
  tmsi : Nat → FiveGLean.TS23003.Guti.FiveGTmsi

/-- The 5G-S-TMSI that the ng-eNB recreates: it splits the Truncated 5G-S-TMSI into its three
parts and applies to each the configured recreation. -/
@[req "REQ-33501-6.16.1.2-003"]
def recreateSTmsi (c : STmsiRecreation) (truncated : Nat) : FiveGLean.TS23003.Guti.FiveGSTmsi :=
  let parts := c.sizes.untruncate truncated
  { setId := c.setId parts.1, pointer := c.pointer parts.2.1, tmsi := c.tmsi parts.2.2 }

/-- The ng-eNB relays the request to the AMF with the recreated 5G-S-TMSI. -/
@[req "REQ-33501-6.16.1.2-004"]
def cpRelocationIndication (c : STmsiRecreation) (r : CpReestablishRequest) (cellId : Nat) :
    FiveGLean.TS23003.Guti.FiveGSTmsi × Nat × Octets × Nat :=
  (recreateSTmsi c r.truncatedSTmsi, r.countLsb, r.ulNasMac, cellId)

/-- The 32-bit NAS-MAC splits into UL_NAS_MAC (first 16 bits) and XDL_NAS_MAC (last 16 bits)
(clause 6.16.1.2). -/
def nasMacParts (nasMac : Octets) : Octets × Octets := (nasMac.take 2, lsb 2 nasMac)

/-- The AMF compares the received UL_NAS_MAC with the first 16 bits of its own XNAS-MAC. -/
def amfChecksUlNasMac (xnasMac received : Octets) : Bool := xnasMac.take 2 == received

/-- DL_NAS_MAC, the last 16 bits of the already computed XNAS-MAC, goes to the ng-eNB in
the Connection Establishment Indication when UL_NAS_MAC matches. -/
def amfConnectionEstablishmentIndication (xnasMac ulNasMac : Octets) : Option Octets :=
  if amfChecksUlNasMac xnasMac ulNasMac then some (lsb 2 xnasMac) else none

/-- After UL_NAS_MAC verified, the AMF sends the last 16 bits of XNAS-MAC to the ng-eNB as
DL_NAS_MAC. -/
@[req "REQ-33501-6.16.1.2-005"]
theorem dl_nas_mac_is_last_16_bits (x u : Octets) (h : amfChecksUlNasMac x u = true) :
    amfConnectionEstablishmentIndication x u = some (lsb 2 x) := by
  simp [amfConnectionEstablishmentIndication, h]

/-- The DL_NAS_MAC field of the RRCConnectionReestablishment of the ng-eNB. -/
structure CpReestablishment where
  dlNasMac : Octets
  deriving DecidableEq, Repr

/-- The target ng-eNB sends the DL_NAS_MAC it got from the AMF to the UE, in the
`dlNasMac` field of the RRCConnectionReestablishment message. -/
@[req "REQ-33501-6.16.1.2-006"]
def ngEnbRrcConnectionReestablishment (dlNasMacFromAmf : Option Octets) :
    Option CpReestablishment :=
  dlNasMacFromAmf.map fun dlNasMac => { dlNasMac := dlNasMac }

/-- The UE completes the re-establishment only when DL_NAS_MAC matches. -/
def ueAcceptsCpReestablishment (stored received : Octets) : Bool := stored == received

@[req "REQ-33501-6.16.1.2-007" "REQ-33501-6.16.1.2-008"]
theorem ue_completes_only_on_match (stored : Octets) (r : CpReestablishment) :
    ueAcceptsCpReestablishment stored r.dlNasMac = true ↔ r.dlNasMac = stored := by
  rw [ueAcceptsCpReestablishment, beq_iff_eq]
  exact eq_comm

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

/-- The AMF's next hop: NCC and the synchronisation input of the next NH. -/
structure AmfNh where
  ncc : Nat
  sync : Octets
  deriving DecidableEq, Repr

/-- On an N2 Suspend or Resume Request the AMF checks its policy: a new pair increases the
NCC, is kept and is sent in the response; otherwise nothing changes. -/
@[req "REQ-33501-6.16.2.2-001" "REQ-33501-6.16.2.4-004"]
def amfOnSuspendOrResume (kamfKey : Octets) (policyNewNh : Bool) (st : AmfNh) :
    AmfNh × Option (Octets × Nat) :=
  if policyNewNh then
    (⟨(st.ncc + 1) % 8, nextHop kamfKey st.sync⟩, some (nextHop kamfKey st.sync, (st.ncc + 1) % 8))
  else (st, none)

/-- When the local policy indicates that a new NH derivation is needed, the AMF increases
its NCC by one, computes a fresh NH with the function of Annex A.10, stores the pair and sends
the stored pair to the ng-eNB in the response. -/
@[req "REQ-33501-6.16.2.2-002" "REQ-33501-6.16.2.2-003" "REQ-33501-6.16.2.4-005"
  "REQ-33501-6.16.2.4-006"]
theorem amf_new_pair_on_local_policy (kamfKey : Octets) (st : AmfNh)
    (localPolicyNeedsNewNh : Bool) (h : localPolicyNeedsNewNh = true) :
    let outcome := amfOnSuspendOrResume kamfKey (policyNewNh := localPolicyNeedsNewNh) st
    outcome.1.ncc = (st.ncc + 1) % 8 ∧ outcome.1.sync = nextHop kamfKey st.sync ∧
      outcome.2 = some (outcome.1.sync, outcome.1.ncc) := by
  subst h
  exact ⟨rfl, rfl, rfl⟩

theorem amf_keeps_pair_without_policy (k : Octets) (st : AmfNh) (p : Bool)
    (h : (amfOnSuspendOrResume k p st).2 ≠ none) :
    p = true ∧ (amfOnSuspendOrResume k p st).2 =
      some ((amfOnSuspendOrResume k p st).1.sync, (amfOnSuspendOrResume k p st).1.ncc) := by
  cases p <;> simp [amfOnSuspendOrResume] at h ⊢

/-- A new {NH, NCC} pair replaces any unused one. -/
@[req "REQ-33501-6.16.2.2-004" "REQ-33501-6.16.2.4-007"]
def ngEnbStorePair (unused fresh : Option (Octets × Nat)) : Option (Octets × Nat) :=
  fresh.or unused

/-- The AS context of a UE at the ng-eNB or the UE. -/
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

/-- The RRC Release that suspends the connection. -/
structure CiotSuspendRelease where
  rrcSuspend : Bool
  ciphered : Bool
  integrityProtected : Bool
  iRnti : Nat
  ncc : Nat
  deriving DecidableEq, Repr

/-- Suspend: the release carries a fresh I-RNTI and the NCC of the unused pair
when there is one. All keys but K_RRCint are deleted; K_gNB is kept only when the
NCC sent is the current one. -/
def suspend (c : CiotAsContext) (iRnti : Nat) : CiotAsContext × CiotSuspendRelease :=
  let sent := match c.nh with | some p => p.2 | none => c.ncc
  ({ c with
      krrcEnc := none, kupEnc := none, kupInt := none,
      kgnb := if sent = c.ncc then c.kgnb else none,
      iRnti := some iRnti }, ⟨true, true, true, iRnti, sent⟩)

@[req "REQ-33501-6.16.2.2-013"]
theorem release_protected_with_irnti (c : CiotAsContext) (i : Nat) :
    (suspend c i).2.rrcSuspend = true ∧ (suspend c i).2.ciphered = true ∧
      (suspend c i).2.integrityProtected = true ∧ (suspend c i).2.iRnti = i ∧
      (suspend c i).1.iRnti = some i := ⟨rfl, rfl, rfl, rfl, rfl⟩

@[req "REQ-33501-6.16.2.2-008" "REQ-33501-6.16.2.2-009"]
theorem release_ncc (c : CiotAsContext) (i : Nat) :
    (suspend c i).2.ncc = (c.nh.map (·.2)).getD c.ncc := by
  cases h : c.nh <;> simp [suspend, h]

@[req "REQ-33501-6.16.2.2-011" "REQ-33501-6.16.2.2-012"]
theorem suspend_kgnb (c : CiotAsContext) (i : Nat) :
    (suspend c i).1.kgnb = (if (suspend c i).2.ncc = c.ncc then c.kgnb else none) ∧
      (suspend c i).1.nh = c.nh ∧ (suspend c i).1.ncc = c.ncc := ⟨rfl, rfl, rfl⟩

@[req "REQ-33501-6.16.2.2-010"]
theorem suspend_keeps_only_rrcInt (c : CiotAsContext) (i : Nat) :
    (suspend c i).1.krrcInt = c.krrcInt ∧ (suspend c i).1.krrcEnc = none ∧
      (suspend c i).1.kupEnc = none ∧ (suspend c i).1.kupInt = none := by
  simp [suspend]

/-- The UE part of the new I-RNTI differs from the previous one. -/
def freshIRnti (previous : Option Nat) (candidate : Nat) : Nat :=
  if previous = some candidate then candidate + 1 else candidate

theorem freshIRnti_differs (p c : Nat) : freshIRnti (some p) c ≠ p := by
  unfold freshIRnti
  split <;> rename_i h
  · simp at h
    omega
  · simp at h
    omega

/-- The ng-eNB suspends a UE. The RRC Release has releaseCause rrc-suspend, an I-RNTI fresh
with respect to the previous one of the UE, and the NCC, and PDCP protects it with the K_RRCint
and K_RRCenc of the current AS security context before the keys are deleted. -/
@[req "REQ-33501-6.16.2.2-005" "REQ-33501-6.16.2.2-006"]
def ngEnbSuspend (cipher macI : Octets → Octets → Octets)
    (encode : CiotSuspendRelease → Octets) (c : CiotAsContext) (candidate : Nat) :
    Option (CiotAsContext × Octets × Octets) := do
  let enc ← c.krrcEnc
  let int ← c.krrcInt
  let (after, release) := suspend c (freshIRnti c.iRnti candidate)
  pure (after, cipher enc (encode release), macI int (encode release))

/-- Consecutive suspensions of a UE carry different I-RNTIs: the one stored after a suspension
is never the one stored before it. -/
@[req "REQ-33501-6.16.2.2-007"]
theorem consecutive_suspends_change_irnti (cipher macI : Octets → Octets → Octets)
    (encode : CiotSuspendRelease → Octets) (c after : CiotAsContext)
    (previous candidate : Nat) (hp : c.iRnti = some previous) (message tag : Octets)
    (h : ngEnbSuspend cipher macI encode c candidate = some (after, message, tag)) :
    after.iRnti ≠ some previous := by
  unfold ngEnbSuspend at h
  obtain ⟨enc, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨int, _, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  rw [hp]
  intro e
  exact freshIRnti_differs previous candidate (Option.some.inj e)

/-- The UE deciphers the RRC Release with K_RRCenc and accepts it only if the PDCP MAC-I that
it computes with K_RRCint is the received one. -/
@[req "REQ-33501-6.16.2.2-014"]
def ueOpenSuspendRelease (decipher macI : Octets → Octets → Octets)
    (kRrcEnc kRrcInt ciphered received : Octets) : Option Octets :=
  if macI kRrcInt (decipher kRrcEnc ciphered) == received then
    some (decipher kRrcEnc ciphered)
  else none

/-- What the UE does with the RRC Release that suspends it. Only when deciphering and the PDCP
MAC-I check succeed (`ueOpenSuspendRelease`) does it save, with its current context, the
received NCC and the I-RNTI that it presents when it resumes. -/
@[req "REQ-33501-6.16.2.2-015"]
def ueOnSuspendRelease (decipher macI : Octets → Octets → Octets)
    (decode : Octets → CiotSuspendRelease) (c : CiotAsContext) (ciphered received : Octets) :
    CiotAsContext :=
  match c.krrcEnc.bind fun enc => c.krrcInt.bind fun int =>
      ueOpenSuspendRelease decipher macI enc int ciphered received with
  | some plain => { c with ncc := (decode plain).ncc, iRnti := some (decode plain).iRnti }
  | none => c

/-- The inputs of the ShortResumeMAC-I: the current K_RRCint, BEARER, DIRECTION and
COUNT all ones, over VarShortResumeMAC-Input. -/
structure VarShortResumeInput where
  sourceCRnti : Nat
  sourcePci : Nat
  resumeConstant : Nat
  targetCellId : Nat
  deriving DecidableEq, Repr

structure ShortMacInputs where
  key : Octets
  bearer : Nat := 31
  direction : Nat := 1
  count : Nat := 2 ^ 32 - 1
  message : VarShortResumeInput
  deriving DecidableEq, Repr

def shortResumeInputs (krrcInt : Octets) (v : VarShortResumeInput) : ShortMacInputs :=
  { key := krrcInt, message := v }

@[req "REQ-33501-6.16.2.3-005" "REQ-33501-6.16.2.3-006" "REQ-33501-6.16.2.3-007"]
theorem shortResume_inputs (k : Octets) (v : VarShortResumeInput) :
    (shortResumeInputs k v).key = k ∧ (shortResumeInputs k v).bearer = 31 ∧
      (shortResumeInputs k v).direction = 1 ∧ (shortResumeInputs k v).count = 2 ^ 32 - 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

@[req "REQ-33501-6.16.2.3-008"]
theorem shortResume_message (k : Octets) (c p r t : Nat) :
    (shortResumeInputs k ⟨c, p, r, t⟩).message = ⟨c, p, r, t⟩ := rfl

/-- The RRC Resume Request: the stored I-RNTI and the 16-bit ShortResumeMAC-I computed with
the stored EIA and K_RRCint. -/
def ueCiotResumeRequest (c : CiotAsContext) (eia : ShortMacInputs → Octets)
    (v : VarShortResumeInput) : Option (Nat × Octets) :=
  c.iRnti.bind fun i => c.krrcInt.map fun k => (i, lsb 2 (eia (shortResumeInputs k v)))

@[req "REQ-33501-6.16.2.3-001" "REQ-33501-6.16.2.3-004"]
theorem resume_request_uses_stored (c : CiotAsContext) (e : ShortMacInputs → Octets)
    (v : VarShortResumeInput) (i : Nat) (m : Octets) (h : ueCiotResumeRequest c e v = some (i, m)) :
    c.iRnti = some i ∧ ∃ k, c.krrcInt = some k ∧ m = lsb 2 (e (shortResumeInputs k v)) := by
  unfold ueCiotResumeRequest at h
  cases hi : c.iRnti <;> simp [hi] at h
  obtain ⟨k, hk, rfl, rfl⟩ := h
  exact ⟨rfl, k, hk, rfl⟩

/-- The I-RNTI of the Resume Request is the one of the RRC Release that suspended the UE, as
the UE received and verified it. -/
@[req "REQ-33501-6.16.2.3-002"]
theorem resume_uses_received_irnti (decipher macI : Octets → Octets → Octets)
    (decode : Octets → CiotSuspendRelease) (c : CiotAsContext)
    (ciphered received enc int plain : Octets) (he : c.krrcEnc = some enc)
    (hi : c.krrcInt = some int)
    (h : ueOpenSuspendRelease decipher macI enc int ciphered received = some plain)
    (eia : ShortMacInputs → Octets) (v : VarShortResumeInput) :
    (ueCiotResumeRequest (ueOnSuspendRelease decipher macI decode c ciphered received) eia v).map
      (·.1) = some (decode plain).iRnti := by
  simp [ueOnSuspendRelease, ueCiotResumeRequest, he, hi, h]

/-- What the UE keeps of the AS security context for the ShortResumeMAC-I: the integrity
algorithm negotiated with the source ng-eNB and the current K_RRCint. -/
structure StoredShortResumeContext where
  algorithm : AlgId
  krrcInt : Octets

/-- The 16-bit ShortResumeMAC-I: computed with the integrity algorithm of the stored AS
security context and its K_RRCint. `eia` applies the algorithm that the identity names. -/
@[req "REQ-33501-6.16.2.3-003"]
def ueShortResumeMacI (eia : AlgId → ShortMacInputs → Octets) (stored : StoredShortResumeContext)
    (v : VarShortResumeInput) : Octets :=
  lsb 2 (eia stored.algorithm (shortResumeInputs stored.krrcInt v))

/-- K_NG-RAN* for the target cell from the unused NH (vertical) or K_gNB (horizontal),
derived even when the UE resumes in the cell where it was suspended. -/
def resumeKey (c : CiotAsContext) (pci earfcn : Octets) : Option Octets :=
  ((c.nh.map (·.1)).or c.kgnb).map fun base => kngranStarEutra base pci earfcn

@[req "REQ-33501-6.16.2.3-009" "REQ-33501-6.16.2.4-002"]
theorem resume_key_derivation (c : CiotAsContext) (pci earfcn base : Octets)
    (h : (c.nh.map (·.1)).or c.kgnb = some base) :
    resumeKey c pci earfcn = some (kngranStarEutra base pci earfcn) := by
  simp [resumeKey, h]

/-- The RRC and UP keys from the new K_NG-RAN*, with the algorithms of the source cell. -/
def resumeAsKeys (kng : Octets) (ciphering integrity : UInt8) : CiotAsContext :=
  { kgnb := some kng, krrcInt := some (algKey kng .rrcInt integrity 128),
    krrcEnc := some (algKey kng .rrcEnc ciphering 128),
    kupEnc := some (algKey kng .upEnc ciphering 128),
    kupInt := some (algKey kng .upInt integrity 128), ncc := 0 }

/-- The UE AS security context of the Retrieve UE Context Response. -/
structure RetrievedContext where
  kng : Octets
  ncc : Nat
  epsCapabilities : Octets
  upPolicy : Octets
  upActivation : Bool × Bool
  ciphering : UInt8
  integrity : UInt8
  deriving DecidableEq, Repr

/-- The source ng-eNB answers the Retrieve UE Context Request with the context holding the
new K_NG-RAN*. -/
@[req "REQ-33501-6.16.2.3-011"]
def ngEnbRetrieveResponse (c : CiotAsContext) (pci earfcn caps policy : Octets)
    (up : Bool × Bool) (cipher integ : UInt8) : Option RetrievedContext :=
  (resumeKey c pci earfcn).map fun k =>
    ⟨k, (c.nh.map (·.2)).getD c.ncc, caps, policy, up, cipher, integ⟩

@[req "REQ-33501-6.16.2.3-012"]
theorem retrieved_context (c : CiotAsContext) (pci e caps pol : Octets) (up : Bool × Bool)
    (ci ig : UInt8) (r : RetrievedContext)
    (h : ngEnbRetrieveResponse c pci e caps pol up ci ig = some r) :
    some r.kng = resumeKey c pci e ∧ r.ncc = (c.nh.map (·.2)).getD c.ncc ∧
      r.epsCapabilities = caps ∧ r.upPolicy = pol ∧ r.upActivation = up ∧ r.ciphering = ci ∧
      r.integrity = ig := by
  simp [ngEnbRetrieveResponse] at h
  obtain ⟨k, hk, rfl⟩ := h
  exact ⟨hk.symm, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- What the target ng-eNB sends after it got the context from the source. -/
inductive TargetAnswer where
  | rrcResume
  /-- RRC Setup on SRB0: the UE proceeds as from RRC_IDLE. -/
  | rrcSetupFallback
  deriving DecidableEq, Repr

/-- The target ng-eNB checks the algorithms of the last source cell against those it supports
and against those it prefers, and resumes only when both checks pass. -/
@[req "REQ-33501-6.16.2.3-013"]
def targetOnContextCiot (supportedCiphering supportedIntegrity : List UInt8)
    (preferredCiphering preferredIntegrity : UInt8) (r : RetrievedContext) : TargetAnswer :=
  if supportedCiphering.contains r.ciphering && supportedIntegrity.contains r.integrity &&
      preferredCiphering == r.ciphering && preferredIntegrity == r.integrity then .rrcResume
  else .rrcSetupFallback

/-- Unsupported algorithms, or a preference for other ones, lead to RRC Setup on SRB0. -/
@[req "REQ-33501-6.16.2.3-014"]
theorem fallback_unless_same_algorithms (sc si : List UInt8) (pc pig : UInt8)
    (r : RetrievedContext)
    (h : r.ciphering ∉ sc ∨ r.integrity ∉ si ∨ pc ≠ r.ciphering ∨ pig ≠ r.integrity) :
    targetOnContextCiot sc si pc pig r = .rrcSetupFallback := by
  unfold targetOnContextCiot
  split
  · rename_i e
    simp only [Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at e
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := e
    rcases h with h | h | h | h
    · exact absurd h1 h
    · exact absurd h2 h
    · exact absurd h3 h
    · exact absurd h4 h
  · rfl

/-- The UP security activation (integrity, ciphering) of the resumed connection: that of the
last source cell when the target can support it, otherwise the target's own. -/
@[req "REQ-33501-6.16.2.3-018"]
def targetUpActivation (capable source own : Bool × Bool) : Bool × Bool :=
  if (!source.1 || capable.1) && (!source.2 || capable.2) then source else own

/-- On resume the target derives the new keys, resets the PDCP COUNTs and answers with a
protected RRC Resume on SRB1. The plan keeps the UP security activations of the source cell,
for a target that supports them (`targetUpActivation`). -/
structure ResumePlan where
  keys : CiotAsContext
  pdcpCounts : Nat
  srb : Nat
  ciphered : Bool
  integrityProtected : Bool
  upActivation : Bool × Bool
  deriving DecidableEq, Repr

def ciotTargetResume (r : RetrievedContext) : ResumePlan :=
  ⟨resumeAsKeys r.kng r.ciphering r.integrity, 0, 1, true, true, r.upActivation⟩

/-- The RRC Resume of the target ng-eNB: sent on SRB1, ciphered with the new K_RRCenc and with
a PDCP MAC-I from the new K_RRCint. -/
@[req "REQ-33501-6.16.2.3-017"]
def targetRrcResume (cipher macI : Octets → Octets → Octets) (r : RetrievedContext)
    (message : Octets) : Nat × Octets × Octets :=
  (1, cipher (algKey r.kng .rrcEnc r.ciphering 128) message,
    macI (algKey r.kng .rrcInt r.integrity 128) message)

@[req "REQ-33501-6.16.2.3-016"]
theorem target_resume_plan (r : RetrievedContext) :
    (ciotTargetResume r).keys = resumeAsKeys r.kng r.ciphering r.integrity ∧
      (ciotTargetResume r).pdcpCounts = 0 ∧ (ciotTargetResume r).srb = 1 ∧
      (ciotTargetResume r).ciphered = true ∧ (ciotTargetResume r).integrityProtected = true ∧
      (ciotTargetResume r).upActivation = r.upActivation := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- When the target supports the algorithms of the source cell and prefers no other ones, it
resumes, and it derives the new AS keys with these algorithms from the received K_NG-RAN*. -/
@[req "REQ-33501-6.16.2.3-015"]
theorem target_derives_keys_when_same_algorithms (sc si : List UInt8) (pc pig : UInt8)
    (r : RetrievedContext) (hc : r.ciphering ∈ sc) (hi : r.integrity ∈ si)
    (hpc : pc = r.ciphering) (hpi : pig = r.integrity) :
    targetOnContextCiot sc si pc pig r = .rrcResume ∧
      (ciotTargetResume r).keys = resumeAsKeys r.kng r.ciphering r.integrity := by
  refine ⟨?_, rfl⟩
  simp [targetOnContextCiot, hc, hi, hpc, hpi]

/-- UE state during a resume attempt: the stored context and the new keys. -/
structure Resuming where
  current : CiotAsContext
  derived : CiotAsContext
  deriving DecidableEq, Repr

/-- On sending the Resume Request the UE derives K_NG-RAN* for the target cell from its current
context, then the RRC and UP keys from that K_NG-RAN*, and keeps both sets until the answer. -/
@[req "REQ-33501-6.16.2.3-010"]
def ueStartResume (c : CiotAsContext) (pci earfcn : Octets) (ciphering integrity : UInt8) :
    Option Resuming :=
  (resumeKey c pci earfcn).map fun k => ⟨c, resumeAsKeys k ciphering integrity⟩

/-- A verified RRC Resume replaces the context; a reject or a failed check
drops the new keys, so the next attempt starts from the same base key. -/
def ueResumeOutcome (verified : Bool) (r : Resuming) : CiotAsContext :=
  if verified then r.derived else r.current

/-- On the RRC Resume the UE deciphers with the K_RRCenc of the new K_NG-RAN, verifies the
PDCP MAC-I with the new K_RRCint and saves the new keys only when it verifies. -/
@[req "REQ-33501-6.16.2.3-019"]
def ueOnRrcResume (decipher macI : Octets → Octets → Octets) (r : Resuming)
    (ciphered received : Octets) : CiotAsContext :=
  ueResumeOutcome (match r.derived.krrcEnc, r.derived.krrcInt with
    | some e, some i => macI i (decipher e ciphered) == received
    | _, _ => false) r

/-- When the PDCP MAC-I of the RRC Resume verifies, the UE's current AS security context holds
the K_RRCint, K_RRCenc, K_UPenc and K_UPint of the new K_NG-RAN*, in place of the old ones. -/
@[req "REQ-33501-6.16.2.3-020"]
theorem verified_resume_saves_new_keys (decipher macI : Octets → Octets → Octets) (r : Resuming)
    (ciphered received e i : Octets) (he : r.derived.krrcEnc = some e)
    (hi : r.derived.krrcInt = some i) (h : macI i (decipher e ciphered) = received) :
    let current := ueOnRrcResume decipher macI r ciphered received
    current.krrcInt = r.derived.krrcInt ∧ current.krrcEnc = r.derived.krrcEnc ∧
      current.kupEnc = r.derived.kupEnc ∧ current.kupInt = r.derived.kupInt := by
  simp [ueOnRrcResume, ueResumeOutcome, he, hi, h]

/-- What the UE holds after a resume attempt is rejected: its current AS context and the
newly derived one, if any is left. -/
structure RejectedResume where
  current : CiotAsContext
  derived : Option CiotAsContext
  deriving DecidableEq, Repr

/-- On an RRC Reject in response to the RRC Resume Request the UE deletes the newly derived
AS keys (K_NG-RAN*, RRC integrity and encryption keys, UP keys) and keeps its current context
with K_RRCint and K_gNB/NH. -/
@[req "REQ-33501-6.16.2.3-023"]
def ueOnRrcReject (attempt : Resuming) : RejectedResume :=
  { current := attempt.current, derived := none }

/-- After an RRC Reject, the next resume to any target ng-eNB (any PCI and EARFCN-DL) starts
from the same K_gNB/NH as at the original suspension and derives from it. -/
@[req "REQ-33501-6.16.2.3-024"]
theorem next_resume_after_reject_uses_same_base (attempt : Resuming) (pci earfcnDl : Octets) :
    let next := (ueOnRrcReject attempt).current
    next.kgnb = attempt.current.kgnb ∧ next.nh = attempt.current.nh ∧
      resumeKey next pci earfcnDl = resumeKey attempt.current pci earfcnDl :=
  ⟨rfl, rfl, rfl⟩

/-- RRC Resume Complete on SRB1 with the new current RRC keys; user data follows the
activation status. -/
structure ResumeComplete where
  srb : Nat
  integrityKey : Option Octets
  cipheringKey : Option Octets
  upActivation : Bool × Bool
  deriving DecidableEq, Repr

def ueResumeComplete (c : CiotAsContext) (up : Bool × Bool) : ResumeComplete :=
  ⟨1, c.krrcInt, c.krrcEnc, up⟩

@[req "REQ-33501-6.16.2.3-021"]
theorem resume_complete_protection (r : Resuming) (up : Bool × Bool) :
    ueResumeComplete (ueResumeOutcome true r) up = ⟨1, r.derived.krrcInt, r.derived.krrcEnc, up⟩ :=
  rfl

/-- The UE protects its UP data as the activation status says: ciphered with K_UPenc and
with a MAC-I from K_UPint for the activated protections. There is no PDU without the key of
an activated protection. -/
@[req "REQ-33501-6.16.2.3-022"]
def ueProtectUpData (cipher macI : Octets → Octets → Octets) (c : CiotAsContext)
    (integrityOn cipheringOn : Bool) (data : Octets) : Option (Octets × Option Octets) :=
  (if cipheringOn then c.kupEnc.map (cipher · data) else some data).bind fun d =>
    if integrityOn then c.kupInt.map fun k => (d, some (macI k data)) else some (d, none)

/-- After a resume the path is switched: a Path Switch for another ng-eNB, an N2 Resume
Request for the same one. -/
inductive AfterResume where
  | pathSwitchRequest
  | n2ResumeRequest
  deriving DecidableEq, Repr

def afterResume (sameNgEnb : Bool) : AfterResume :=
  if sameNgEnb then .n2ResumeRequest else .pathSwitchRequest

/-- What the ng-eNB does about the path once an attempt to resume has ended. -/
def afterResumeAttempt (succeeded sameNgEnb : Bool) : Option AfterResume :=
  if succeeded then some (afterResume sameNgEnb) else none

/-- After a successful resume in another ng-eNB, the target performs the Path Switch
procedure. -/
@[req "REQ-33501-6.16.2.3-025"]
theorem successful_resume_at_target_switches_path :
    afterResumeAttempt (succeeded := true) (sameNgEnb := false) =
      some AfterResume.pathSwitchRequest := rfl

/-- After a successful resume in the same ng-eNB, it sends the N2 Resume Request. -/
@[req "REQ-33501-6.16.2.4-003"]
theorem successful_resume_sends_n2_resume_request :
    afterResumeAttempt (succeeded := true) (sameNgEnb := true) =
      some AfterResume.n2ResumeRequest := rfl

theorem path_switch_or_n2_resume :
    afterResume false = .pathSwitchRequest ∧ afterResume true = .n2ResumeRequest := ⟨rfl, rfl⟩

/-- User data with EDT or PUR: ciphered with the new K_UPenc when UP ciphering is on. -/
def earlyData (cipher : Octets → Octets → Octets) (newKupEnc : Octets) (cipheringOn : Bool)
    (data : Octets) : Octets :=
  if cipheringOn then cipher newKupEnc data else data

/-- With the same key and activation, what one side protects the other recovers, in both
directions. -/
theorem earlyData_recovered (enc dec : Octets → Octets → Octets)
    (h : ∀ k d, dec k (enc k d) = d) (kng : Octets) (ci ig : UInt8) (on : Bool) (data : Octets) :
    earlyData dec (algKey kng .upEnc ci 128) on
      (earlyData enc (algKey kng .upEnc ci 128) on data) = data ∧
      (resumeAsKeys kng ci ig).kupEnc = some (algKey kng .upEnc ci 128) := by
  refine ⟨?_, rfl⟩
  cases on <;> simp [earlyData, h]

/-- The target ng-eNB reads the uplink data of EDT or PUR once it has the context of the
source: with the K_UPenc derived from the K_NG-RAN* in it, as the UP security activation
(integrity, ciphering) says. -/
@[req "REQ-33501-6.16.2.3-028"]
def targetReadsEarlyData (dec : Octets → Octets → Octets) (retrieved : Option RetrievedContext)
    (data : Octets) : Option Octets :=
  retrieved.map fun r =>
    earlyData dec (algKey r.kng .upEnc r.ciphering 128) r.upActivation.2 data

/-- Downlink data sent with the RRC Release or RRC Resume: the UE, which derives K_NG-RAN*
from its own context, and the target, which has it from the source, use the same K_UPenc and
the same UP activation. So the UE recovers what the target protected. -/
@[req "REQ-33501-6.16.2.3-029"]
theorem ue_and_target_share_downlink_protection (enc dec : Octets → Octets → Octets)
    (h : ∀ k d, dec k (enc k d) = d) (ue source : CiotAsContext) (hn : ue.nh = source.nh)
    (hg : ue.kgnb = source.kgnb) (pci earfcn caps policy : Octets) (up : Bool × Bool)
    (ci ig : UInt8) (r : RetrievedContext)
    (hr : ngEnbRetrieveResponse source pci earfcn caps policy up ci ig = some r)
    (data : Octets) :
    ∃ k, resumeKey ue pci earfcn = some k ∧
      earlyData dec (algKey k .upEnc ci 128) up.2
        (earlyData enc (algKey r.kng .upEnc r.ciphering 128) r.upActivation.2 data) = data := by
  obtain ⟨hk, _, _, _, hup, hci, _⟩ :=
    retrieved_context source pci earfcn caps policy up ci ig r hr
  refine ⟨r.kng, ?_, ?_⟩
  · rw [hk]; simp [resumeKey, hn, hg]
  · rw [hup, hci]
    cases hu : up.2 <;> simp [earlyData, h]

/-- With EDT or PUR the UE ciphers its uplink data with the K_UPenc that it derives for this
resume attempt, when UP ciphering is activated, and sends it together with the RRC Resume
Request. -/
@[req "REQ-33501-6.16.2.3-027"]
def ueEarlyDataRequest (c : CiotAsContext) (eia : ShortMacInputs → Octets)
    (v : VarShortResumeInput) (cipher : Octets → Octets → Octets) (pci earfcn : Octets)
    (ciphering integrity : UInt8) (cipheringOn : Bool) (data : Octets) :
    Option ((Nat × Octets) × Octets) :=
  (ueCiotResumeRequest c eia v).bind fun request =>
    (ueStartResume c pci earfcn ciphering integrity).bind fun attempt =>
      (if cipheringOn then attempt.derived.kupEnc.map (cipher · data) else some data).map
        (request, ·)

/-- Redirection to EPC by Registration Reject: sent only once NAS security is
established, acted on only when the integrity check succeeds. -/
def amfRejectNo5gc (nasSecurity : Bool) (cause : Nat) : Option Nat :=
  if nasSecurity then some cause else none

/-- A Registration Reject with such a cause is sent only when NAS security has been
established between the AMF and the UE. -/
@[req "REQ-33501-6.16.4-003"]
theorem reject_sent_only_with_nas_security (nasSecurityEstablished : Bool) (cause sent : Nat)
    (h : amfRejectNo5gc (nasSecurity := nasSecurityEstablished) cause = some sent) :
    nasSecurityEstablished = true := by
  cases nasSecurityEstablished <;> simp [amfRejectNo5gc] at h ⊢

/-- The UE acts on the Registration Reject only when it carries a message authentication code
and that code verifies with the integrity algorithm and K_NASint; the result is the message
the UE acts on, `none` when it is ignored. -/
@[req "REQ-33501-6.16.4-004"]
def ueActOnNo5gcReject (integrity : Octets → Octets → Octets) (knasInt message : Octets)
    (receivedMac : Option Octets) : Option Octets :=
  match receivedMac with
  | some mac => if integrity knasInt message == mac then some message else none
  | none => none

/-! ## L1/L2 triggered mobility (clause 6.17) -/

/-- What the serving gNB gives each LTM candidate. -/
structure LtmCandidateRequest where
  keyAndNcc : Octets × Nat
  capabilities : Octets
  servingAlgs : Nat × Nat
  upPolicy : Octets
  securityContext : Octets
  deriving DecidableEq, Repr

/-- The HANDOVER REQUESTs of LTM preparation, one per candidate cell: its own K_NG-RAN* of
annex A.11 from the key `base` of the serving gNB, with the NCC, the UE's 5G security
capabilities, the algorithms of the serving cell, the UP security policy and the UE security
context. -/
@[req "REQ-33501-6.17.1-001"]
def ltmPrepare (base : Octets) (pci arfcn : Nat → Octets) (ncc : Nat) (caps : Octets)
    (algs : Nat × Nat) (policy context : Octets) (cells : List Nat) : List LtmCandidateRequest :=
  cells.map fun c => ⟨(kngranStarNr base (pci c) (arfcn c), ncc), caps, algs, policy, context⟩

/-- One request, with its own key, per candidate cell. -/
theorem ltmPrepare_per_cell (base : Octets) (pci arfcn : Nat → Octets) (n : Nat) (c : Octets)
    (a : Nat × Nat) (p context : Octets) (cells : List Nat) :
    (ltmPrepare base pci arfcn n c a p context cells).map (·.keyAndNcc.1) =
      cells.map fun cell => kngranStarNr base (pci cell) (arfcn cell) := by
  simp [ltmPrepare, Function.comp_def]

/-- The configuration of one accepted candidate cell. -/
structure LtmConfiguration where
  cell : Nat
  algorithms : Nat × Nat
  upActivation : Bool × Bool
  deriving DecidableEq, Repr

/-- HANDOVER REQUEST ACKNOWLEDGE: the configurations of the accepted cells, with the
selected algorithms and UP activation. -/
@[req "REQ-33501-6.17.1-002"]
def ltmAck (accept : Nat → Bool) (select : Nat → Nat × Nat) (up : Nat → Bool × Bool)
    (cells : List Nat) : List LtmConfiguration :=
  (cells.filter accept).map fun c => ⟨c, select c, up c⟩

/-- The RRCReconfiguration to the UE carries the acknowledged configurations. -/
structure LtmReconfiguration where
  candidates : List LtmConfiguration
  deriving DecidableEq, Repr

def ltmReconfiguration (acks : List LtmConfiguration) : LtmReconfiguration := ⟨acks⟩

/-- The RRCReconfiguration to the UE holds, for each accepted candidate cell, a configuration
with the selected AS security algorithms and the UP security activation status of that cell. -/
@[req "REQ-33501-6.17.1-003"]
theorem reconfiguration_includes_selected_security (accept : Nat → Bool)
    (selectedAlgorithms : Nat → Nat × Nat) (upActivationStatus : Nat → Bool × Bool)
    (cells : List Nat) (cell : Nat) (hc : cell ∈ cells) (ha : accept cell = true) :
    ∃ configuration ∈ (ltmReconfiguration
        (ltmAck accept selectedAlgorithms upActivationStatus cells)).candidates,
      configuration.cell = cell ∧ configuration.algorithms = selectedAlgorithms cell ∧
        configuration.upActivation = upActivationStatus cell := by
  refine ⟨⟨cell, selectedAlgorithms cell, upActivationStatus cell⟩, ?_, rfl, rfl, rfl⟩
  simp only [ltmReconfiguration, ltmAck, List.mem_map, List.mem_filter]
  exact ⟨cell, ⟨hc, ha⟩, rfl⟩

/-- A new K_gNB or an unused {NCC, NH} pair at the serving gNB means the
candidates' keys are derived again, as K_NG-RAN* of annex A.11, and sent in LTM
Configuration Update. -/
def ltmUpdate (newKgnb unusedPair : Bool) (base : Octets) (pci arfcn : Nat → Octets) (ncc : Nat)
    (cells : List Nat) : Option (List (Nat × Octets × Nat)) :=
  if newKgnb || unusedPair then
    some (cells.map fun c => (c, kngranStarNr base (pci c) (arfcn c), ncc))
  else none

@[req "REQ-33501-6.17.1-004"]
theorem ltm_update_when_key_changes (n u : Bool) (base : Octets) (p a : Nat → Octets) (ncc : Nat)
    (cells : List Nat) : ltmUpdate n u base p a ncc cells ≠ none ↔ n = true ∨ u = true := by
  cases n <;> cases u <;> simp [ltmUpdate]

@[req "REQ-33501-6.17.1-005"]
theorem ltm_update_keys (n u : Bool) (base : Octets) (p a : Nat → Octets) (ncc : Nat)
    (cells : List Nat) (h : n = true ∨ u = true) :
    ltmUpdate n u base p a ncc cells =
      some (cells.map fun c => (c, kngranStarNr base (p c) (a c), ncc)) := by
  rcases h with h | h <;> simp [ltmUpdate, h]

/-- With DC, on the cell switch command the UE derives the SN key with the existing SN
counter and activates it with the SN. -/
structure LtmSnActivation where
  snCounter : Nat
  ksn : Octets
  deriving DecidableEq, Repr

def ueOnLtmCellSwitch (kgnb : Octets) (snCounter : Nat) : LtmSnActivation :=
  ⟨snCounter, ksn kgnb (natBE 2 snCounter)⟩

@[req "REQ-33501-6.17.2-002"]
theorem cell_switch_keeps_sn_counter (kgnb : Octets) (n : Nat) :
    (ueOnLtmCellSwitch kgnb n).snCounter = n ∧
      (ueOnLtmCellSwitch kgnb n).ksn = ksn kgnb (natBE 2 n) := ⟨rfl, rfl⟩

/-- The keys of the connection with the SN. -/
structure LtmSnKeys where
  kRrcEnc : Octets
  kRrcInt : Octets
  kUpEnc : Octets
  kUpInt : Octets
  deriving DecidableEq, Repr

/-- At the cell switch the UE activates, with the SN, the ciphering and integrity keys of the
chosen algorithms derived from the K_SN. -/
def ueActivateSnKeys (s : LtmSnActivation) (ciphering integrity : UInt8) : LtmSnKeys :=
  { kRrcEnc := algKey s.ksn .rrcEnc ciphering 128, kRrcInt := algKey s.ksn .rrcInt integrity 128,
    kUpEnc := algKey s.ksn .upEnc ciphering 128, kUpInt := algKey s.ksn .upInt integrity 128 }

/-- What the UE does on an inter-MN LTM cell switch with an SN, after it derived K_SN. -/
inductive UeLtmStep where
  | sendReconfigurationCompleteToMn
  | activateKeysWithSn (keys : LtmSnKeys)
  deriving DecidableEq, Repr

/-- The UE sends the RRC Reconfiguration Complete to the MN and at that point activates with the
SN the ciphering and integrity keys of the chosen algorithms. -/
@[req "REQ-33501-6.17.2-003"]
def ueCompleteLtmSwitch (s : LtmSnActivation) (chosenCiphering chosenIntegrity : UInt8) :
    List UeLtmStep :=
  [.sendReconfigurationCompleteToMn,
   .activateKeysWithSn (ueActivateSnKeys s chosenCiphering chosenIntegrity)]

/-- The MN delivers K_SN once K_gNB is available. -/
def mnDeliverKsn (kgnb : Option Octets) (snCounter : Nat) : Option Octets :=
  kgnb.map (ksn · (natBE 2 snCounter))

@[req "REQ-33501-6.17.2-004"]
theorem ksn_delivered_when_kgnb_available (k : Octets) (n : Nat) :
    mnDeliverKsn (some k) n = some (ksn k (natBE 2 n)) ∧ mnDeliverKsn none n = none := ⟨rfl, rfl⟩

/-- The SN side of an inter-MN LTM: the K_SN it has, whether it has activated security, and
the uplink messages it holds back. -/
structure LtmSnSecurity where
  ksn : Option Octets := none
  active : Bool := false
  deferred : List Octets := []
  deriving DecidableEq, Repr

/-- The MN's K_SN reaches the SN. This alone activates nothing. -/
def snOnKsn (s : LtmSnSecurity) (k : Octets) : LtmSnSecurity := { s with ksn := some k }

/-- An uplink message is processed once security is active, and held back until then: the
new state and the messages processed now. -/
def snOnUplink (s : LtmSnSecurity) (msg : Octets) : LtmSnSecurity × List Octets :=
  if s.active then (s, [msg]) else ({ s with deferred := s.deferred ++ [msg] }, [])

/-- On SN Reconfiguration Complete or a Random Access request the SN activates security,
which needs K_SN, and processes the messages it held back. -/
def snOnActivation (s : LtmSnSecurity) : LtmSnSecurity × List Octets :=
  if s.ksn.isSome then ({ s with active := true, deferred := [] }, s.deferred) else (s, [])

/-- Without K_SN an uplink message is deferred. It stays deferred when K_SN arrives, and is
processed when security is activated. -/
@[req "REQ-33501-6.17.2-005"]
theorem sn_defers_until_activation (s : LtmSnSecurity) (msg k : Octets) (hk : s.ksn = none)
    (ha : s.active = false) :
    (snOnUplink s msg).2 = [] ∧
      (snOnActivation (snOnUplink s msg).1).2 = [] ∧
      (snOnKsn (snOnUplink s msg).1 k).deferred = s.deferred ++ [msg] ∧
      (snOnActivation (snOnKsn (snOnUplink s msg).1 k)).2 = s.deferred ++ [msg] := by
  simp [snOnUplink, snOnKsn, snOnActivation, hk, ha]

end FiveGLean.TS33501
