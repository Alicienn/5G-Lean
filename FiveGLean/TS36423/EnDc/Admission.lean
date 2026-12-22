/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36423.EnDc.Context

/-!
# The en-gNB's admission decisions (TS 36.423 clauses 8.7.4 and 8.7.6)

`handleAddition` and `handleModification` are the en-gNB's answers to `SGNB ADDITION
REQUEST` and `SGNB MODIFICATION REQUEST`: an acknowledgement with the admitted and not
admitted E-RABs, or a rejection with a cause. What the specification leaves to the
implementation (radio resources, whether to activate the SCG, tunnel endpoints, and so on)
is the parameter `SnPolicy`.
-/

namespace FiveGLean.TS36423.EnDc

open FiveGLean.TS33501 (AlgId selectAlg selectAlg_mem selectAlg_none_iff)

/-- The choices of an en-gNB that the specification leaves open, and its configuration. -/
structure SnPolicy where
  supports : Feature → Bool := fun _ => true
  /-- Configured lists of allowed algorithms, highest priority first. -/
  ciphering : List AlgId := [2, 1, 0]
  integrity : List AlgId := [2, 1]
  /-- Whether a SgNB UE X2AP ID designates an existing UE context. -/
  knownUe : Nat → Bool := fun _ => true
  /-- Radio resource admission of one E-RAB. -/
  accepts : ErabId → Bool := fun _ => true
  supportsIntegrity : Bool := true
  /-- Whether "preferred" integrity protection is performed. -/
  protectsPreferred : Bool := true
  acceptsDlForwarding : ErabId → Bool := fun _ => true
  wantsUlForwarding : ErabId → Bool := fun _ => false
  /-- Local tunnel endpoints allocated by the en-gNB. -/
  tunnel : ErabId → Tunnel := fun i => i.val
  rlcMode : ErabId → Bool := fun _ => true
  snLength : ErabId → Option Nat := fun _ => none
  /-- PDCP duplication configured at the en-gNB for the bearer. -/
  duplication : ErabId → Bool := fun _ => false
  /-- The en-gNB applies full (rather than delta) configuration. -/
  fullConfiguration : Bool := false
  configuresFastMcg : Bool := false
  releasesFastMcg : Bool := false
  activatesScg : Bool := true
  locationInformation : Option Nat := none
  directPath : Nat → Bool := fun _ => false
  /-- The en-gNB can confirm a release request. -/
  confirmsRelease : Bool := true
  /-- Release the UE after a failed SgNB initiated modification or change. -/
  releasesOnFailure : Bool := false
  /-- A conditional PSCell change has been triggered for the UE. -/
  cpcTriggered : Bool := false
  hasScgHistory : Bool := false
  qosMapping : ErabId → Option Nat := fun _ => none
  sourceForwardingIp : Option Nat := none
  /-- `SgNB to MeNB Container` carries a `CG-CandidateList`. -/
  cgCandidates : Bool := false
  coordination : Option SnCoordination := none
  /-- RLC has been re-established at the en-gNB (`RLC Status`). -/
  rlcReestablished : Bool := false
  /-- The en-gNB applied a new full or delta configuration, for example after a change of
  DU. -/
  appliedNewConfiguration : Bool := false
  /-- The en-gNB follows the split SRB requests. -/
  followsSplitSrbRequests : Bool := true
  /-- The new MCG UL configuration of an SN terminated split bearer, if it changes. -/
  mcgUlConfiguration : ErabId → Option Nat := fun _ => none
  /-- The en-gNB offers a secondary tunnel for duplication although the request had none. -/
  unsolicitedDuplication : ErabId → Bool := fun _ => false

/-! ## Security algorithms -/

/-- The ciphering algorithm: the first configured one that the UE supports, NEA0 being
supported by every UE. -/
@[req "REQ-36423-8.7.4.2-010" "REQ-36423-8.7.6.2-029"]
def cipherChoice (p : SnPolicy) (c : NrSecurityCapabilities) : Option AlgId :=
  selectAlg p.ciphering (0 :: c.encryption)

/-- The integrity algorithm: the first configured one that the UE supports. -/
def integrityChoice (p : SnPolicy) (c : NrSecurityCapabilities) : Option AlgId :=
  selectAlg p.integrity c.integrity

/-- Both algorithms, or `none` when one of the lists has no common algorithm, in which case the
procedure is rejected. -/
@[req "REQ-36423-8.7.4.4-003" "REQ-36423-8.7.4.4-004" "REQ-36423-8.7.6.4-004"
  "REQ-36423-8.7.6.4-005"]
def algorithms (p : SnPolicy) (c : NrSecurityCapabilities) : Option (AlgId × AlgId) :=
  match cipherChoice p c, integrityChoice p c with
  | some e, some i => some (e, i)
  | _, _ => none

/-- The procedure is rejected exactly when the encryption or the integrity algorithms do not
match. -/
theorem algorithms_none_iff (p : SnPolicy) (c : NrSecurityCapabilities) :
    algorithms p c = none ↔
      (∀ a ∈ p.ciphering, a ∉ (0 :: c.encryption)) ∨ (∀ a ∈ p.integrity, a ∉ c.integrity) := by
  rw [← selectAlg_none_iff, ← selectAlg_none_iff]
  unfold algorithms cipherChoice integrityChoice
  cases selectAlg p.ciphering (0 :: c.encryption) <;> cases selectAlg p.integrity c.integrity
    <;> simp

/-- The algorithms used are allowed by the en-gNB and supported by the UE. -/
theorem algorithms_sound (p : SnPolicy) (c : NrSecurityCapabilities) (e i : AlgId)
    (h : algorithms p c = some (e, i)) :
    e ∈ p.ciphering ∧ e ∈ (0 :: c.encryption) ∧ i ∈ p.integrity ∧ i ∈ c.integrity := by
  unfold algorithms cipherChoice integrityChoice at h
  cases he : selectAlg p.ciphering (0 :: c.encryption) with
  | none => simp [he] at h
  | some a =>
    cases hi : selectAlg p.integrity c.integrity with
    | none => simp [he, hi] at h
    | some b =>
      simp only [he, hi, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨(selectAlg_mem he).1, (selectAlg_mem he).2, (selectAlg_mem hi).1,
        (selectAlg_mem hi).2⟩

/-! ## One E-RAB to be added -/

/-- Whether the E-RAB ID occurs more than once among `ids`. -/
def duplicated (ids : List ErabId) (i : ErabId) : Bool := 1 < ids.count i

/-- Several items with the same E-RAB ID: the establishment of that E-RAB fails. -/
@[req "REQ-36423-8.7.4.4-001" "REQ-36423-8.7.6.4-001"]
def duplicateRefusal (ids : List ErabId) (i : ErabId) : Option Cause :=
  if duplicated ids i then some .multipleErabIdInstances else none

/-- A GBR QCI without `GBR QoS Information` fails. -/
@[req "REQ-36423-8.7.4.4-002" "REQ-36423-8.7.6.4-003"]
def qosRefusal (gbrQci gbrInfo : Bool) : Option Cause :=
  if gbrQci && !gbrInfo then some .invalidQosCombination else none

/-- "Required" integrity protection that cannot be performed fails the E-RAB. -/
@[req "REQ-36423-8.7.4.2-055" "REQ-36423-8.7.6.2-073"]
def integrityRefusal (p : SnPolicy) (s : Option Integrity) : Option Cause :=
  if s = some .required ∧ p.supportsIntegrity = false then
    some .upIntegrityProtectionNotPossible
  else none

/-- Whether user plane integrity protection is performed. -/
@[req "REQ-36423-8.7.4.2-057" "REQ-36423-8.7.6.2-075"]
def integrityPerformed (p : SnPolicy) : Option Integrity → Bool
  | some .required => p.supportsIntegrity
  | some .preferred => p.supportsIntegrity && p.protectsPreferred
  | _ => false

/-- The `Integrity Protection result` is reported for "preferred". -/
@[req "REQ-36423-8.7.4.2-056" "REQ-36423-8.7.6.2-074"]
def integrityResult (p : SnPolicy) : Option Integrity → Option Bool
  | some .preferred => some (integrityPerformed p (some .preferred))
  | _ => none

/-- Why an E-RAB to be added is not admitted, if it is not. -/
def additionRefusal (p : SnPolicy) (ids : List ErabId) (e : ErabToAdd) : Option Cause :=
  (duplicateRefusal ids e.id).or <|
  (qosRefusal e.gbrQci e.gbrInfo).or <|
  (integrityRefusal p e.security).or <|
  if p.accepts e.id then none else some .noRadioResourcesAvailable

/-- Data forwarding: the en-gNB accepts a proposed downlink forwarding with its tunnel and may
ask for uplink forwarding. -/
@[req "REQ-36423-8.7.4.2-019" "REQ-36423-8.7.4.2-020" "REQ-36423-8.7.4.2-022"
  "REQ-36423-8.7.6.2-031"]
def forwardingTunnels (p : SnPolicy) (i : ErabId) (dlProposed : Bool) :
    Option Tunnel × Option Tunnel :=
  (if dlProposed && p.acceptsDlForwarding i then some (p.tunnel i) else none,
    if p.wantsUlForwarding i then some (p.tunnel i) else none)

/-- The X2-U and S1-U addresses of a bearer whose PDCP entity is at the en-gNB: the S1 UL
tunnel of the request is used towards the S-GW, and the MeNB DL tunnel at MCG (if any) for
DL PDCP PDUs. -/
@[req "REQ-36423-8.7.4.2-023" "REQ-36423-8.7.4.2-025" "REQ-36423-8.7.6.2-042"
  "REQ-36423-8.7.6.2-044"]
def usedAddresses (e : ErabToAdd) : Option Tunnel × Option Tunnel :=
  (e.s1UlTunnel, if e.config.mcgResources then e.meNbDlAtMcg else none)

/-- What the acknowledgement must report for a bearer whose PDCP entity is at the en-gNB: the
SgNB UL tunnel at PDCP, the S1 DL tunnel at the SgNB and the RLC mode. -/
@[req "REQ-36423-8.7.4.2-026" "REQ-36423-8.7.4.2-027" "REQ-36423-8.7.4.2-028"
  "REQ-36423-8.7.6.2-035"]
def snTerminatedInfo (p : SnPolicy) (i : ErabId) :
    Option Tunnel × Option Tunnel × Option Bool × Option Nat :=
  (some (p.tunnel i), some (p.tunnel i), some (p.rlcMode i), p.snLength i)

/-- PDCP duplication for an MN terminated bearer: the SgNB DL tunnel at SCG and the LCID are
given only when the request has the secondary MeNB tunnel and duplication activation and
duplication is configured. -/
@[req "REQ-36423-8.7.4.2-038" "REQ-36423-8.7.6.2-058"]
def duplicationInfo (p : SnPolicy) (e : ErabToAdd) : Option (Tunnel × Nat) :=
  if !e.config.pdcpAtSgNB && (e.secondaryMeNbUl.isSome && p.duplication e.id ||
      p.unsolicitedDuplication e.id) then
    some (p.tunnel e.id, e.id.val)
  else none

/-- Header compression hints: no IP header compression for "non IP" bearers, and the Ethernet
type is taken into account. -/
@[req "REQ-36423-8.7.4.2-029" "REQ-36423-8.7.4.2-030" "REQ-36423-8.7.6.2-036"
  "REQ-36423-8.7.6.2-037"]
def compression (p : SnPolicy) (nonIp ethernet : Bool) : Bool × Bool :=
  (!(nonIp && p.supports .headerCompressionHint),
    ethernet && p.supports .headerCompressionHint)

/-- The `E-RABs Admitted To Be Added` item of an admitted E-RAB. It carries the same
`EN-DC Resource Configuration` as the request. -/
@[req "REQ-36423-8.7.4.2-018" "REQ-36423-8.7.6.2-028"]
def admittedItem (p : SnPolicy) (e : ErabToAdd) : ErabAdmitted :=
  let sn := if e.config.pdcpAtSgNB then snTerminatedInfo p e.id else (none, none, none, none)
  let used := if e.config.pdcpAtSgNB then usedAddresses e else (none, none)
  let fwd := if e.config.pdcpAtSgNB then forwardingTunnels p e.id e.dlForwarding else (none, none)
  { id := e.id
    config := e.config
    integrityResult := integrityResult p e.security
    integrityPerformed := integrityPerformed p e.security
    ipHeaderCompression := (compression p e.nonIp e.ethernet).1
    ethernetHeaderCompression := (compression p e.nonIp e.ethernet).2
    dlForwardingTunnel := fwd.1
    ulForwardingTunnel := fwd.2
    sgNbUlAtPdcp := sn.1
    s1DlAtSgNB := sn.2.1
    rlcMode := sn.2.2.1
    pdcpSnLength := sn.2.2.2
    secondarySgNbDl := duplicationInfo p e
    qosMapping := if e.config.pdcpAtSgNB then p.qosMapping e.id else none
    usedS1Ul := used.1
    usedDlX2U := used.2 }

/-! ## The lists of the acknowledgement -/

/-- The admitted E-RABs among those to be added; `ids` are all the E-RAB IDs of the request
against which duplicates are counted. -/
@[req "REQ-36423-8.7.4.2-015" "REQ-36423-8.7.4.2-016" "REQ-36423-8.7.6.2-026"]
def admittedList (p : SnPolicy) (ids : List ErabId) (es : List ErabToAdd) : List ErabAdmitted :=
  (es.filter fun e => (additionRefusal p ids e).isNone).map (admittedItem p)

/-- The E-RABs that are not admitted, each with its cause; an E-RAB ID is listed once. -/
@[req "REQ-36423-8.7.4.2-017" "REQ-36423-8.7.6.2-027"]
def notAdmittedList (p : SnPolicy) (ids : List ErabId) (es : List ErabToAdd) :
    List ErabNotAdmitted :=
  (es.filterMap fun e => (additionRefusal p ids e).map (⟨e.id, ·⟩)).eraseDups

/-- Every E-RAB of the request is reported, either admitted or not admitted. -/
@[req "REQ-36423-8.7.4.2-015"]
theorem reported (p : SnPolicy) (ids : List ErabId) (es : List ErabToAdd) (e : ErabToAdd)
    (he : e ∈ es) :
    e.id ∈ (admittedList p ids es).map (·.id) ∨
      e.id ∈ (notAdmittedList p ids es).map (·.id) := by
  cases h : additionRefusal p ids e with
  | none =>
    refine Or.inl (List.mem_map.mpr ⟨admittedItem p e, ?_, rfl⟩)
    exact List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, by simp [h]⟩, rfl⟩
  | some c =>
    refine Or.inr (List.mem_map.mpr ⟨⟨e.id, c⟩, ?_, rfl⟩)
    exact List.mem_eraseDups.mpr (List.mem_filterMap.mpr ⟨e, he, by simp [h]⟩)

/-- Two different items with the same ID make that ID duplicated. -/
theorem duplicated_of_two (es : List ErabToAdd) (a b : ErabToAdd) (ha : a ∈ es) (hb : b ∈ es)
    (hne : a ≠ b) (hid : a.id = b.id) : duplicated (es.map (·.id)) a.id = true := by
  induction es with
  | nil => simp at ha
  | cons x xs ih =>
    unfold duplicated at ih ⊢
    simp only [decide_eq_true_eq] at ih ⊢
    rw [List.map_cons, List.count_cons]
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact absurd rfl hne
      · have : 0 < (xs.map (·.id)).count a.id :=
          List.count_pos_iff.mpr (List.mem_map.mpr ⟨b, hb', hid.symm⟩)
        simp only [beq_self_eq_true, ite_true]
        omega
    · rcases List.mem_cons.mp hb with rfl | hb'
      · have : 0 < (xs.map (·.id)).count a.id :=
          List.count_pos_iff.mpr (List.mem_map.mpr ⟨a, ha', rfl⟩)
        simp only [show (b.id == a.id) = true by simp [hid], ite_true]
        omega
      · have := ih ha' hb'
        omega

/-- No E-RAB ID is reported both as admitted and as not admitted. -/
theorem admitted_disjoint (p : SnPolicy) (es : List ErabToAdd) (i : ErabId)
    (ha : i ∈ (admittedList p (es.map (·.id)) es).map (·.id)) :
    i ∉ (notAdmittedList p (es.map (·.id)) es).map (·.id) := by
  intro hn
  obtain ⟨x, hx, hxi⟩ := List.mem_map.mp ha
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  obtain ⟨he, hok⟩ := List.mem_filter.mp he
  obtain ⟨y, hy, hyi⟩ := List.mem_map.mp hn
  obtain ⟨f, hf, hfy⟩ := List.mem_filterMap.mp (List.mem_eraseDups.mp hy)
  cases hrf : additionRefusal p (es.map (·.id)) f with
  | none => simp [hrf] at hfy
  | some c =>
    simp only [hrf, Option.map_some, Option.some.injEq] at hfy
    subst hfy
    have hei : e.id = i := hxi
    have hfi : f.id = i := hyi
    by_cases hef : e = f
    · subst hef
      simp [hrf] at hok
    · have hd := duplicated_of_two es e f he hf hef (hei.trans hfi.symm)
      simp [additionRefusal, duplicateRefusal, hd] at hok

/-- An admitted bearer has the requested `EN-DC Resource Configuration`. -/
theorem admitted_config (p : SnPolicy) (ids : List ErabId) (es : List ErabToAdd)
    (a : ErabAdmitted) (ha : a ∈ admittedList p ids es) :
    ∃ e ∈ es, a.id = e.id ∧ a.config = e.config := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
  exact ⟨e, (List.mem_filter.mp he).1, rfl, rfl⟩

/-- A bearer that requires integrity protection is admitted only if it is protected. -/
theorem admitted_required_integrity (p : SnPolicy) (ids : List ErabId) (e : ErabToAdd)
    (h : additionRefusal p ids e = none) (hr : e.security = some .required) :
    (admittedItem p e).integrityPerformed = true := by
  cases hs : p.supportsIntegrity with
  | true => simp [admittedItem, hr, integrityPerformed, hs]
  | false =>
    have : integrityRefusal p e.security = some .upIntegrityProtectionNotPossible := by
      simp [integrityRefusal, hr, hs]
    simp [additionRefusal, this] at h

/-! ## `SGNB ADDITION REQUEST` -/

/-- The `SGNB ADDITION REQUEST`. -/
structure AdditionRequest where
  erabs : List ErabToAdd
  capabilities : NrSecurityCapabilities
  ies : ContextIes := {}
  sgnbUeId : Option Nat := none
  /-- `SGNB Addition Trigger Indication` is included. -/
  triggerIndication : Bool := false
  requestedFastMcg : Bool := false
  /-- `SCG Activation Request`: `some true` is "Activate SCG". -/
  scgActivation : Option Bool := none
  sourceNodeId : Option Nat := none
  locationReportingPscell : Bool := false
  deriving DecidableEq, Repr

/-- The request is for a conditional configuration (conditional handover or CPAC): it does
not start `TDCoverall`. -/
def AdditionRequest.conditional (r : AdditionRequest) : Bool :=
  r.ies.choInformation.isSome || r.ies.cpacRequest.isSome

/-- The `SGNB ADDITION REQUEST ACKNOWLEDGE`. -/
structure AdditionAck where
  admitted : List ErabAdmitted
  notAdmitted : List ErabNotAdmitted
  ciphering : AlgId
  integrity : AlgId
  /-- `RRC config indication`: `some true` is full configuration. -/
  rrcConfigIndication : Option Bool := none
  availableFastMcg : Bool := false
  /-- `SCG Activation Status`: `some true` is "SCG activated". -/
  scgActivationStatus : Option Bool := none
  locationInformation : Option Nat := none
  directForwardingAvailable : Bool := false
  cpacAcknowledge : Bool := false
  /-- `Source DL Forwarding IP Address`. -/
  sourceForwardingIp : Option Nat := none
  cgCandidateList : Bool := false
  coordination : Option SnCoordination := none
  deriving DecidableEq, Repr

/-- `RRC config indication` answers an addition trigger indication. -/
@[req "REQ-36423-8.7.4.2-037"]
def configIndication (p : SnPolicy) (trigger : Bool) : Option Bool :=
  if trigger then some p.fullConfiguration else none

/-- Fast MCG link recovery via SRB3 is reported available when requested and configured. -/
@[req "REQ-36423-8.7.4.2-049" "REQ-36423-8.7.6.2-056"]
def fastMcgAvailable (p : SnPolicy) (requested : Bool) : Bool :=
  requested && p.configuresFastMcg && p.supports .fastMcgRecovery

/-- The `SCG Activation Status` is included when an activation or deactivation is requested,
and is "SCG activated" when activation is requested and done. -/
@[req "REQ-36423-8.7.4.2-058" "REQ-36423-8.7.4.2-059" "REQ-36423-8.7.6.2-081"]
def activationStatus (p : SnPolicy) (request : Option Bool) : Option Bool :=
  if p.supports .scgActivation then request.map (fun a => a && p.activatesScg) else none

/-- The location of the UE is reported when the reporting is requested and available. -/
@[req "REQ-36423-8.7.4.2-040" "REQ-36423-8.7.4.2-041" "REQ-36423-8.7.6.2-064"
  "REQ-36423-8.7.6.2-065"]
def locationReport (p : SnPolicy) (requested : Bool) : Option Nat :=
  if requested then p.locationInformation else none

/-- Direct data forwarding path availability with the source NG-RAN node. -/
@[req "REQ-36423-8.7.4.2-054"]
def directForwarding (p : SnPolicy) (source : Option Nat) : Bool :=
  p.supports .directForwarding && source.any p.directPath

/-- A CPAC request is acknowledged if supported. -/
@[req "REQ-36423-8.7.4.2-069" "REQ-36423-8.7.6.2-084"]
def cpacAcknowledged (p : SnPolicy) (request : Option Nat) : Bool :=
  p.supports .cpac && request.isSome

/-- Why the whole addition is rejected: an unknown SgNB UE X2AP ID. -/
@[req "REQ-36423-8.7.4.4-005"]
def unknownUe (p : SnPolicy) (id : Option Nat) : Bool := id.any (fun i => !p.knownUe i)

/-- The acknowledgement of an accepted request with algorithms `algs`. -/
def additionAck (p : SnPolicy) (r : AdditionRequest) (algs : AlgId × AlgId) : AdditionAck :=
  let ids := r.erabs.map (·.id)
  { admitted := admittedList p ids r.erabs
    notAdmitted := notAdmittedList p ids r.erabs
    ciphering := algs.1
    integrity := algs.2
    rrcConfigIndication := configIndication p r.triggerIndication
    availableFastMcg := fastMcgAvailable p r.requestedFastMcg
    scgActivationStatus := activationStatus p r.scgActivation
    locationInformation := locationReport p r.locationReportingPscell
    directForwardingAvailable := directForwarding p r.sourceNodeId
    cpacAcknowledge := cpacAcknowledged p r.ies.cpacRequest
    sourceForwardingIp := p.sourceForwardingIp
    cgCandidateList := p.cgCandidates
    coordination := p.coordination }

/-- The en-gNB's answer to an addition request: an acknowledgement when at least one E-RAB
is admitted, otherwise a `SGNB ADDITION REQUEST REJECT` with a cause. -/
def handleAddition (p : SnPolicy) (r : AdditionRequest) : Except Cause AdditionAck :=
  if unknownUe p r.sgnbUeId then .error .unknownPairOfUeX2apId
  else match algorithms p r.capabilities with
    | none => .error .encryptionAndOrIntegrityProtectionAlgorithmsNotSupported
    | some algs =>
      let a := additionAck p r algs
      if a.admitted.isEmpty then
        .error ((a.notAdmitted.head?.map (·.cause)).getD .noRadioResourcesAvailable)
      else .ok a

/-- An acknowledgement admits at least one E-RAB. -/
theorem handleAddition_admits (p : SnPolicy) (r : AdditionRequest) (a : AdditionAck)
    (h : handleAddition p r = .ok a) : a.admitted ≠ [] := by
  unfold handleAddition at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i algs _
      cases he : (additionAck p r algs).admitted.isEmpty with
      | true => simp [he] at h
      | false =>
        simp only [he, Bool.false_eq_true, ite_false, Except.ok.injEq] at h
        subst h
        simpa using he

/-- An acknowledged request names no unknown UE context. -/
theorem handleAddition_known (p : SnPolicy) (r : AdditionRequest) (a : AdditionAck)
    (h : handleAddition p r = .ok a) (i : Nat) (hi : r.sgnbUeId = some i) : p.knownUe i = true := by
  unfold handleAddition at h
  split at h
  · cases h
  · rename_i hu
    simpa [unknownUe, hi] using hu

end FiveGLean.TS36423.EnDc
