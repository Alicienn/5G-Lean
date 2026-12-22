/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33501.AlgSelection
import FiveGLean.TS36423.EnDc.Context

/-!
# LTE dual connectivity: admission at the SeNB (TS 36.423 clauses 8.6.1 and 8.6.3)

`SENB ADDITION REQUEST` and `SENB MODIFICATION REQUEST` at the secondary eNB: which E-RABs are
admitted and when the request is rejected. A bearer is an SCG bearer or a split bearer.
-/

namespace FiveGLean.TS36423.SeNB

open FiveGLean.TS36423.EnDc (ErabId Tunnel newer)
open FiveGLean.TS33501 (AlgId selectAlg)

/-- Why an E-RAB or a whole request is not admitted. -/
inductive Reason where
  | multipleErabIdInstances
  | invalidQosCombination
  | bothCorrelationIds
  | noRadioResources
  | noCommonCiphering
  | csgMembershipMissing
  | unknownSenbUeId
  | rrcContextIncomplete
  deriving DecidableEq, Repr

/-- One requested E-RAB. -/
structure ScgErab where
  id : ErabId
  splitBearer : Bool := false
  gbrQci : Bool := false
  gbrInfo : Bool := false
  correlationId : Option Nat := none
  siptoCorrelationId : Option Nat := none
  nonIp : Bool := false
  ethernet : Bool := false
  dlForwarding : Bool := false
  sourceDlForwardingIp : Option Nat := none
  deriving DecidableEq, Repr

/-- `SENB ADDITION REQUEST`. -/
structure AdditionRequest where
  erabs : List ScgErab
  ciphering : List AlgId
  securityKey : Nat
  csgMembership : Bool := false
  senbUeId : Option Nat := none
  servingPlmn : Option Nat := none
  expectedUeBehaviour : Option Nat := none
  deriving DecidableEq, Repr

/-- The SeNB's choices and configuration. -/
structure SenbPolicy where
  /-- Allowed ciphering algorithms by priority. -/
  ciphering : List AlgId
  admits : ScgErab → Bool := fun _ => true
  /-- The served SCell is hybrid. -/
  hybridCell : Bool := false
  knownUe : Nat → Bool := fun _ => false
  supportsHeaderOption : Bool := true
  supportsSourceIp : Bool := true
  supportsStorage : Bool := true
  tunnel : ErabId → Tunnel := fun i => i.val
  ulForwarding : ErabId → Option Tunnel := fun _ => none

/-- The ciphering algorithm: EEA0 is supported by every UE. -/
@[req "REQ-36423-8.6.1.2-008" "REQ-36423-8.6.1.4-003" "REQ-36423-8.6.3.2-011"
  "REQ-36423-8.6.3.4-004"]
def cipherChoice (p : SenbPolicy) (ue : List AlgId) : Option AlgId :=
  selectAlg p.ciphering (0 :: ue)

/-- What the SeNB configures for an admitted E-RAB. -/
structure Admitted where
  id : ErabId
  headerCompression : Bool
  ethernetCompression : Bool
  lipa : Option Nat
  sipto : Option Nat
  dlForwardingTunnel : Option Tunnel
  ulForwardingTunnel : Option Tunnel
  sourceIp : Option Nat
  deriving DecidableEq, Repr

/-- Admission of one E-RAB of a request with E-RAB IDs `ids`. -/
@[req "REQ-36423-8.6.1.4-001" "REQ-36423-8.6.1.4-002" "REQ-36423-8.6.1.4-006"
  "REQ-36423-8.6.1.2-002"]
def admitErab (p : SenbPolicy) (ids : List ErabId) (e : ScgErab) : Except Reason Admitted :=
  if 1 < ids.count e.id then .error .multipleErabIdInstances
  else if e.gbrQci && !e.gbrInfo then .error .invalidQosCombination
  else if e.correlationId.isSome && e.siptoCorrelationId.isSome then
    .error .bothCorrelationIds
  else if p.admits e then
    .ok { id := e.id
          headerCompression := !(e.nonIp && p.supportsHeaderOption)
          ethernetCompression := e.ethernet && p.supportsHeaderOption
          lipa := e.correlationId
          sipto := e.siptoCorrelationId
          dlForwardingTunnel := if e.dlForwarding then some (p.tunnel e.id) else none
          ulForwardingTunnel := p.ulForwarding e.id
          sourceIp := if p.supportsSourceIp then e.sourceDlForwardingIp else none }
  else .error .noRadioResources

/-- The options of an admitted E-RAB: header compression, LIPA and SIPTO correlation, the source
forwarding address. -/
@[req "REQ-36423-8.6.1.2-013" "REQ-36423-8.6.1.2-014" "REQ-36423-8.6.1.2-015"
  "REQ-36423-8.6.1.2-016"]
theorem admitErab_options (p : SenbPolicy) (ids : List ErabId) (e : ScgErab) (a : Admitted)
    (h : admitErab p ids e = .ok a) :
    a.id = e.id ∧ a.lipa = e.correlationId ∧ a.sipto = e.siptoCorrelationId ∧
      a.headerCompression = !(e.nonIp && p.supportsHeaderOption) ∧
      a.ethernetCompression = (e.ethernet && p.supportsHeaderOption) := by
  unfold admitErab at h
  repeat' split at h
  all_goals first
    | (cases h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩)
    | cases h

/-- Downlink forwarding is accepted only where the MeNB proposes it, and an uplink tunnel asks
for uplink forwarding; the source address is kept when supported. -/
@[req "REQ-36423-8.6.1.2-009" "REQ-36423-8.6.1.2-010" "REQ-36423-8.6.1.2-012"
  "REQ-36423-8.6.1.2-021"]
theorem admitErab_forwarding (p : SenbPolicy) (ids : List ErabId) (e : ScgErab) (a : Admitted)
    (h : admitErab p ids e = .ok a) :
    a.dlForwardingTunnel.isSome = e.dlForwarding ∧ a.ulForwardingTunnel = p.ulForwarding e.id ∧
      a.sourceIp = (if p.supportsSourceIp then e.sourceDlForwardingIp else none) := by
  unfold admitErab at h
  repeat' split at h
  all_goals first
    | cases h
    | skip
  all_goals simp_all

/-- The admitted and the not admitted E-RABs. -/
@[req "REQ-36423-8.6.1.2-006" "REQ-36423-8.6.1.2-007" "REQ-36423-8.6.3.2-009"
  "REQ-36423-8.6.3.2-010"]
def split (p : SenbPolicy) (erabs : List ScgErab) : List Admitted × List (ErabId × Reason) :=
  let ids := erabs.map (·.id)
  (erabs.filterMap (fun e => (admitErab p ids e).toOption),
   (erabs.filterMap (fun e => match admitErab p ids e with
    | .ok _ => none
    | .error r => some (e.id, r))).eraseDups)

/-- Every requested E-RAB is reported. -/
@[req "REQ-36423-8.6.1.2-005"]
theorem split_reported (p : SenbPolicy) (erabs : List ScgErab) (e : ScgErab) (h : e ∈ erabs) :
    (∃ a ∈ (split p erabs).1, a.id = e.id) ∨ (∃ x ∈ (split p erabs).2, x.1 = e.id) := by
  cases hr : admitErab p (erabs.map (·.id)) e with
  | ok a =>
    left
    exact ⟨a, List.mem_filterMap.mpr ⟨e, h, by simp [hr, Except.toOption]⟩,
      (admitErab_options p _ e a hr).1⟩
  | error r =>
    right
    exact ⟨(e.id, r), List.mem_eraseDups.mpr (List.mem_filterMap.mpr ⟨e, h, by simp [hr]⟩), rfl⟩

/-- `SENB ADDITION REQUEST ACKNOWLEDGE`. -/
structure AdditionAck where
  admitted : List Admitted
  notAdmitted : List (ErabId × Reason)
  algorithm : AlgId
  deriving DecidableEq, Repr

/-- The reason for which a whole addition is rejected. -/
@[req "REQ-36423-8.6.1.4-004" "REQ-36423-8.6.1.4-005"]
def additionRejection (p : SenbPolicy) (r : AdditionRequest) : Option Reason :=
  if p.hybridCell && !r.csgMembership then some .csgMembershipMissing
  else if r.senbUeId.any (fun i => !p.knownUe i) then some .unknownSenbUeId
  else if (cipherChoice p r.ciphering).isNone then some .noCommonCiphering
  else none

/-- The SeNB's handling of an addition request. -/
def handleAddition (p : SenbPolicy) (r : AdditionRequest) : Except Reason AdditionAck :=
  match additionRejection p r, cipherChoice p r.ciphering with
  | some x, _ => .error x
  | none, none => .error .noCommonCiphering
  | none, some a =>
    .ok { admitted := (split p r.erabs).1, notAdmitted := (split p r.erabs).2, algorithm := a }

/-- A hybrid cell without CSG membership rejects, as does an unknown SeNB UE ID. -/
theorem handleAddition_hybrid (p : SenbPolicy) (r : AdditionRequest) (h : p.hybridCell = true)
    (hc : r.csgMembership = false) : handleAddition p r = .error .csgMembershipMissing := by
  simp [handleAddition, additionRejection, h, hc]

/-- What the SeNB stores when supported, and the serving PLMN it may use. -/
@[req "REQ-36423-8.6.1.2-003" "REQ-36423-8.6.1.2-004" "REQ-36423-8.6.1.2-019"
  "REQ-36423-8.6.1.2-017"]
def storedInfo (p : SenbPolicy) (r : AdditionRequest) : Option Nat × Option Nat × Option Nat :=
  (r.servingPlmn, if p.supportsStorage then r.expectedUeBehaviour else none,
    if p.supportsStorage then r.senbUeId else none)

/-! ## Modification -/

/-- The SeNB UE context. -/
structure SenbContext where
  ambr : Option Nat := none
  erabs : List ErabId := []
  s1UlAddress : ErabId → Option Tunnel := fun _ => none
  x2UlAddress : ErabId → Option Tunnel := fun _ => none
  sourceIp : Option Nat := none

/-- An E-RAB to be modified. -/
structure ModifiedErab where
  id : ErabId
  splitBearer : Bool := false
  s1Ul : Option Tunnel := none
  menbX2Ul : Option Tunnel := none
  qos : Option Nat := none
  gbrQci : Bool := false
  gbrInfo : Bool := false
  deriving DecidableEq, Repr

/-- `SENB MODIFICATION REQUEST`. -/
structure ModificationRequest where
  toAdd : List ScgErab := []
  toModify : List ModifiedErab := []
  toRelease : List ErabId := []
  ambr : Option Nat := none
  ciphering : Option (List AlgId) := none
  containerComplete : Bool := true
  sourceDlForwardingIp : Option Nat := none
  deriving DecidableEq, Repr

/-- The action on an E-RAB is refused when its ID occurs twice among the additions and
modifications, or when a GBR bearer has no GBR information. -/
@[req "REQ-36423-8.6.3.4-001" "REQ-36423-8.6.3.4-003" "REQ-36423-8.6.3.4-006"]
def modificationRefusal (r : ModificationRequest) (m : ModifiedErab) : Option Reason :=
  if 1 < (r.toAdd.map (·.id) ++ r.toModify.map (·.id)).count m.id then
    some .multipleErabIdInstances
  else if m.gbrQci && !m.gbrInfo then some .invalidQosCombination
  else none

/-- Duplicates in the release list are released once. -/
@[req "REQ-36423-8.6.3.4-002"]
def releaseList (l : List ErabId) : List ErabId := l.eraseDups

/-- The new addresses of a modified E-RAB: S1 uplink for an SCG bearer, X2 uplink for a split
bearer; the AMBR replaces the previous one. -/
@[req "REQ-36423-8.6.3.2-004" "REQ-36423-8.6.3.2-005" "REQ-36423-8.6.3.2-023"
  "REQ-36423-8.6.3.2-024"]
def applyModification (s : SenbContext) (r : ModificationRequest) : SenbContext :=
  { s with
    ambr := newer r.ambr s.ambr
    s1UlAddress := fun i =>
      match r.toModify.find? (fun m => m.id == i && !m.splitBearer) with
      | some m => newer m.s1Ul (s.s1UlAddress i)
      | none => s.s1UlAddress i
    x2UlAddress := fun i =>
      match r.toModify.find? (fun m => m.id == i && m.splitBearer) with
      | some m => newer m.menbX2Ul (s.x2UlAddress i)
      | none => s.x2UlAddress i }

theorem applyModification_ambr (s : SenbContext) (r : ModificationRequest) (v : Nat)
    (h : r.ambr = some v) : (applyModification s r).ambr = some v := by
  simp [applyModification, newer, h]

/-- The downlink tunnel the SeNB may give for a modified E-RAB: S1 for SCG, X2 for split. -/
@[req "REQ-36423-8.6.3.2-025" "REQ-36423-8.6.3.2-026" "REQ-36423-8.6.3.2-022"]
def modifiedDlTunnel (p : SenbPolicy) (m : ModifiedErab) : Bool × Tunnel :=
  (m.splitBearer, p.tunnel m.id)

/-- A modification is rejected when the container lacks information, there is no common
algorithm, or nothing is admitted. -/
@[req "REQ-36423-8.6.3.3-001" "REQ-36423-8.6.3.3-002" "REQ-36423-8.6.3.3-003"
  "REQ-36423-8.6.3.2-008"]
def modificationRejection (p : SenbPolicy) (r : ModificationRequest) : Option Reason :=
  if !r.containerComplete then some .rrcContextIncomplete
  else if r.ciphering.any (fun c => (cipherChoice p c).isNone) then some .noCommonCiphering
  else if (split p r.toAdd).1.isEmpty && r.toRelease.isEmpty &&
      r.toModify.all (fun m => (modificationRefusal r m).isSome) && r.ambr.isNone then
    some .noRadioResources
  else none

/-- A container without the required information rejects the request. -/
theorem modificationRejection_container (p : SenbPolicy) (r : ModificationRequest)
    (h : r.containerComplete = false) :
    modificationRejection p r = some .rrcContextIncomplete := by
  simp [modificationRejection, h]

/-- Release of a LIPA bearer also asks the collocated L-GW to release the PDN connection. -/
@[req "REQ-36423-8.6.3.2-030"]
def releaseLipaPdn (lipaLgw : Bool) (released : List ErabId) (lipa : ErabId → Bool) : Bool :=
  lipaLgw && released.any lipa

/-- Forwarding tunnels given for released E-RABs, and whether the SCG Change Indication asks
for respective behaviour. -/
@[req "REQ-36423-8.6.3.2-012" "REQ-36423-8.6.3.2-014" "REQ-36423-8.6.3.2-021"
  "REQ-36423-8.6.3.2-027"]
def releaseForwarding (dl ul : Option Tunnel) (scgBearer : Bool) :
    Option Tunnel × Option Tunnel :=
  (dl, if scgBearer then ul else none)

end FiveGLean.TS36423.SeNB
