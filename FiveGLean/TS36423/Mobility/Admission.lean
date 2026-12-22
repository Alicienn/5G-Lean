/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36423.EnDc.Types

/-!
# X2 handover preparation at the target eNB (TS 36.423 clause 8.2.1)

Admission of a `HANDOVER REQUEST`: which E-RABs are admitted, and when the whole procedure is
answered with `HANDOVER PREPARATION FAILURE`. Radio resource admission is a policy.
-/

namespace FiveGLean.TS36423.Mobility

open FiveGLean.TS36423.EnDc (ErabId Tunnel Integrity)
open FiveGLean.TS33501 (AlgId UeSecurityCapabilities selectAlg selectAlg_none_iff)

/-- Why an E-RAB is not admitted, or why the preparation fails. -/
inductive Reason where
  | multipleErabIdInstances
  | invalidQosCombination
  | integrityProtectionNotPossible
  | noRadioResources
  | rrcContextIncomplete
  | noCommonAlgorithms
  | plmnUnknown
  | plmnNotSupported
  | csgMembershipMissing
  | csgSourceMissing
  | csgMismatch
  | choNotPrepared
  | noNonGbrErab
  deriving DecidableEq, Repr

/-- One entry of `E-RABs To Be Setup List`. -/
structure HoErab where
  id : ErabId
  /-- The QCI is that of a GBR bearer. -/
  gbrQci : Bool := false
  /-- The `GBR QoS Information` IE is present. -/
  gbrInfo : Bool := false
  /-- The `Security Indication`, `none` when absent. -/
  integrity : Option Integrity := none
  /-- `Bearer Type` set to "non IP". -/
  nonIp : Bool := false
  /-- `Ethernet Type` set to "True". -/
  ethernet : Bool := false
  /-- The `DL Forwarding` IE: the source proposes forwarding of downlink data. -/
  dlForwarding : Bool := false
  /-- `DAPS Request Information`. -/
  daps : Bool := false
  deriving DecidableEq, Repr

/-- `Conditional Handover Information Request`. -/
structure ChoRequest where
  /-- `New eNB UE X2AP ID`: identifies an existing prepared conditional handover. -/
  newEnbUeId : Option Nat := none
  /-- `CHO trigger` set to "CHO-replace". -/
  replace : Bool := false
  arrivalProbability : Option Nat := none
  timeInformation : Option Nat := none
  deriving DecidableEq, Repr

/-- The parts of `HANDOVER REQUEST` that admission reads. -/
structure HandoverRequest where
  targetCell : Nat
  erabs : List HoErab
  capabilities : UeSecurityCapabilities
  /-- The serving PLMN of the `Handover Restriction List`, when the list is included. -/
  restrictedPlmn : Option Nat := none
  csgMembership : Bool := false
  sourceCsg : Option Nat := none
  /-- The RRC Context includes the information TS 36.331 requires. -/
  rrcContextComplete : Bool := true
  cho : Option ChoRequest := none
  deriving DecidableEq, Repr

/-- The target cell. -/
structure TargetCell where
  plmns : List Nat := []
  csg : Option Nat := none
  hybrid : Bool := false
  deriving DecidableEq, Repr

/-- Implementation choices and capabilities of the target eNB. -/
structure TargetPolicy where
  /-- Allowed ciphering and integrity algorithms, by priority. -/
  ciphering : List AlgId
  integrity : List AlgId
  supportsUpIntegrity : Bool := true
  protectsPreferred : Bool := true
  /-- Radio resource admission of one E-RAB, following its ARP. -/
  admits : HoErab → Bool := fun _ => true
  /-- The PLMN can be determined without a restriction list. -/
  plmnKnownOtherwise : Bool := true
  supportsEthernet : Bool := true
  dlTunnel : ErabId → Tunnel := fun i => i.val
  ulTunnel : ErabId → Option Tunnel := fun _ => none

/-- Ciphering algorithm: EEA0 is supported by all UEs. -/
@[req "REQ-36423-8.2.1.4-003"]
def cipherChoice (p : TargetPolicy) (c : UeSecurityCapabilities) : Option AlgId :=
  selectAlg p.ciphering (0 :: c.ciphering)

/-- Integrity algorithm: EIA0 is supported by all UEs; a UE that only declares EIA0 gets it
when it is allowed. -/
@[req "REQ-36423-8.2.1.4-004" "REQ-36423-8.2.1.2-031" "REQ-36423-8.2.1.2-010"]
def integrityChoice (p : TargetPolicy) (c : UeSecurityCapabilities) : Option AlgId :=
  selectAlg p.integrity (0 :: c.integrity)

/-- No algorithm of one kind is common to the UE and the target. -/
def noAlgorithms (p : TargetPolicy) (c : UeSecurityCapabilities) : Bool :=
  (cipherChoice p c).isNone || (integrityChoice p c).isNone

theorem noAlgorithms_iff (p : TargetPolicy) (c : UeSecurityCapabilities) :
    noAlgorithms p c = true ↔
      (∀ a ∈ p.ciphering, a ∉ (0 :: c.ciphering)) ∨
        (∀ a ∈ p.integrity, a ∉ (0 :: c.integrity)) := by
  simp only [noAlgorithms, cipherChoice, integrityChoice, Bool.or_eq_true,
    Option.isNone_iff_eq_none, selectAlg_none_iff]

/-- Whether the UE declares EIA7, the user plane integrity capability of EPS. -/
def declaresUpIntegrity (c : UeSecurityCapabilities) : Bool := c.integrity.contains 7

/-- The user plane integrity protection decision for one E-RAB, when the UE declares EIA7:
"required" must be performed or the E-RAB rejected, "preferred" should be, "not needed" must
not be. -/
@[req "REQ-36423-8.2.1.2-067" "REQ-36423-8.2.1.2-068" "REQ-36423-8.2.1.2-069"]
def upIntegrity (p : TargetPolicy) (c : UeSecurityCapabilities) (i : Option Integrity) :
    Except Reason Bool :=
  if declaresUpIntegrity c then
    match i with
    | some .required =>
      if p.supportsUpIntegrity then .ok true else .error .integrityProtectionNotPossible
    | some .preferred => .ok (p.supportsUpIntegrity && p.protectsPreferred)
    | some .notNeeded => .ok false
    | none => .ok false
  else .ok false

/-- An admitted E-RAB with what the target configured for it. -/
structure AdmittedErab where
  id : ErabId
  upIntegrity : Bool
  headerCompression : Bool
  ethernetCompression : Bool
  /-- Accepts the proposed downlink forwarding. -/
  dlTunnel : Option Tunnel
  /-- Requests uplink forwarding. -/
  ulTunnel : Option Tunnel
  daps : Bool
  deriving DecidableEq, Repr

/-- The E-RAB ID occurs more than once in the request. -/
def duplicated (ids : List ErabId) (i : ErabId) : Bool := 1 < ids.count i

/-- Admission of one E-RAB of a request whose E-RAB IDs are `ids`. -/
@[req "REQ-36423-8.2.1.4-001" "REQ-36423-8.2.1.4-002" "REQ-36423-8.2.1.2-004"]
def admitErab (p : TargetPolicy) (c : UeSecurityCapabilities) (ids : List ErabId)
    (e : HoErab) : Except Reason AdmittedErab :=
  if duplicated ids e.id then .error .multipleErabIdInstances
  else if e.gbrQci && !e.gbrInfo then .error .invalidQosCombination
  else match upIntegrity p c e.integrity with
    | .error r => .error r
    | .ok protect =>
      if p.admits e then
        .ok { id := e.id
              upIntegrity := protect
              headerCompression := !e.nonIp
              ethernetCompression := e.ethernet && p.supportsEthernet
              dlTunnel := if e.dlForwarding then some (p.dlTunnel e.id) else none
              ulTunnel := p.ulTunnel e.id
              daps := e.daps }
      else .error .noRadioResources

/-- A non IP bearer gets no IP header compression, an Ethernet one is taken into account, and a
DAPS request is answered for that E-RAB. -/
@[req "REQ-36423-8.2.1.2-048" "REQ-36423-8.2.1.2-049" "REQ-36423-8.2.1.2-054"
  "REQ-36423-8.2.1.2-055"]
theorem admitErab_config (p : TargetPolicy) (c : UeSecurityCapabilities) (ids : List ErabId)
    (e : HoErab) (a : AdmittedErab) (h : admitErab p c ids e = .ok a) :
    a.id = e.id ∧ a.headerCompression = !e.nonIp ∧ a.daps = e.daps ∧
      a.ethernetCompression = (e.ethernet && p.supportsEthernet) := by
  unfold admitErab at h
  repeat' split at h
  all_goals first
    | (cases h; exact ⟨rfl, rfl, rfl, rfl⟩)
    | cases h

/-- Downlink forwarding is accepted only where the source proposes it. -/
@[req "REQ-36423-8.2.1.2-011" "REQ-36423-8.2.1.2-013" "REQ-36423-8.2.1.2-015"]
theorem admitErab_forwarding (p : TargetPolicy) (c : UeSecurityCapabilities)
    (ids : List ErabId) (e : HoErab) (a : AdmittedErab) (h : admitErab p c ids e = .ok a)
    (hd : a.dlTunnel.isSome) : e.dlForwarding = true := by
  unfold admitErab at h
  repeat' split at h
  all_goals first
    | cases h
    | skip
  all_goals simp_all

/-- A duplicated E-RAB ID is not admitted. -/
theorem admitErab_duplicated (p : TargetPolicy) (c : UeSecurityCapabilities)
    (ids : List ErabId) (e : HoErab) (h : duplicated ids e.id = true) :
    admitErab p c ids e = .error .multipleErabIdInstances := by
  simp [admitErab, h]

/-- `HANDOVER REQUEST ACKNOWLEDGE`. -/
structure HandoverAck where
  admitted : List AdmittedErab
  notAdmitted : List (ErabId × Reason)
  /-- `Conditional Handover Information Acknowledge`. -/
  choAck : Bool
  deriving DecidableEq, Repr

/-- On reception of `HANDOVER REQUEST` the target prepares the AS security configuration from
the UE Security Capabilities and the AS Security Information. -/
@[req "REQ-36423-8.2.1.2-009"]
def asSecurityInput (capabilities : UeSecurityCapabilities) (asSecurity : Nat) :
    UeSecurityCapabilities × Nat :=
  (capabilities, asSecurity)

/-- The forwarding tunnel of the acknowledgement may differ from the one of the S1 path switch. -/
@[req "REQ-36423-8.2.1.2-014"]
def x2AndS1Tunnels (x2 s1 : Tunnel) : Tunnel × Tunnel := (x2, s1)

/-- `HANDOVER PREPARATION FAILURE`. -/
structure HandoverFailure where
  reason : Reason
  /-- `Requested Target Cell ID`, for a conditional handover. -/
  requestedCell : Option Nat
  deriving DecidableEq, Repr

/-- The E-RAB IDs of a request. -/
def erabIds (r : HandoverRequest) : List ErabId := r.erabs.map (·.id)

/-- The admitted E-RABs. -/
@[req "REQ-36423-8.2.1.2-007"]
def admittedList (p : TargetPolicy) (r : HandoverRequest) : List AdmittedErab :=
  r.erabs.filterMap (fun e => (admitErab p r.capabilities (erabIds r) e).toOption)

/-- The E-RABs not admitted, with the reason. -/
@[req "REQ-36423-8.2.1.2-008"]
def notAdmittedList (p : TargetPolicy) (r : HandoverRequest) : List (ErabId × Reason) :=
  (r.erabs.filterMap (fun e =>
    match admitErab p r.capabilities (erabIds r) e with
    | .ok _ => none
    | .error reason => some (e.id, reason))).eraseDups

/-- Every requested E-RAB is reported, as admitted or as not admitted. -/
theorem requested_reported (p : TargetPolicy) (r : HandoverRequest) (e : HoErab)
    (h : e ∈ r.erabs) :
    (∃ a ∈ admittedList p r, a.id = e.id) ∨ (∃ x ∈ notAdmittedList p r, x.1 = e.id) := by
  cases hr : admitErab p r.capabilities (erabIds r) e with
  | ok a =>
    left
    exact ⟨a, List.mem_filterMap.mpr ⟨e, h, by simp [hr, Except.toOption]⟩,
      (admitErab_config p _ _ e a hr).1⟩
  | error reason =>
    right
    exact ⟨(e.id, reason), List.mem_eraseDups.mpr (List.mem_filterMap.mpr ⟨e, h, by simp [hr]⟩),
      rfl⟩

/-- Whether a non GBR E-RAB is admitted. -/
def admitsNonGbr (p : TargetPolicy) (r : HandoverRequest) : Bool :=
  r.erabs.any (fun e => !e.gbrQci && (admitErab p r.capabilities (erabIds r) e).isOk)

/-- The PLMN checks. -/
@[req "REQ-36423-8.2.1.4-005" "REQ-36423-8.2.1.4-006"]
def plmnCheck (p : TargetPolicy) (cell : TargetCell) (r : HandoverRequest) : Option Reason :=
  match r.restrictedPlmn with
  | none => if p.plmnKnownOtherwise then none else some .plmnUnknown
  | some plmn => if cell.plmns.contains plmn then none else some .plmnNotSupported

/-- The CSG checks of a hybrid or CSG cell. -/
@[req "REQ-36423-8.2.1.4-007" "REQ-36423-8.2.1.4-008" "REQ-36423-8.2.1.4-009"]
def csgCheck (cell : TargetCell) (r : HandoverRequest) : Option Reason :=
  if cell.hybrid then
    if r.csgMembership then none else some .csgMembershipMissing
  else match cell.csg with
    | none => none
    | some c => match r.sourceCsg with
      | none => some .csgSourceMissing
      | some s => if s == c then none else some .csgMismatch

/-- The first reason for which the whole request is rejected. `prepared` says whether a
conditional handover with the given New eNB UE X2AP ID and target cell was prepared on this
UE-associated connection. -/
@[req "REQ-36423-8.2.1.4-010" "REQ-36423-8.2.1.3-003"]
def rejection (p : TargetPolicy) (cell : TargetCell) (prepared : Nat → Nat → Bool)
    (r : HandoverRequest) : Option Reason :=
  if !r.rrcContextComplete then some .rrcContextIncomplete
  else if noAlgorithms p r.capabilities then some .noCommonAlgorithms
  else if (r.cho.any (fun c => c.replace &&
      !(c.newEnbUeId.any (fun i => prepared i r.targetCell)))) then some .choNotPrepared
  else match plmnCheck p cell r with
    | some x => some x
    | none => match csgCheck cell r with
      | some x => some x
      | none => if admitsNonGbr p r then none else some .noNonGbrErab

/-- The target eNB's answer to a `HANDOVER REQUEST`. -/
@[req "REQ-36423-8.2.1.2-006" "REQ-36423-8.2.1.3-001" "REQ-36423-8.2.1.3-002"
  "REQ-36423-8.2.1.3-004"]
def handleRequest (p : TargetPolicy) (cell : TargetCell) (prepared : Nat → Nat → Bool)
    (r : HandoverRequest) : Except HandoverFailure HandoverAck :=
  match rejection p cell prepared r with
  | some reason =>
    .error { reason := reason, requestedCell := r.cho.map (fun _ => r.targetCell) }
  | none =>
    .ok { admitted := admittedList p r
          notAdmitted := notAdmittedList p r
          choAck := r.cho.isSome }

/-- A conditional handover request is acknowledged with the conditional handover
information. -/
@[req "REQ-36423-8.2.1.2-002"]
theorem handleRequest_cho (p : TargetPolicy) (cell : TargetCell) (prepared : Nat → Nat → Bool)
    (r : HandoverRequest) (a : HandoverAck) (h : handleRequest p cell prepared r = .ok a) :
    a.choAck = r.cho.isSome := by
  unfold handleRequest at h
  split at h
  · cases h
  · cases h
    rfl

/-- An acknowledgement admits a non GBR E-RAB. -/
theorem handleRequest_nonGbr (p : TargetPolicy) (cell : TargetCell)
    (prepared : Nat → Nat → Bool) (r : HandoverRequest) (a : HandoverAck)
    (h : handleRequest p cell prepared r = .ok a) : admitsNonGbr p r = true := by
  unfold handleRequest at h
  split at h
  · cases h
  · rename_i hn
    unfold rejection at hn
    repeat' split at hn
    all_goals first
      | cases hn
      | skip
    assumption

/-- Without a common algorithm the preparation fails. -/
theorem handleRequest_algorithms (p : TargetPolicy) (cell : TargetCell)
    (prepared : Nat → Nat → Bool) (r : HandoverRequest) (hc : r.rrcContextComplete = true)
    (h : noAlgorithms p r.capabilities = true) :
    ∃ f, handleRequest p cell prepared r = .error f ∧ f.reason = .noCommonAlgorithms := by
  refine ⟨{ reason := .noCommonAlgorithms,
            requestedCell := r.cho.map (fun _ => r.targetCell) }, ?_, rfl⟩
  simp [handleRequest, rejection, hc, h]

end FiveGLean.TS36423.Mobility
