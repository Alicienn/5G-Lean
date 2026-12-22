/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36423.EnDc.Admission

/-!
# `SGNB MODIFICATION REQUEST` (TS 36.423 clause 8.7.6)

The en-gNB's answer to the MeNB initiated SgNB modification: which E-RABs are added,
modified, released or not admitted, and when the whole request is rejected.
-/

namespace FiveGLean.TS36423.EnDc

open FiveGLean.TS33501 (AlgId)

/-- An item of `E-RABs To Be Modified List`. -/
structure ErabToModify where
  id : ErabId
  config : ResourceConfig
  gbrQci : Bool := false
  gbrInfo : Bool := false
  /-- `Full E-RAB Level QoS Parameters`, `Maximum MCG admittable E-RAB Level QoS Parameters`
  or `Requested SCG E-RAB Level QoS Parameters` is included. -/
  qosUpdate : Bool := false
  /-- `MeNB UL GTP Tunnel Endpoint at PDCP` (PDCP at the MeNB). -/
  meNbUlAtPdcp : Option Tunnel := none
  /-- `S1 UL GTP Tunnel Endpoint` (PDCP at the en-gNB). -/
  s1UlTunnel : Option Tunnel := none
  /-- `MeNB DL GTP Tunnel Endpoint at MCG` (PDCP at the en-gNB, MCG resources). -/
  meNbDlAtMcg : Option Tunnel := none
  /-- `UL Configuration` changed for an MN terminated split bearer. -/
  ulConfiguration : Option Nat := none
  /-- `Secondary MeNB UL GTP Tunnel Endpoint at PDCP` with `Duplication Activation`. -/
  secondaryMeNbUl : Option Tunnel := none
  deriving DecidableEq, Repr

/-- An item of `E-RABs Admitted To Be Modified List`. -/
structure ErabModified where
  id : ErabId
  config : ResourceConfig
  /-- New UL X2-U address used by the en-gNB. -/
  usedUlX2U : Option Tunnel := none
  /-- New UL S1-U address used by the en-gNB. -/
  usedS1Ul : Option Tunnel := none
  /-- DL X2-U address used by the en-gNB. -/
  usedDlX2U : Option Tunnel := none
  sgNbDlAtScg : Option Tunnel := none
  s1DlAtSgNB : Option Tunnel := none
  /-- The radio configuration of the SgNB to MeNB container changes resources for it. -/
  radioReconfigured : Bool := false
  /-- `UL Configuration`: the MCG UL configuration of the UE has changed. -/
  mcgUlConfiguration : Option Nat := none
  deriving DecidableEq, Repr

/-- The `Lower Layer presence status change` IE. -/
inductive LowerLayerChange where
  | release
  | reestablish
  | suspend
  | resume
  deriving DecidableEq, Repr

/-- The `SGNB MODIFICATION REQUEST`. -/
structure ModificationRequest where
  toAdd : List ErabToAdd := []
  toModify : List ErabToModify := []
  toRelease : List ErabId := []
  /-- E-RABs to be released for which DL and UL forwarding tunnels are given. -/
  releaseForwarding : List ErabId := []
  /-- `UE Context Information` carries new NR UE security capabilities. -/
  capabilities : Option NrSecurityCapabilities := none
  ies : ContextIes := {}
  /-- `MeNB to SgNB Container`: `some false` when it lacks required information
  (TS 38.331). -/
  container : Option Bool := none
  scgConfigQuery : Bool := false
  splitSrbs : Option Nat := none
  releaseSplitSrbs : Option Nat := none
  requestedFastMcg : Bool := false
  releaseFastMcg : Bool := false
  rlcStatus : Bool := false
  lowerLayers : Option LowerLayerChange := none
  scgActivation : Option Bool := none
  /-- `Conditional PSCell Change Information Update`. -/
  cpcUpdate : Option Nat := none
  pscellHistoryRetrieve : Bool := false
  /-- `SN triggered` set to "True". -/
  snTriggered : Bool := false
  triggerIndication : Bool := false
  locationReportingPscell : Bool := false
  deriving DecidableEq, Repr

/-- The `SGNB MODIFICATION REQUEST ACKNOWLEDGE`. -/
structure ModificationAck where
  added : List ErabAdmitted
  modified : List ErabModified
  released : List ErabId
  notAdmitted : List ErabNotAdmitted
  algorithms : Option (AlgId × AlgId) := none
  /-- `SgNB to MeNB Container` is included: an RRC reconfiguration must follow. -/
  container : Bool := false
  rrcConfigIndication : Option Bool := none
  availableFastMcg : Bool := false
  releasedFastMcg : Bool := false
  scgActivationStatus : Option Bool := none
  locationInformation : Option Nat := none
  cpacAcknowledge : Bool := false
  /-- `RLC Status`: RLC has been re-established at the en-gNB. -/
  rlcStatus : Bool := false
  sourceForwardingIp : Option Nat := none
  cgCandidateList : Bool := false
  coordination : Option SnCoordination := none
  splitSrbs : Option Nat := none
  releasedSplitSrbs : Option Nat := none
  deriving DecidableEq, Repr

/-- All E-RAB IDs of the lists to be added and to be modified. -/
def ModificationRequest.changedIds (r : ModificationRequest) : List ErabId :=
  r.toAdd.map (·.id) ++ r.toModify.map (·.id)

/-- Why an E-RAB to be modified is not admitted. -/
def modificationRefusal (p : SnPolicy) (ids : List ErabId) (e : ErabToModify) : Option Cause :=
  (duplicateRefusal ids e.id).or <|
  (qosRefusal e.gbrQci e.gbrInfo).or <|
  if p.accepts e.id then none else some .noRadioResourcesAvailable

/-- A new MeNB UL tunnel at PDCP becomes the UL X2-U address of an MN terminated SCG
bearer (the handling of the other cases is in TS 37.340). -/
@[req "REQ-36423-8.7.6.2-038" "REQ-36423-8.7.6.2-039"]
def newUlX2U (e : ErabToModify) : Option Tunnel :=
  if !e.config.pdcpAtSgNB && e.config.scgResources then e.meNbUlAtPdcp else none

/-- For a bearer with the PDCP entity at the en-gNB, a new S1 UL tunnel becomes the UL S1-U
address and the MeNB DL tunnel at MCG the DL X2-U address. -/
@[req "REQ-36423-8.7.6.2-042" "REQ-36423-8.7.6.2-044"]
def newSnAddresses (e : ErabToModify) : Option Tunnel × Option Tunnel :=
  if e.config.pdcpAtSgNB then (e.s1UlTunnel, e.meNbDlAtMcg) else (none, none)

/-- The optional downlink tunnels of the acknowledgement. -/
@[req "REQ-36423-8.7.6.2-040" "REQ-36423-8.7.6.2-047"]
def downlinkTunnels (p : SnPolicy) (e : ErabToModify) : Option Tunnel × Option Tunnel :=
  (if !e.config.pdcpAtSgNB && e.config.scgResources then some (p.tunnel e.id) else none,
    if e.config.pdcpAtSgNB then some (p.tunnel e.id) else none)

/-- New QoS parameters make the en-gNB allocate resources and provide the radio
configuration. -/
@[req "REQ-36423-8.7.6.2-041"]
def reallocates (e : ErabToModify) : Bool := e.qosUpdate

/-- An SCG UL configuration change from the MeNB for an MN terminated split bearer needs a
radio reconfiguration. -/
@[req "REQ-36423-8.7.6.2-043"]
def ulReconfigured (e : ErabToModify) : Bool :=
  !e.config.pdcpAtSgNB && e.ulConfiguration.isSome

/-- The new MCG UL configuration of an SN terminated split bearer. -/
@[req "REQ-36423-8.7.6.2-034"]
def mcgUlChange (p : SnPolicy) (e : ErabToModify) : Option Nat :=
  if e.config.pdcpAtSgNB && e.config.mcgResources && e.config.scgResources then
    p.mcgUlConfiguration e.id
  else none

/-- The `E-RABs Admitted To Be Modified` item, with the requested resource configuration. -/
def modifiedItem (p : SnPolicy) (e : ErabToModify) : ErabModified :=
  { id := e.id
    config := e.config
    usedUlX2U := newUlX2U e
    usedS1Ul := (newSnAddresses e).1
    usedDlX2U := (newSnAddresses e).2
    sgNbDlAtScg := (downlinkTunnels p e).1
    s1DlAtSgNB := (downlinkTunnels p e).2
    radioReconfigured := reallocates e || ulReconfigured e
    mcgUlConfiguration := mcgUlChange p e }

/-- The admitted E-RABs to be added. -/
def ModificationRequest.added (p : SnPolicy) (r : ModificationRequest) : List ErabAdmitted :=
  admittedList p r.changedIds r.toAdd

/-- The admitted E-RABs to be modified. -/
def ModificationRequest.modified (p : SnPolicy) (r : ModificationRequest) : List ErabModified :=
  (r.toModify.filter fun e => (modificationRefusal p r.changedIds e).isNone).map (modifiedItem p)

/-- The released E-RABs: an ID listed several times in the release list is released once. -/
@[req "REQ-36423-8.7.6.4-002"]
def ModificationRequest.releasedIds (r : ModificationRequest) : List ErabId :=
  r.toRelease.eraseDups

/-- The E-RABs that are not admitted. -/
def ModificationRequest.refused (p : SnPolicy) (r : ModificationRequest) : List ErabNotAdmitted :=
  (notAdmittedList p r.changedIds r.toAdd ++
    r.toModify.filterMap fun e => (modificationRefusal p r.changedIds e).map (⟨e.id, ·⟩) :
      List ErabNotAdmitted).eraseDups

/-- Whether any E-RAB change is requested. -/
def ModificationRequest.requestsErabs (r : ModificationRequest) : Bool :=
  !(r.toAdd.isEmpty && r.toModify.isEmpty && r.toRelease.isEmpty)

/-- A radio reconfiguration is needed when an E-RAB is added, reallocated or released, or an
SCG configuration is queried: the acknowledgement then carries the container. -/
@[req "REQ-36423-8.7.6.2-053"]
def needsContainer (p : SnPolicy) (r : ModificationRequest) : Bool :=
  !(r.added p).isEmpty || (r.modified p).any (·.radioReconfigured) ||
    !r.releasedIds.isEmpty || r.scgConfigQuery

/-- A requested release of fast MCG link recovery is reported when the en-gNB releases it. -/
@[req "REQ-36423-8.7.6.2-057"]
def fastMcgReleased (p : SnPolicy) (requested : Bool) : Bool :=
  requested && p.releasesFastMcg && p.supports .fastMcgRecovery

/-- A full or delta configuration that the en-gNB applied, for example after a change of DU,
is reported. -/
@[req "REQ-36423-8.7.6.2-060" "REQ-36423-8.7.7.2-011"]
def appliedConfigIndication (p : SnPolicy) : Option Bool :=
  if p.appliedNewConfiguration then some p.fullConfiguration else none

/-- The requested split SRBs are added or released when the en-gNB follows the request. -/
@[req "REQ-36423-8.7.6.2-054" "REQ-36423-8.7.6.2-055"]
def splitSrbAnswer (p : SnPolicy) (requested : Option Nat) : Option Nat :=
  if p.followsSplitSrbRequests then requested else none

/-- The acknowledgement of an accepted modification with new algorithms `algs`. -/
def modificationAck (p : SnPolicy) (r : ModificationRequest) (algs : Option (AlgId × AlgId)) :
    ModificationAck :=
  { added := r.added p
    modified := r.modified p
    released := r.releasedIds
    notAdmitted := r.refused p
    algorithms := algs
    container := needsContainer p r
    rrcConfigIndication :=
      (configIndication p r.triggerIndication).or (appliedConfigIndication p)
    availableFastMcg := fastMcgAvailable p r.requestedFastMcg
    releasedFastMcg := fastMcgReleased p r.releaseFastMcg
    scgActivationStatus := activationStatus p r.scgActivation
    locationInformation := locationReport p r.locationReportingPscell
    cpacAcknowledge := cpacAcknowledged p r.ies.cpacRequest
    rlcStatus := p.rlcReestablished
    sourceForwardingIp := p.sourceForwardingIp
    cgCandidateList := p.cgCandidates && needsContainer p r
    coordination := p.coordination
    splitSrbs := splitSrbAnswer p r.splitSrbs
    releasedSplitSrbs := splitSrbAnswer p r.releaseSplitSrbs }

/-- The security algorithms of a request: `none` when the capabilities do not change, an error
when they match no configured algorithm. -/
def newAlgorithms (p : SnPolicy) :
    Option NrSecurityCapabilities → Except Cause (Option (AlgId × AlgId))
  | none => .ok none
  | some c => match algorithms p c with
    | some a => .ok (some a)
    | none => .error .encryptionAndOrIntegrityProtectionAlgorithmsNotSupported

/-- The en-gNB rejects a container without the required information. -/
@[req "REQ-36423-8.7.6.3-003"]
def containerRejected (c : Option Bool) : Bool := c == some false

/-- "Does not admit any modification": E-RAB changes are requested and none is admitted. -/
@[req "REQ-36423-8.7.6.2-025" "REQ-36423-8.7.6.3-001"]
def admitsNothing (p : SnPolicy) (r : ModificationRequest) : Bool :=
  r.requestsErabs && (r.added p).isEmpty && (r.modified p).isEmpty && r.releasedIds.isEmpty

/-- The en-gNB's answer to a modification request: an acknowledgement, or a
`SGNB MODIFICATION REQUEST REJECT` with a cause. -/
@[req "REQ-36423-8.7.6.3-002"]
def handleModification (p : SnPolicy) (r : ModificationRequest) :
    Except Cause ModificationAck :=
  if containerRejected r.container then .error .unspecified
  else match newAlgorithms p r.capabilities with
    | .error c => .error c
    | .ok algs =>
      if admitsNothing p r then
        .error (((r.refused p).head?.map (·.cause)).getD .noRadioResourcesAvailable)
      else .ok (modificationAck p r algs)

/-- A rejected container is never acknowledged. -/
theorem handleModification_container (p : SnPolicy) (r : ModificationRequest)
    (h : r.container = some false) : handleModification p r = .error .unspecified := by
  simp [handleModification, containerRejected, h]

/-- An acknowledgement of a request with E-RAB changes admits at least one change. -/
theorem handleModification_admits (p : SnPolicy) (r : ModificationRequest) (a : ModificationAck)
    (h : handleModification p r = .ok a) (hr : r.requestsErabs = true) :
    a.added ≠ [] ∨ a.modified ≠ [] ∨ a.released ≠ [] := by
  unfold handleModification at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i algs _
      split at h
      · cases h
      · rename_i hn
        simp only [Except.ok.injEq] at h
        subst h
        simp only [admitsNothing, hr, Bool.true_and, Bool.and_eq_true, not_and,
          List.isEmpty_iff] at hn
        rcases Decidable.em (r.added p = []) with h1 | h1
        · rcases Decidable.em (r.modified p = []) with h2 | h2
          · exact Or.inr (Or.inr (hn ⟨h1, h2⟩))
          · exact Or.inr (Or.inl h2)
        · exact Or.inl h1

/-- Every E-RAB of the release list is released, exactly once. -/
theorem released_mem (r : ModificationRequest) (i : ErabId) :
    i ∈ r.releasedIds ↔ i ∈ r.toRelease := List.mem_eraseDups

/-- Data is forwarded only when the MeNB proposed it: a bearer added by a modification gets a
downlink forwarding tunnel only with `DL Forwarding` in the request, and an uplink one only if
the en-gNB wants it. -/
@[req "REQ-36423-8.7.6.2-030" "REQ-36423-8.7.6.2-033"]
theorem forwarding_proposed (p : SnPolicy) (e : ErabToAdd) (h : e.dlForwarding = false) :
    (admittedItem p e).dlForwardingTunnel = none ∧
      (p.wantsUlForwarding e.id = false → (admittedItem p e).ulForwardingTunnel = none) := by
  cases hc : e.config.pdcpAtSgNB <;> simp [admittedItem, forwardingTunnels, h, hc]

end FiveGLean.TS36423.EnDc
