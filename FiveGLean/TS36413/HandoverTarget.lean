/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36413.Erab
import FiveGLean.TS36413.Restriction
import FiveGLean.TS36413.Security

/-!
# The target eNB of an S1 handover (clause 8.4.2)

`handleHandover` is the answer to HANDOVER REQUEST: HANDOVER FAILURE with a cause, or HANDOVER
REQUEST ACKNOWLEDGE with the admitted and failed E-RABs.

"If the target eNB does not admit at least one non-GBR E-RAB" is read as: no non-GBR E-RAB is
admitted (-- see AMB-3641301).
-/

namespace FiveGLean.TS36413

open FiveGLean.TS33501 (AlgorithmLists ChosenAlgs)

/-- The kind of the target cell. -/
inductive CellAccess where
  | openCell
  | csg (csgId : Nat)
  | hybrid (csgId : Nat)
  deriving DecidableEq, Repr

/-- The CSG Id the target cell broadcasts. -/
def CellAccess.csgId : CellAccess → Option Nat
  | .openCell => none
  | .csg i => some i
  | .hybrid i => some i

/-- One E-RAB of the HANDOVER REQUEST with the information of the source container. -/
structure HoItem extends SetupItem where
  /-- `Data Forwarding Not Possible`. -/
  forwardingNotPossible : Bool := false
  /-- The source proposes downlink forwarding. -/
  dlForwardingProposed : Bool := false
  dapsRequested : Bool := false
  particularArp : Bool := false

/-- The HANDOVER REQUEST. -/
structure HoRequest where
  erabs : List HoItem
  capabilities : CapabilityBits
  csgId : Option Nat := none
  csgMember : Option Bool := none
  restriction : Option Restrictions := none
  /-- The RRC Container of the source contains the information TS 36.331 requires. -/
  rrcContainerComplete : Bool := true
  /-- The source is an NG-RAN node; E-RABs of the container not in this list are ignored. -/
  containerErabs : List ErabId := []
  intraLte : Bool := true
  hasRadioCapabilityId : Bool := false
  securityIndicationInContainer : Bool := false
  directPathAvailable : Bool := false

/-- The target eNB. -/
structure TargetNode where
  policy : Policy
  allowed : AlgorithmLists
  cell : CellAccess := .openCell
  /-- The serving PLMN can be determined without the Handover Restriction List. -/
  plmnKnown : Bool := true
  plmnSupported : Nat → Bool := fun _ => true
  acceptsForwarding : ErabId → Bool := fun _ => true
  sendsRacsIndication : Bool := false

/-- Why the whole handover is refused before E-RAB admission. -/
@[req "REQ-36413-8.4.2.4-006" "REQ-36413-8.4.2.4-007"
  "REQ-36413-8.4.2.3-002" "REQ-36413-8.4.2.3-003"]
def preCheck (n : TargetNode) (r : HoRequest) : Option Cause :=
  if r.restriction.isNone && !n.plmnKnown then some .unspecified
  else if r.restriction.any (fun x => !n.plmnSupported x.servingPlmn) then some .unspecified
  else if r.csgMember.isNone && r.csgId.any (fun i => n.cell.csgId != some i) then
    some .csgNotAccessible
  else if !r.rrcContainerComplete then some .unspecified
  else none

/-- A non-member of a closed cell with an E-RAB of a particular ARP value gets only those. -/
@[req "REQ-36413-8.4.2.2-017"]
def csgRestricted (n : TargetNode) (r : HoRequest) : Bool :=
  r.csgId.isSome && r.csgMember == some false && (n.cell matches .csg _) &&
    r.erabs.any (·.particularArp)

/-- The items the target considers for admission. -/
def admissible (n : TargetNode) (r : HoRequest) : List SetupItem :=
  (r.erabs.filter fun e => !csgRestricted n r || e.particularArp).map (·.toSetupItem)

/-- The E-RABs refused because of the closed cell, reported as failed. -/
def closedCellRefused (n : TargetNode) (r : HoRequest) : List (ErabId × Cause) :=
  ((dedup ((r.erabs.filter fun e => csgRestricted n r && !e.particularArp).map (·.id))).filter
    fun i => !(admissible n r).any (·.id == i)).map (·, .csgNotAccessible)

/-- The acknowledgement. -/
structure HoAck where
  admitted : List ErabId
  failed : List (ErabId × Cause)
  algorithms : ChosenAlgs
  /-- Admitted E-RABs for which a downlink forwarding tunnel is offered. -/
  dlForwarding : List ErabId
  /-- The CSG ID broadcast by a CSG or hybrid target cell. -/
  csgId : Option Nat
  /-- The member QoS is provided. -/
  memberQos : Bool
  /-- E-RABs for which a DAPS Response Information is included. -/
  dapsResponses : List ErabId
  racsIndication : Bool
  securityResult : Bool
  directForwardingPath : Bool
  deriving Repr

/-- The answer. -/
inductive HoAnswer where
  | acknowledge (ack : HoAck)
  | failure (cause : Cause)
  deriving Repr

/-- The eNB's answer to HANDOVER REQUEST. -/
@[req "REQ-36413-8.4.2.3-001" "REQ-36413-8.4.2.2-028"
  "REQ-36413-8.4.2.2-029" "REQ-36413-8.4.2.2-030"]
def handleHandover (n : TargetNode) (r : HoRequest) : HoAnswer :=
  match preCheck n r with
  | some c => .failure c
  | none =>
    match selectSecurity n.allowed r.capabilities with
    | none => .failure .encryptionAndOrIntegrityAlgorithmsNotSupported
    | some algs =>
      let s := setup n.policy [] (admissible n r)
      if !(s.table.any fun e => !n.policy.gbrQci e.qos.qci) then
        .failure .radioResourcesNotAvailable
      else .acknowledge
        { admitted := s.setup,
          failed := s.failed ++ closedCellRefused n r,
          algorithms := algs,
          dlForwarding := s.setup.filter fun i =>
            n.acceptsForwarding i &&
              r.erabs.any fun e => e.id == i && e.dlForwardingProposed && !e.forwardingNotPossible,
          csgId := n.cell.csgId,
          memberQos := r.csgMember == some true && r.csgId.any (fun i => n.cell.csgId == some i),
          dapsResponses := (r.erabs.filter (·.dapsRequested)).map (·.id),
          racsIndication := r.hasRadioCapabilityId && n.sendsRacsIndication,
          securityResult := r.securityIndicationInContainer,
          directForwardingPath := r.directPathAvailable }

/-- The failure and success conditions that do not depend on admission. -/
theorem precheck_fails (n : TargetNode) (r : HoRequest) (c : Cause) (h : preCheck n r = some c) :
    handleHandover n r = .failure c := by
  simp [handleHandover, h]

/-- Without an allowed algorithm the target rejects the procedure. -/
theorem no_algorithm_fails (n : TargetNode) (r : HoRequest) (h : preCheck n r = none)
    (ha : selectSecurity n.allowed r.capabilities = none) :
    handleHandover n r = .failure .encryptionAndOrIntegrityAlgorithmsNotSupported := by
  simp [handleHandover, h, ha]

theorem acknowledge_fields {n r a} (h : handleHandover n r = .acknowledge a) :
    a.admitted = (setup n.policy [] (admissible n r)).setup ∧
      a.failed = (setup n.policy [] (admissible n r)).failed ++ closedCellRefused n r ∧
      a.csgId = n.cell.csgId ∧
      a.dapsResponses = (r.erabs.filter (·.dapsRequested)).map (·.id) ∧
      a.securityResult = r.securityIndicationInContainer ∧
      a.directForwardingPath = r.directPathAvailable := by
  unfold handleHandover at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · dsimp only at h
      split at h
      · simp at h
      · simp only [HoAnswer.acknowledge.injEq] at h
        subst h
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Every requested E-RAB is in the admitted list or in the failed list. -/
theorem acknowledge_reports_all {n r a} (h : handleHandover n r = .acknowledge a)
    (e : HoItem) (he : e ∈ r.erabs) : e.id ∈ a.admitted ∨ e.id ∈ a.failed.map (·.1) := by
  obtain ⟨h1, h2, _⟩ := acknowledge_fields h
  rw [h1, h2, List.map_append, List.mem_append]
  by_cases hc : (!csgRestricted n r || e.particularArp) = true
  · have : e.id ∈ (admissible n r).map (·.id) := by
      refine List.mem_map.mpr ⟨e.toSetupItem, ?_, rfl⟩
      exact List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, hc⟩, rfl⟩
    rcases (setup_reports_all n.policy [] _ e.id).mp this with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · by_cases ha : (admissible n r).any (·.id == e.id) = true
    · obtain ⟨x, hx, hxe⟩ := List.any_eq_true.mp ha
      have : e.id ∈ (admissible n r).map (·.id) :=
        List.mem_map.mpr ⟨x, hx, by simpa using hxe⟩
      rcases (setup_reports_all n.policy [] _ e.id).mp this with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr (List.mem_map.mpr ⟨(e.id, .csgNotAccessible), ?_, rfl⟩))
      refine List.mem_map.mpr ⟨e.id, List.mem_filter.mpr ⟨?_, by simpa using ha⟩, rfl⟩
      rw [mem_dedup]
      refine List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, ?_⟩, rfl⟩
      cases hx : csgRestricted n r <;> cases hy : e.particularArp <;> simp [hx, hy] at hc ⊢

/-- An E-RAB ID appears once in the admitted and failed lists together. -/
@[req "REQ-36413-9.1.5.5-001"]
theorem acknowledge_nodup {n r a} (h : handleHandover n r = .acknowledge a) :
    (a.admitted ++ a.failed.map (·.1)).Nodup := by
  obtain ⟨h1, h2, _⟩ := acknowledge_fields h
  have closed : (closedCellRefused n r).map (·.1) =
      (dedup ((r.erabs.filter fun e => csgRestricted n r && !e.particularArp).map (·.id))).filter
        fun i => !(admissible n r).any (·.id == i) := by
    simp [closedCellRefused, List.map_map, Function.comp_def]
  rw [h1, h2, List.map_append, ← List.append_assoc, List.nodup_append, closed]
  refine ⟨setup_lists_nodup _ _ _, (nodup_dedup _).filter _, ?_⟩
  intro x hx y hy hxy
  subst hxy
  have hm : x ∈ (admissible n r).map (·.id) :=
    (setup_reports_all n.policy [] _ x).mpr (List.mem_append.mp hx)
  obtain ⟨z, hz, hzx⟩ := List.mem_map.mp hm
  have := (List.mem_filter.mp hy).2
  simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at this
  exact this z hz hzx

/-- The target cell's CSG ID is reported, including when it differs from the requested one. -/
@[req "REQ-36413-8.4.2.2-013" "REQ-36413-8.4.2.2-015" "REQ-36413-8.4.2.2-016"]
theorem csg_id_reported {n r a} (h : handleHandover n r = .acknowledge a) :
    a.csgId = n.cell.csgId := (acknowledge_fields h).2.2.1

/-- A member of the CSG the cell broadcasts gets the member QoS; one with another CSG Id does
not. -/
@[req "REQ-36413-8.4.2.2-014"]
theorem member_qos_needs_matching_csg {n r a} (h : handleHandover n r = .acknowledge a)
    (hm : a.memberQos = true) : r.csgMember = some true := by
  unfold handleHandover at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · dsimp only at h
      split at h
      · simp at h
      · simp only [HoAnswer.acknowledge.injEq] at h
        subst h
        simp only [Bool.and_eq_true, beq_iff_eq] at hm
        exact hm.1

/-- A DAPS Response Information is returned for each E-RAB with a DAPS request. -/
@[req "REQ-36413-8.4.2.2-065" "REQ-36413-8.4.2.2-066"]
theorem daps_responses {n r a} (h : handleHandover n r = .acknowledge a) (e : HoItem)
    (he : e ∈ r.erabs) (hd : e.dapsRequested = true) : e.id ∈ a.dapsResponses := by
  rw [(acknowledge_fields h).2.2.2.1]
  exact List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, hd⟩, rfl⟩

/-- A Security Indication in the source container is answered with a Security Result, and an
available direct forwarding path is indicated. -/
@[req "REQ-36413-8.4.2.2-068" "REQ-36413-8.4.2.2-069" "REQ-36413-8.4.2.2-075"]
theorem security_result_and_path {n r a} (h : handleHandover n r = .acknowledge a) :
    (r.securityIndicationInContainer = true → a.securityResult = true) ∧
      (r.directPathAvailable = true → a.directForwardingPath = true) := by
  obtain ⟨_, _, _, _, h1, h2⟩ := acknowledge_fields h
  exact ⟨fun x => h1 ▸ x, fun x => h2 ▸ x⟩

/-- Downlink forwarding tunnels are offered only for admitted E-RABs with a proposal, and never
for one with "Data forwarding not possible". -/
@[req "REQ-36413-8.4.2.2-031" "REQ-36413-8.4.2.2-032"]
theorem dl_forwarding_conditions {n r a} (h : handleHandover n r = .acknowledge a) (i : ErabId)
    (hi : i ∈ a.dlForwarding) :
    i ∈ a.admitted ∧ ∃ e ∈ r.erabs, e.id = i ∧ e.dlForwardingProposed = true ∧
      e.forwardingNotPossible = false := by
  have h1 := (acknowledge_fields h).1
  unfold handleHandover at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · dsimp only at h
      split at h
      · simp at h
      · simp only [HoAnswer.acknowledge.injEq] at h
        subst h
        simp only [List.mem_filter, Bool.and_eq_true, List.any_eq_true, beq_iff_eq,
          Bool.not_eq_true'] at hi
        obtain ⟨hs, _, e, he, ⟨hid, hp⟩, hf⟩ := hi
        exact ⟨hs, e, he, hid, hp, hf⟩

/-- E-RABs of an NG-RAN source container that are not in the HANDOVER REQUEST are not handed
over. -/
@[req "REQ-36413-8.4.2.2-053"]
def handedOver (r : HoRequest) : List ErabId :=
  r.containerErabs.filter fun i => r.erabs.any (·.id == i)

/-- A target cell that is no longer active: the eNB may still acknowledge when another active
cell uses its PCI. -/
@[req "REQ-36413-8.4.2.2-040"]
def mayAcknowledgeDeactivated (targetActive pciUsedByActive : Bool) : Bool :=
  targetActive || pciUsedByActive

/-- The requested location reporting is performed as in clause 8.11. -/
@[req "REQ-36413-8.4.2.2-033"]
def performsLocationReporting (requestType : Option Nat) : Bool := requestType.isSome

/-- The MME takes the CE mode B support of the acknowledgement into account for NAS timers. -/
@[req "REQ-36413-8.4.2.2-043"]
def extendedNasTimers (ceModeBSupported : Option Bool) (mmeSupports : Bool) : Bool :=
  ceModeBSupported == some true && mmeSupports

/-- The GUMMEI and MME UE S1AP ID 2 are contained only in the cases TS 36.300 describes. -/
@[req "REQ-36413-8.3.1.2-011" "REQ-36413-8.3.1.2-012"]
def includesSecondMmeIdentity (ts36300Case : Bool) (value : Nat) : Option Nat :=
  if ts36300Case then some value else none

/-! ## Inter system measurement configuration -/

/-- The thresholds of the Inter System Measurement Configuration. -/
structure Thresholds where
  rsrp : Option Int := none
  rsrq : Option Int := none
  sinr : Option Int := none

/-- At least one threshold is present. -/
@[req "REQ-36413-8.4.2.2-059"]
def Thresholds.wellFormed (t : Thresholds) : Bool :=
  t.rsrp.isSome || t.rsrq.isSome || t.sinr.isSome

/-- The measured values of a cell. -/
structure Measurement where
  rsrp : Int
  rsrq : Int
  sinr : Int

/-- A measurement satisfies the radio conditions when it exceeds every present threshold. -/
@[req "REQ-36413-8.4.2.2-060"]
def exceeds (t : Thresholds) (m : Measurement) : Bool :=
  t.rsrp.all (· < m.rsrp) && t.rsrq.all (· < m.rsrq) && t.sinr.all (· < m.sinr)

/-- With only the RSRP threshold present, only RSRP is compared. -/
theorem only_rsrp (x : Int) (m : Measurement) :
    exceeds { rsrp := some x } m = decide (x < m.rsrp) := by
  simp [exceeds]

/-- The report to the source NR node: each sample says which single NR cell, or group of cells,
covers the UE, `none` when nothing exceeds the thresholds. `early` says the UE went back to NR
within the measurement duration. -/
@[req "REQ-36413-8.4.2.2-061" "REQ-36413-8.4.2.2-062" "REQ-36413-8.4.2.2-063"]
def interSystemReport (t : Thresholds) (samples : List (List Measurement))
    (backToNr : Bool) : Option Bool :=
  if samples.all fun s => s.any (exceeds t) then some backToNr else none

/-- The report is sent only when the coverage holds for every sample of the duration, with
`Early IRAT HO` "true" exactly when the UE was handed back to NR. -/
theorem report_requires_coverage (t : Thresholds) (s : List (List Measurement)) (b early : Bool)
    (h : interSystemReport t s b = some early) :
    early = b ∧ ∀ x ∈ s, ∃ m ∈ x, exceeds t m = true := by
  unfold interSystemReport at h
  split at h
  · rename_i hc
    cases h
    refine ⟨rfl, fun x hx => ?_⟩
    have := List.all_eq_true.mp hc x hx
    simpa using this
  · simp at h

/-- A Source SN ID lets the target decide whether a direct forwarding path exists; the DL
endpoints of an inter system handover may be assigned using the source's information, and the
UE context reference may identify an existing UE for internal forwarding; time based handover
information may be used to allocate resources. -/
@[req "REQ-36413-8.4.2.2-027" "REQ-36413-8.4.2.2-077"]
def usesSourceHints (contextRefKnown timeBased : Bool) : Bool × Bool := (contextRefKnown, timeBased)

/-- A RACS Indication is only returned for a request with a UE Radio Capability ID. -/
@[req "REQ-36413-8.4.2.2-072"]
theorem racs_needs_capability_id {n r a} (h : handleHandover n r = .acknowledge a)
    (hr : a.racsIndication = true) : r.hasRadioCapabilityId = true := by
  unfold handleHandover at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · dsimp only at h
      split at h
      · simp at h
      · simp only [HoAnswer.acknowledge.injEq] at h
        subst h
        simp only [Bool.and_eq_true] at hr
        exact hr.1

/-- With IMS voice fallback from 5G the eNB records that the UE comes from NG-RAN. -/
@[req "REQ-36413-8.4.2.2-025" "REQ-36413-8.4.2.2-026"]
theorem handover_bearer_types (p : Policy) (it : SetupItem) :
    (it.nonIp = true → (build p it).headerCompression = false) ∧
      (build p it).ethernetHeaderCompression = (it.ethernet && p.ethernetSupported) := by
  exact ⟨fun h => by simp [build, h], rfl⟩

end FiveGLean.TS36413
