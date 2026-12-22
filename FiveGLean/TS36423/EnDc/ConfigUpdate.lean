/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36423.EnDc.Interface

/-!
# EN-DC Configuration Update and Cell Activation (TS 36.423 clauses 8.7.2 and 8.7.3)

An update adds, modifies and deletes served cells of the peer, and manages TNL associations.
A modified cell is replaced with its whole list of neighbour cells.
-/

namespace FiveGLean.TS36423.EnDc

/-! ## TNL associations -/

/-- A TNL endpoint. -/
structure Endpoint where
  ip : Nat
  port : Nat
  deriving DecidableEq, Repr

/-- `TNLA Transport Layer Information`, with its optional port number. -/
structure TnlaInfo where
  ip : Nat
  port : Option Nat := none
  usage : Nat := 0
  deriving DecidableEq, Repr

/-- The port of an added association: 36422 when the IE has none. -/
@[req "REQ-36423-8.7.2.2-037"]
def TnlaInfo.endpoint (i : TnlaInfo) : Endpoint := ⟨i.ip, i.port.getD 36422⟩

/-- Whether the information designates an endpoint: with a port, that endpoint; without, every
endpoint of the IP address. -/
@[req "REQ-36423-8.7.2.2-041" "REQ-36423-8.7.2.2-042"]
def TnlaInfo.designates (i : TnlaInfo) (e : Endpoint) : Bool :=
  i.ip == e.ip && i.port.all (· == e.port)

/-- A TNL association with its usage. -/
structure TnlAssoc where
  endpoint : Endpoint
  usage : Nat := 0
  deriving DecidableEq, Repr

/-! ## The update -/

/-- `EN-DC CONFIGURATION UPDATE`. -/
structure ConfigUpdate where
  add : List ServedCell := []
  /-- Modified cells, identified by their old NR CGI. -/
  modify : List (Nat × ServedCell) := []
  delete : List Nat := []
  protectedResources : Option Nat := none
  tnlAddress : Option Nat := none
  tnlaAdd : List TnlaInfo := []
  tnlaRemove : List TnlaInfo := []
  tnlaUpdate : List TnlaInfo := []
  /-- `Cell Assistance Information`, asking the en-gNB for its served cells. -/
  cellAssistance : Option (List Nat) := none
  measurementTimingRequest : List Nat := []
  deriving DecidableEq, Repr

/-- The data held about the peer, with its TNL associations. -/
structure PeerState where
  data : PeerData := {}
  associations : List TnlAssoc := []
  deriving DecidableEq, Repr

/-- The entry of an updated cell: the whole record, so the whole neighbour list. -/
@[req "REQ-36423-8.7.2.2-017" "REQ-36423-8.7.2.2-028"]
def modifyEntry (current : ServedCell) : Nat × ServedCell := (current.cgi, current)

/-- Apply the modifications to one cell. -/
@[req "REQ-36423-8.7.2.2-018" "REQ-36423-8.7.2.2-029" "REQ-36423-8.7.2.2-026"]
def modifyCell (modify : List (Nat × ServedCell)) (c : ServedCell) : ServedCell :=
  match modify.find? (·.1 == c.cgi) with
  | some (_, n) => c.merge n
  | none => c

/-- The served cells after an update: deleted, modified, then added. -/
@[req "REQ-36423-8.7.2.2-024" "REQ-36423-8.7.2.2-025" "REQ-36423-8.7.2.2-027"]
def applyCells (u : ConfigUpdate) (cells : List ServedCell) : List ServedCell :=
  (cells.filter (fun c => !u.delete.contains c.cgi)).map (modifyCell u.modify) ++ u.add

/-- The added cells are in the result. -/
theorem mem_applyCells_add (u : ConfigUpdate) (cells : List ServedCell) (c : ServedCell)
    (h : c ∈ u.add) : c ∈ applyCells u cells := by
  exact List.mem_append_right _ h

/-- A cell of the result is an added cell, or the modification of a cell that was not deleted. -/
theorem mem_applyCells (u : ConfigUpdate) (cells : List ServedCell) (c : ServedCell)
    (h : c ∈ applyCells u cells) :
    c ∈ u.add ∨ ∃ o ∈ cells, o.cgi ∉ u.delete ∧ c = modifyCell u.modify o := by
  rcases List.mem_append.mp h with h | h
  · obtain ⟨o, ho, rfl⟩ := List.mem_map.mp h
    obtain ⟨hmem, hdel⟩ := List.mem_filter.mp ho
    refine Or.inr ⟨o, hmem, ?_, rfl⟩
    simpa using hdel
  · exact Or.inl h

/-- A cell that is neither deleted nor modified stays as it was. -/
theorem applyCells_untouched (u : ConfigUpdate) (cells : List ServedCell) (c : ServedCell)
    (hc : c ∈ cells) (hd : c.cgi ∉ u.delete) (hm : u.modify.find? (·.1 == c.cgi) = none) :
    c ∈ applyCells u cells := by
  refine List.mem_append_left _ (List.mem_map.mpr ⟨c, ?_, ?_⟩)
  · exact List.mem_filter.mpr ⟨hc, by simpa using hd⟩
  · simp [modifyCell, hm]

/-- The TNL associations after an update, given which new ones can be established. -/
@[req "REQ-36423-8.7.2.2-036"]
def applyAssociations (canEstablish : Endpoint → Bool) (u : ConfigUpdate)
    (l : List TnlAssoc) : List TnlAssoc :=
  let kept := l.filter (fun a => !u.tnlaRemove.any (·.designates a.endpoint))
  let updated := kept.map (fun a =>
    match u.tnlaUpdate.find? (·.designates a.endpoint) with
    | some i => { a with usage := i.usage }
    | none => a)
  updated ++ (u.tnlaAdd.filter (fun i => canEstablish i.endpoint)).map
    (fun i => { endpoint := i.endpoint, usage := i.usage })

/-- A removed association does not remain, unless it is added again. -/
theorem removed_associations (can : Endpoint → Bool) (u : ConfigUpdate) (l : List TnlAssoc)
    (hadd : u.tnlaAdd = []) (i : TnlaInfo) (hi : i ∈ u.tnlaRemove) (a : TnlAssoc)
    (ha : a ∈ applyAssociations can u l) : i.designates a.endpoint = false := by
  simp only [applyAssociations, hadd, List.filter_nil, List.map_nil, List.append_nil,
    List.mem_map, List.mem_filter] at ha
  obtain ⟨b, ⟨_, hb⟩, rfl⟩ := ha
  have hb' : i.designates b.endpoint = false := by
    have hb : u.tnlaRemove.any (·.designates b.endpoint) = false := by simpa using hb
    simpa using (List.any_eq_false.mp hb) i hi
  split <;> exact hb'

/-- The report of the established and failed TNL associations. -/
@[req "REQ-36423-8.7.2.2-038" "REQ-36423-8.7.2.2-039" "REQ-36423-8.7.2.2-040"]
def tnlaReport (canEstablish : Endpoint → Bool) (add : List TnlaInfo) :
    List Endpoint × List Endpoint :=
  ((add.map (·.endpoint)).filter canEstablish,
    (add.map (·.endpoint)).filter (fun e => !canEstablish e))

/-- Every requested association is reported in exactly one of the two lists. -/
theorem tnlaReport_exactly (can : Endpoint → Bool) (add : List TnlaInfo) (i : TnlaInfo)
    (h : i ∈ add) :
    (i.endpoint ∈ (tnlaReport can add).1 ∧ i.endpoint ∉ (tnlaReport can add).2) ∨
      (i.endpoint ∈ (tnlaReport can add).2 ∧ i.endpoint ∉ (tnlaReport can add).1) := by
  have hm : i.endpoint ∈ add.map (·.endpoint) := List.mem_map_of_mem h
  cases hc : can i.endpoint <;> simp [tnlaReport, List.mem_filter, hm, hc]

/-- The data held about the peer after an accepted update. -/
@[req "REQ-36423-8.7.2.2-005" "REQ-36423-8.7.2.2-006" "REQ-36423-8.7.2.2-009"
  "REQ-36423-8.7.2.2-031"]
def applyUpdate (p : IfPolicy) (canEstablish : Endpoint → Bool) (u : ConfigUpdate)
    (s : PeerState) : PeerState :=
  { data :=
      { s.data with
        cells := applyCells u s.data.cells
        protectedResources := newer u.protectedResources s.data.protectedResources
        tnlAddress := if p.usesTnlAddress then newer u.tnlAddress s.data.tnlAddress
          else s.data.tnlAddress }
    associations := applyAssociations canEstablish u s.associations }

/-- An update without any IE changes nothing. -/
@[req "REQ-36423-8.7.2.2-023"]
theorem applyUpdate_empty (p : IfPolicy) (can : Endpoint → Bool) (s : PeerState) :
    applyUpdate p can {} s = s := by
  have hc : applyCells {} s.data.cells = s.data.cells := by
    have : modifyCell [] = id := by funext c; rfl
    simp [applyCells, this]
  have ha : applyAssociations can {} s.associations = s.associations := by
    simp [applyAssociations]
  unfold applyUpdate
  rw [hc, ha]
  cases p.usesTnlAddress <;> simp [newer]

/-! ## Answering an update -/

/-- `EN-DC CONFIGURATION UPDATE ACKNOWLEDGE`. -/
structure UpdateAck where
  /-- `List of Served NR Cells`, generated from the cell assistance information. -/
  cells : List ServedCell := []
  protectedResources : Option Nat := none
  tnlAddress : Option Nat := none
  tnlaSetup : List Endpoint := []
  tnlaFailed : List Endpoint := []
  measurementTiming : List (Nat × Nat) := []
  deriving DecidableEq, Repr

/-- The node's answer: an update it cannot accept leaves the configuration data as it was and is
answered with `EN-DC CONFIGURATION UPDATE FAILURE`. -/
@[req "REQ-36423-8.7.2.2-003" "REQ-36423-8.7.2.2-022" "REQ-36423-8.7.2.3-001"
  "REQ-36423-8.7.2.3-003"]
def respondUpdate (p : IfPolicy) (node : LocalNode) (canEstablish : Endpoint → Bool)
    (u : ConfigUpdate) (s : PeerState) : PeerState × Except SetupFailure UpdateAck :=
  if node.accepts then
    let report := tnlaReport canEstablish u.tnlaAdd
    let cells := match u.cellAssistance with
      | none => []
      | some w => (servedList p (some w) node.cells).1
    (applyUpdate p canEstablish u s,
      .ok { cells := cells
            tnlaSetup := report.1
            tnlaFailed := report.2
            protectedResources := node.protectedResources
            tnlAddress := node.tnlAddress
            measurementTiming := measurementTimingList p node u.measurementTimingRequest })
  else
    (s, .error { cause := node.rejectCause, timeToWait := node.timeToWait })

/-- A rejected update changes nothing. -/
theorem respondUpdate_failure (p : IfPolicy) (node : LocalNode) (can : Endpoint → Bool)
    (u : ConfigUpdate) (s : PeerState) (f : SetupFailure)
    (h : (respondUpdate p node can u s).2 = .error f) : (respondUpdate p node can u s).1 = s := by
  unfold respondUpdate at h ⊢
  split at h
  · cases h
  · rename_i hn
    simp [hn]

/-- The list of served cells generated from the cell assistance information. -/
@[req "REQ-36423-8.7.2.2-004"]
theorem respondUpdate_assisted (p : IfPolicy) (node : LocalNode) (can : Endpoint → Bool)
    (u : ConfigUpdate) (s : PeerState) (w : List Nat) (a : UpdateAck)
    (hw : u.cellAssistance = some w) (h : (respondUpdate p node can u s).2 = .ok a) :
    a.cells = (servedList p (some w) node.cells).1 := by
  unfold respondUpdate at h
  split at h
  · cases h
    simp [hw]
  · cases h

/-- The acknowledgement of an accepted update applies the peer's information. -/
@[req "REQ-36423-8.7.2.2-010" "REQ-36423-8.7.2.2-032"]
def applyAck (p : IfPolicy) (a : UpdateAck) (s : PeerState) : PeerState :=
  { s with data :=
      { s.data with
        cells := s.data.cells.map (modifyCell (a.cells.map (fun c => (c.cgi, c))))
        tnlAddress := if p.usesTnlAddress then newer a.tnlAddress s.data.tnlAddress
          else s.data.tnlAddress } }

/-- The intended TDD configurations of updated cells, which may be forwarded to neighbours. -/
@[req "REQ-36423-8.7.2.2-019" "REQ-36423-8.7.2.2-020" "REQ-36423-8.7.2.2-045"
  "REQ-36423-8.7.2.2-046"]
def tddToForwardAfter (u : ConfigUpdate) : List (Nat × Nat) :=
  tddToForward (u.add ++ u.modify.map (·.2))

/-- The CSI-RS and measurement timing information of the cells of an update. -/
@[req "REQ-36423-8.7.2.2-012" "REQ-36423-8.7.2.2-013" "REQ-36423-8.7.2.2-034"
  "REQ-36423-8.7.2.2-035"]
def csiRsAfter (u : ConfigUpdate) : List (Nat × Option Nat × Option Nat) :=
  csiRsKnowledge (u.add ++ u.modify.map (·.2))

/-- The intended TDD configurations to take into account for cross-link interference
management. -/
@[req "REQ-36423-8.7.1.2-017" "REQ-36423-8.7.1.2-034" "REQ-36423-8.7.2.2-015"
  "REQ-36423-8.7.2.2-043"]
def crossLinkPatterns (s : PeerState) : List (Nat × Nat) := tddToForward s.data.cells

/-- Protected E-UTRA resources stay valid until an update carries new ones. -/
@[req "REQ-36423-8.7.1.2-009" "REQ-36423-8.7.1.2-025"]
theorem applyUpdate_protected (p : IfPolicy) (can : Endpoint → Bool) (u : ConfigUpdate)
    (s : PeerState) (h : u.protectedResources = none) :
    (applyUpdate p can u s).data.protectedResources = s.data.protectedResources := by
  simp [applyUpdate, newer, h]

/-! ## Cell activation -/

/-- `EN-DC CELL ACTIVATION`: the en-gNB switches on the cells it can; the response lists them,
and a request for which none can be activated fails. -/
@[req "REQ-36423-8.7.3.2-001" "REQ-36423-8.7.3.3-001"]
def activateCells (canActivate : Nat → Bool) (requested : List Nat) :
    Except Cause (List Nat) :=
  let done := requested.filter canActivate
  if done.isEmpty then .error .unspecified else .ok done

/-- The activated cells are requested ones, and there is at least one. -/
theorem activateCells_sound (can : Nat → Bool) (req done : List Nat)
    (h : activateCells can req = .ok done) :
    done ≠ [] ∧ ∀ c ∈ done, c ∈ req ∧ can c = true := by
  simp only [activateCells] at h
  split at h
  · cases h
  · rename_i he
    cases h
    refine ⟨by simpa [List.isEmpty_iff] using he, fun c hc => ?_⟩
    exact List.mem_filter.mp hc

/-- Whether the en-gNB sends a configuration update: a change of the activation state of the
cells that the eNB asked to activate is not a reason for one. -/
@[req "REQ-36423-8.7.3.2-003"]
def updateNeeded (activationChanged activatedOnRequest : List Nat) (otherChanges : Bool) :
    Bool :=
  otherChanges || activationChanged.any (fun c => !activatedOnRequest.contains c)

theorem updateNeeded_activation (changed requested : List Nat)
    (h : ∀ c ∈ changed, c ∈ requested) : updateNeeded changed requested false = false := by
  simpa [updateNeeded] using h

end FiveGLean.TS36423.EnDc
