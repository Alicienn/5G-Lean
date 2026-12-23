/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38473.Base

/-!
# F1AP UE context management (TS 38.473 clause 8.3)

The gNB-DU side of the UE context: setup with a result for every requested bearer and the
failure cases, release, modification with its setup, modified and failed lists, and the
gNB-DU initiated modification that the gNB-CU confirms or refuses. The effect of the single
IEs is in the rule tables (`Rules/UeSetup.lean`, `Rules/UeModification.lean`).
-/

namespace FiveGLean.TS38473.UeContext

/-! ## Results for requested bearers -/

/-- The bearers and channels that a request can ask for. -/
inductive Kind where
  | drb
  | srb
  | bhRlc
  | slDrb
  | uuRlc
  | pc5Rlc
  deriving DecidableEq, Repr, Inhabited

/-- The QoS information of a requested DRB. -/
structure DrbQos where
  eutran : Bool := false
  gbr : Bool := false
  gbrQosInfo : Bool := false
  gbrFlowInfo : Bool := false
  delayCritical : Bool := false
  maxDataBurst : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- A requested bearer or channel; the QoS information matters for DRBs only. -/
structure Req where
  kind : Kind
  id : Nat
  qos : DrbQos := {}
  deriving DecidableEq, Repr, Inhabited

/-- A failed item with the cause, precise enough for the gNB-CU to know why. -/
structure Failed where
  item : Req
  cause : String
  deriving DecidableEq, Repr, Inhabited

/-- The gNB-DU's decision for each requested item: a cause when it cannot establish it. -/
abbrev Decide := Req → Option String

/-- The items established. -/
def established (d : Decide) (l : List Req) : List Req := l.filter fun r => (d r).isNone

/-- The items that failed, each with its cause. -/
def failed (d : Decide) (l : List Req) : List Failed :=
  l.filterMap fun r => (d r).map fun c => ⟨r, c⟩

/-- The list of one kind of item, such as the DRB Setup List. -/
def ofKind (k : Kind) (l : List Req) : List Req := l.filter (·.kind == k)

/-- The failed list of one kind of item. -/
def failedOfKind (k : Kind) (l : List Failed) : List Failed := l.filter (·.item.kind == k)

/-- Every requested item is reported: in the setup list, or in the failed list with a cause,
never both. -/
@[req "REQ-38473-8.3.1.2-052" "REQ-38473-8.3.1.2-066" "REQ-38473-8.3.4.2-092"
  "REQ-38473-8.3.4.2-123"]
theorem reported_once (d : Decide) (l : List Req) (r : Req) (h : r ∈ l) :
    (r ∈ established d l ∧ ∀ f ∈ failed d l, f.item ≠ r) ∨
      (r ∉ established d l ∧ ∃ c, ⟨r, c⟩ ∈ failed d l) := by
  cases hd : d r with
  | none =>
    refine Or.inl ⟨List.mem_filter.mpr ⟨h, by simp [hd]⟩, ?_⟩
    intro f hf he
    obtain ⟨x, _, hx⟩ := List.mem_filterMap.mp hf
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hx
    have : x = r := he
    subst this
    rw [hd] at hc
    cases hc
  | some c =>
    refine Or.inr ⟨fun hm => ?_, c, List.mem_filterMap.mpr ⟨r, h, by simp [hd]⟩⟩
    have := (List.mem_filter.mp hm).2
    simp [hd] at this

/-- The lists of the response to a UE Context Setup Request (the SRB setup list is only
filled when CA based PDCP duplication is initiated for the SRB). -/
structure SetupLists where
  drbSetup : List Req
  drbFailed : List Failed
  srbSetup : List Req
  srbFailed : List Failed
  bhSetup : List Req
  bhFailed : List Failed
  slSetup : List Req
  slFailed : List Failed
  uuSetup : List Req
  uuFailed : List Failed
  pc5Setup : List Req
  pc5Failed : List Failed
  deriving Repr

@[req "REQ-38473-8.3.1.2-053" "REQ-38473-8.3.1.2-054"]
def drbLists (d : Decide) (l : List Req) : List Req × List Failed :=
  (ofKind .drb (established d l), failedOfKind .drb (failed d l))

@[req "REQ-38473-8.3.1.2-055" "REQ-38473-8.3.1.2-056"]
def srbLists (caDuplication : Nat → Bool) (d : Decide) (l : List Req) :
    List Req × List Failed :=
  ((ofKind .srb (established d l)).filter fun r => caDuplication r.id,
   failedOfKind .srb (failed d l))

@[req "REQ-38473-8.3.1.2-057" "REQ-38473-8.3.1.2-058"]
def bhLists (d : Decide) (l : List Req) : List Req × List Failed :=
  (ofKind .bhRlc (established d l), failedOfKind .bhRlc (failed d l))

@[req "REQ-38473-8.3.1.2-059" "REQ-38473-8.3.1.2-060"]
def slLists (d : Decide) (l : List Req) : List Req × List Failed :=
  (ofKind .slDrb (established d l), failedOfKind .slDrb (failed d l))

@[req "REQ-38473-8.3.1.2-061" "REQ-38473-8.3.1.2-062"]
def uuLists (d : Decide) (l : List Req) : List Req × List Failed :=
  (ofKind .uuRlc (established d l), failedOfKind .uuRlc (failed d l))

@[req "REQ-38473-8.3.1.2-063" "REQ-38473-8.3.1.2-064"]
def pc5Lists (d : Decide) (l : List Req) : List Req × List Failed :=
  (ofKind .pc5Rlc (established d l), failedOfKind .pc5Rlc (failed d l))

/-- All the result lists of a setup response. -/
def setupLists (caDup : Nat → Bool) (d : Decide) (l : List Req) : SetupLists :=
  { drbSetup := (drbLists d l).1, drbFailed := (drbLists d l).2,
    srbSetup := (srbLists caDup d l).1, srbFailed := (srbLists caDup d l).2,
    bhSetup := (bhLists d l).1, bhFailed := (bhLists d l).2,
    slSetup := (slLists d l).1, slFailed := (slLists d l).2,
    uuSetup := (uuLists d l).1, uuFailed := (uuLists d l).2,
    pc5Setup := (pc5Lists d l).1, pc5Failed := (pc5Lists d l).2 }

/-! ## Admission of a data radio bearer (8.3.1.4 and 8.3.4.4) -/

/-- Why a DRB cannot be established: a GBR bearer without its GBR information, or a delay
critical one without a Maximum Data Burst Volume. -/
def qosCause (q : DrbQos) : Option String :=
  if q.eutran && q.gbr && !q.gbrQosInfo then some "GBR QoS information missing"
  else if !q.eutran && q.gbr && !q.gbrFlowInfo then some "GBR QoS flow information missing"
  else if q.delayCritical && !q.maxDataBurst then some "maximum data burst volume missing"
  else none

@[req "REQ-38473-8.3.1.4-001" "REQ-38473-8.3.4.4-001"]
theorem eutran_gbr_without_info_fails (q : DrbQos) (he : q.eutran = true) (hg : q.gbr = true)
    (hi : q.gbrQosInfo = false) : (qosCause q).isSome = true := by
  simp [qosCause, he, hg, hi]

@[req "REQ-38473-8.3.1.4-002" "REQ-38473-8.3.4.4-002"]
theorem gbr_without_flow_info_fails (q : DrbQos) (he : q.eutran = false) (hg : q.gbr = true)
    (hi : q.gbrFlowInfo = false) : (qosCause q).isSome = true := by
  simp [qosCause, he, hg, hi]

@[req "REQ-38473-8.3.1.4-003" "REQ-38473-8.3.4.4-003"]
theorem delay_critical_without_volume_fails (q : DrbQos) (hd : q.delayCritical = true)
    (hm : q.maxDataBurst = false) : (qosCause q).isSome = true := by
  unfold qosCause
  split
  · rfl
  · split
    · rfl
    · simp [hd, hm]

/-- The gNB-DU's decision once the QoS conditions are applied: a DRB with missing QoS
information fails whatever the gNB-DU would otherwise decide. -/
def withQos (d : Decide) : Decide := fun r =>
  if r.kind == .drb then (qosCause r.qos).or (d r) else d r

/-- A DRB that is admitted has complete QoS information. -/
theorem withQos_admits (d : Decide) (r : Req) (hk : r.kind = .drb) (h : withQos d r = none) :
    qosCause r.qos = none := by
  unfold withQos at h
  cases hq : qosCause r.qos with
  | none => rfl
  | some c => simp [hk, hq] at h

/-! ## Reporting in the response -/

/-- The setup list of one kind in the response. -/
def SetupLists.setupOf (s : SetupLists) : Kind → List Req
  | .drb => s.drbSetup
  | .srb => s.srbSetup
  | .bhRlc => s.bhSetup
  | .slDrb => s.slSetup
  | .uuRlc => s.uuSetup
  | .pc5Rlc => s.pc5Setup

/-- The failed list of one kind in the response. -/
def SetupLists.failedOf (s : SetupLists) : Kind → List Failed
  | .drb => s.drbFailed
  | .srb => s.srbFailed
  | .bhRlc => s.bhFailed
  | .slDrb => s.slFailed
  | .uuRlc => s.uuFailed
  | .pc5Rlc => s.pc5Failed

/-- Every requested item is in the setup list of its kind or in the failed list of its kind
with a cause; only an established SRB without CA based duplication is in neither. -/
theorem setupLists_reports (caDup : Nat → Bool) (d : Decide) (l : List Req) (r : Req)
    (h : r ∈ l) (hs : r.kind = .srb → caDup r.id = true) :
    r ∈ (setupLists caDup d l).setupOf r.kind ∨
      ∃ c, ⟨r, c⟩ ∈ (setupLists caDup d l).failedOf r.kind := by
  cases hd : d r with
  | none =>
    have he : r ∈ established d l := List.mem_filter.mpr ⟨h, by simp [hd]⟩
    refine Or.inl ?_
    cases hk : r.kind <;>
      simp_all [SetupLists.setupOf, setupLists, drbLists, srbLists, bhLists, slLists, uuLists,
        pc5Lists, ofKind]
  | some c =>
    have hf : (⟨r, c⟩ : Failed) ∈ failed d l := List.mem_filterMap.mpr ⟨r, h, by simp [hd]⟩
    refine Or.inr ⟨c, ?_⟩
    cases hk : r.kind <;>
      simp_all [SetupLists.failedOf, setupLists, drbLists, srbLists, bhLists, slLists, uuLists,
        pc5Lists, failedOfKind]

/-! ## UE Context Setup (8.3.1) -/

/-- What the gNB-DU knows about a setup request. -/
structure SetupReq where
  items : List Req := []
  spCell : Nat := 0
  candidates : List Nat := []
  conditionalOrLtm : Bool := false
  handoverOrSnAddition : Bool := false
  deriving Repr, Inhabited

/-- A failure message of the UE Context Setup. -/
structure SetupFailure where
  cause : String
  requestedTarget : Option Nat := none
  potentialSpCells : Option (List Nat) := none
  deriving DecidableEq, Repr, Inhabited

/-- The gNB-DU's abilities. `preference` orders the cells it could accept, the lowest value
(the least loaded, say) being the most desired. -/
structure DuView where
  acceptsCell : Nat → Bool
  preference : Nat → Nat
  decide : Decide
  reportPotential : Bool := true
  /-- Whether CA based PDCP duplication is initiated for an SRB. -/
  caDuplication : Nat → Bool := fun _ => false

/-- The Potential SpCell List: acceptable candidates, most desired first. -/
@[req "REQ-38473-8.3.1.3-005"]
def potentialSpCells (v : DuView) (candidates : List Nat) : List Nat :=
  (candidates.filter v.acceptsCell).mergeSort (fun a b => v.preference a ≤ v.preference b)

/-- The list holds acceptable candidate cells only, in order of preference. -/
theorem potentialSpCells_mem (v : DuView) (c : List Nat) :
    ∀ x ∈ potentialSpCells v c, x ∈ c ∧ v.acceptsCell x = true := by
  intro x hx
  have := (List.mergeSort_perm _ _).mem_iff.mp hx
  exact List.mem_filter.mp this

theorem potentialSpCells_sorted (v : DuView) (c : List Nat) :
    (potentialSpCells v c).Pairwise (fun a b => v.preference a ≤ v.preference b) := by
  have h := List.pairwise_mergeSort (le := fun a b => decide (v.preference a ≤ v.preference b))
    (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
    (c.filter v.acceptsCell)
  unfold potentialSpCells
  exact h.imp (by simp)

/-- The gNB-DU accepts the setup, or fails it: when it cannot accept the SpCell, or cannot
establish even one bearer. A failure of a conditional or LTM setup names the requested
target cell, and the potential SpCells are offered when the SpCell is not accepted. -/
@[req "REQ-38473-8.3.1.3-001" "REQ-38473-8.3.1.3-002" "REQ-38473-8.3.1.3-003"
  "REQ-38473-8.3.1.3-004"]
def setup (v : DuView) (r : SetupReq) : Except SetupFailure SetupLists :=
  let target := if r.conditionalOrLtm then some r.spCell else none
  if !v.acceptsCell r.spCell then
    .error { cause := "SpCell not accepted", requestedTarget := target,
             potentialSpCells := if v.reportPotential && !r.candidates.isEmpty then
               some (potentialSpCells v r.candidates) else none }
  else if !r.items.isEmpty && (established (withQos v.decide) r.items).isEmpty then
    .error { cause := "no bearer can be established", requestedTarget := target }
  else .ok (setupLists v.caDuplication (withQos v.decide) r.items)

/-- A successful setup with requested items establishes at least one of them. -/
theorem setup_establishes (v : DuView) (r : SetupReq) (res : SetupLists)
    (h : setup v r = .ok res) (hne : r.items ≠ []) :
    established (withQos v.decide) r.items ≠ [] := by
  unfold setup at h
  simp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i hn
      intro he
      apply hn
      simp [he, hne]

/-- A successful setup never admits a DRB that lacks the QoS information it needs. -/
theorem setup_rejects_incomplete_qos (v : DuView) (r : SetupReq) (res : SetupLists)
    (h : setup v r = .ok res) (x : Req) (hx : x ∈ res.drbSetup) : qosCause x.qos = none := by
  unfold setup at h
  simp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h
      obtain ⟨he, hk⟩ := List.mem_filter.mp hx
      obtain ⟨_, hn⟩ := List.mem_filter.mp he
      exact withQos_admits v.decide x (by simpa using hk) (by simpa using hn)

/-- A request whose SpCell is refused fails. -/
theorem setup_bad_spcell (v : DuView) (r : SetupReq) (h : v.acceptsCell r.spCell = false) :
    ∃ f, setup v r = .error f := by
  unfold setup
  simp [h]

/-- A Potential SpCell List without any item tells the gNB-CU that no candidate is
acceptable. -/
@[req "REQ-38473-8.3.1.3-006"]
def candidatesLeft (candidates : List Nat) : Option (List Nat) → List Nat
  | some [] => []
  | some l => l
  | none => candidates

/-- The gNB-CU initiates the setup for handover or secondary node addition only with at
least one DRB, or one BH RLC channel for an IAB-MT. -/
@[req "REQ-38473-8.3.1.2-075"]
def cuMayInitiate (r : SetupReq) : Bool :=
  !r.handoverOrSnAddition || r.items.any (fun i => i.kind == .drb || i.kind == .bhRlc)

/-- Uplink transport of a DRB: two UL tunnels are answered by two DL tunnels and two RLC
entities (packet duplication); one or two additional ones by as many. -/
@[req "REQ-38473-8.3.1.2-037" "REQ-38473-8.3.1.2-038"]
def dlTunnelsFor (ulTunnels additionalUl : Nat) : Nat × Nat :=
  (min ulTunnels 2, min additionalUl 2)

/-! ## The context and its release (8.3.2 and 8.3.3) -/

/-- A UE context of the gNB-DU. -/
structure Ctx where
  cuId : Nat
  duId : Nat
  drbs : List Nat := []
  srbs : List Nat := []
  bhChannels : List Nat := []
  /-- Cells prepared for conditional mobility under this association. -/
  prepared : List Nat := []
  /-- LTM candidate cells of this association. -/
  ltmCells : List Nat := []
  /-- Whether an SRS configuration (the positioning context) exists. -/
  srsConfigured : Bool := false
  /-- Bearers configured for SDT, with their F1-U connections. -/
  sdtBearers : List Nat := []
  /-- The L1/L2 configuration in use, and one not yet confirmed by the gNB-CU. -/
  config : Nat := 0
  pending : Option Nat := none
  deriving DecidableEq, Repr, Inhabited

/-- The state of the gNB-DU: the contexts of the UEs that have a logical connection. -/
abbrev State := List Ctx

/-- Whether a logical connection exists for these IDs. -/
def lookup (s : State) (du : Nat) : Option Ctx := List.find? (·.duId == du) s

/-- A setup opens the UE-associated logical F1 connection when there is none. -/
@[req "REQ-38473-8.3.1.2-001"]
def establish (s : State) (c : Ctx) : State :=
  match lookup s c.duId with
  | some _ => s
  | none => List.cons c s

theorem establish_has (s : State) (c : Ctx) : (lookup (establish s c) c.duId).isSome = true := by
  unfold establish
  cases h : lookup s c.duId with
  | some x => simp [h]
  | none => simp [lookup]

/-- What the gNB-CU does with the CellGroupConfig of a successful setup. -/
inductive RrcAction where
  /-- RRC Reconfiguration or resume carrying the CellGroupConfig, unchanged. -/
  | toConnected (cellGroupConfig : List UInt8)
  | ignoreCellGroupConfig
  deriving DecidableEq, Repr, Inhabited

/-- Except for RACH based SDT and BWP specific ServingCellMO, the gNB-CU sends the UE to
RRC_CONNECTED and forwards the CellGroupConfig transparently. -/
@[req "REQ-38473-8.3.1.2-002"]
def rrcAction (rachSdt bwpServingCellMo : Bool) (cellGroupConfig : List UInt8) : RrcAction :=
  if rachSdt || bwpServingCellMo then .ignoreCellGroupConfig
  else .toConnected cellGroupConfig

theorem rrcAction_transparent (c : List UInt8) :
    rrcAction false false c = .toConnected c := rfl

/-! ## Which QoS IE a bearer or BH channel carries (9.2.2.1 and 9.2.2.7) -/

/-- A DRB carries the E-UTRAN QoS IE for EN-DC and the DRB Information IE for NG-RAN. -/
@[req "REQ-38473-9.2.2.1-006" "REQ-38473-9.2.2.1-007" "REQ-38473-9.2.2.7-010"
  "REQ-38473-9.2.2.7-011"]
def drbQosIe (endc : Bool) : String := if endc then "E-UTRAN QoS" else "DRB Information"

/-- A BH RLC channel carries the E-UTRAN QoS for EN-DC and the QoS flow level one for SA. -/
@[req "REQ-38473-9.2.2.1-008" "REQ-38473-9.2.2.1-009" "REQ-38473-9.2.2.7-012"
  "REQ-38473-9.2.2.7-013"]
def bhQosIe (endc : Bool) : String :=
  if endc then "E-UTRAN BH RLC CH QoS" else "BH RLC CH QoS"

/-- The channels to be modified follow the same choice as the channels to be set up. -/
@[req "REQ-38473-9.2.2.7-014" "REQ-38473-9.2.2.7-015"]
theorem bhQosIe_modified :
    bhQosIe false = "BH RLC CH QoS" ∧ bhQosIe true = "E-UTRAN BH RLC CH QoS" := ⟨rfl, rfl⟩

/-- Cancelling prepared candidates affects those of this association only; a candidate that
was not prepared here is ignored. -/
@[req "REQ-38473-8.3.3.4-001" "REQ-38473-8.3.3.4-002" "REQ-38473-8.3.4.4-004"
  "REQ-38473-8.3.4.4-006"]
def cancelCandidates (c : Ctx) (cancel : List Nat) : Ctx :=
  { c with prepared := c.prepared.filter (fun x => !cancel.contains x) }

/-- A UE CONTEXT RELEASE COMMAND. -/
structure ReleaseCmd where
  du : Nat
  oldDu : Option Nat := none
  /-- Candidate Cells To Be Cancelled List. -/
  cancel : Option (List Nat) := none
  /-- LTM Cells To Be Released List. -/
  ltmRelease : Option (List Nat) := none
  /-- Positioning Context Reservation Indication. -/
  keepPositioning : Bool := false
  /-- CG-SDT Kept Indicator set to "true". -/
  keepCgSdt : Bool := false
  deriving Repr, Inhabited

/-- With a list of cells to cancel or release, the command cancels those preparations only;
the context stays. -/
def ReleaseCmd.cellsOnly (cmd : ReleaseCmd) : Bool := cmd.cancel.isSome || cmd.ltmRelease.isSome

/-- What the gNB-DU still holds after releasing a context. -/
structure Retained where
  du : Nat
  /-- The positioning context, with its SRS configuration. -/
  srs : Bool
  /-- The F1-U connections of the SDT bearers. -/
  sdtBearers : List Nat
  deriving DecidableEq, Repr, Inhabited

/-- What survives the release of a context. -/
@[req "REQ-38473-8.3.3.2-002" "REQ-38473-8.3.3.2-007"]
def retain (cmd : ReleaseCmd) (c : Ctx) : Option Retained :=
  let srs := cmd.keepPositioning && c.srsConfigured
  let sdt := if cmd.keepCgSdt then c.sdtBearers else []
  if srs || !sdt.isEmpty then some ⟨c.duId, srs, sdt⟩ else none

/-- Whether the command releases this context as a whole. -/
def ReleaseCmd.releases (cmd : ReleaseCmd) (c : Ctx) : Bool :=
  cmd.oldDu == some c.duId || (!cmd.cellsOnly && c.duId == cmd.du)

/-- The preparations that the command cancels in its own context. -/
@[req "REQ-38473-8.3.3.2-006" "REQ-38473-8.3.3.2-008"]
def cancelListed (cmd : ReleaseCmd) (c : Ctx) : Ctx :=
  if c.duId == cmd.du then
    let c' := cancelCandidates c (cmd.cancel.getD [])
    { c' with ltmCells := c'.ltmCells.filter (fun x => !(cmd.ltmRelease.getD []).contains x) }
  else c

/-- The gNB-DU releases the resources of the context, and of the old gNB-DU UE F1AP ID when
one is given, or only cancels the listed cells. It returns the new state and what it keeps.
A UE CONTEXT RELEASE COMPLETE follows in every case. -/
@[req "REQ-38473-8.3.3.2-001" "REQ-38473-8.3.3.2-003" "REQ-38473-8.3.3.2-011"
  "REQ-38473-8.3.2.2-005"]
def release (s : State) (cmd : ReleaseCmd) : State × List Retained :=
  ((List.filter (fun c => !cmd.releases c) s).map (cancelListed cmd),
   (List.filter cmd.releases s).filterMap (retain cmd))

theorem cancelListed_duId (cmd : ReleaseCmd) (c : Ctx) : (cancelListed cmd c).duId = c.duId := by
  unfold cancelListed
  split <;> rfl

/-- Without a list of cells the context is gone. -/
theorem release_gone (s : State) (cmd : ReleaseCmd) (h : cmd.cellsOnly = false) :
    lookup (release s cmd).1 cmd.du = none := by
  simp only [release, lookup, List.find?_eq_none, List.mem_map, List.mem_filter]
  rintro y ⟨x, ⟨_, hx⟩, rfl⟩
  rw [cancelListed_duId]
  intro hd
  simp [ReleaseCmd.releases, h, beq_iff_eq.mp hd] at hx

/-- With a list of cells the context stays, with all its bearers and channels; only the
listed preparations go. -/
theorem release_cells_only (s : State) (cmd : ReleaseCmd) (c : Ctx) (h : c ∈ s)
    (hd : c.duId = cmd.du) (hc : cmd.cellsOnly = true) (ho : cmd.oldDu ≠ some c.duId) :
    ∃ c' ∈ (release s cmd).1, c'.duId = c.duId ∧ c'.drbs = c.drbs ∧ c'.srbs = c.srbs ∧
      c'.bhChannels = c.bhChannels ∧
      c'.prepared = c.prepared.filter (fun x => !(cmd.cancel.getD []).contains x) := by
  have hr : cmd.releases c = false := by simp [ReleaseCmd.releases, hc, ho]
  refine ⟨cancelListed cmd c, List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨h, by simp [hr]⟩, rfl⟩,
    ?_⟩
  unfold cancelListed
  simp [hd, cancelCandidates]

/-- A release leaves the other contexts alone. -/
theorem release_keeps_others (s : State) (cmd : ReleaseCmd) (c : Ctx) (h : c ∈ s)
    (hc : c.duId ≠ cmd.du) (ho : cmd.oldDu ≠ some c.duId) : c ∈ (release s cmd).1 := by
  have hr : cmd.releases c = false := by simp [ReleaseCmd.releases, hc, ho]
  have hid : cancelListed cmd c = c := by simp [cancelListed, hc]
  exact List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨h, by simp [hr]⟩, hid⟩

/-- The positioning context survives a release that says so. -/
theorem release_keeps_positioning (s : State) (cmd : ReleaseCmd) (c : Ctx) (h : c ∈ s)
    (hd : c.duId = cmd.du) (hc : cmd.cellsOnly = false) (hk : cmd.keepPositioning = true)
    (hs : c.srsConfigured = true) : ∃ r ∈ (release s cmd).2, r.du = c.duId ∧ r.srs = true := by
  have hr : cmd.releases c = true := by simp [ReleaseCmd.releases, hc, hd]
  refine ⟨⟨c.duId, true, if cmd.keepCgSdt then c.sdtBearers else []⟩,
    List.mem_filterMap.mpr ⟨c, List.mem_filter.mpr ⟨h, hr⟩, ?_⟩, rfl, rfl⟩
  simp [retain, hk, hs]

/-- The gNB-CU, too, ignores cells that were not prepared under this association. -/
@[req "REQ-38473-8.3.2.3-001" "REQ-38473-8.3.2.3-002" "REQ-38473-8.3.5.3-001"
  "REQ-38473-8.3.5.3-002"]
def cancelAtCu (prepared cancel : List Nat) : List Nat :=
  cancel.filter (prepared.contains ·)

theorem cancelCandidates_keeps (c : Ctx) (cancel : List Nat) (x : Nat) (h : x ∈ c.prepared)
    (hx : x ∉ cancel) : x ∈ (cancelCandidates c cancel).prepared :=
  List.mem_filter.mpr ⟨h, by simpa using hx⟩

theorem cancelAtCu_associated (p c : List Nat) : ∀ x ∈ cancelAtCu p c, x ∈ p := by
  intro x hx
  simpa using (List.mem_filter.mp hx).2

/-- After an Access Success the gNB-CU holds the other preparations of this gNB-DU as
cancelled, except in case of subsequent mobility, where they are kept. -/
@[req "REQ-38473-8.3.8.2-001"]
def accessSuccess (prepared : List Nat) (cell : Nat) (subsequentMobility : Bool) : List Nat :=
  if subsequentMobility then prepared else prepared.filter (· == cell)

theorem accessSuccess_cancels_others (p : List Nat) (cell : Nat) :
    ∀ x ∈ accessSuccess p cell false, x = cell := by
  intro x hx
  simpa using (List.mem_filter.mp hx).2

/-! ## UE Context Modification (8.3.4) -/

/-- The CHO Trigger of the Conditional Intra-DU Mobility Information. -/
inductive ChoTrigger where
  | initiation
  | replace
  | cancel
  deriving DecidableEq, Repr, Inhabited

/-- A UE CONTEXT MODIFICATION REQUEST as far as the context goes. -/
structure ModReq where
  setup : List Req := []
  modify : List Req := []
  releaseBh : List Nat := []
  releaseDrbs : List Nat := []
  releaseSrbs : List Nat := []
  spCell : Option Nat := none
  choTrigger : Option ChoTrigger := none
  /-- Candidate Cells To Be Cancelled List. -/
  cancel : List Nat := []
  ltmModify : Bool := false
  /-- LTM Cells To Be Released List. -/
  ltmRelease : List Nat := []
  csiConfig : Bool := false
  ltmCommandTriggered : Bool := false
  txDirectLists : Nat := 0
  /-- RRC Reconfiguration Complete Indicator: "true" or "failure". -/
  reconfigComplete : Option Bool := none
  /-- Any other change asked for, such as an RRC message to forward. -/
  otherChange : Bool := false
  deriving Repr, Inhabited

/-- The result lists of a modification response. -/
structure ModLists where
  setup : List Req
  setupFailed : List Failed
  modified : List Req
  modifyFailed : List Failed
  deriving Repr

@[req "REQ-38473-8.3.4.2-093" "REQ-38473-8.3.4.2-094" "REQ-38473-8.3.4.2-095"
  "REQ-38473-8.3.4.2-096"]
def drbModLists (d : Decide) (r : ModReq) : ModLists :=
  ⟨ofKind .drb (established (withQos d) r.setup), failedOfKind .drb (failed (withQos d) r.setup),
   ofKind .drb (established d r.modify), failedOfKind .drb (failed d r.modify)⟩

@[req "REQ-38473-8.3.4.2-097" "REQ-38473-8.3.4.2-098" "REQ-38473-8.3.4.2-099"]
def srbModLists (caDuplication : Nat → Bool) (d : Decide) (r : ModReq) : ModLists :=
  ⟨(ofKind .srb (established d r.setup)).filter (fun x => caDuplication x.id),
   failedOfKind .srb (failed d r.setup),
   (ofKind .srb (established d r.modify)).filter (fun x => caDuplication x.id),
   []⟩

@[req "REQ-38473-8.3.4.2-100" "REQ-38473-8.3.4.2-101" "REQ-38473-8.3.4.2-102"
  "REQ-38473-8.3.4.2-103"]
def bhModLists (d : Decide) (r : ModReq) : ModLists :=
  ⟨ofKind .bhRlc (established d r.setup), failedOfKind .bhRlc (failed d r.setup),
   ofKind .bhRlc (established d r.modify), failedOfKind .bhRlc (failed d r.modify)⟩

@[req "REQ-38473-8.3.4.2-104" "REQ-38473-8.3.4.2-105" "REQ-38473-8.3.4.2-106"
  "REQ-38473-8.3.4.2-107"]
def uuModLists (d : Decide) (r : ModReq) : ModLists :=
  ⟨ofKind .uuRlc (established d r.setup), failedOfKind .uuRlc (failed d r.setup),
   ofKind .uuRlc (established d r.modify), failedOfKind .uuRlc (failed d r.modify)⟩

@[req "REQ-38473-8.3.4.2-108" "REQ-38473-8.3.4.2-109" "REQ-38473-8.3.4.2-110"
  "REQ-38473-8.3.4.2-111"]
def pc5ModLists (d : Decide) (r : ModReq) : ModLists :=
  ⟨ofKind .pc5Rlc (established d r.setup), failedOfKind .pc5Rlc (failed d r.setup),
   ofKind .pc5Rlc (established d r.modify), failedOfKind .pc5Rlc (failed d r.modify)⟩

@[req "REQ-38473-8.3.4.2-112" "REQ-38473-8.3.4.2-113" "REQ-38473-8.3.4.2-114"
  "REQ-38473-8.3.4.2-115"]
def slModLists (d : Decide) (r : ModReq) : ModLists :=
  ⟨ofKind .slDrb (established d r.setup), failedOfKind .slDrb (failed d r.setup),
   ofKind .slDrb (established d r.modify), failedOfKind .slDrb (failed d r.modify)⟩

/-- Whether the request asks for something besides adding or modifying bearers, which the
gNB-DU can perform even when no bearer can be established: releases, cancellations, a new
SpCell and the like. -/
def ModReq.hasOtherChange (r : ModReq) : Bool :=
  !r.releaseBh.isEmpty || !r.releaseDrbs.isEmpty || !r.releaseSrbs.isEmpty ||
    !r.cancel.isEmpty || !r.ltmRelease.isEmpty || r.spCell.isSome ||
    r.reconfigComplete.isSome || r.otherChange

/-- Why a modification request fails as a whole. -/
def modFailureCause (acceptsCell : Nat → Bool) (d : Decide) (r : ModReq) : Option String :=
  if r.txDirectLists > 1 then some "logical error: several Uplink TxDirectCurrent lists"
  else if (r.choTrigger == some .initiation || r.choTrigger == some .replace) &&
      r.spCell.isNone then some "SpCell ID missing"
  else if r.ltmModify && r.spCell.isNone && !r.csiConfig then some "LTM target missing"
  else if r.spCell.any (fun c => !acceptsCell c) then some "SpCell not accepted"
  else if r.ltmCommandTriggered then some "LTM command already triggered"
  else if !(r.setup ++ r.modify).isEmpty &&
      (established (withQos d) (r.setup ++ r.modify)).isEmpty && !r.hasOtherChange then
    some "no modification possible"
  else none

/-- A failure message of the UE Context Modification. -/
structure ModFailure where
  cause : String
  requestedTarget : Option Nat := none
  deriving DecidableEq, Repr, Inhabited

/-- Add IDs to a list, replacing the ones already there. -/
def addIds (old new : List Nat) : List Nat := old.filter (fun x => !new.contains x) ++ new

theorem addIds_nodup {old new : List Nat} (ho : old.Nodup) (hn : new.Nodup) :
    (addIds old new).Nodup := by
  refine List.nodup_append.mpr ⟨ho.filter _, hn, ?_⟩
  intro a ha b hb he
  subst he
  have := (List.mem_filter.mp ha).2
  simp [hb] at this

/-- The IDs of one kind that the request sets up. -/
def setUp (d : Decide) (k : Kind) (r : ModReq) : List Nat :=
  (ofKind k (established (withQos d) r.setup)).map (·.id)

/-- The indication that a reconfiguration was performed makes the pending configuration the
one in use; a failure keeps the old one. -/
@[req "REQ-38473-8.3.4.2-053" "REQ-38473-8.3.4.2-054"]
def reconfigurationDone (c : Ctx) (success : Bool) : Ctx :=
  { c with config := if success then c.pending.getD c.config else c.config, pending := none }

theorem failed_reconfiguration_keeps (c : Ctx) : (reconfigurationDone c false).config = c.config :=
  rfl

theorem successful_reconfiguration_applies (c : Ctx) (n : Nat) (h : c.pending = some n) :
    (reconfigurationDone c true).config = n := by
  simp [reconfigurationDone, h]

/-- The cells prepared for conditional mobility after a request. -/
def preparedAfter (r : ModReq) (c : Ctx) : List Nat :=
  match r.choTrigger, r.spCell with
  | some .initiation, some cell => addIds c.prepared [cell]
  | some .replace, some cell => addIds c.prepared [cell]
  | some .cancel, _ => (cancelCandidates c r.cancel).prepared
  | _, _ => c.prepared

/-- The LTM candidate cells after a request. -/
def ltmAfter (r : ModReq) (c : Ctx) : List Nat :=
  let kept := c.ltmCells.filter (fun x => !r.ltmRelease.contains x)
  match r.ltmModify, r.spCell with
  | true, some cell => addIds kept [cell]
  | _, _ => kept

/-- The context once the modifications of an accepted request are performed. -/
def applyMod (d : Decide) (r : ModReq) (c : Ctx) : Ctx :=
  let c' := match r.reconfigComplete with
    | some ok => reconfigurationDone c ok
    | none => c
  { c' with
    drbs := addIds (c.drbs.filter (fun x => !r.releaseDrbs.contains x)) (setUp d .drb r),
    srbs := addIds (c.srbs.filter (fun x => !r.releaseSrbs.contains x)) (setUp d .srb r),
    bhChannels := addIds (c.bhChannels.filter (fun x => !r.releaseBh.contains x))
      (setUp d .bhRlc r),
    prepared := preparedAfter r c,
    ltmCells := ltmAfter r c }

/-- The gNB-DU performs the modifications and reports them, or fails the procedure; a failed
CHO initiation names the requested target cell. -/
@[req "REQ-38473-8.3.4.2-001" "REQ-38473-8.3.4.3-001" "REQ-38473-8.3.4.3-002"
  "REQ-38473-8.3.4.3-003"]
def modify (acceptsCell : Nat → Bool) (d : Decide) (r : ModReq) (c : Ctx) :
    Except ModFailure Ctx :=
  match modFailureCause acceptsCell d r with
  | some cause =>
    .error ⟨cause, if r.choTrigger == some .initiation then r.spCell else none⟩
  | none => .ok (applyMod d r c)

theorem modify_ok (a : Nat → Bool) (d : Decide) (r : ModReq) (c c' : Ctx)
    (h : modify a d r c = .ok c') : c' = applyMod d r c := by
  unfold modify at h
  split at h
  · cases h
  · cases h
    rfl

/-- A request that releases something is not refused for lack of an admissible bearer. -/
theorem release_is_performable (a : Nat → Bool) (d : Decide) (r : ModReq)
    (h : r.releaseDrbs ≠ []) : modFailureCause a d r ≠ some "no modification possible" := by
  have : r.hasOtherChange = true := by simp [ModReq.hasOtherChange, h]
  unfold modFailureCause
  simp only [this, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false]
  repeat' split
  all_goals decide

/-- A CHO initiation or replacement without the SpCell ID fails. -/
@[req "REQ-38473-8.3.4.3-004"]
theorem cho_needs_spcell (a : Nat → Bool) (d : Decide) (r : ModReq) (c : Ctx)
    (h : r.choTrigger = some .initiation ∨ r.choTrigger = some .replace)
    (hs : r.spCell = none) : ∃ f, modify a d r c = .error f := by
  have : (modFailureCause a d r).isSome = true := by
    unfold modFailureCause
    split
    · rfl
    · rcases h with h | h <;> simp [h, hs]
  obtain ⟨cause, hcause⟩ := Option.isSome_iff_exists.mp this
  exact ⟨_, by unfold modify; rw [hcause]⟩

/-- An LTM modification without SpCell ID and CSI Resource Configuration fails, and so does
a mobility request after an LTM command was triggered. -/
@[req "REQ-38473-8.3.4.3-005" "REQ-38473-8.3.4.3-006"]
theorem ltm_failures (a : Nat → Bool) (d : Decide) (r : ModReq) (c : Ctx)
    (h : (r.ltmModify = true ∧ r.spCell = none ∧ r.csiConfig = false) ∨
      r.ltmCommandTriggered = true) : ∃ f, modify a d r c = .error f := by
  have : (modFailureCause a d r).isSome = true := by
    unfold modFailureCause
    split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · rename_i hn
          split
          · rfl
          · rcases h with ⟨h1, h2, h3⟩ | h
            · simp [h1, h2, h3] at hn
            · simp [h]
  obtain ⟨cause, hcause⟩ := Option.isSome_iff_exists.mp this
  exact ⟨_, by unfold modify; rw [hcause]⟩

/-- A successful modification removes the released BH RLC channels that it does not
establish again. -/
@[req "REQ-38473-8.3.4.2-039"]
theorem modify_releases_bh (a : Nat → Bool) (d : Decide) (r : ModReq) (c c' : Ctx)
    (h : modify a d r c = .ok c') (x : Nat) (hx : x ∈ r.releaseBh)
    (hn : x ∉ setUp d .bhRlc r) : x ∉ c'.bhChannels := by
  rw [modify_ok a d r c c' h]
  simp only [applyMod, addIds, List.mem_append, not_or]
  refine ⟨fun hm => ?_, hn⟩
  have := (List.mem_filter.mp (List.mem_filter.mp hm).1).2
  simp [hx] at this

/-- A DRB of the context after a modification is an old one, or one set up with complete
QoS information. -/
theorem modify_new_drbs (a : Nat → Bool) (d : Decide) (r : ModReq) (c c' : Ctx)
    (h : modify a d r c = .ok c') (x : Nat) (hx : x ∈ c'.drbs) :
    x ∈ c.drbs ∨ ∃ q ∈ r.setup, q.id = x ∧ qosCause q.qos = none := by
  rw [modify_ok a d r c c' h] at hx
  simp only [applyMod, addIds, List.mem_append] at hx
  rcases hx with hx | hx
  · exact Or.inl (List.mem_filter.mp (List.mem_filter.mp hx).1).1
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
    obtain ⟨he, hk⟩ := List.mem_filter.mp hq
    obtain ⟨hm, hn⟩ := List.mem_filter.mp he
    exact Or.inr ⟨q, hm, rfl, withQos_admits d q (by simpa using hk) (by simpa using hn)⟩

/-- A request naming each DRB once leaves no DRB twice in the context. -/
theorem modify_drbs_nodup (a : Nat → Bool) (d : Decide) (r : ModReq) (c c' : Ctx)
    (h : modify a d r c = .ok c') (hc : c.drbs.Nodup) (hr : (r.setup.map (·.id)).Nodup) :
    c'.drbs.Nodup := by
  rw [modify_ok a d r c c' h]
  refine addIds_nodup (hc.filter _) (hr.sublist (List.Sublist.map _ ?_))
  exact List.Sublist.trans List.filter_sublist List.filter_sublist

/-- Only one of the three Uplink TxDirectCurrent lists may be in a request; more is a logical
error. -/
@[req "REQ-38473-8.3.4.2-088" "REQ-38473-8.3.4.4-005"]
theorem txDirect_logical_error (a : Nat → Bool) (d : Decide) (r : ModReq) (c : Ctx)
    (h : r.txDirectLists > 1) : ∃ f, modify a d r c = .error f := by
  refine ⟨⟨"logical error: several Uplink TxDirectCurrent lists",
    if r.choTrigger == some .initiation then r.spCell else none⟩, ?_⟩
  simp [modify, modFailureCause, h]

/-- The CSI resource release lists in a response are ignored by the gNB-CU. -/
@[req "REQ-38473-8.3.1.4-005" "REQ-38473-8.3.4.4-007"]
def cuHonoursCsiReleaseList (_ : String) : Bool := false

/-- A candidate of a "CHO-replace" that was not prepared under this association is ignored. -/
@[req "REQ-38473-8.3.1.4-004"]
def replaceCandidate (c : Ctx) (target : Nat) : Bool := c.prepared.contains target

/-- Additional PDCP duplication tunnels are mirrored in the response and as many additional
RLC entities are set up. -/
@[req "REQ-38473-8.3.4.2-042"]
def additionalRlcEntities (additionalUl : Nat) : Nat := min additionalUl 2

/-- When a DRB with two tunnels is modified to one, duplication is de-configured and the
Duplication Activation IE is not sent for it. -/
@[req "REQ-38473-8.3.4.2-051"]
def sendDuplicationActivation (tunnelsBefore tunnelsAfter : Nat) : Bool :=
  !(tunnelsBefore == 2 && tunnelsAfter == 1)

theorem deconfigured_no_activation : sendDuplicationActivation 2 1 = false := rfl

/-! ## gNB-DU initiated modification (8.3.5) -/

/-- What the gNB-CU answers to a UE CONTEXT MODIFICATION REQUIRED. -/
inductive RequiredAnswer where
  | confirm
  | refuse (cause : String)
  deriving DecidableEq, Repr, Inhabited

/-- The gNB-CU confirms, or refuses when none of the requested modifications can be
performed. -/
@[req "REQ-38473-8.3.5.2A-001"]
def answerRequired (performable : String → Bool) (requested : List String) : RequiredAnswer :=
  if !requested.isEmpty && !(requested.any performable) then .refuse "none can be performed"
  else .confirm

theorem answerRequired_confirm (p : String → Bool) (l : List String) (x : String)
    (hx : x ∈ l) (hp : p x = true) : answerRequired p l = .confirm := by
  unfold answerRequired
  have : l.any p = true := List.any_eq_true.mpr ⟨x, hx, hp⟩
  simp [this]

end FiveGLean.TS38473.UeContext
