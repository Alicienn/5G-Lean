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

/-- A requested bearer or channel. -/
structure Req where
  kind : Kind
  id : Nat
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

/-- The QoS information of a requested DRB. -/
structure DrbQos where
  eutran : Bool := false
  gbr : Bool := false
  gbrQosInfo : Bool := false
  gbrFlowInfo : Bool := false
  delayCritical : Bool := false
  maxDataBurst : Bool := false
  deriving DecidableEq, Repr, Inhabited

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
  else if !r.items.isEmpty && (established v.decide r.items).isEmpty then
    .error { cause := "no bearer can be established", requestedTarget := target }
  else .ok (setupLists (fun _ => false) v.decide r.items)

/-- A successful setup with requested items establishes at least one of them. -/
theorem setup_establishes (v : DuView) (r : SetupReq) (res : SetupLists)
    (h : setup v r = .ok res) (hne : r.items ≠ []) : established v.decide r.items ≠ [] := by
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
  /-- Cells prepared for conditional mobility or LTM under this association. -/
  prepared : List Nat := []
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

/-- The gNB-DU releases all the resources of the context and answers with a UE CONTEXT
RELEASE COMPLETE. The context is gone even if it was never set up with bearers. -/
@[req "REQ-38473-8.3.3.2-001" "REQ-38473-8.3.3.2-011" "REQ-38473-8.3.2.2-005"]
def release (s : State) (du : Nat) : State × Bool :=
  (List.filter (·.duId != du) s, true)

theorem release_gone (s : State) (du : Nat) : lookup (release s du).1 du = none := by
  simp only [release, lookup, List.find?_eq_none, List.mem_filter]
  intro x hx
  simpa using hx.2

theorem release_keeps_others (s : State) (du : Nat) (c : Ctx) (h : c ∈ s) (hc : c.duId ≠ du) :
    c ∈ (release s du).1 :=
  List.mem_filter.mpr ⟨h, by simpa using hc⟩

/-- Cancelling prepared candidates affects those of this association only; a candidate that
was not prepared here is ignored. -/
@[req "REQ-38473-8.3.3.4-001" "REQ-38473-8.3.3.4-002" "REQ-38473-8.3.4.4-004"
  "REQ-38473-8.3.4.4-006"]
def cancelCandidates (c : Ctx) (cancel : List Nat) : Ctx :=
  { c with prepared := c.prepared.filter (fun x => !cancel.contains x) }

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

/-! ## UE Context Modification (8.3.4) -/

/-- A UE CONTEXT MODIFICATION REQUEST as far as bearers go. -/
structure ModReq where
  setup : List Req := []
  modify : List Req := []
  releaseBh : List Nat := []
  releaseDrbs : List Nat := []
  spCell : Option Nat := none
  choTrigger : Option String := none
  ltmModify : Bool := false
  csiConfig : Bool := false
  ltmCommandTriggered : Bool := false
  txDirectLists : Nat := 0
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
  ⟨ofKind .drb (established d r.setup), failedOfKind .drb (failed d r.setup),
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

/-- Why a modification request fails as a whole. -/
def modFailureCause (acceptsCell : Nat → Bool) (d : Decide) (r : ModReq) : Option String :=
  if r.txDirectLists > 1 then some "logical error: several Uplink TxDirectCurrent lists"
  else if (r.choTrigger == some "CHO-initiation" || r.choTrigger == some "CHO-replace") &&
      r.spCell.isNone then some "SpCell ID missing"
  else if r.ltmModify && r.spCell.isNone && !r.csiConfig then some "LTM target missing"
  else if r.spCell.any (fun c => !acceptsCell c) then some "SpCell not accepted"
  else if r.ltmCommandTriggered then some "LTM command already triggered"
  else if !(r.setup ++ r.modify).isEmpty && (established d (r.setup ++ r.modify)).isEmpty then
    some "no modification possible"
  else none

/-- A failure message of the UE Context Modification. -/
structure ModFailure where
  cause : String
  requestedTarget : Option Nat := none
  deriving DecidableEq, Repr, Inhabited

/-- The gNB-DU performs the modifications and reports them, or fails the procedure; a failed
CHO initiation names the requested target cell. -/
@[req "REQ-38473-8.3.4.2-001" "REQ-38473-8.3.4.3-001" "REQ-38473-8.3.4.3-002"
  "REQ-38473-8.3.4.3-003"]
def modify (acceptsCell : Nat → Bool) (d : Decide) (r : ModReq) (c : Ctx) :
    Except ModFailure Ctx :=
  match modFailureCause acceptsCell d r with
  | some cause =>
    .error ⟨cause, if r.choTrigger == some "CHO-initiation" then r.spCell else none⟩
  | none =>
    .ok { c with
      drbs := c.drbs.filter (fun x => !r.releaseDrbs.contains x) ++
        (ofKind .drb (established d r.setup)).map (·.id),
      srbs := c.srbs ++ (ofKind .srb (established d r.setup)).map (·.id),
      bhChannels := c.bhChannels.filter (fun x => !r.releaseBh.contains x) ++
        (ofKind .bhRlc (established d r.setup)).map (·.id) }

/-- A CHO initiation or replacement without the SpCell ID fails. -/
@[req "REQ-38473-8.3.4.3-004"]
theorem cho_needs_spcell (a : Nat → Bool) (d : Decide) (r : ModReq) (c : Ctx)
    (h : r.choTrigger = some "CHO-initiation" ∨ r.choTrigger = some "CHO-replace")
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

/-- Releasing BH RLC channels removes them; a successful modification releases all listed
channels that it does not establish again. -/
@[req "REQ-38473-8.3.4.2-039"]
theorem modify_releases_bh (a : Nat → Bool) (d : Decide) (r : ModReq) (c c' : Ctx)
    (h : modify a d r c = .ok c') (x : Nat) (hx : x ∈ r.releaseBh)
    (hn : x ∉ (ofKind .bhRlc (established d r.setup)).map (·.id)) : x ∉ c'.bhChannels := by
  unfold modify at h
  split at h
  · cases h
  · cases h
    simp only [List.mem_append, not_or]
    refine ⟨fun hm => ?_, hn⟩
    have := (List.mem_filter.mp hm).2
    simp [hx] at this

/-- Only one of the three Uplink TxDirectCurrent lists may be in a request; more is a logical
error. -/
@[req "REQ-38473-8.3.4.2-088" "REQ-38473-8.3.4.4-005"]
theorem txDirect_logical_error (a : Nat → Bool) (d : Decide) (r : ModReq) (c : Ctx)
    (h : r.txDirectLists > 1) : ∃ f, modify a d r c = .error f := by
  refine ⟨⟨"logical error: several Uplink TxDirectCurrent lists",
    if r.choTrigger == some "CHO-initiation" then r.spCell else none⟩, ?_⟩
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
