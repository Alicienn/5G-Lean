/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36300.Measurement

/-!
# TS 36.300 clauses 10.1.5 to 10.3.1: random access, RAN sharing, RRC_INACTIVE, inter-RAT
measurements and UE capabilities
-/

namespace FiveGLean.TS36300

open FiveGLean.Spec

/-! ## Random access (10.1.5) -/

structure RandomAccessResponse where
  preamble : Nat
  timingAdvance : Nat
  ulGrant : Nat
  tempCRnti : Nat
  deriving DecidableEq, Repr

/-- The response gives at least the preamble identifier, the pTAG timing alignment, an initial
grant and a temporary C-RNTI, which becomes permanent or not at contention resolution. -/
@[req "REQ-36300-10.1.5.1-001"]
def randomAccessResponse (preamble ta grant cRnti : Nat) : RandomAccessResponse :=
  ⟨preamble, ta, grant, cRnti⟩

/-- Contention is resolved early: the eNB does not wait for the NAS reply. -/
@[req "REQ-36300-10.1.5.1-002"]
def mayResolveContention (identityReceived _nasReplyReceived : Bool) : Bool := identityReceived

theorem resolution_without_nas : mayResolveContention true false = true := rfl

/-- For NB-IoT initial access, resume and re-establishment the eNB may send the contention
resolution identity alone, without an RRC message. -/
@[req "REQ-36300-10.1.5.1-003"]
def msg4WithoutRrcAllowed (nbIot : Bool) (causeInitialResumeOrReestablishment : Bool) : Bool :=
  nbIot && causeInitialResumeOrReestablishment

/-- A PDCCH order for the timing advance of an sTAG is sent on the scheduling cell of an
activated SCell of the sTAG, which is not the PSCell. -/
structure STagCell where
  cell : Nat
  activated : Bool
  pscell : Bool
  schedulingCell : Nat
  deriving DecidableEq, Repr

@[req "REQ-36300-10.1.5.2-001" "REQ-36300-10.1.5.2-002"]
def pdcchOrderCells (sTag : List STagCell) : List Nat :=
  (sTag.filter fun c => c.activated && !c.pscell).map (·.schedulingCell)

theorem order_only_via_activated (l : List STagCell) (x : Nat) (h : x ∈ pdcchOrderCells l) :
    ∃ c ∈ l, c.activated = true ∧ c.pscell = false ∧ c.schedulingCell = x := by
  simp only [pdcchOrderCells, List.mem_map, List.mem_filter] at h
  obtain ⟨c, ⟨hc, hf⟩, he⟩ := h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hf
  exact ⟨c, hc, hf.1, hf.2, he⟩

/-! ## Radio access network sharing (10.1.7) -/

/-- One shared cell: its tracking area codes and cell identities per PLMN. -/
structure SharedCell where
  plmns : List Nat
  tac : Nat → Nat
  cellIdentity : Nat → Nat

/-- A single TAC and cell identity valid for all sharing PLMNs. -/
@[req "REQ-36300-10.1.7-002"]
def SharedCell.common (plmns : List Nat) (tac cid : Nat) : SharedCell :=
  ⟨plmns, fun _ => tac, fun _ => cid⟩

theorem common_identity (l : List Nat) (t c : Nat) (p q : Nat) :
    (SharedCell.common l t c).tac p = (SharedCell.common l t c).tac q := rfl

/-- Alternatively, TACs and cell identities valid for a subset of the PLMNs only. -/
@[req "REQ-36300-10.1.7-003"]
def SharedCell.perSubset (plmns : List Nat) (tacOf cidOf : Nat → Nat) : SharedCell :=
  ⟨plmns, tacOf, cidOf⟩

/-- A UE reads up to six PLMN identities and selects one of them. -/
@[req "REQ-36300-10.1.7-004"]
def readPlmns (broadcast : List Nat) : List Nat := broadcast.take 6

theorem read_at_most_six (b : List Nat) : (readPlmns b).length ≤ 6 := by
  simp only [readPlmns, List.length_take]
  omega

/-- E-UTRAN nodes connect to several EPC nodes (S1-flex) and select an MME for the PLMN the UE
indicates; once attached, the UE can point at its MME. -/
structure SharedMme where
  id : Nat
  plmn : Nat
  deriving DecidableEq, Repr

@[req "REQ-36300-10.1.7-001" "REQ-36300-10.1.7-005" "REQ-36300-10.1.7-006"]
def selectMme (mmes : List SharedMme) (plmn : Nat) (indicated : Option Nat) : Option SharedMme :=
  (mmes.find? fun m => m.plmn = plmn && some m.id == indicated).or
    (mmes.find? fun m => m.plmn = plmn)

theorem selected_mme_serves_plmn (l : List SharedMme) (p : Nat) (i : Option Nat) (m : SharedMme)
    (h : selectMme l p i = some m) : m.plmn = p := by
  unfold selectMme at h
  cases h1 : l.find? (fun m => m.plmn = p && some m.id == i) with
  | none =>
    rw [h1] at h
    simpa using List.find?_some h
  | some d =>
    rw [h1] at h
    have hd := List.find?_some h1
    simp only [Option.some_or, Option.some.injEq] at h
    subst h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
    exact hd.1

/-- Roaming and access restrictions of connected UEs follow clause 10.4. -/
@[req "REQ-36300-10.1.7-007"]
def sharedRestrictionSource : String := "clause 10.4"

/-! ## RRC_INACTIVE in ng-eNB cells (10.1.9) -/

inductive RanNode where | gnb | ngEnb
  deriving DecidableEq, Repr

/-- The procedures of the 5G stage 2 apply with the ng-eNB in place of the gNB. -/
@[req "REQ-36300-10.1.9.1-001" "REQ-36300-10.1.9.4.1-001" "REQ-36300-10.1.9.4.2-001"
  "REQ-36300-10.1.9.5-001"]
def inactiveNode : RanNode → RanNode
  | .gnb => .ngEnb
  | n => n

/-- The network triggered resume uses the UE triggered procedure. -/
@[req "REQ-36300-10.1.9.4.2-002"]
def resumeProcedure (_networkTriggered : Bool) : String := "clause 10.1.9.4.1"

theorem same_resume (a b : Bool) : resumeProcedure a = resumeProcedure b := rfl

/-! ## Inter-RAT measurements and mobility (10.2.0 to 10.2.6) -/

/-- Inter-RAT reporting is not needed in `RRCConnectionRequest`. -/
@[req "REQ-36300-10.2.0-001"]
def connectionRequestFields : List String := ["ue-Identity", "establishmentCause"]

theorem no_inter_rat_report : "interRatReport" ∉ connectionRequestFields := by decide

/-- A connected UE follows the measurement parameters RRC directs, an idle one the broadcast
ones, for inter-RAT measurements too. -/
@[req "REQ-36300-10.2.3.1-001" "REQ-36300-10.2.3.3-001"]
def interRatParameterSource (connected : Bool) : ConfigSource :=
  if connected then .rrcDedicated else .broadcast

/-- Measurement load is kept low: E-UTRAN knows the UE capabilities, configures only measurements
the UE supports, and limits the number of criteria. -/
structure MeasurementCapability where
  rats : List String
  maxCriteria : Nat
  deriving Repr

@[req "REQ-36300-10.2.3.4-001" "REQ-36300-10.2.3.4-002" "REQ-36300-10.2.3.4-003"]
def configureMeasurements (cap : MeasurementCapability) (wanted : List (String × Nat)) :
    List (String × Nat) :=
  (wanted.filter fun w => cap.rats.contains w.1).take cap.maxCriteria

theorem measurements_within (c : MeasurementCapability) (w : List (String × Nat)) :
    (configureMeasurements c w).length ≤ c.maxCriteria ∧
      ∀ m ∈ configureMeasurements c w, m.1 ∈ c.rats := by
  constructor
  · simp only [configureMeasurements, List.length_take]
    omega
  · intro m hm
    have := List.mem_of_mem_take hm
    simpa [List.mem_filter] using (List.mem_filter.mp this).2

/-- The network may ask idle or inactive UEs to measure NR carriers, through system information
or the release message, and ask for the report after security activation. -/
@[req "REQ-36300-10.2.3.5-001" "REQ-36300-10.2.3.5-002"]
def nrIdleReportAllowed (configured securityActivated : Bool) : Bool :=
  configured && securityActivated

/-- The operator may require integrity protection of a redirection to GERAN. -/
@[req "REQ-36300-10.2.4-001"]
def geranRedirectionAllowed (operatorRequiresIntegrity protectionApplied : Bool) : Bool :=
  !operatorRequiresIntegrity || protectionApplied

theorem unprotected_redirect_blocked : geranRedirectionAllowed true false = false := rfl

/-- NB-IoT and E-UTRAN (or GERAN) may give each other assistance information for cell selection,
which a UE may use; E-UTRAN may also redirect to NB-IoT NTN. -/
inductive AssistanceSource where | nbIot | eutran | geran
  deriving DecidableEq, Repr

@[req "REQ-36300-10.2.6-001" "REQ-36300-10.2.6-002"]
def assistanceAllowed : AssistanceSource → AssistanceSource → Bool
  | .nbIot, .eutran | .nbIot, .geran | .eutran, .nbIot => true
  | _, _ => false

@[req "REQ-36300-10.2.6-003"]
def redirectToNbIotNtn (ueSupports : Bool) (carrier : Nat) : Option Nat :=
  if ueSupports then some carrier else none

/-! ## UE capability transfer (10.3.1) -/

structure UeCapability where
  release : Nat
  bands : List Nat
  dualReceiver : Bool
  otherRats : List String := []
  deriving Repr

/-- The UE can tell E-UTRAN its radio capability, and sends the capability of other RATs by the
same procedure. -/
@[req "REQ-36300-10.3.1-001" "REQ-36300-10.3.1-002"]
def capabilityTransfer (c : UeCapability) (requestedRats : List String) : UeCapability :=
  { c with otherRats := c.otherRats.filter requestedRats.contains }

theorem eutra_part_always_sent (c : UeCapability) (r : List String) :
    (capabilityTransfer c r).release = c.release ∧ (capabilityTransfer c r).bands = c.bands :=
  ⟨rfl, rfl⟩

end FiveGLean.TS36300
