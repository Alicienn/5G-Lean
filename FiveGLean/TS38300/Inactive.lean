/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38300.Access

/-!
# TS 38.300 clause 9.2.2: RRC_INACTIVE

RAN paging, RNA, and the stage-2 resume, RNA update and release procedures with UE context
relocation between gNBs.
-/

namespace FiveGLean.TS38300

open FiveGLean.Spec

/-! ## Last serving gNB and RAN paging (9.2.2.1) -/

/-- eDRX threshold above which the AMF handles MT communication (10.24 s, in milliseconds). -/
def edrxThresholdMs : Nat := 10240

/-- With a long eDRX cycle the NG-RAN node may ask the AMF for MT communication handling. -/
@[req "REQ-38300-9.2.2.1-001"]
def mtHandlingRequestAllowed (edrxMs : Nat) : Bool := edrxThresholdMs < edrxMs

example : mtHandlingRequestAllowed 10240 = false ∧ mtHandlingRequestAllowed 20480 = true := by
  decide

/-- The events at the last serving gNB that may trigger RAN paging. -/
inductive InactiveEvent where
  | dlDataOrSignalling
  | ranPagingRequest
  | ueContextRelease
  | ngReset
  deriving DecidableEq, Repr

/-- The RNA: a set of cells, possibly spread over neighbour gNBs. -/
structure Rna where
  cells : List (Nat × Nat)
  deriving DecidableEq, Repr

/-- The cells served locally and the neighbour gNBs of an RNA. -/
def Rna.localCells (r : Rna) (me : Nat) : List Nat := (r.cells.filter (·.1 == me)).map (·.2)

def Rna.neighbours (r : Rna) (me : Nat) : List Nat :=
  ((r.cells.filter (·.1 != me)).map (·.1)).eraseDups

/-- Actions of the last serving gNB: page in its RNA cells, send XnAP RAN paging to the
neighbour gNBs holding RNA cells. -/
structure RanPaging where
  localCells : List Nat
  xnPaging : List Nat
  deriving DecidableEq, Repr

/-- DL data or UE-associated signalling while INACTIVE: page in the RNA. A RAN paging request from
the AMF (eDRX beyond the threshold), a context release and an NG reset may also page, to
resume or release the UE. -/
@[req "REQ-38300-9.2.2.1-002" "REQ-38300-9.2.2.1-003" "REQ-38300-9.2.2.1-004"
  "REQ-38300-9.2.2.1-005"]
def ranPaging (me : Nat) (r : Rna) (_e : InactiveEvent) : RanPaging :=
  ⟨r.localCells me, r.neighbours me⟩

theorem no_xn_paging_when_rna_local (me : Nat) (cells : List (Nat × Nat)) (e : InactiveEvent)
    (h : ∀ c ∈ cells, c.1 = me) : (ranPaging me ⟨cells⟩ e).xnPaging = [] := by
  have : cells.filter (fun c => c.1 != me) = [] := by
    rw [List.filter_eq_nil_iff]; intro c hc; simp [h c hc]
  simp [ranPaging, Rna.neighbours, this]

/-- The purpose of RAN paging after a RAN Paging Request: resume to CONNECTED, or stay INACTIVE
for DL SDT when the DL data size is small enough. -/
def pagingPurpose (dlBytes : Option Nat) (sdtThreshold : Nat) : String :=
  match dlBytes with
  | some n => if n ≤ sdtThreshold then "DL SDT" else "resume"
  | none => "resume"

/-- UE-related information carried for RAN paging. -/
structure PagingAssistance where
  radioCapabilityForPaging : Option Nat := none
  peiSubgrouping : Option Nat := none
  lpWusSubgrouping : Option Nat := none
  extendedUeIdentityIndex : Option Nat := none
  pagingCause : Option Nat := none
  emergencyPduSession : Bool := false
  deriving DecidableEq, Repr

/-- The information sent in XnAP RAN Paging: the PEI subgrouping information is withheld when the
UE context contains an emergency PDU session. -/
@[req "REQ-38300-9.2.2.1-006" "REQ-38300-9.2.2.1-007" "REQ-38300-9.2.2.1-008"]
def xnPagingAssistance (a : PagingAssistance) : PagingAssistance :=
  { a with peiSubgrouping := if a.emergencyPduSession then none else a.peiSubgrouping }

theorem emergency_no_pei_subgroup (a : PagingAssistance) (h : a.emergencyPduSession = true) :
    (xnPagingAssistance a).peiSubgrouping = none := by
  simp [xnPagingAssistance, h]

/-! ## UE context relocation (9.2.2.1) -/

/-- The UE context held by the last serving gNB. -/
structure UeContext where
  iRnti : Nat
  periodicRnaTimer : Option Nat := none
  sliceInfo : List Nat := []
  deriving DecidableEq, Repr

/-- The periodic RNA update timer may be configured at the transition to INACTIVE. -/
@[req "REQ-38300-9.2.2.1-009"]
def suspendContext (iRnti : Nat) (timer : Option Nat) (slices : List Nat) : UeContext :=
  ⟨iRnti, timer, slices⟩

/-- XnAP messages of a context retrieval. -/
inductive ContextMsg where
  | retrieveUeContext (iRnti : Nat)
  | xnUAddressIndication
  | pathSwitchRequest
  | retrieveFailure
  deriving DecidableEq, Repr

/-- A gNB that is not the last serving one retrieves the context, may request DL forwarding,
admits the slices, becomes serving and asks for a path switch. Without success, the request
fails. -/
@[req "REQ-38300-9.2.2.1-010" "REQ-38300-9.2.2.1-011"]
def retrieveContext (ctx : Option UeContext) (iRnti : Nat) (admitted : Nat → Bool)
    (forwardData : Bool) : List ContextMsg :=
  match ctx with
  | some c =>
    if c.iRnti == iRnti && c.sliceInfo.all admitted then
      .retrieveUeContext iRnti :: (if forwardData then [.xnUAddressIndication] else []) ++
        [.pathSwitchRequest]
    else [.retrieveUeContext iRnti, .retrieveFailure]
  | none => [.retrieveUeContext iRnti, .retrieveFailure]

theorem path_switch_needs_context (c : Option UeContext) (i : Nat) (a : Nat → Bool) (f : Bool)
    (h : ContextMsg.pathSwitchRequest ∈ retrieveContext c i a f) :
    ∃ u, c = some u ∧ u.iRnti = i ∧ u.sliceInfo.all a = true := by
  unfold retrieveContext at h
  split at h
  · split at h
    · rename_i u hu
      simp only [Bool.and_eq_true, beq_iff_eq] at hu
      exact ⟨u, rfl, hu⟩
    · simp at h
  · simp at h

/-- An AMF-initiated class 1 procedure that allows an unsuccessful response fails while the UE
is not reachable; an undelivered NAS PDU without PDU session may be reported. -/
@[req "REQ-38300-9.2.2.1-012" "REQ-38300-9.2.2.1-013"]
def classOneWhileUnreachable (reachable hasUnsuccessfulResponse : Bool)
    (nasPduSessionRelated : Option Bool) : String × Bool :=
  (if reachable then "proceed" else if hasUnsuccessfulResponse then "fail" else "ignore",
   !reachable && nasPduSessionRelated == some false)

theorem unreachable_class_one_fails (n : Option Bool) :
    (classOneWhileUnreachable false true n).1 = "fail" := rfl

/-- What the receiving gNB may do with the UE after an RNA update. -/
inductive AfterContext where
  | keepInactive
  | toConnected
  | toIdle
  | releaseWithRedirect
  deriving DecidableEq, Repr

/-- After an RNA update the receiving gNB may keep the UE in INACTIVE, move it to CONNECTED or send
it to IDLE; the release message is `RRCRelease`. -/
@[req "REQ-38300-9.2.2.1-014" "REQ-38300-9.2.2.5-004" "REQ-38300-9.2.2.6-001"]
def rrcMessageFor : AfterContext → String
  | .toConnected => "RRCResume"
  | _ => "RRCRelease"

/-! ## RNA (9.2.2.3) -/

/-- An RNA is within the CN registration area and, in this release, needs Xn connectivity. -/
@[req "REQ-38300-9.2.2.3-001"]
def rnaValid (registrationArea : List (Nat × Nat)) (xnPeers : List Nat) (me : Nat) (r : Rna) :
    Bool :=
  !r.cells.isEmpty && r.cells.all registrationArea.contains
    && (r.neighbours me).all xnPeers.contains

example : rnaValid [(1, 0), (2, 0)] [2] 1 ⟨[(1, 0), (2, 0)]⟩ = true := by decide
example : rnaValid [(1, 0), (2, 0)] [] 1 ⟨[(1, 0), (2, 0)]⟩ = false := by decide

/-- How an RNA is given to a UE. -/
inductive RnaDefinition where
  | cellList (cells : List Nat)
  | ranAreaList (areas : List Nat)
  | trackingAreaList (tas : List Nat)
  deriving DecidableEq, Repr

/-- The UE supports every definition kind; a UE has a single definition at a time, which the
network may choose differently per UE. -/
@[req "REQ-38300-9.2.2.3-002" "REQ-38300-9.2.2.3-003"]
def rnaDefinitionFor (_ue : Nat) (chosen : RnaDefinition) : RnaDefinition := chosen

/-! ## Data forwarding and SRB1 use (9.2.2.4, 9.2.2.5) -/

/-- To avoid losing buffered DL data, the receiving gNB gives forwarding addresses. -/
@[req "REQ-38300-9.2.2.4.1-001" "REQ-38300-9.2.2.5-005" "REQ-38300-9.2.2.6-002"]
def forwardingAddresses (preventLoss : Bool) (addr : Nat) : Option Nat :=
  if preventLoss then some addr else none

theorem forwarding_when_loss_prevented (a : Nat) : forwardingAddresses true a = some a := rfl

/-- Signalling radio bearer used to reconfigure an INACTIVE UE or push it to IDLE: SRB1, with the
integrity protection and ciphering previously configured for it. -/
@[req "REQ-38300-9.2.2.4.1-002"]
def inactiveReconfigBearer (previousIntegrity previousCiphering : Bool) : String × Bool × Bool :=
  ("SRB1", previousIntegrity, previousCiphering)

/-! ### RNA update (9.2.2.5) -/

/-- The UE triggers an RNA update when it leaves the RNA or when the periodic timer expires. -/
@[req "REQ-38300-9.2.2.5-001"]
def rnaUpdateDue (r : Rna) (cell : Nat × Nat) (periodicExpired : Bool) : Bool :=
  !r.cells.contains cell || periodicExpired

/-- Choices of the last serving gNB when another gNB asks for the context. -/
inductive LastServingDecision where
  | provideContext
  | keepInInactive
  | moveToIdle
  deriving DecidableEq, Repr

/-- The last serving gNB may give the context, or move the UE to IDLE, or keep it INACTIVE if the
UE is still within the configured RNA. -/
@[req "REQ-38300-9.2.2.5-002" "REQ-38300-9.2.2.5-003"]
def decisionAllowed (r : Rna) (cell : Nat × Nat) : LastServingDecision → Bool
  | .provideContext => true
  | .moveToIdle => true
  | .keepInInactive => r.cells.contains cell

theorem keep_only_inside_rna (r : Rna) (c : Nat × Nat)
    (h : decisionAllowed r c .keepInInactive = true) : r.cells.contains c = true := h

end FiveGLean.TS38300
