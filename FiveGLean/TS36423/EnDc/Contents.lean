/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23401.Bearer
import FiveGLean.TS36423.EnDc.MeNB
import FiveGLean.TS36423.EnDc.Signalling

/-!
# What the optional content of EN-DC messages asks for (TS 36.423 clauses 8.7 and 8.8)

The "may contain" lists, the allocation principles taken over from E-RAB Setup, the search of the
target NR cell and the F1-C traffic transfer.
-/

namespace FiveGLean.TS36423.EnDc

open FiveGLean.TS23401 (Arp mayPreempt)

/-! ## `SGNB MODIFICATION REQUEST` -/

/-- The request changes the UE context at the en-gNB: E-RABs to add, modify or release. -/
@[req "REQ-36423-8.7.6.2-003" "REQ-36423-8.7.6.2-004" "REQ-36423-8.7.6.2-005"
  "REQ-36423-8.7.6.2-006"]
def ModificationRequest.modifiesContext (r : ModificationRequest) : Bool :=
  !r.toAdd.isEmpty || !r.toModify.isEmpty || !r.toRelease.isEmpty

/-- The request carries configuration of the MeNB: AMBR, container, SCG configuration query or
resource coordination. -/
@[req "REQ-36423-8.7.6.2-007" "REQ-36423-8.7.6.2-008" "REQ-36423-8.7.6.2-009"
  "REQ-36423-8.7.6.2-010"]
def ModificationRequest.carriesConfiguration (r : ModificationRequest) : Bool :=
  r.ies.ueAmbr.isSome || r.container.isSome || r.scgConfigQuery ||
    r.ies.ulCoordination.isSome || r.ies.dlCoordination.isSome

/-- The request asks for a change of the split SRBs or of fast MCG recovery via SRB3. -/
@[req "REQ-36423-8.7.6.2-011" "REQ-36423-8.7.6.2-012" "REQ-36423-8.7.6.2-013"
  "REQ-36423-8.7.6.2-014"]
def ModificationRequest.changesSrbs (r : ModificationRequest) : Bool :=
  r.splitSrbs.isSome || r.releaseSplitSrbs.isSome || r.requestedFastMcg || r.releaseFastMcg

/-- Everything listed is optional: a request may ask for nothing of it. -/
@[req "REQ-36423-8.7.6.2-002"]
theorem ModificationRequest.empty_asks_nothing :
    ({} : ModificationRequest).modifiesContext = false ∧
      ({} : ModificationRequest).carriesConfiguration = false ∧
      ({} : ModificationRequest).changesSrbs = false := by
  decide

/-! ## Reconfiguration complete, modification required and change required -/

/-- The content of `SGNB RECONFIGURATION COMPLETE`: whether the UE applied the configuration,
and possibly the NR `RRCReconfigurationComplete` of the UE. -/
structure ReconfigurationCompleteContent where
  failure : Option Cause := none
  nrRrcContainer : Option Nat := none
  deriving DecidableEq, Repr

/-- The message reports success exactly when it carries no failure cause; the NR container is
forwarded when there is one. -/
@[req "REQ-36423-8.7.5.2-001" "REQ-36423-8.7.5.2-002"]
def reconfigurationContent (failure : Option Cause) (nrRrc : Option Nat) :
    ReconfigurationCompleteContent :=
  { failure, nrRrcContainer := nrRrc }

/-- The optional parts of `SGNB MODIFICATION REQUIRED`, and the container of the confirm and of
the change required. -/
@[req "REQ-36423-8.7.7.2-002" "REQ-36423-8.7.7.2-006" "REQ-36423-8.7.7.3-002"
  "REQ-36423-8.7.8.2-002"]
def withOptionalContainer (container : Option Nat) (message : List Nat) : List Nat :=
  message ++ container.toList

theorem withOptionalContainer_none (m : List Nat) : withOptionalContainer none m = m := by
  simp [withOptionalContainer]

/-! ## Allocation by the Allocation and Retention Priority -/

/-- The E-RAB Setup principle of TS 36.413: a new E-RAB is allocated when resources are free, or
when its ARP may pre-empt that of an established one. -/
@[req "REQ-36423-8.7.4.2-002" "REQ-36423-8.7.6.2-020"]
def allocates (free : Nat) (established : List Arp) (new : Arp) : Bool :=
  free != 0 || established.any (mayPreempt new)

/-- Without free resources and without the pre-emption capability nothing is allocated. -/
theorem allocates_no_capability (established : List Arp) (new : Arp)
    (h : new.preemptCap = false) : allocates 0 established new = false := by
  simp [allocates, mayPreempt, h]

/-! ## Target NR cell -/

/-- The en-gNB searches the target NR cell among the NR neighbours of the E-UTRAN cell given in
`MeNB Cell ID`. -/
@[req "REQ-36423-8.7.4.2-013" "REQ-36423-8.7.6.2-062"]
def targetCandidates (neighbours : Nat → List Nat) (menbCell : Nat) (cells : List Nat) :
    List Nat :=
  cells.filter (neighbours menbCell).contains

theorem targetCandidates_neighbours (neighbours : Nat → List Nat) (c : Nat) (cells : List Nat)
    (x : Nat) (h : x ∈ targetCandidates neighbours c cells) : x ∈ neighbours c := by
  have := (List.mem_filter.mp h).2
  simpa using this

/-! ## Forwarding tunnel -/

/-- The tunnel given in the EN-DC exchange and the one of the S1 `E-RAB MODIFICATION INDICATION`
are independent: implementations may choose different ones. -/
@[req "REQ-36423-8.7.4.2-021"]
def enDcAndS1Tunnels (enDc s1 : Tunnel) : Tunnel × Tunnel := (enDc, s1)

/-! ## F1-C traffic transfer -/

/-- Where the F1-C traffic of an IAB-node goes. -/
inductive F1cDestination where
  /-- The MeNB delivers it to the IAB-node (TS 36.331). -/
  | iabNode
  /-- The en-gNB handles it in F1 (TS 38.472 and TS 38.473). -/
  | f1Interface
  deriving DecidableEq, Repr

/-- `F1-C TRAFFIC TRANSFER` received by the MeNB or by the en-gNB. -/
@[req "REQ-36423-8.8.1.2-001" "REQ-36423-8.8.1.2-002"]
def f1cTransfer (atMenb : Bool) (traffic : Nat) : F1cDestination × Nat :=
  (if atMenb then .iabNode else .f1Interface, traffic)

/-! ## SCG Failure Transfer -/

/-- `SCG FAILURE TRANSFER`: the en-gNB tells the MeNB that the root cause of the SCG failure may
lie in another node, named by the source and failed cells. -/
@[req "REQ-36423-8.7.27.1-001"]
structure ScgFailureTransfer where
  ue : Nat
  sourceCell : Option Nat := none
  failedCell : Option Nat := none
  deriving DecidableEq, Repr

end FiveGLean.TS36423.EnDc
