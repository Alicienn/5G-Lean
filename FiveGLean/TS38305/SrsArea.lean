/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38305.Integrity

/-!
# TS 38.305 clauses 7.14 and 7.15: area-specific SRS and positioning data collection

The activation and deactivation of an area-specific SRS for a UE in RRC_INACTIVE, with or
without relocation of the UE context to the gNB where the UE resumes, and the ground truth
labels that a gNB-side model needs.

Main properties: `ids_travel_without_relocation` and `paging_covers_rna`.
-/

namespace FiveGLean.TS38305.SrsArea

open FiveGLean.Spec

/-- The activation request of a semi-persistent SRS: the resource sets to activate and,
possibly, the spatial relation. -/
@[req "REQ-38305-7.14.4-001"]
structure ActivationRequest where
  resourceSets : List Nat
  spatialRelation : Option Nat := none
  deriving DecidableEq, Repr

/-- The answer of the last serving gNB to the Retrieve UE Context Request: the context with the
configuration, the routing identifier and the NRPPa transaction identifier, or a failure with
an RRC release. -/
inductive ContextAnswer where
  | response (srsConfig : List Nat) (routingId transactionId : Nat) (toActivate : List Nat)
  | failure (rrcReleaseConfig : List Nat) (toActivate : List Nat)
  deriving DecidableEq, Repr

/-- The resource set identifiers to activate travel with the answer, whether the context is
relocated or not. -/
@[req "REQ-38305-7.14.4-002"]
def contextAnswer (relocate : Bool) (cfg : List Nat) (routing txn : Nat)
    (req : Option ActivationRequest) : ContextAnswer :=
  let ids := (req.map (·.resourceSets)).getD []
  if relocate then .response cfg routing txn ids else .failure cfg ids

/-- The identifiers to activate carried by an answer. -/
def ContextAnswer.ids : ContextAnswer → List Nat
  | .response _ _ _ i => i
  | .failure _ i => i

/-- With or without relocation the receiving gNB learns the sets to activate. -/
theorem ids_travel_without_relocation (b : Bool) (c : List Nat) (r t : Nat)
    (req : ActivationRequest) :
    (contextAnswer b c r t (some req)).ids = req.resourceSets := by
  cases b <;> rfl

/-- The cells to page to deactivate: the cells of the RAN notification area, plus those of
neighbour gNBs reached with XnAP RAN Paging. -/
@[req "REQ-38305-7.14.5-001"]
def pagingCells (rna neighbour : List Nat) : List Nat := rna ++ neighbour

/-- Every cell of the notification area is paged. -/
theorem paging_covers_rna (r n : List Nat) (c : Nat) (h : c ∈ r) : c ∈ pagingCells r n :=
  List.mem_append_left _ h

/-- What a gNB with a gNB-side model needs: ground truth labels and related data from the LMF
and measurements from the TRPs. -/
@[req "REQ-38305-7.15.1-001"]
structure DataCollectionNeed where
  groundTruthFromLmf : Bool := true
  trpMeasurements : Bool := true
  deriving DecidableEq, Repr

/-- The LMF answer to a data collection need: the labels per TRP, or the information that they
are unavailable. -/
def collectionReport (needed : List Nat) (labels : Nat → Option Int) :
    List (Nat × Option Int) :=
  needed.map (fun trp => (trp, labels trp))

/-- Every TRP asked about gets an entry, with the label or marked unavailable. -/
theorem report_complete (needed : List Nat) (l : Nat → Option Int) (trp : Nat)
    (h : trp ∈ needed) : (trp, l trp) ∈ collectionReport needed l :=
  List.mem_map_of_mem h

end FiveGLean.TS38305.SrsArea
