/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.SM.NetModUeReest

/-!
# TS 24.501 clause 6.3.2.3: the UE checks the mapped EPS bearer contexts

The UE checks each mapped EPS bearer context of the command for errors in the mapped EPS bearer
operation (a), in the TFT operation (b1, b2) and in the packet filters of the TFT (b3, b4). The
traffic flow template is coded as in TS 24.008 and is opaque in the IE (`MappedEpsBearerContext`),
so the facts of a context that the checks need are given by `EpsFacts` (the decoding is a
parameter, as the clause itself leaves the semantic error of a packet filter to the
implementation).

`contextVerdict` gives, for one context, either "no error" (with the resolution the clause
prescribes for the inconsistencies that are not diagnosed) or the cause of the PDU SESSION
MODIFICATION REQUEST that deletes the context, sent after the PDU SESSION MODIFICATION COMPLETE.
-/

namespace FiveGLean.TS24501.SM.NetMod

open FiveGLean.Core FiveGLean.TS24501.IE.Sm FiveGLean.TS24501.SM.ModRel FiveGLean.Spec

/-- The facts of one mapped EPS bearer context. -/
structure EpsFacts where
  op : EpsOp
  /-- A context with this EBI exists and is associated with this PDU session / with another one. -/
  existsHere : Bool := false
  existsElsewhere : Bool := false
  /-- The resulting context has invalid or missing mandatory parameters. -/
  invalidParams : Bool := false
  /-- The context includes a TFT. -/
  hasTft : Bool := false
  dedicated : Bool := false
  -- semantic errors in TFT operations
  createWhileTft : Bool := false
  noTftForOp : Bool := false
  deleteOp : Bool := false
  addOrReplaceOp : Bool := false
  deleteFiltersEmptiesTft : Bool := false
  deleteTftOnDedicated : Bool := false
  -- syntactical errors in TFT operations
  emptyFilterList : Bool := false
  nonEmptyForDeleteOrNoOp : Bool := false
  tftCodingError : Bool := false
  -- semantic errors in packet filters
  conflictingFilter : Bool := false
  dedicatedWithoutUl : Bool := false
  -- syntactical errors in packet filters
  duplicateIdsInRequest : Bool := false
  duplicateIdsWithOld : Bool := false
  duplicatePrecedence : Bool := false
  oldDuplicateInDefault : Bool := false
  filterCodingError : Bool := false
  deriving DecidableEq, Repr

/-- The result for one context. -/
inductive EpsVerdict where
  /-- No error is diagnosed. -/
  | ok
  /-- The context is deleted by a PDU SESSION MODIFICATION REQUEST with the cause, sent after the
  PDU SESSION MODIFICATION COMPLETE. -/
  | deleteContext (cause : Nat)
  deriving DecidableEq, Repr

/-- Errors of the mapped EPS bearer operation (a). A create for an EBI that exists in this PDU
session and a delete of a context that does not exist are not errors. -/
@[req "REQ-24501-6.3.2.3-018" "REQ-24501-6.3.2.3-019" "REQ-24501-6.3.2.3-020"
  "REQ-24501-6.3.2.3-021"]
def operationError (f : EpsFacts) : Bool :=
  match f.op with
  | .create => f.existsElsewhere || f.invalidParams
  | .delete => false
  | .modify => !f.existsHere || f.invalidParams

/-- Errors in the TFT operation that lead to the deletion with #41 (b1 iii on a dedicated bearer, and
b1 iv), the ones that lead to #42 (b2 i, ii, vi), #44 (b3) and #45 (b4). Inconsistencies that
the UE resolves without diagnosing an error (b1 i, b1 ii, b1 iii on the default bearer, b2 iii and
iv, b4 i without duplicates in the request, b4 ii with old filters outside the default bearer)
give no cause. -/
@[req "REQ-24501-6.3.2.3-022" "REQ-24501-6.3.2.3-023" "REQ-24501-6.3.2.3-024"
  "REQ-24501-6.3.2.3-025" "REQ-24501-6.3.2.3-026" "REQ-24501-6.3.2.3-027"
  "REQ-24501-6.3.2.3-028" "REQ-24501-6.3.2.3-029" "REQ-24501-6.3.2.3-030"
  "REQ-24501-6.3.2.3-031" "REQ-24501-6.3.2.3-032" "REQ-24501-6.3.2.3-033"
  "REQ-24501-6.3.2.3-034" "REQ-24501-6.3.2.3-035" "REQ-24501-6.3.2.3-036"
  "REQ-24501-6.3.2.3-037" "REQ-24501-6.3.2.3-038" "REQ-24501-6.3.2.3-039"
  "REQ-24501-6.3.2.3-040"]
def tftCause (f : EpsFacts) : Option Nat :=
  if !f.hasTft then none
  else if f.deleteTftOnDedicated || (f.deleteFiltersEmptiesTft && f.dedicated) then
    some Cause.semanticTft
  else if f.emptyFilterList || f.nonEmptyForDeleteOrNoOp || f.tftCodingError then
    some Cause.syntacticalTft
  else if f.conflictingFilter || f.dedicatedWithoutUl then some Cause.semanticPacketFilter
  else if (f.duplicateIdsWithOld && f.duplicateIdsInRequest) ||
      (f.duplicatePrecedence && f.oldDuplicateInDefault) || f.filterCodingError then
    some Cause.syntacticalPacketFilter
  else none

/-- The verdict for a context: an error of the operation gives #85 "invalid mapped EPS bearer
identity", then the TFT errors in the order of the clause. -/
def contextVerdict (f : EpsFacts) : EpsVerdict :=
  if operationError f then .deleteContext Cause.invalidMappedEbi
  else match tftCause f with
    | some c => .deleteContext c
    | none => .ok

/-- The deletions requested for the contexts of the command, as (EBI, cause). An error detected in
a mapped EPS bearer context does not make the UE discard the QoS rules and QoS flow descriptions
(NOTE 3): the deletions are only reported. -/
def epsDeletions (cs : List (Nat × EpsFacts)) : List (Nat × Nat) :=
  cs.filterMap fun p =>
    match contextVerdict p.2 with
    | .deleteContext c => some (p.1, c)
    | .ok => none

/-- The 5GSM cause of the single PDU SESSION MODIFICATION REQUEST that deletes the erroneous mapped
EPS bearer contexts (and optionally the erroneous QoS rules): one of the causes the NOTE allows,
chosen among the causes of the deletions (the choice is the UE's; the first is taken). The cause
IE is always included. -/
@[req "REQ-24501-6.3.2.3-043" "REQ-24501-6.3.2.3-044"]
def combinedCause (causes : List Nat) : Option Nat :=
  (causes.filter fun c => Cause.deletionCauses.contains c).head?

/-! ## Associations between QoS flows and mapped EPS bearer contexts -/

/-- The association (QFI, EBI). -/
abbrev Assoc := List (Nat × Nat)

/-- Update of the association: a QoS flow description with a new EBI for a flow that can be moved
to EPS replaces the association; a flow description without the EBI parameter leaves it unchanged;
the "Delete existing EPS bearer" operation discards the associations of the deleted context. -/
@[req "REQ-24501-6.3.2.3-016" "REQ-24501-6.3.2.3-041" "REQ-24501-6.3.2.3-042"]
def updateAssoc (a : Assoc) (newEbis : List (Nat × Nat)) (deletedEbis : List Nat) : Assoc :=
  let a1 := a.filter fun p => !(newEbis.any fun n => n.1 == p.1)
  (a1 ++ newEbis).filter fun p => !deletedEbis.contains p.2

/-- After the PDU SESSION MODIFICATION COMPLETE: for each "Create new EPS bearer" context with
neither a corresponding QoS flow description in the command nor an existing one, the UE sends a
PDU SESSION MODIFICATION REQUEST deleting the context. -/
@[req "REQ-24501-6.3.2.3-110"]
def createWithoutFlow (created inCommand existing : List Nat) : List Nat :=
  created.filter fun e => !inCommand.contains e && !existing.contains e

/-- After the PDU SESSION MODIFICATION COMPLETE: if there are mapped EPS bearer contexts but none
is associated with the default QoS rule, the UE deletes them locally and deletes the stored EBI in
all the QoS flow descriptions. Returns whether the UE does so. -/
@[req "REQ-24501-6.3.2.3-111"]
def dropEpsContexts (contexts : List Nat) (assocWithDefault : Nat → Bool) : Bool :=
  !contexts.isEmpty && !contexts.any assocWithDefault

/-! ## EBIs that the UE cannot use -/

/-- Situations where the UE does not accept the EPS bearer identity of the QoS flow descriptions. -/
structure EbiCtx where
  unstructured : Bool := false
  ethernet : Bool := false
  ueN1ToS1 : Bool := false
  ueNonIpPdn : Bool := false
  ethernetPdnSupported : Bool := true
  disasterRoaming : Bool := false
  emergency : Bool := false
  deriving DecidableEq, Repr

/-- What the UE does when the parameters list of a QoS flow description contains an EBI. -/
structure EbiAction where
  removeEbi : Bool := false
  /-- After the COMPLETE, a PDU SESSION MODIFICATION REQUEST with #85 deletes the mapped EPS
  bearer context. -/
  deleteWith85 : Bool := false
  dropMappedEpsIe : Bool := false
  deriving DecidableEq, Repr

@[req "REQ-24501-6.3.2.3-066" "REQ-24501-6.3.2.3-067" "REQ-24501-6.3.2.3-068"
  "REQ-24501-6.3.2.3-069" "REQ-24501-6.3.2.3-070" "REQ-24501-6.3.2.3-071"]
def ebiAction (c : EbiCtx) (flowHasEbi : Bool) : EbiAction :=
  if !flowHasEbi then {}
  else if c.disasterRoaming && !c.emergency then
    { removeEbi := true, dropMappedEpsIe := true }
  else if c.unstructured && c.ueN1ToS1 && !c.ueNonIpPdn then
    { removeEbi := true, deleteWith85 := true }
  else if c.ethernet && c.ueN1ToS1 && !c.ueNonIpPdn && !c.ethernetPdnSupported then
    { removeEbi := true, deleteWith85 := true }
  else {}

end FiveGLean.TS24501.SM.NetMod
