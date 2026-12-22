/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38401.Flows.Common

/-!
# Intra-gNB-CU mobility and gNB-CU-UP change
(TS 38.401 clauses 8.2.1, 8.2.2, 8.3, 8.9.4, 8.9.5)
-/

namespace FiveGLean.TS38401

private abbrev src := Node.du
private abbrev tgt := Node.tDu

/-! ## Inter-gNB-DU mobility (8.2.1.1) -/

/-- Measurement, and optional query of the source configuration. -/
@[req "REQ-38401-8.2.1.1-001"]
def measureAndQuery : Flow :=
  ulRrc src .cu "MeasurementReport" ++ optional (ctxMod .cu src)

def hoPreparation : Flow := ctxSetup .cu tgt

/-- Command to the UE, access to the target, then release of the source. Downlink
data that the source did not deliver is sent again by the target. -/
@[req "REQ-38401-8.2.1.1-002"]
def hoExecution : Flow :=
  [f1 .cu src "UEContextModificationRequest",
   up src .cu "DL Data Delivery Status",
   rrc src .ue "RRCReconfiguration",
   f1 src .cu "UEContextModificationResponse",
   radio .ue tgt "random access",
   up tgt .cu "DL Data Delivery Status",
   up .cu tgt "downlink PDCP PDUs"] ++
  ulRrc tgt .cu "RRCReconfigurationComplete" ++ ctxRelease .cu src

def interDuHandover : Flow := measureAndQuery ++ hoPreparation ++ hoExecution

/-- Make before release: the source context is released only after the UE
confirmed the reconfiguration in the target. -/
theorem interDuHandover_release_after_complete {t : List Msg}
    (h : accepts interDuHandover t = true)
    (hr : (f1 .cu .du "UEContextReleaseCommand").msg ∈ t) :
    [(rrc .ue .tDu "RRCReconfigurationComplete").msg,
      (f1 .cu .du "UEContextReleaseCommand").msg].Sublist t :=
  before_of_precedes (f := interDuHandover) (by decide) h hr

/-- The UE is commanded only after the target DU accepted the context. -/
theorem interDuHandover_command_after_target {t : List Msg}
    (h : accepts interDuHandover t = true)
    (hr : (rrc .du .ue "RRCReconfiguration").msg ∈ t) :
    [(f1 .tDu .cu "UEContextSetupResponse").msg, (rrc .du .ue "RRCReconfiguration").msg].Sublist t :=
  before_of_precedes (f := interDuHandover) (by decide) h hr

/-! ## Intra-gNB-DU handover (8.2.1.2) -/

/-- UL GTP TEID used by the DU: the previous one until it re-established RLC. -/
@[req "REQ-38401-8.2.1.2-001"]
def ulTeid (old new : Nat) (rlcReestablished : Bool) : Nat := if rlcReestablished then new else old

/-- DL GTP TEID used by the CU: the previous one until PDCP re-establishment or
data recovery. -/
@[req "REQ-38401-8.2.1.2-002"]
def dlTeid (old new : Nat) (pdcpReestablishedOrRecovered : Bool) : Nat :=
  if pdcpReestablishedOrRecovered then new else old

/-! ## Conditional handover, PSCell change and subsequent CPAC (8.2.1.3) -/

/-- Downlink data not delivered by the source is sent to the target. -/
@[req "REQ-38401-8.2.1.3-001"]
def conditionalExecution : Flow :=
  [act .ue "execution condition fulfilled",
   radio .ue tgt "random access",
   up tgt .cu "DL Data Delivery Status",
   f1 tgt .cu "AccessSuccess"] ++
  ulRrc tgt .cu "RRCReconfigurationComplete" ++
  [f1 .cu src "UEContextModificationRequest",
   up src .cu "DL Data Delivery Status",
   up .cu tgt "downlink PDCP PDUs",
   f1 src .cu "UEContextModificationResponse"]

def conditionalHandover : Flow :=
  measureAndQuery ++ ctxSetup .cu tgt ++ dlRrc .cu src "RRCReconfiguration" ++
  ulRrc src .cu "RRCReconfigurationComplete" ++ conditionalExecution ++
  optional (ctxRelease .cu src)

/-- The source DU keeps the UE context when all its PSCells stay candidates of
the subsequent CPAC. -/
@[req "REQ-38401-8.2.1.3-002"]
def releaseSourceAfterCpac (sourcePsCells candidates : List Nat) : Bool :=
  !sourcePsCells.all (candidates.contains ·)

theorem releaseSourceAfterCpac_kept {s c : List Nat} (h : ∀ x ∈ s, x ∈ c) :
    releaseSourceAfterCpac s c = false := by
  simp only [releaseSourceAfterCpac, Bool.not_eq_false', List.all_eq_true]
  exact fun x hx => by simpa using h x hx

/-- In a conditional handover the source is stopped only once the target
reported the access. -/
theorem conditionalHandover_stop_after_access {t : List Msg}
    (h : accepts conditionalHandover t = true)
    (hr : (up .du .cu "DL Data Delivery Status").msg ∈ t) :
    [(f1 .tDu .cu "AccessSuccess").msg, (up .du .cu "DL Data Delivery Status").msg].Sublist t :=
  before_of_precedes (f := conditionalHandover) (by decide) h hr

/-! ## EN-DC mobility (8.2.2) -/

/-- Query of the latest SCG configuration of the source DU. -/
@[req "REQ-38401-8.2.2.1-001"]
def endcQuery : Flow :=
  [rrc .ue .mn "ULInformationTransferMRDC", x2 .mn .cu "RRCTransfer"] ++
  optional (ctxMod .cu src)

/-- The SN initiated modification may trigger an MN initiated one; downlink data
not delivered by the source is sent to the target. -/
@[req "REQ-38401-8.2.2.1-002" "REQ-38401-8.2.2.1-003"]
def endcExecution : Flow :=
  [f1 .cu src "UEContextModificationRequest",
   up src .cu "DL Data Delivery Status",
   f1 src .cu "UEContextModificationResponse",
   x2 .cu .mn "SgNBModificationRequired",
   (x2 .mn .cu "SgNBModificationRequest").o,
   (x2 .cu .mn "SgNBModificationRequestAcknowledge").o,
   rrc .mn .ue "RRCConnectionReconfiguration",
   rrc .ue .mn "RRCConnectionReconfigurationComplete",
   x2 .mn .cu "SgNBModificationConfirm",
   radio .ue tgt "random access",
   up tgt .cu "DL Data Delivery Status",
   up .cu tgt "downlink PDCP PDUs"] ++ ctxRelease .cu src

def endcMcgMobility : Flow := endcQuery ++ ctxSetup .cu tgt ++ endcExecution

/-- With SRB3 the procedure is the intra-NR one (the context setup then carries
CG-ConfigInfo). -/
def endcScgMobility : Flow := interDuHandover

@[req "REQ-38401-8.2.2.3-001"]
def endcConditionalPsCellChange : Flow :=
  endcQuery ++ ctxSetup .cu tgt ++
  [x2 .cu .mn "SgNBModificationRequired", rrc .mn .ue "RRCConnectionReconfiguration",
   rrc .ue .mn "RRCConnectionReconfigurationComplete", x2 .mn .cu "SgNBModificationConfirm",
   act .ue "execution condition fulfilled", radio .ue tgt "random access",
   up tgt .cu "DL Data Delivery Status", f1 tgt .cu "AccessSuccess",
   x2 .mn .cu "RRCTransfer",
   f1 .cu src "UEContextModificationRequest", up src .cu "DL Data Delivery Status",
   up .cu tgt "downlink PDCP PDUs", f1 src .cu "UEContextModificationResponse"] ++
  ctxRelease .cu src

/-! ## Centralized retransmission (8.3.1) -/

/-- A radio leg of a bearer through one gNB-DU. -/
structure Leg where
  du : Nat
  outage : Bool := false
  deriving DecidableEq, Repr

/-- DL Data Delivery Status notifications relevant to the leg. The outage one may
carry sequence numbers for retransmission; resume may follow. -/
inductive LegReport where
  | outage (highestDelivered : Option Nat)
  | resume
  deriving DecidableEq, Repr

@[req "REQ-38401-8.3.1-001" "REQ-38401-8.3.1-002"]
def legReport (legs : List Leg) (du : Nat) (r : LegReport) : List Leg :=
  legs.map fun l => if l.du = du then { l with outage := r != .resume } else l

/-- The legs the gNB-CU sends on: those not in outage. After a resume the leg may
be used again. -/
@[req "REQ-38401-8.3.1-003"]
def usableLegs (legs : List Leg) : List Nat := (legs.filter (!·.outage)).map (·.du)

theorem no_traffic_on_outage_leg (legs : List Leg) (du : Nat) (h : Option Nat) :
    du ∉ usableLegs (legReport legs du (.outage h)) := by
  intro hm
  simp only [usableLegs, legReport, List.mem_map, List.mem_filter] at hm
  obtain ⟨l, ⟨⟨x, _, rfl⟩, ho⟩, he⟩ := hm
  by_cases hx : x.du = du <;> simp_all

#guard usableLegs (legReport (legReport [⟨1, false⟩, ⟨2, false⟩] 1 (.outage none)) 1 .resume)
  == [1, 2]

/-! ## Inter-gNB handover and change of gNB-CU-UP (8.9.4, 8.9.5) -/

/-- Inter-gNB handover with gNB-CU-UP change; data may be forwarded between the
two CU-UPs. `cu` here is the source CU-CP `cucp` and target `tCucp`. -/
@[req "REQ-38401-8.9.4-001"]
def interGnbHandoverForwarding : Flow := [(up .cuup .tCuup "data forwarding").o]

def interGnbHandoverCuUp : Flow :=
  [xn .cucp .tCucp "HandoverRequest"] ++ bearerSetup .tCucp .tCuup ++
  [xn .tCucp .cucp "HandoverRequestAcknowledge"] ++ ctxMod .cucp .du ++
  bearerMod .cucp .cuup ++ [xn .cucp .tCucp "SNStatusTransfer"] ++ bearerMod .tCucp .tCuup ++
  interGnbHandoverForwarding ++
  [ng .tCucp .amf "PathSwitchRequest", ng .amf .tCucp "PathSwitchRequestAcknowledge",
   xn .tCucp .cucp "UEContextRelease"] ++
  bearerRelease .cucp .cuup ++ ctxRelease .cucp .du

/-- Change of gNB-CU-UP inside a gNB; data may be forwarded. -/
@[req "REQ-38401-8.9.5-001"]
def changeCuUp : Flow :=
  [act .cucp "decide gNB-CU-UP change"] ++ bearerSetup .cucp .tCuup ++ ctxMod .cucp .du ++
  bearerMod .cucp .cuup ++ bearerMod .cucp .tCuup ++ [(up .cuup .tCuup "data forwarding").o,
   ng .cucp .amf "PDUSessionResourceModifyIndication",
   ng .amf .cucp "PDUSessionResourceModifyConfirm"] ++ bearerRelease .cucp .cuup

theorem changeCuUp_release_after_path {t : List Msg} (h : accepts changeCuUp t = true)
    (hr : (e1 .cucp .cuup "BearerContextReleaseCommand").msg ∈ t) :
    [(ng .amf .cucp "PDUSessionResourceModifyConfirm").msg,
      (e1 .cucp .cuup "BearerContextReleaseCommand").msg].Sublist t :=
  before_of_precedes (f := changeCuUp) (by decide) h hr

end FiveGLean.TS38401
