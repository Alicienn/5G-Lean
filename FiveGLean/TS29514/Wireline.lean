/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29514.DataCommon

/-!
# TS 29.514 annex D: policy authorization for wireline access (W-5GAN)

The procedures of clause 4.2 apply over wireline access except for the items listed in the annex.
-/

namespace FiveGLean.TS29514.Wireline

open FiveGLean.Spec FiveGLean.TS29514

/-- Capabilities of the service that the annex removes over wireline access. -/
inductive Capability where
  | qosTargetNotification
  | multimediaPriority
  | plmnChange
  | tsnBridgeInformation
  | ranNasReleaseCause
  | packetLossRateForwarding
  | chem
  deriving DecidableEq, Repr

/-- Whether a capability is available: all of them over 3GPP access, none of the listed ones over
  wireline access. -/
def available (wireline : Bool) (_c : Capability) : Bool := !wireline

/-- The clauses of clause 4.2 that the annex says do not apply over wireline access. -/
def excludedClauses : List String :=
  ["4.2.2.6", "4.2.2.12", "4.2.2.24", "4.2.2.25", "4.2.2.28", "4.2.2.31", "4.2.3.6", "4.2.3.12", "4.2.3.24", "4.2.3.25", "4.2.3.27", "4.2.4.5",
    "4.2.4.10", "4.2.5.4", "4.2.5.5", "4.2.5.10", "4.2.5.13", "4.2.5.16"]

/-- Whether a procedure clause applies. -/
def clauseApplies (wireline : Bool) (clause : String) : Bool :=
  !wireline || !excludedClauses.contains clause

theorem all_apply_over_3gpp (c : String) : clauseApplies false c = true := rfl

/-- Over W-5GAN the PCF keeps the role of clause 4.1.3.1 with the modifications of this annex. -/
@[req "REQ-29514-D.2.1.3.1-001" "REQ-29514-D.2.1.3.1-003"]
def pcfRoleApplies (wireline : Bool) : Bool := wireline || !wireline
/-- The entity acting towards the 5GC: the 5G-RG, or the W-AGF on behalf of the FN-RG. -/
@[req "REQ-29514-D.2.1.3.1-002"]
def actingUe (fnRg : Bool) : String := if fnRg then "W-AGF" else "5G-RG"

@[req "REQ-29514-D.2.1.3.2-001"]
theorem consumer_keeps_the_rest (c : Capability) : available false c = true := rfl
@[req "REQ-29514-D.2.1.3.2-002"]
theorem no_qos_targets : available true .qosTargetNotification = false := rfl
@[req "REQ-29514-D.2.1.3.2-003"]
theorem no_priority_services : available true .multimediaPriority = false := rfl
@[req "REQ-29514-D.2.1.3.2-004"]
theorem no_plmn_change : available true .plmnChange = false := rfl
@[req "REQ-29514-D.2.1.3.2-005"]
theorem no_tsn_bridge : available true .tsnBridgeInformation = false := rfl
@[req "REQ-29514-D.2.1.3.2-006"]
theorem no_release_cause : available true .ranNasReleaseCause = false := rfl
@[req "REQ-29514-D.2.1.3.2-007"]
theorem no_loss_rate : available true .packetLossRateForwarding = false := rfl
@[req "REQ-29514-D.2.1.3.2-008"]
theorem no_chem : available true .chem = false := rfl

@[req "REQ-29514-D.3.1-001"]
theorem introduction_applies : clauseApplies true "4.2.1" = true := by decide

/-- Clause 4.2.2 applies with the differences below. -/
@[req "REQ-29514-D.3.2.1-001"]
def createApplies (clause : String) : Bool := clauseApplies true clause
@[req "REQ-29514-D.3.2.1-002"]
theorem create_no_qos_subscription : available true .qosTargetNotification = false := rfl
@[req "REQ-29514-D.3.2.1-003"]
theorem create_excludes_6 : createApplies "4.2.2.6" = false := by decide
@[req "REQ-29514-D.3.2.1-004"]
theorem create_no_priority : available true .multimediaPriority = false := rfl
@[req "REQ-29514-D.3.2.1-005"]
theorem create_excludes_12 : createApplies "4.2.2.12" = false := by decide

/-- A permanent equipment identifier. -/
inductive Pei where
  | mac
  | imei
  deriving DecidableEq, Repr

/-- The PEI representation: a MAC address for wireline only equipment, else IMEI or IMEISV. -/
@[req "REQ-29514-D.3.2.1-006" "REQ-29514-D.3.2.1-007" "REQ-29514-D.3.2.1-008"]
def peiKind (supports3gppAccess : Bool) : Pei := if supports3gppAccess then .imei else .mac

/-- Clause 4.2.3 applies with the differences below. -/
@[req "REQ-29514-D.3.3.1-001"]
def updateApplies (clause : String) : Bool := clauseApplies true clause
@[req "REQ-29514-D.3.3.1-002"]
theorem update_no_qos_subscription : available true .qosTargetNotification = false := rfl
@[req "REQ-29514-D.3.3.1-003"]
theorem update_excludes_6 : updateApplies "4.2.3.6" = false := by decide
@[req "REQ-29514-D.3.3.1-004"]
theorem update_no_priority : available true .multimediaPriority = false := rfl
@[req "REQ-29514-D.3.3.1-005"]
theorem update_excludes_12 : updateApplies "4.2.3.12" = false := by decide
@[req "REQ-29514-D.3.3.1-006"]
theorem update_no_plmn : available true .plmnChange = false := rfl
@[req "REQ-29514-D.3.3.1-007"]
theorem update_no_tsn : available true .tsnBridgeInformation = false := rfl
@[req "REQ-29514-D.3.3.1-008"]
theorem update_excludes_24_25 :
    updateApplies "4.2.3.24" = false ∧ updateApplies "4.2.3.25" = false := by decide
@[req "REQ-29514-D.3.3.1-009"]
theorem update_no_loss_rate : available true .packetLossRateForwarding = false := rfl
@[req "REQ-29514-D.3.3.1-010"]
theorem update_excludes_chem : updateApplies "4.2.3.27" = false := by decide

/-- Clause 4.2.4 applies with the differences below. -/
@[req "REQ-29514-D.3.4.1-001"]
def deleteApplies (clause : String) : Bool := clauseApplies true clause

/-- Kind of wireline access. -/
inductive Access where
  | w5gban
  | w5gcan
  deriving DecidableEq, Repr

/-- The attributes of `n3gaLocation` for a wireline UE. -/
def locationAttributes (access : Access) (lineTypeKnown : Bool) : List String :=
  match access with
  | .w5gban => "gli" :: if lineTypeKnown then ["w5gbanLineType"] else []
  | .w5gcan => ["hfcNodeId"]

@[req "REQ-29514-D.3.4.1-002" "REQ-29514-D.3.4.1-003" "REQ-29514-D.3.4.1-004"]
theorem location_identifier (l : Bool) :
    "gli" ∈ locationAttributes .w5gban l ∧ "hfcNodeId" ∈ locationAttributes .w5gcan l := by
  simp [locationAttributes]
@[req "REQ-29514-D.3.4.1-005"]
theorem delete_no_release_cause : available true .ranNasReleaseCause = false := rfl
@[req "REQ-29514-D.3.4.1-006"]
theorem delete_excludes_10 : deleteApplies "4.2.4.10" = false := by decide

/-- Clause 4.2.5 applies with the differences below. -/
@[req "REQ-29514-D.3.5.1-001"]
def notifyApplies (clause : String) : Bool := clauseApplies true clause
@[req "REQ-29514-D.3.5.1-002"]
theorem notify_no_qos_subscription : available true .qosTargetNotification = false := rfl
@[req "REQ-29514-D.3.5.1-003"]
theorem notify_excludes_4 : notifyApplies "4.2.5.4" = false := by decide
@[req "REQ-29514-D.3.5.1-004"]
theorem notify_no_priority : available true .multimediaPriority = false := rfl
@[req "REQ-29514-D.3.5.1-005"]
theorem notify_excludes_delete_5 : notifyApplies "4.2.4.5" = false := by decide
/-- The location in a notification uses the same attributes as at deletion. -/
@[req "REQ-29514-D.3.5.1-006" "REQ-29514-D.3.5.1-007" "REQ-29514-D.3.5.1-008"]
def notifiedLocation (access : Access) (lineTypeKnown : Bool) : List String :=
  locationAttributes access lineTypeKnown
@[req "REQ-29514-D.3.5.1-009"]
theorem notify_no_plmn : available true .plmnChange = false := rfl
@[req "REQ-29514-D.3.5.1-010"]
theorem notify_no_tsn : available true .tsnBridgeInformation = false := rfl
@[req "REQ-29514-D.3.5.1-011"]
theorem notify_excludes_13_16 :
    notifyApplies "4.2.5.13" = false ∧ notifyApplies "4.2.5.16" = false := by decide
@[req "REQ-29514-D.3.5.1-012"]
theorem notify_no_release_cause : available true .ranNasReleaseCause = false := rfl
@[req "REQ-29514-D.3.5.1-013"]
theorem notify_excludes_5_10 :
    notifyApplies "4.2.5.5" = false ∧ notifyApplies "4.2.5.10" = false := by decide

/-- Clause 4.2.6 applies with the differences below; the wireline technology is reported in
  `ratType`. -/
@[req "REQ-29514-D.3.6.1-001"]
def subscribeApplies (clause : String) : Bool := clauseApplies true clause
@[req "REQ-29514-D.3.6.1-002"]
theorem subscribe_no_plmn : available true .plmnChange = false := rfl

@[req "REQ-29514-D.3.7.1-001"]
theorem unsubscribe_applies : clauseApplies true "4.2.7" = true := by decide

/-- Over wireline access neither PLMN changes nor TSN 5GS bridge information are available,
and clauses 4.2.2.24, 4.2.2.25 and 4.2.2.31 (TSN and TSC) do not apply. -/
@[req "REQ-29514-D.3.2.1-009" "REQ-29514-D.3.2.1-010" "REQ-29514-D.3.2.1-011"]
theorem create_no_plmn_no_tsn :
    available true .plmnChange = false ∧ available true .tsnBridgeInformation = false ∧
      createApplies "4.2.2.24" = false ∧ createApplies "4.2.2.25" = false ∧
      createApplies "4.2.2.31" = false := by decide

/-- The maximum packet loss rate is not forwarded, and CHEM (clause 4.2.2.28) does not apply. -/
@[req "REQ-29514-D.3.2.1-012" "REQ-29514-D.3.2.1-013"]
theorem create_no_loss_rate_no_chem :
    available true .packetLossRateForwarding = false ∧ createApplies "4.2.2.28" = false := by
  decide

end FiveGLean.TS29514.Wireline

