/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29512.UpdateReports

/-!
# TS 29.512 clause 4.2.4.17: UE initiated resource modification
-/

namespace FiveGLean.TS29512

/-- The "ruleOp" values. -/
inductive RuleOp where
  | createPccRule | addPacketFilters | replacePacketFilters | deletePacketFilters
  | modifyWithoutFilters | deletePccRule
  deriving DecidableEq, Repr

/-- A packet filter of the request: identifier assigned by the PCF and the
content given by the UE. -/
structure PacketFilterInfo where
  packFiltId : Option String := none
  packFiltCont : Option String := none
  tosTrafficClass : Option String := none
  spi : Option String := none
  flowLabel : Option String := none
  flowDirection : Option String := none
  deriving DecidableEq, Repr

/-- Requested QoS. -/
structure RequestedQos where
  fiveQi : Nat
  gbrUl : Option Nat := none
  gbrDl : Option Nat := none
  deriving DecidableEq, Repr

/-- The "UeInitiatedResourceRequest" data structure. -/
structure UeInitiatedResourceRequest where
  ruleOp : RuleOp
  pccRuleId : Option String := none
  packFiltInfo : List PacketFilterInfo := []
  reqQos : Option RequestedQos := none
  precedence : Option Nat := none
  deriving DecidableEq, Repr

/-- The request of the UE, as received by the SMF in the NAS procedure. -/
inductive UeQosOperation where
  | create (filters : List PacketFilterInfo) (qos : RequestedQos) (precedence : Nat)
  | addFilters (rule : String) (filters : List PacketFilterInfo) (qos : Option RequestedQos)
      (precedence : Nat)
  | replaceFilters (rule : String) (filters : List PacketFilterInfo) (qos : Option RequestedQos)
      (precedence : Nat)
  | deleteFilters (rule : String) (filterIds : List String) (qos : Option RequestedQos)
  | modifyOnly (rule : String) (anyFilterId : String) (qos : RequestedQos) (precedence : Nat)
  | delete (rule : String) (anyFilterId : String)
  deriving DecidableEq, Repr

/-- Content of "ueInitResReq" for each UE operation: one filter instance per
filter for creation, addition and replacement, only identifiers for deletion of
filters, and one identifier for a rule modification or deletion without filters.
Precedence accompanies creation, addition, replacement and modification. -/
@[req "REQ-29512-4.2.4.17-002" "REQ-29512-4.2.4.17-003" "REQ-29512-4.2.4.17-004"
  "REQ-29512-4.2.4.17-028"]
def toRequest : UeQosOperation → UeInitiatedResourceRequest
  | .create fs q p =>
    { ruleOp := .createPccRule, packFiltInfo := fs, reqQos := some q, precedence := some p }
  | .addFilters r fs q p =>
    { ruleOp := .addPacketFilters, pccRuleId := some r, packFiltInfo := fs, reqQos := q,
      precedence := some p }
  | .replaceFilters r fs q p =>
    { ruleOp := .replacePacketFilters, pccRuleId := some r, packFiltInfo := fs, reqQos := q,
      precedence := some p }
  | .deleteFilters r ids q =>
    { ruleOp := .deletePacketFilters, pccRuleId := some r,
      packFiltInfo := ids.map fun i => { packFiltId := some i }, reqQos := q }
  | .modifyOnly r i q p =>
    { ruleOp := .modifyWithoutFilters, pccRuleId := some r,
      packFiltInfo := [{ packFiltId := some i }], reqQos := some q, precedence := some p }
  | .delete r i =>
    { ruleOp := .deletePccRule, pccRuleId := some r,
      packFiltInfo := [{ packFiltId := some i }] }

@[req "REQ-29512-4.2.4.17-008" "REQ-29512-4.2.4.17-009" "REQ-29512-4.2.4.17-010"]
theorem toRequest_add (r fs q p) :
    (toRequest (.addFilters r fs q p)).pccRuleId = some r ∧
    (toRequest (.addFilters r fs q p)).packFiltInfo = fs ∧
    (toRequest (.addFilters r fs q p)).reqQos = q := ⟨rfl, rfl, rfl⟩

@[req "REQ-29512-4.2.4.17-012" "REQ-29512-4.2.4.17-013" "REQ-29512-4.2.4.17-014"]
theorem toRequest_replace (r fs q p) :
    (toRequest (.replaceFilters r fs q p)).pccRuleId = some r ∧
    (toRequest (.replaceFilters r fs q p)).packFiltInfo = fs ∧
    (toRequest (.replaceFilters r fs q p)).reqQos = q := ⟨rfl, rfl, rfl⟩

@[req "REQ-29512-4.2.4.17-016" "REQ-29512-4.2.4.17-017" "REQ-29512-4.2.4.17-018"]
theorem toRequest_deleteFilters (r ids q) :
    (toRequest (.deleteFilters r ids q)).pccRuleId = some r ∧
    (toRequest (.deleteFilters r ids q)).packFiltInfo.map (·.packFiltId) = ids.map some ∧
    (toRequest (.deleteFilters r ids q)).reqQos = q := by
  simp [toRequest]

@[req "REQ-29512-4.2.4.17-020" "REQ-29512-4.2.4.17-021"]
theorem toRequest_modifyOnly (r i q p) :
    (toRequest (.modifyOnly r i q p)).packFiltInfo = [{ packFiltId := some i }] ∧
    (toRequest (.modifyOnly r i q p)).reqQos = some q := ⟨rfl, rfl⟩

@[req "REQ-29512-4.2.4.17-022" "REQ-29512-4.2.4.17-023"]
theorem toRequest_delete (r i) :
    (toRequest (.delete r i)).ruleOp = .deletePccRule ∧
    (toRequest (.delete r i)).packFiltInfo = [{ packFiltId := some i }] := ⟨rfl, rfl⟩

/-- The Update request of a UE initiated modification, with "RES_MO_RE". -/
@[req "REQ-29512-4.2.4.17-001"]
def ueModificationUpdate (op : UeQosOperation) :
    List String × UeInitiatedResourceRequest :=
  (["RES_MO_RE"], toRequest op)

/-- A PCC rule with its packet filters (identifier and content). -/
structure UeRule where
  pccRuleId : String
  filters : List (String × PacketFilterInfo) := []
  qos : Option RequestedQos := none
  deriving DecidableEq, Repr

/-- The filters with identifiers assigned by the PCF. -/
@[req "REQ-29512-4.2.4.17-033"]
def assignFilterIds (next : Nat) (filters : List PacketFilterInfo) :
    List (String × PacketFilterInfo) :=
  filters.zipIdx.map fun (f, k) =>
    (toString (next + k), { f with packFiltId := some (toString (next + k)) })

/-- Effect of an authorized request on the rules of the PCF: creation, adding,
replacing and removing packet filters, and removal of the rule. -/
@[req "REQ-29512-4.2.4.17-005" "REQ-29512-4.2.4.17-011" "REQ-29512-4.2.4.17-015"
  "REQ-29512-4.2.4.17-019"]
def pcfApplyRequest (newId : String) (next : Nat) (q : UeInitiatedResourceRequest)
    (rules : List UeRule) : List UeRule :=
  let target := fun (r : UeRule) => some r.pccRuleId == q.pccRuleId
  let qos := fun (r : UeRule) => q.reqQos.or r.qos
  match q.ruleOp with
  | .createPccRule =>
    { pccRuleId := newId, filters := assignFilterIds next q.packFiltInfo, qos := q.reqQos }
      :: rules
  | .addPacketFilters => rules.map fun r =>
    if target r then
      { r with filters := r.filters ++ assignFilterIds next q.packFiltInfo, qos := qos r }
    else r
  | .replacePacketFilters => rules.map fun r =>
    if target r then { r with filters := assignFilterIds next q.packFiltInfo, qos := qos r }
    else r
  | .deletePacketFilters => rules.map fun r =>
    if target r then
      { r with
        filters := r.filters.filter fun x => !q.packFiltInfo.any (·.packFiltId == some x.1)
        qos := qos r }
    else r
  | .modifyWithoutFilters => rules.map fun r =>
    if target r then { r with qos := qos r } else r
  | .deletePccRule => rules.filter fun r => !target r

/-- Deleting an existing rule removes it. -/
@[req "REQ-29512-4.2.4.17-024"]
theorem pcfApplyRequest_delete (newId next i r rules) :
    ∀ x ∈ pcfApplyRequest newId next (toRequest (.delete r i)) rules, x.pccRuleId ≠ r := by
  intro x hx
  simp [pcfApplyRequest, toRequest] at hx
  exact hx.2

/-- Mappings kept by the SMF between PCC rule and QoS rule identifiers, and
between packet filter identifiers. -/
structure SmfQosRules where
  ruleMap : List (String × Nat) := []
  filterMap : List (String × Nat) := []
  nextRule : Nat := 1
  nextFilter : Nat := 1
  deriving DecidableEq, Repr

/-- On a new PCC rule the SMF derives a QoS rule with a new identifier; on a
modified one it keeps it. Each added packet filter gets a new identifier, and both
mappings are kept. -/
@[req "REQ-29512-4.2.4.17-006" "REQ-29512-4.2.4.17-007" "REQ-29512-4.2.4.17-034"]
def smfDeriveQosRule (r : UeRule) (s : SmfQosRules) : SmfQosRules :=
  let known := s.ruleMap.any (·.1 == r.pccRuleId)
  let added := r.filters.filter fun x => !s.filterMap.any (·.1 == x.1)
  { ruleMap := if known then s.ruleMap else (r.pccRuleId, s.nextRule) :: s.ruleMap
    filterMap := (added.zipIdx.map fun (x, k) => (x.1, s.nextFilter + k)) ++ s.filterMap
    nextRule := if known then s.nextRule else s.nextRule + 1
    nextFilter := s.nextFilter + added.length }

/-- The requested GBR: the authorized GBR of the rule adjusted by the difference
between the requested and the previously negotiated GBR of the QoS flow, or the
GBR asked by the UE for a new rule. -/
@[req "REQ-29512-4.2.4.17-025" "REQ-29512-4.2.4.17-026"]
def requestedGbr (existing : Option (Nat × Nat)) (ueFlowGbr : Nat) : Nat :=
  match existing with
  | some (authorized, negotiated) => authorized + ueFlowGbr - negotiated
  | none => ueFlowGbr

/-- When the request covers all the rules bound to a flow, the SMF may ask for a
5QI change for them. -/
@[req "REQ-29512-4.2.4.17-027"]
def mayRequestFiveQiChange (flowRules requestRules : List String) : Bool :=
  flowRules.all requestRules.contains

/-- What the user is allowed to request. -/
structure UeAuthorization where
  afSessionServices : Bool
  unknownServices : Bool
  /-- Whether the requested QoS and packet filters can be authorized. -/
  authorizable : Bool
  /-- Whether the filters are covered by rules being provisioned. -/
  covered : Bool := false
  /-- Whether the traffic mapping filters are accepted. -/
  filtersAccepted : Bool := true

/-- The check of the PCF on a UE request: services allowed, otherwise the right
to request resources for unknown services, and the filter checks. -/
@[req "REQ-29512-4.2.4.17-029" "REQ-29512-4.2.4.17-030" "REQ-29512-4.2.4.17-031"
  "REQ-29512-4.2.4.17-036"]
def pcfAuthorizeUe (a : UeAuthorization) : Option UpdateError :=
  if !a.filtersAccepted then some .errorTrafficMappingInfoRejected
  else if a.covered then some .errorConflictingRequest
  else if !a.afSessionServices && !(a.unknownServices && a.authorizable) then
    some .policyContextDenied
  else none

/-- An authorized request leads to the rules built from it and authorized for QoS. -/
@[req "REQ-29512-4.2.4.17-032" "REQ-29512-4.2.4.17-035" "REQ-29512-4.2.4.17-038"]
def pcfUeAnswer (a : UeAuthorization) (rules : List UeRule)
    (authorizeQos : UeRule → UeRule) : Sum UpdateError (List UeRule) :=
  match pcfAuthorizeUe a with
  | some e => .inl e
  | none => .inr (rules.map authorizeQos)

/-- With "ERROR_CONFLICTING_REQUEST" the SMF ignores the modification; with the
other rejections it rejects it. -/
@[req "REQ-29512-4.2.4.17-037"]
def smfOnUeRejection : UpdateError → String
  | .errorConflictingRequest => "ignore PDU session modification"
  | _ => "reject PDU session modification"

end FiveGLean.TS29512
