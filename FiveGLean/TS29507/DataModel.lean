/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29507.Basic

/-!
# TS 29.507 clause 5.6 and annex A.2: presence conditions of the data model

Each condition of the attribute tables is a rule over named facts and attributes; a message
conforms when it violates none (`valid`).
-/

namespace FiveGLean.TS29507.DataModel

open FiveGLean.Spec FiveGLean.TS29507

/-- The reported or provisioned trigger of a context. -/
def trig (t : String) : C := F ("trigger:" ++ t)
/-- A negotiated feature. -/
def feat (f : String) : C := F ("feature:" ++ f)

/-- The map is keyed by the named identifier of its values. -/
def keyed (attr id : String) : R :=
  holds attr ["key=" ++ id] (H attr)

/-! ## PolicyAssociation -/

@[req "REQ-29507-5.6.2.2-001" "REQ-29507-5.6.2.2-002"]
def paRfspValTime : R := permitted "rfspValTime" (F "rfspPrioritizesEps")
@[req "REQ-29507-5.6.2.2-003"]
def paTargetRfsp : R :=
  shall "targetRfsp" (All [F "targetNssaiReceived", trig "TARGET_NSSAI"])
@[req "REQ-29507-5.6.2.2-004"]
def paPras : R := shall "pras" (trig "PRA_CH")
@[req "REQ-29507-5.6.2.2-005" "REQ-29507-5.6.2.2-007"]
def paPrasKey : R := keyed "pras" "praId (area or area set)"
@[req "REQ-29507-5.6.2.2-006"]
def paPrasNoState : List R :=
  [shallNot "pras.presenceState" T, shallNot "pras.additionalPraId" T]
@[req "REQ-29507-5.6.2.2-008"]
def paSmfSel : R := shall "smfSelInfo" (trig "SMF_SELECT_CH")
@[req "REQ-29507-5.6.2.2-009" "REQ-29507-5.6.2.2-010"]
def paMatchPdus : R := shall "matchPdus" (H "pcfUeInfo")
@[req "REQ-29507-5.6.2.2-011"]
def paSliceUsgKey : R := keyed "sliceUsgCtrlInfoSets" "snssai"

/-- The rules of `PolicyAssociation`. -/
def policyAssociation : List R :=
  [paRfspValTime, paTargetRfsp, paPras, paPrasKey] ++ paPrasNoState ++
    [paSmfSel, paMatchPdus, paSliceUsgKey]

/-! ## PolicyAssociationRequest -/

@[req "REQ-29507-5.6.2.3-001"]
def reqAllowedSnssais : R := shall "allowedSnssais"
  (Any [feat "SliceSupport", feat "NetSliceRepl", feat "DNNReplacementControl"])
@[req "REQ-29507-5.6.2.3-002"]
def reqPartKey : R := keyed "partAllowedNssai" "snssai"
@[req "REQ-29507-5.6.2.3-003"]
def reqRejectedKey : R := keyed "snssaisPartRejected" "snssai"
@[req "REQ-29507-5.6.2.3-004"]
def reqTarget : R := shall "targetSnssais" (All [F "available", feat "TargetNSSAI"])
@[req "REQ-29507-5.6.2.3-005" "REQ-29507-5.6.2.3-006"]
def reqMapping : R := shall "mappingSnssais" (All [F "available", feat "DNNReplacementControl"])
@[req "REQ-29507-5.6.2.3-007"]
def reqMappingN3g : R := permitted "mappingSnssais" (All [feat "DNNReplacementControl",
  feat "MultipleAccessTypes", F "non3gppRegistered"])
@[req "REQ-29507-5.6.2.3-008"]
def reqN3gAllowed : R := shall "n3gAllowedSnssais" (All [feat "MultipleAccessTypes",
  Any [feat "SliceSupport", feat "DNNReplacementControl"], F "non3gppRegistered"])
@[req "REQ-29507-5.6.2.3-009"]
def reqGuami : R := shall "guami" (F "consumerIsAmf")
@[req "REQ-29507-5.6.2.3-010"]
def reqServiceName : R := should "serviceName" (F "consumerIsAmf")
@[req "REQ-29507-5.6.2.3-011"]
def reqTrace : R := shall "traceReq" (F "traceActivationRequired")

/-- The rules of `PolicyAssociationRequest`. -/
def policyAssociationRequest : List R :=
  [reqAllowedSnssais, reqPartKey, reqRejectedKey, reqTarget, reqMapping, reqMappingN3g,
    reqN3gAllowed, reqGuami, reqServiceName, reqTrace]

/-! ## PolicyAssociationUpdateRequest -/

@[req "REQ-29507-5.6.2.4-001" "REQ-29507-5.6.2.4-003"]
def updPraStatuses : R := shall "praStatuses.presenceState" (trig "PRA_CH")
@[req "REQ-29507-5.6.2.4-002" "REQ-29507-5.6.2.4-005"]
def updPraKey : R := keyed "praStatuses" "praId (individual area)"
@[req "REQ-29507-5.6.2.4-004"]
def updNoAdditionalPra : R := shallNot "praStatuses.additionalPraId" T
@[req "REQ-29507-5.6.2.4-006"]
def updUserLoc : R := shall "userLoc" (trig "LOC_CH")
@[req "REQ-29507-5.6.2.4-007"]
def updAllowed : R := shall "allowedSnssais" (trig "ALLOWED_NSSAI_CH")
@[req "REQ-29507-5.6.2.4-008" "REQ-29507-5.6.2.4-009"]
def updPart : List R :=
  [shall "partAllowedNssai" (trig "PARTIALLY_ALLOWED_NSSAI_CH"),
    keyed "partAllowedNssai" "snssai"]
@[req "REQ-29507-5.6.2.4-010" "REQ-29507-5.6.2.4-011"]
def updPartRejected : List R :=
  [shall "snssaisPartRejected" (trig "SNSSAIS_PARTIALLY_REJECTED_CH"),
    keyed "snssaisPartRejected" "snssai"]
@[req "REQ-29507-5.6.2.4-012"]
def updRejected : R := shall "rejectedSnssais" (trig "REJECTED_SNSSAIS_CH")
@[req "REQ-29507-5.6.2.4-013"]
def updPending : R := shall "pendingNssai" (trig "PENDING_NSSAI_CH")
@[req "REQ-29507-5.6.2.4-014"]
def updTarget : R := shall "targetSnssais" (trig "TARGET_NSSAI")
@[req "REQ-29507-5.6.2.4-015"]
def updMapping : R := shall "mappingSnssais" (All [F "available",
  Any [trig "ALLOWED_NSSAI_CH", trig "PARTIALLY_ALLOWED_NSSAI_CH"]])
@[req "REQ-29507-5.6.2.4-016"]
def updMappingN3g : R := permitted "mappingSnssais" (All [feat "DNNReplacementControl",
  feat "MultipleAccessTypes", F "non3gppRegistered"])
@[req "REQ-29507-5.6.2.4-017"]
def updN3gAllowed : R := shall "n3gAllowedSnssais" (All [trig "ALLOWED_NSSAI_CH",
  feat "MultipleAccessTypes", Any [feat "SliceSupport", feat "DNNReplacementControl"],
  F "non3gppRegistered"])
@[req "REQ-29507-5.6.2.4-018" "REQ-29507-5.6.2.4-019"]
def updSliceReplacement : List R :=
  [shall "unavailSnssais" (All [trig "SLICE_REPLACE_MGMT", feat "NetSliceRepl",
      F "alternativeUnknown"]),
    shall "snssaiReplInfos" (All [trig "SLICE_REPLACE_MGMT", feat "NetSliceRepl",
      F "alternativeKnown"])]
@[req "REQ-29507-5.6.2.4-020" "REQ-29507-5.6.2.4-021" "REQ-29507-5.6.2.4-022"]
def updTrace : List R :=
  [shall "traceReq" (F "traceChanged"),
    holds "traceReq" ["completeReplacement"] (F "traceModification"),
    holds "traceReq" ["null"] (F "traceDeactivation")]
@[req "REQ-29507-5.6.2.4-023"]
def updGuami : R := shall "guami" (All [F "consumerIsAmf", F "amfRelocation"])
@[req "REQ-29507-5.6.2.4-024"]
def updAfOutcome : R := shallNot "afSliceReplOut" (N (trig "SLICE_REPLACE_OUTCOME"))
@[req "REQ-29507-5.6.2.4-025"]
def updEnergy : R := shallNot "enrgSavInd" (N (trig "ENERGY_SAV_IND_CH"))
@[req "REQ-29507-5.6.2.4-026"]
def updSuppFeat : R := shall "suppFeat" (All [trig "FEAT_RENEG", F "interAmfMobility"])

/-- The rules of `PolicyAssociationUpdateRequest`. -/
def policyAssociationUpdateRequest : List R :=
  [updPraStatuses, updPraKey, updNoAdditionalPra, updUserLoc, updAllowed] ++ updPart ++
    updPartRejected ++
    [updRejected, updPending, updTarget, updMapping, updMappingN3g, updN3gAllowed] ++
    updSliceReplacement ++ updTrace ++ [updGuami, updAfOutcome, updEnergy, updSuppFeat]

/-! ## PolicyUpdate -/

@[req "REQ-29507-5.6.2.5-001" "REQ-29507-5.6.2.5-002"]
def puRfspValTime : List R :=
  [permitted "rfspValTime" (F "rfspPrioritizesEps"),
    shallNot "rfspValTime" (N (F "rfspPrioritizesEps"))]
@[req "REQ-29507-5.6.2.5-003"]
def puTargetRfsp : R := shall "targetRfsp" (F "targetNssaiReceived")
@[req "REQ-29507-5.6.2.5-004" "REQ-29507-5.6.2.5-005"]
def puSmfSel : List R :=
  [permitted "smfSelInfo" (F "smfSelectionConditionsUpdated"),
    shall "smfSelInfo.dnn" (F "smfSelInfoRequested")]
@[req "REQ-29507-5.6.2.5-006"]
def puPras : R := shall "pras" (Any [trig "PRA_CH", F "prasNeedChange"])
@[req "REQ-29507-5.6.2.5-007" "REQ-29507-5.6.2.5-009"]
def puPrasKey : R := keyed "pras" "praId (area or area set)"
@[req "REQ-29507-5.6.2.5-008"]
def puPrasNoState : R := shallNot "pras.presenceState" T
@[req "REQ-29507-5.6.2.5-010" "REQ-29507-5.6.2.5-011"]
def puMatchPdus : R :=
  shall "matchPdus" (All [H "pcfUeInfo", N (F "pcfUeInfoAlreadyProvisioned")])
@[req "REQ-29507-5.6.2.5-012"]
def puReplKey : R := keyed "snssaiReplInfos" "unavailable snssai"
@[req "REQ-29507-5.6.2.5-013"]
def puSliceUsgKey : R := keyed "sliceUsgCtrlInfoSets" "snssai"
@[req "REQ-29507-5.6.2.5-014"]
def puSuppFeat : R := shall "suppFeat" (All [F "httpPostResponse", F "consumerSentSuppFeat"])

/-- The rules of `PolicyUpdate`. -/
def policyUpdate : List R :=
  puRfspValTime ++ [puTargetRfsp] ++ puSmfSel ++
    [puPras, puPrasKey, puPrasNoState, puMatchPdus, puReplKey, puSliceUsgKey, puSuppFeat]

/-! ## Other structured types -/

@[req "REQ-29507-5.6.2.7-001"]
def smfUnsupportedDnn : Duty := cShall (F "unsuppDnnTrue") "request DNN replacement"
@[req "REQ-29507-5.6.2.7-002"]
def smfCandidatesKey : R := keyed "candidates" "snssai"
@[req "REQ-29507-5.6.2.7-003" "REQ-29507-5.6.2.7-004" "REQ-29507-5.6.2.7-005"
  "REQ-29507-5.6.2.7-006"]
def smfSelAttributes : List R :=
  [shall "snssai" (F "updateRequest"), permitted "mappingSnssai" (F "updateRequest"),
    shall "dnn" (F "updateRequest"), shall "dnn" (F "updateResponse")]

/-- A DNN with the Network Identifier only has no `.mnc<MNC>.mcc<MCC>.gprs` operator part. -/
@[req "REQ-29507-5.6.2.7-007" "REQ-29507-5.6.2.8-002"]
def networkIdentifierOnly (dnn : String) : Bool := !dnn.endsWith ".gprs"

/-- The S-NSSAI of a candidate is one of the Allowed NSSAI, or of the Partially Allowed NSSAI
with "PartNetSliceSupport" or "NetSliceRepl". -/
@[req "REQ-29507-5.6.2.8-001"]
def candidateSliceOk {α : Type} [BEq α] (partFeature : Bool) (allowed partAllowed : List α)
    (s : α) : Bool :=
  allowed.contains s || (partFeature && partAllowed.contains s)

@[req "REQ-29507-5.6.2.9-001" "REQ-29507-5.6.2.9-003" "REQ-29507-5.6.2.9-004"
  "REQ-29507-5.6.2.9-005"]
def reportLocationAccess : List R :=
  [shall "userLoc" (All [trig "LOC_CH", F "available"]),
    shall "praStatuses" (All [trig "PRA_CH", F "available"]),
    shall "accessTypes" (All [trig "ACCESS_TYPE_CH", F "available"]),
    shall "ratTypes" (All [F "available", Any [All [trig "ACCESS_TYPE_CH",
      feat "MultipleAccessTypes"], All [trig "RAT_TYPE_CH", feat "RatTypeChange"]]])]
@[req "REQ-29507-5.6.2.9-002" "REQ-29507-5.6.2.9-009" "REQ-29507-5.6.2.9-011"]
def reportKeys : List R :=
  [keyed "praStatuses" "praId", keyed "partAllowedNssai" "snssai",
    keyed "snssaisPartRejected" "snssai"]
@[req "REQ-29507-5.6.2.9-006" "REQ-29507-5.6.2.9-007" "REQ-29507-5.6.2.9-008"]
def reportAllowed : List R :=
  [shall "allowedSnssais" (All [trig "ALLOWED_NSSAI_CH", F "available"]),
    shall "n3gAllowedSnssais" (All [trig "ALLOWED_NSSAI_CH", F "available"]),
    shall "partAllowedNssai" (All [trig "PARTIALLY_ALLOWED_NSSAI_CH", F "available"])]
@[req "REQ-29507-5.6.2.9-010" "REQ-29507-5.6.2.9-012" "REQ-29507-5.6.2.9-013"]
def reportRejected : List R :=
  [shall "snssaisPartRejected" (All [trig "SNSSAIS_PARTIALLY_REJECTED_CH", F "available"]),
    shall "rejectedSnssais" (All [trig "REJECTED_SNSSAIS_CH", F "available"]),
    shall "pendingNssai" (All [trig "PENDING_NSSAI_CH", F "available"])]

/-- The rules of `AmRequestedValueRep`. -/
def amRequestedValueRep : List R :=
  reportLocationAccess ++ reportKeys ++ reportAllowed ++ reportRejected

/-- `asTimeDistInd`: true means activated, false (the default) deactivated. -/
@[req "REQ-29507-5.6.2.10-001"]
def timeDistributionActivated (ind : Option Bool) : Bool := ind.getD false
@[req "REQ-29507-5.6.2.10-002"]
def clockAcceptance : R :=
  shall "clkQltAcptCri" (F "clkQltDetLvlAcceptIndication")
/-- The key of the `ueSliceMbrs` map is any string. -/
@[req "REQ-29507-5.6.2.11-001"]
def ueSliceMbrKey (_key : String) : Bool := true

/-- Clause 5.6.3.2: the simple data types of table 5.6.3.2-1 are supported; the table defines
none for this API. -/
@[req "REQ-29507-5.6.3.2-001"]
def simpleDataTypes : List String := []

/-- The SMF selection information of the response may be replaced by the PCF. -/
@[req "REQ-29507-5.6.1-001"]
def smfSelInfoReplaceable : Duty := pMay T "replace the SMF selection information"

/-! ## Annex A.2 -/

/-- The descriptions of the OpenAPI annex that restate a map key: the attribute and the key. -/
@[req "REQ-29507-A.2-001" "REQ-29507-A.2-002" "REQ-29507-A.2-003" "REQ-29507-A.2-004"]
def openApiKeys1 : List R :=
  [keyed "sliceUsgCtrlInfoSets" "snssai", keyed "partAllowedNssai" "snssai",
    keyed "snssaisPartRejected" "snssai"]
@[req "REQ-29507-A.2-005" "REQ-29507-A.2-006" "REQ-29507-A.2-007"]
def openApiKeys2 : List R :=
  [keyed "partAllowedNssai" "snssai", keyed "snssaiReplInfos" "unavailable snssai",
    keyed "sliceUsgCtrlInfoSets" "snssai"]
@[req "REQ-29507-A.2-008"]
def openApiSmfSelection : Duty := pMay T "replace the SMF selection information"
@[req "REQ-29507-A.2-009" "REQ-29507-A.2-010"]
def openApiKeys3 : List R :=
  [keyed "partAllowedNssai" "snssai", keyed "snssaisPartRejected" "snssai"]

#guard !valid policyUpdate (ctx ["targetNssaiReceived"]) (msg ([] : List (String × String)))
#guard timeDistributionActivated none == false

end FiveGLean.TS29507.DataModel
