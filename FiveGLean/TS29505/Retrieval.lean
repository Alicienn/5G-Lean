/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Optional
import FiveGLean.TS29505.Common
import FiveGLean.TS29571.Identifiers
import FiveGLean.TS29571.Generic
import FiveGLean.TS29571.Subscription

/-!
# TS 29.505: which data a query returns (clause 5.2)

The S-NSSAI filter, the DNN configurations of the session management data, the retrieval of
several provisioned or context data sets at once, the identifiers that a resource URI may hold and
the enumerations of the data set names (clauses 5.4.3.2 to 5.4.3.6 and 5.4.3.11).
-/

namespace FiveGLean.TS29505

open FiveGLean.TS29571 (Snssai isValidExternalGroupId classifyVarUeId VarUeIdKind)

/-! ## The S-NSSAI filter -/

/-- A query S-NSSAI matches a stored one: same slice type, and the same slice differentiator, or
any (or none) when the query gives no differentiator. -/
@[req "REQ-29505-5.2.5.3.1-002" "REQ-29505-5.2.26.3.1-005" "REQ-29505-5.2.38.3.1-002"
  "REQ-29505-5.2.47.3.1-007"]
def snssaiMatches (query stored : Snssai) : Bool :=
  query.sst == stored.sst && query.sd.all fun d => stored.sd == some d

/-- The same filter for the service specific authorization data. -/
@[req "REQ-29505-5.2.48.3.1-002"]
def serviceAuthorizationMatches (query stored : Snssai) : Bool := snssaiMatches query stored

/-- Without a differentiator, every slice of the type matches. -/
theorem snssaiMatches_noSd (sst : Int) (stored : Snssai) :
    snssaiMatches { sst } stored = (sst == stored.sst) := by
  simp [snssaiMatches]

/-! ## Session management subscription data (clause 5.2.5.3.1) -/

/-- A DNN configuration of a network slice. -/
structure DnnConfig where
  snssai : Snssai
  dnn : String
  deriving DecidableEq

/-- The DNN configurations returned for the optional `single-nssai` and `dnn` parameters. -/
def selectDnns (nssai : Option Snssai) (dnn : Option String) (all : List DnnConfig) :
    List DnnConfig :=
  all.filter fun c => nssai.all (snssaiMatches · c.snssai) && dnn.all (c.dnn == ·)

/-- `single-nssai` and `dnn` are each a filter: omitted it removes nothing, given it only
restricts. -/
theorem selectDnns_nssai_isFilter (dnn : Option String) (l : List DnnConfig) :
    FiveGLean.Optional.IsFilter (selectDnns none dnn l) (selectDnns · dnn l) := by
  have h := FiveGLean.Optional.IsFilter.of_test_left (fun q (c : DnnConfig) => snssaiMatches q c.snssai)
    (fun c => dnn.all (c.dnn == ·)) l
  simpa only [selectDnns, Option.all_none, Bool.true_and] using h

theorem selectDnns_dnn_isFilter (nssai : Option Snssai) (l : List DnnConfig) :
    FiveGLean.Optional.IsFilter (selectDnns nssai none l) (selectDnns nssai · l) := by
  have h := FiveGLean.Optional.IsFilter.of_test (fun d (c : DnnConfig) => c.dnn == d)
    (fun c => nssai.all (snssaiMatches · c.snssai)) l
  simpa only [selectDnns, Option.all_none, Bool.and_true] using h

/-- Without parameters all configurations of all slices are returned. -/
@[req "REQ-29505-5.2.5.3.1-004"]
theorem selectDnns_all (l : List DnnConfig) : selectDnns none none l = l := by
  simp [selectDnns]

/-- With `single-nssai` alone, the configurations of that slice. -/
@[req "REQ-29505-5.2.5.3.1-005"]
theorem mem_selectDnns_nssai (n : Snssai) (l : List DnnConfig) (c : DnnConfig) :
    c ∈ selectDnns (some n) none l ↔ c ∈ l ∧ snssaiMatches n c.snssai = true := by
  simp [selectDnns]

/-- With `dnn` alone, that DNN in every slice where it exists. -/
@[req "REQ-29505-5.2.5.3.1-006"]
theorem mem_selectDnns_dnn (d : String) (l : List DnnConfig) (c : DnnConfig) :
    c ∈ selectDnns none (some d) l ↔ c ∈ l ∧ c.dnn = d := by
  simp [selectDnns]

/-- With both, the configuration of that DNN in that slice, if it exists. -/
@[req "REQ-29505-5.2.5.3.1-007"]
theorem mem_selectDnns_both (n : Snssai) (d : String) (l : List DnnConfig) (c : DnnConfig) :
    c ∈ selectDnns (some n) (some d) l ↔ c ∈ l ∧ snssaiMatches n c.snssai = true ∧ c.dnn = d := by
  simp [selectDnns]

/-! ## Data set names (clauses 5.4.3.4, 5.4.3.6 and 5.4.3.11) -/

/-- `ProvisionedDataSetName`. -/
def provisionedSetNames : List String :=
  ["AM", "SMF_SEL", "SMS_SUB", "SM", "TRACE", "SMS_MNG", "LCS_PRIVACY", "LCS_MO", "LCS_BCA",
    "LCS_SUB", "V2X", "PROSE", "ODB", "EE_PROF", "PP_PROF", "NIDD_AUTH", "USER_CONSENT", "MBS",
    "PP_DATA", "A2X", "RANGINGSL_PRIVACY"]

/-- `ContextDataSetName`, with the OpenAPI spelling (see AMB-2950502). -/
def contextSetNames : List String :=
  ["AMF_3GPP", "AMF_NON_3GPP", "SDM_SUBSCRIPTIONS", "EE_SUBSCRIPTIONS", "SMSF_3GPP",
    "SMSF_NON_3GPP", "SUBS_TO_NOTIFY", "SMF_REG", "IP_SM_GW", "ROAMING_INFO", "PEI_INFO"]

/-- `UeSubscribedDataSetName` beyond the two lists above. -/
def extraSetNames : List String := ["UE_UPD_CONF"]

/-- A data set is returned when it is asked for, or when nothing is asked for. -/
def askedFor (names : Option (List String)) (set : String) : Bool :=
  names.all (·.contains set)

/-- The provisioned data sets returned among those the UE has: the ones named, or all. -/
@[req "REQ-29505-5.2.26.3.1-002" "REQ-29505-5.2.26.3.1-003"]
def provisionedSets (names : Option (List String)) (held : List String) : List String :=
  held.filter (askedFor names)

/-- Without `dataset-names` every provisioned data set is returned. -/
theorem provisionedSets_all (held : List String) : provisionedSets none held = held := by
  simp [provisionedSets, askedFor]

/-- `dataset-names` only restricts. -/
theorem provisionedSets_isFilter (held : List String) :
    FiveGLean.Optional.IsFilter held (provisionedSets · held) :=
  FiveGLean.Optional.IsFilter.of_all (fun (n : List String) s => n.contains s) held

/-- The context data sets returned: the ones named. -/
@[req "REQ-29505-5.2.32.3.1-002"]
def contextSets (names : List String) (held : List String) : List String :=
  held.filter (names.contains ·)

/-- The restrictions of the adjacent PLMNs that were indicated, out of those the UE has. -/
@[req "REQ-29505-5.2.3.3.1-003" "REQ-29505-5.2.26.3.1-004" "REQ-29505-5.2.47.3.1-006"]
def adjacentRestrictions {α : Type} (indicated : List String) (held : List (String × α)) :
    List (String × α) :=
  held.filter fun p => indicated.contains p.1

/-! ## The whole UE subscription data (clause 5.2.47) -/

/-- The data sets that a consumer and the UDR may retrieve on `.../subscription-data/{ueId}`:
with `UESubDataSetRetrieve` the provisioned ones, with `UESubDataSetRetrieveExt` also the context
ones. -/
@[req "REQ-29505-5.2.47.3.1-001" "REQ-29505-5.2.47.3.1-002"]
def retrievableSets (retrieve ext : Bool) : List String :=
  if retrieve then
    provisionedSetNames ++ if ext then contextSetNames ++ extraSetNames else []
  else []

/-- The names asked for, among the retrievable ones. -/
@[req "REQ-29505-5.2.47.3.1-004"]
def requestedSets (retrieve ext : Bool) (names : List String) : List String :=
  names.filter ((retrievableSets retrieve ext).contains ·)

/-- The data sets that depend on the serving PLMN. -/
@[req "REQ-29505-5.2.47.3.1-010" "REQ-29505-5.2.47.3.1-011" "REQ-29505-5.2.47.3.1-012"
  "REQ-29505-5.2.47.3.1-013"]
def servingPlmnSets : List String :=
  ["AM", "SMF_SEL", "SMS_SUB", "SM", "TRACE", "SMS_MNG", "LCS_BCA"]

/-- The serving PLMN is given when one of those data sets is asked for. -/
@[req "REQ-29505-5.2.47.3.1-005" "REQ-29505-5.2.47.3.1-014" "REQ-29505-5.2.47.3.1-015"
  "REQ-29505-5.2.47.3.1-016"]
def servingPlmnOk (names : List String) (servingPlmn : Option String) : Bool :=
  servingPlmn.isSome || names.all fun n => !servingPlmnSets.contains n

/-! ## Parameters that go with a data set (clauses 5.2.26 and 5.2.47) -/

/-- The query parameters that only go with a data set, and that data set. -/
@[req "REQ-29505-5.2.26.3.1-008" "REQ-29505-5.2.26.3.1-009" "REQ-29505-5.2.26.3.1-010"
  "REQ-29505-5.2.26.3.1-011"]
def paramNeeds : List (String × String) :=
  [("adjacent-plmns", "AM"), ("single-nssai", "SM"), ("dnn", "SM"), ("ext-group-ids", "PP_PROF"),
    ("uc-purpose", "USER_CONSENT")]

/-- Such a parameter may be present when its data set is asked for. -/
@[req "REQ-29505-5.2.26.3.1-012" "REQ-29505-5.2.47.3.1-017"]
def paramAllowed (names : List String) (param : String) : Bool :=
  (paramNeeds.lookup param).all (names.contains ·)

/-! ## Identifiers in resource URIs -/

/-- `VarUeGroupId`: an external group identifier or any UE (clause 5.4.3.2). -/
def isUeGroupId (s : String) : Bool := s == "anyUE" || isValidExternalGroupId s

/-- The three forms of the `ueId` of the provisioned parameter data entries: one UE (SUPI or
GPSI), a group of UEs (external group identifier) or any UE. -/
@[req "REQ-29505-5.2.14B.2-002" "REQ-29505-5.2.14B.2-003" "REQ-29505-5.2.14B.2-004"]
def ppEntryUeIdOk (ueId : String) : Bool :=
  ueId == "anyUE" || isValidExternalGroupId ueId ||
    match classifyVarUeId ueId with
    | .imsi | .nai | .msisdn | .extid | .gci | .gli => true
    | .other => false

/-- The same forms for the list of the entries. -/
@[req "REQ-29505-5.2.14C.2-002" "REQ-29505-5.2.14C.2-003" "REQ-29505-5.2.14C.2-004"]
def ppEntriesUeIdOk (ueId : String) : Bool := ppEntryUeIdOk ueId

/-- The resources of the event exposure subscriptions of a group, of its profile and of the
subscriptions of the AMF and SMF take an external group identifier or any UE. -/
@[req "REQ-29505-5.2.19A.2-002" "REQ-29505-5.2.19B.2-002" "REQ-29505-5.2.19C.2-002"
  "REQ-29505-5.2.19D.2-002"]
def eeGroupIdOk (ueGroupId : String) : Bool := isUeGroupId ueGroupId

/-- The same for the collection of the group subscriptions. -/
@[req "REQ-29505-5.2.29.2-002"]
def eeGroupCollectionIdOk (ueGroupId : String) : Bool := isUeGroupId ueGroupId

/-- The HSS subscription information of a group takes an external group identifier only. -/
@[req "REQ-29505-5.2.19E.2-002"]
def hssGroupIdOk (ueGroupId : String) : Bool := isValidExternalGroupId ueGroupId

/-- `VarPlmnId`: 5 or 6 digits, optionally a `-` and an 11 digit hexadecimal NID. -/
def isVarPlmnId (s : String) : Bool :=
  let digits := s.toList.takeWhile Char.isDigit
  let rest := s.toList.drop digits.length
  (digits.length == 5 || digits.length == 6) &&
    (rest.isEmpty || (rest.head? == some '-' && rest.length == 12 &&
      rest.tail.all fun c => c.isDigit || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')))

/-- The simple data types of the table. -/
@[req "REQ-29505-5.4.3.2-001"]
def simpleTypes : List (String × (String → Bool)) :=
  [("VarUeGroupId", isUeGroupId), ("VarPlmnId", isVarPlmnId)]

end FiveGLean.TS29505
