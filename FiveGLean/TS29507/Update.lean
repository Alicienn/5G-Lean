/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29507.Create

/-!
# TS 29.507 clause 4.2.3: Npcf_AMPolicyControl_Update

Triggers, the request, the PCF handling and the encoding of changes (clause 4.2.3.3), with a
patch semantics for attributes and maps.
-/

namespace FiveGLean.TS29507.Update

open FiveGLean.Spec FiveGLean.TS29507
open FiveGLean.TS29571 (ServiceAreaRestriction RfspIndex Ambr Snssai)

/-! ## When the consumer invokes the procedure -/

/-- A trigger that needs no subscription always causes an update; one that needs it causes it
only when the PCF subscribed to it. -/
@[req "REQ-29507-4.2.3.1-001" "REQ-29507-4.2.3.1-002"]
def mustInvoke (subscribed : List Trigger) (t : Trigger) : Bool :=
  !t.needsSubscription || subscribed.contains t

theorem mustInvoke_unsubscribed (t : Trigger) (h : t.needsSubscription = true) :
    mustInvoke [] t = false := by
  simp [mustInvoke, h]

theorem mustInvoke_serviceArea (s : List Trigger) : mustInvoke s .servAreaCh = true := rfl

/-- The relocation cases in which the (new) AMF updates the Notification URI and the GUAMI. -/
@[req "REQ-29507-4.2.3.1-003" "REQ-29507-4.2.3.1-004"]
def relocationDuties : List Duty :=
  [cMay (F "contextMovedWithinAmfSet") "update Notification URI and GUAMI",
   cShall (All [F "amfRelocation", F "resourceUriReceived", F "oldPcfSelected"])
     "update Notification URI and GUAMI"]

@[req "REQ-29507-4.2.3.1-005"]
def alternateAddresses : Duty := cMay (F "amfRelocation") "update alternate or backup addresses"
@[req "REQ-29507-4.2.3.1-006"]
def renegotiation : Duty :=
  cMay (All [F "amfRelocation", F "FeatureRenegotiation"]) "renegotiate features"

/-! ## The request -/

/-- `PolicyAssociationUpdateRequest`. `traceReq := some none` terminates the trace. -/
structure UpdateRequest where
  notificationUri : Option String := none
  triggers : List Trigger := []
  servAreaRes : Option ServiceAreaRestriction := none
  rfsp : Option RfspIndex := none
  userLoc : Option String := none
  praStatuses : List (String × Bool) := []
  traceReq : Option (Option String) := none
  allowedSnssais : List Snssai := []
  altNotifAddrs : List String := []
  guami : Option String := none
  ueAmbr : Option Ambr := none
  smfSelInfo : Option (String × Snssai) := none
  mappingSnssais : List (Snssai × Snssai) := []
  ueSliceMbrs : List (Snssai × Ambr) := []
  nwdafDatas : List String := []
  targetSnssais : Option (List Snssai) := none
  unavailSnssais : List Snssai := []
  snssaiReplInfos : List SliceReplaceInfo := []
  partAllowedNssai : List Snssai := []
  snssaisPartRejected : List Snssai := []
  rejectedSnssais : List Snssai := []
  pendingNssai : List Snssai := []
  ratTypes : List String := []
  afSliceReplOut : Option String := none
  enrgSavInd : Option Bool := none
  suppFeat : Option Features := none

/-- The request carries at least a new Notification URI or an observed trigger. -/
@[req "REQ-29507-4.2.3.1-007" "REQ-29507-4.2.3.1-008" "REQ-29507-4.2.3.1-009"]
def wellFormed (q : UpdateRequest) : Bool := q.notificationUri.isSome || !q.triggers.isEmpty

/-- The custom operation URI of the update. -/
def updateUri (apiRoot polAssoId : String) : String :=
  apiRoot ++ "/npcf-am-policy-control/v1/policies/" ++ polAssoId ++ "/update"

/-! ## The PCF handling -/

/-- The handling result. -/
inductive Result where
  | ok (body : Create.Association)
  | redirect (status : Nat)
  | rejected (error : AppError)

/-- Updates the stored request with the information of the update request. -/
def merge (r : Create.Request) (q : UpdateRequest) : Create.Request :=
  { r with
    notificationUri := q.notificationUri.getD r.notificationUri
    servAreaRes := q.servAreaRes.or r.servAreaRes
    rfsp := q.rfsp.or r.rfsp
    userLoc := q.userLoc.or r.userLoc
    guami := q.guami.or r.guami
    ueAmbr := q.ueAmbr.or r.ueAmbr
    targetSnssais := q.targetSnssais.or r.targetSnssais
    traceReq := q.traceReq.getD r.traceReq
    allowedSnssais := if q.allowedSnssais.isEmpty then r.allowedSnssais else q.allowedSnssais
    mappingSnssais := if q.mappingSnssais.isEmpty then r.mappingSnssais else q.mappingSnssais
    ueSliceMbrs := if q.ueSliceMbrs.isEmpty then r.ueSliceMbrs else q.ueSliceMbrs
    nwdafDatas := if q.nwdafDatas.isEmpty then r.nwdafDatas else q.nwdafDatas
    enrgSavInd := q.enrgSavInd.or r.enrgSavInd }

/-- Handling of an update: the resource is updated, the policy decided again and returned with
200; an incomplete request is rejected; with "ES3XX" a changed PCF instance may redirect. -/
@[req "REQ-29507-4.2.3.1-010" "REQ-29507-4.2.3.1-011" "REQ-29507-4.2.3.1-012"
  "REQ-29507-4.2.3.1-014"]
def handle (d : Create.PcfData) (stored : Create.Request) (q : UpdateRequest) : Result :=
  if !wellFormed q || !d.complete then .rejected .errorRequestParameters
  else .ok (Create.decidePolicy d (merge stored q))

theorem empty_update_rejected (d : Create.PcfData) (r : Create.Request) :
    handle d r {} = .rejected .errorRequestParameters := rfl

/-- The redirect of a PCF whose (service) instance changed, with "ES3XX". -/
@[req "REQ-29507-4.2.3.1-015"]
def redirectAllowed (s : Features) (instanceChanged : Bool) : Bool :=
  s.contains .es3xx && instanceChanged

@[req "REQ-29507-4.2.3.1-013"]
def rfspValidityInUpdate (s : Features) (p : RfspPolicy) (index : RfspIndex) : Option Nat :=
  TS29507.rfspValTime s p index

/-- The unavailable slices of the request are answered with their alternative. -/
def replacementsFor (unavailable : List Snssai) (alternative : Snssai → Option Snssai) :
    List SliceReplaceInfo :=
  unavailable.map fun s => { snssai := s, status := .unavailable, alternative := alternative s }

theorem replacementsFor_keys (u : List Snssai) (f : Snssai → Option Snssai) :
    (replacementsFor u f).map SliceReplaceInfo.snssai = u := by
  simp [replacementsFor, Function.comp_def]

@[req "REQ-29507-4.2.3.1-016"]
def tracing : Duty := pShall (H "traceReq") "perform trace procedures of TS 32.422"

/-! ## The consumer after the response or a UDM removal -/

/-- The authorized and locally configured values held by the AMF. -/
structure Enforced (α : Type) where
  authorized : Option α := none
  configured : α

/-- The value in force: the authorized one, else the configured one. -/
def Enforced.value {α : Type} (e : Enforced α) : α := e.authorized.getD e.configured

/-- When the UDM asks to remove the data, the AMF removes the authorized value and applies the
configured one, without interacting with the PCF. -/
@[req "REQ-29507-4.2.3.1-017"]
def Enforced.remove {α : Type} (e : Enforced α) : Enforced α := { e with authorized := none }

theorem Enforced.remove_value {α : Type} (e : Enforced α) : e.remove.value = e.configured := rfl

/-- A PDU session of the UE: the DNN and S-NSSAI, the applied SMF selection data and PCF for the
UE information. -/
structure PduSession where
  dnn : String
  snssai : Snssai
  smfSelInfo : Option SmfSelectionData := none
  pcfUeInfo : Option String := none
  deriving DecidableEq

/-- Updated SMF selection information applies to new PDU sessions only. -/
@[req "REQ-29507-4.2.3.1-018" "REQ-29507-4.2.4.2-014"]
def applySmfSelection (new : SmfSelectionData) (sessions : List PduSession)
    (established : PduSession) : List PduSession :=
  sessions ++ [{ established with smfSelInfo := some new }]

theorem applySmfSelection_keeps (n : SmfSelectionData) (l : List PduSession) (e s : PduSession)
    (h : s ∈ l) : s ∈ applySmfSelection n l e := List.mem_append_left _ h

/-- With "AMInfluence", the affected established PDU sessions are updated: the matching
combinations get the information, the removed ones lose it. -/
@[req "REQ-29507-4.2.3.1-020" "REQ-29507-4.2.4.2-016"]
def updateInfluence (info : String) (matched removed : List (String × Snssai))
    (s : PduSession) : PduSession :=
  if matched.contains (s.dnn, s.snssai) then { s with pcfUeInfo := some info }
  else if removed.contains (s.dnn, s.snssai) then { s with pcfUeInfo := none }
  else s

theorem updateInfluence_unaffected (i : String) (s : PduSession) :
    updateInfluence i [] [] s = s := rfl

/-- A changed PCF callback applies to new PDU sessions only. -/
@[req "REQ-29507-4.2.3.1-022" "REQ-29507-4.2.4.2-018"]
def newCallbackFor (isNew : Bool) (old new : String) : String := if isNew then new else old

@[req "REQ-29507-4.2.3.1-019"]
def amInfluenceUpdate : Duty := pShall (All [F "AMInfluence", F "policyInfluencedByTraffic",
  F "subscribePolicy"]) "provide pcfUeInfo and the complete list of matchPdus"
@[req "REQ-29507-4.2.3.1-021" "REQ-29507-4.2.4.2-017"]
def bindingUpdate : Duty :=
  pMay (All [F "AMInfluence", F "pcfBindingChanged"]) "update the information in the AMF"
@[req "REQ-29507-4.2.3.1-023"]
def guamiFollowUp : Duty := pMay (F "newGuamiReceived")
  "subscribe to AMFStatusChange and query the AMF set"
@[req "REQ-29507-4.2.3.1-024"]
def sarNotifications : Duty := pShall (F "serviceAreaRestrictionsChanged")
  "notify the subscribed consumers (AMPolicyAuthorization, EventExposure)"
@[req "REQ-29507-4.2.3.1-025"]
def nwdafReselection : Duty := pMay (H "nwdafDatas") "select NWDAF instances from the new list"
@[req "REQ-29507-4.2.3.1-026"]
def replacementNotifications : Duty := pShall (H "afSliceReplOut")
  "notify the subscribed consumers of the replacement outcome"

/-- All duties of this block. -/
def duties : List Duty :=
  relocationDuties ++ [alternateAddresses, renegotiation, tracing, amInfluenceUpdate,
    bindingUpdate, guamiFollowUp, sarNotifications, nwdafReselection, replacementNotifications]

/-! ## Encoding of changes (clause 4.2.3.3) -/

/-- The change of an attribute of a `PolicyUpdate`: absent (unchanged), NULL (deleted) or a
complete new value (created or replaced). -/
inductive Change (α : Type) where
  | keep
  | delete
  | set (value : α)
  deriving DecidableEq, Repr

/-- Applies a change to the current value of an attribute. -/
@[req "REQ-29507-4.2.3.3.1-007" "REQ-29507-4.2.3.3.1-008" "REQ-29507-4.2.3.3.1-009"]
def Change.apply {α : Type} (old : Option α) : Change α → Option α
  | .keep => old
  | .delete => none
  | .set v => some v

/-- The change that turns `old` into `new`. -/
@[req "REQ-29507-4.2.3.3.1-001"]
def Change.diff {α : Type} [DecidableEq α] (old new : Option α) : Change α :=
  if old = new then .keep else match new with
    | none => .delete
    | some v => .set v

theorem Change.apply_diff {α : Type} [DecidableEq α] (old new : Option α) :
    Change.apply old (Change.diff old new) = new := by
  unfold Change.diff
  split
  · rename_i h; simp [Change.apply, h]
  · cases new <;> simp [Change.apply]

/-- A map attribute, as a function from keys to values. -/
abbrev MapVal (κ α : Type) := κ → Option α

/-- A map patch: for each key, unchanged, NULL (entry deleted) or a value (entry added or
modified). Entries that are not mentioned are unmodified. -/
@[req "REQ-29507-4.2.3.3.1-002" "REQ-29507-4.2.3.3.1-003" "REQ-29507-4.2.3.3.1-004"
  "REQ-29507-4.2.3.3.1-005"]
def patchMap {κ α : Type} (old : MapVal κ α) (p : κ → Change α) : MapVal κ α :=
  fun k => Change.apply (old k) (p k)

theorem patchMap_diff {κ α : Type} [DecidableEq α] (old new : MapVal κ α) :
    patchMap old (fun k => Change.diff (old k) (new k)) = new := by
  funext k; exact Change.apply_diff _ _

theorem patchMap_keep {κ α : Type} (old : MapVal κ α) :
    patchMap old (fun _ => .keep) = old := rfl

/-- A structured data type value is patched attribute by attribute, with the same rules. -/
@[req "REQ-29507-4.2.3.3.1-006"]
def patchStruct {κ α : Type} (old : MapVal κ α) (p : κ → Change α) : MapVal κ α :=
  patchMap old p

/-! ## The content of an updated policy (clause 4.2.3.3.2) -/

/-- The attributes a `PolicyUpdate` may carry, each with the feature it requires. -/
@[req "REQ-29507-4.2.3.3.2-001" "REQ-29507-4.2.3.3.2-002" "REQ-29507-4.2.3.3.2-003"]
def policyUpdateAttributes : List (String × Features) :=
  [("servAreaRes", []), ("rfsp", []), ("targetRfsp", []), ("ueAmbr", [.ueAmbrAuthorization]),
   ("ueSliceMbrs", [.ueSliceMbrAuthorization]), ("smfSelInfo", [.dnnReplacementControl]),
   ("snssaiReplInfos", [.netSliceRepl]), ("asTimeDisParam", [.accessStratumTime]),
   ("sliceReplReq", [.afNetSliceRepl]), ("triggers", []), ("pras", []),
   ("sliceUsgCtrlInfoSets", [.netSliceUsageCtrl])]

/-- May the attribute be provided with the negotiated features? -/
def attributeAllowed (s : Features) (name : String) : Bool :=
  policyUpdateAttributes.any fun e => e.1 == name && (e.2.isEmpty || e.2.any s.contains)

/-- The new list of triggers, or NULL to remove them all. -/
def newTriggers (s : Features) (wanted : List Trigger) : Change (List Trigger) :=
  if wanted.isEmpty then .delete else .set (Create.provisionTriggers s wanted)

/-- When "PRA_CH" is removed, the `pras` are removed with NULL; when it is provided or the areas
change, the wanted areas are given. -/
@[req "REQ-29507-4.2.3.3.2-004"]
def prasChange (before after : List Trigger) (oldPras newPras : List String) :
    Change (List String) :=
  if after.contains .praCh then
    if before.contains .praCh && oldPras == newPras then .keep else .set newPras
  else if before.contains .praCh then .delete else .keep

/-- `unsuppDnn` and the candidates are given when "SMF_SELECT_CH" is provided or they change. -/
@[req "REQ-29507-4.2.3.3.2-005" "REQ-29507-4.2.3.3.2-006"]
def smfSelChange (before after : List Trigger) (old new : SmfSelectionData) :
    Change SmfSelectionData :=
  if after.contains .smfSelectCh then
    if before.contains .smfSelectCh && old == new then .keep else .set new
  else if before.contains .smfSelectCh then .delete else .keep

theorem removed_trigger_nulls_pras (p q : List String) :
    prasChange [.praCh] [] p q = .delete := rfl

theorem removed_trigger_nulls_smfSel (a b : SmfSelectionData) :
    smfSelChange [.smfSelectCh] [] a b = .delete := rfl

/-- With "NetSliceUsageCtrl" the PCF may provision, update or remove the usage control data of
the on-demand slices. -/
@[req "REQ-29507-4.2.3.3.2-007" "REQ-29507-4.2.3.3.2-008"]
def sliceUsageChange (s : Features) (old new : MapVal Snssai SliceUsageCtrl) :
    Snssai → Change SliceUsageCtrl :=
  fun k => if s.contains .netSliceUsageCtrl then Change.diff (old k) (new k) else .keep

/-! ## Feature renegotiation during AMF relocation (clause 4.2.3.4) -/

/-- The request of the new AMF: the "FEAT_RENEG" trigger, its supported features and the
information that the features need. -/
@[req "REQ-29507-4.2.3.4-001" "REQ-29507-4.2.3.4-002"]
def renegotiationRequest (mine : Features) (notificationUri guami : String) : UpdateRequest :=
  { notificationUri := some notificationUri, guami := some guami, triggers := [.featReneg],
    suppFeat := some mine }

/-- The PCF answers with the negotiated features and the complete association. -/
@[req "REQ-29507-4.2.3.4-003"]
def renegotiationResponse (d : Create.PcfData) (stored : Create.Request)
    (q : UpdateRequest) : Result :=
  handle d { stored with suppFeat := q.suppFeat.getD stored.suppFeat } q

theorem renegotiation_wellFormed (m : Features) (u g : String) :
    wellFormed (renegotiationRequest m u g) = true := rfl

#guard mustInvoke [.locCh] .locCh && !mustInvoke [] .locCh
#guard (Change.apply (some 1) (Change.diff (some 1) (none : Option Nat))) == none

end FiveGLean.TS29507.Update
