/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29507.Update
import FiveGLean.TS29507.Wireline
import FiveGLean.TS29507.DataModel

/-!
# TS 29.507: content of the create and update requests

Which attributes the Npcf_AMPolicyControl requests carry: at creation everything the AMF has
(4.2.2.1, 5.6.2.3), at update what each observed Policy Control Request Trigger requires
(5.6.2.4), with the feature renegotiation of clause 4.2.3.4.
-/

namespace FiveGLean.TS29507.ProvisionedContent

open FiveGLean.Spec FiveGLean.TS29507 FiveGLean.TS29507.Create FiveGLean.TS29507.Update
open FiveGLean.TS29571 (ServiceAreaRestriction RfspIndex Ambr Snssai Supi)

/-! ## The create request -/

/-- A service area of the UDM data, by tracking areas or by a geographical area. -/
inductive ServiceArea where
  | tais (l : List String)
  | geographical (name : String)
  deriving DecidableEq, Repr

/-- The tracking areas of the service area restriction: geographical areas are mapped into
TAIs by the AMF. -/
@[req "REQ-29507-4.2.2.1-031"]
def toTais (mapping : String → List String) (areas : List ServiceArea) : List String :=
  areas.flatMap fun
    | .tais l => l
    | .geographical n => mapping n

theorem toTais_keeps (m : String → List String) (areas : List ServiceArea) (l : List String)
    (h : ServiceArea.tais l ∈ areas) : ∀ t ∈ l, t ∈ toTais m areas := by
  intro t ht
  exact List.mem_flatMap.mpr ⟨_, h, ht⟩

/-- The RFSP index and the group identifiers of the UDM are sent as obtained. -/
@[req "REQ-29507-4.2.2.1-032" "REQ-29507-4.2.2.1-033"]
theorem rfsp_and_groups_sent (s : Features) (u : UeContext) :
    (buildRequest s u).rfsp = u.rfsp ∧ (buildRequest s u).groupIds = u.groupIds := ⟨rfl, rfl⟩

/-- The alternate or backup addresses and the trace information are sent as they are. -/
@[req "REQ-29507-4.2.2.1-034" "REQ-29507-4.2.2.1-035" "REQ-29507-4.2.2.1-036"
  "REQ-29507-4.2.2.1-037"]
theorem backup_addresses_and_trace (s : Features) (u : UeContext) :
    (buildRequest s u).altNotifIpv4Addrs = u.altNotifIpv4Addrs ∧
      (buildRequest s u).altNotifIpv6Addrs = u.altNotifIpv6Addrs ∧
      (buildRequest s u).altNotifFqdns = u.altNotifFqdns ∧
      (buildRequest s u).traceReq = u.traceReq := ⟨rfl, rfl, rfl, rfl⟩

/-- The partially rejected, rejected and pending S-NSSAIs are sent in 3GPP access with
"PartNetSliceSupport". -/
@[req "REQ-29507-4.2.2.1-038" "REQ-29507-4.2.2.1-039" "REQ-29507-4.2.2.1-040"]
theorem rejected_slices_sent (s : Features) (u : UeContext)
    (hf : s.contains Feature.partNetSliceSupport = true) (ha : u.via3gpp = true) :
    (buildRequest s u).snssaisPartRejected = u.snssaisPartRejected ∧
      (buildRequest s u).rejectedSnssais = u.rejectedSnssais ∧
      (buildRequest s u).pendingNssai = u.pendingNssai := by
  simp at hf
  simp [buildRequest, gateL, hf, ha]

/-! ## `PolicyAssociationRequest` (clause 5.6.2.3): provided when available -/

@[req "REQ-29507-5.6.2.3-012" "REQ-29507-5.6.2.3-015" "REQ-29507-5.6.2.3-016"
  "REQ-29507-5.6.2.3-017"]
theorem identity_and_location_provided (s : Features) (u : UeContext) :
    (buildRequest s u).gpsi = u.gpsi ∧ (buildRequest s u).pei = u.pei ∧
      (buildRequest s u).userLoc = u.userLoc ∧ (buildRequest s u).timeZone = u.timeZone :=
  buildRequest_forwards s u

/-- The single access type and RAT type without "MultipleAccessTypes", the lists with it. -/
@[req "REQ-29507-5.6.2.3-013" "REQ-29507-5.6.2.3-014" "REQ-29507-5.6.2.3-019"
  "REQ-29507-5.6.2.3-020"]
theorem access_and_rat_provided (s : Features) (u : UeContext) :
    (s.contains Feature.multipleAccessTypes = false →
      (buildRequest s u).accessType = u.accessType ∧ (buildRequest s u).ratType = u.ratType) ∧
    (s.contains Feature.multipleAccessTypes = true →
      (buildRequest s u).accessTypes = u.accessTypes ∧
        (buildRequest s u).ratTypes = u.ratTypes) := by
  constructor <;> intro h <;> simp at h <;> simp [buildRequest, gate, gateL, h]

@[req "REQ-29507-5.6.2.3-018" "REQ-29507-5.6.2.3-021" "REQ-29507-5.6.2.3-022"
  "REQ-29507-5.6.2.3-023"]
theorem plmn_and_policy_provided (s : Features) (u : UeContext) :
    (buildRequest s u).servingPlmn = u.servingPlmn ∧ (buildRequest s u).groupIds = u.groupIds ∧
      (buildRequest s u).servAreaRes = u.servAreaRes ∧ (buildRequest s u).rfsp = u.rfsp :=
  ⟨rfl, rfl, rfl, rfl⟩

@[req "REQ-29507-5.6.2.3-024" "REQ-29507-5.6.2.3-025"]
theorem ambr_provided (s : Features) (u : UeContext) :
    (s.contains Feature.ueAmbrAuthorization = true → (buildRequest s u).ueAmbr = u.ueAmbr) ∧
      (s.contains Feature.ueSliceMbrAuthorization = true →
        (buildRequest s u).ueSliceMbrs = u.ueSliceMbrs) := by
  constructor <;> intro h <;> simp at h <;> simp [buildRequest, gate, gateL, h]

/-! ## `PolicyAssociationUpdateRequest` (clause 5.6.2.4) -/

/-- The attributes that an observed trigger makes mandatory. -/
def attributesFor (s : Features) : Trigger → List String
  | .servAreaCh => ["servAreaRes", "wlServAreaRes"]
  | .rfspCh => ["rfsp"]
  | .smfSelectCh => ["smfSelInfo"]
  | .ueAmbrCh => ["ueAmbr"]
  | .ueSliceMbrCh => ["ueSliceMbrs"]
  | .accessTypeCh =>
    "accessTypes" :: if s.contains .multipleAccessTypes then ["ratTypes"] else []
  | .ratTypeCh => if s.contains .ratTypeChange then ["ratTypes"] else []
  | _ => []

/-- The attributes of an update for the triggers that occurred: the triggers themselves and
what each of them requires. -/
@[req "REQ-29507-5.6.2.4-027"]
def updateAttributes (s : Features) (occurred : List Trigger) : List String :=
  if occurred.isEmpty then [] else "triggers" :: occurred.flatMap (attributesFor s)

theorem updateAttributes_contains (s : Features) (ts : List Trigger) (t : Trigger) (a : String)
    (ht : t ∈ ts) (ha : a ∈ attributesFor s t) : a ∈ updateAttributes s ts := by
  cases ts with
  | nil => cases ht
  | cons x l =>
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨t, ht, ha⟩)

@[req "REQ-29507-5.6.2.4-028" "REQ-29507-5.6.2.4-029" "REQ-29507-5.6.2.4-030"
  "REQ-29507-5.6.2.4-031"]
theorem area_rfsp_and_smf_attributes (s : Features) :
    attributesFor s .servAreaCh = ["servAreaRes", "wlServAreaRes"] ∧
      attributesFor s .rfspCh = ["rfsp"] ∧ attributesFor s .smfSelectCh = ["smfSelInfo"] :=
  ⟨rfl, rfl, rfl⟩

@[req "REQ-29507-5.6.2.4-032" "REQ-29507-5.6.2.4-033" "REQ-29507-5.6.2.4-034"
  "REQ-29507-5.6.2.4-035"]
theorem ambr_and_access_attributes (s : Features) :
    attributesFor s .ueAmbrCh = ["ueAmbr"] ∧ attributesFor s .ueSliceMbrCh = ["ueSliceMbrs"] ∧
      "accessTypes" ∈ attributesFor s .accessTypeCh ∧
      (s.contains Feature.ratTypeChange = true → attributesFor s .ratTypeCh = ["ratTypes"]) := by
  refine ⟨rfl, rfl, by simp [attributesFor], fun h => ?_⟩
  simp at h
  simp [attributesFor, h]

/-! ## Update requests (clauses 4.2.3.1 to 4.2.3.3) -/

/-- The SMF selection information of an update request: the requested DNN and S-NSSAI and, if
available, the mapped home S-NSSAI. -/
@[req "REQ-29507-4.2.3.1-027" "REQ-29507-4.2.3.1-028" "REQ-29507-4.2.2.3.4-007"]
def smfSelectionUpdate (dnn : String) (snssai : Snssai) (home : Option Snssai) :
    UpdateRequest :=
  { triggers := [.smfSelectCh], smfSelInfo := some (dnn, snssai),
    mappingSnssais := (home.map fun h => [(snssai, h)]).getD [] }

theorem smfSelectionUpdate_wellFormed (d : String) (s : Snssai) (h : Option Snssai) :
    wellFormed (smfSelectionUpdate d s h) = true := rfl

/-- Attributes that are not added, modified or deleted are not sent, and keep their value. -/
@[req "REQ-29507-4.2.3.3.1-010"]
theorem unchanged_not_provided {α : Type} (old : Option α) : Change.apply old .keep = old := rfl

/-- A location or presence area change is reported by its trigger, and `NULL` removes all
installed triggers. -/
@[req "REQ-29507-4.2.3.3.2-009" "REQ-29507-4.2.3.3.2-010" "REQ-29507-4.2.3.3.2-011"]
theorem location_pra_and_removal (old : Option (List Trigger)) :
    Trigger.locCh ∈ Trigger.all ∧ Trigger.praCh ∈ Trigger.all ∧
      Change.apply old .delete = none := ⟨by decide, by decide, rfl⟩

/-- A renegotiation asks with `FEAT_RENEG` and the AMF features. -/
@[req "REQ-29507-4.2.3.4-004" "REQ-29507-4.2.3.4-005"]
theorem renegotiation_content (mine : Features) (uri guami : String) :
    (renegotiationRequest mine uri guami).triggers = [.featReneg] ∧
      (renegotiationRequest mine uri guami).suppFeat = some mine := ⟨rfl, rfl⟩

/-- The answer to a renegotiation is the whole association, negotiated with the new features. -/
@[req "REQ-29507-4.2.3.4-006" "REQ-29507-4.2.3.4-007"]
theorem renegotiation_answer (d : PcfData) (stored : Create.Request) (mine : Features)
    (uri guami : String) (hc : d.complete = true) :
    renegotiationResponse d stored (renegotiationRequest mine uri guami) =
      .ok (Create.decidePolicy d (merge { stored with suppFeat := mine }
        (renegotiationRequest mine uri guami))) := by
  simp [renegotiationResponse, Update.handle, wellFormed, renegotiationRequest, hc]

/-! ## API (clause 5.5), data types (clause 5.6) and annexes -/

/-- A redirect is only answered with "ES3XX". -/
@[req "REQ-29507-5.5.2.2-004" "REQ-29507-5.5.3.2-004"]
theorem redirect_needs_es3xx (s : Features) (changed : Bool)
    (h : redirectAllowed s changed = true) : s.contains Feature.es3xx = true := by
  simp only [redirectAllowed, Bool.and_eq_true] at h
  exact h.1

/-- `asTimeDisEnabled`: true means activated; false, the default, deactivated. -/
@[req "REQ-29507-5.6.2.10-003" "REQ-29507-5.6.2.10-004"]
theorem time_distribution_default :
    DataModel.timeDistributionActivated (some true) = true ∧
      DataModel.timeDistributionActivated none = false :=
  ⟨rfl, rfl⟩

/-- The S-NSSAI of the serving PLMN of a `UeSliceMbr` is only sent when the serving PLMN is
not the home one. -/
@[req "REQ-29507-5.6.2.11-002" "REQ-29507-A.2-011" "REQ-29507-A.2-012"]
def servingSnssaiOf (servingIsHome : Bool) (mapped : Option Snssai) : Option Snssai :=
  if servingIsHome then none else mapped

theorem servingSnssai_provided_when_roaming (m : Option Snssai) :
    servingSnssaiOf false m = m ∧ servingSnssaiOf true m = none := ⟨rfl, rfl⟩

/-- Over wireline access the access type change and the SMF selection change are observed. -/
@[req "REQ-29507-B.3.4.2-005" "REQ-29507-B.3.4.2-006"]
theorem wireline_access_and_smf_triggers :
    Trigger.accessTypeCh ∈ Wireline.wirelineTriggers ∧
      Trigger.smfSelectCh ∈ Wireline.wirelineTriggers := by decide

end FiveGLean.TS29507.ProvisionedContent
