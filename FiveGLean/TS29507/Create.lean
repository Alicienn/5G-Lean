/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29507.Policy

/-!
# TS 29.507 clause 4.2.2: Npcf_AMPolicyControl_Create

The AMF decision to establish an association, the content of the request, and the handling in the
PCF (errors and the response).
-/

namespace FiveGLean.TS29507.Create

open FiveGLean.Spec FiveGLean.TS29507
open FiveGLean.TS29571 (ServiceAreaRestriction RfspIndex Ambr Snssai Supi)

/-! ## The decision of the AMF -/

/-- The AM Policy Association Indicator received from the UDM. -/
inductive Indicator where
  | enabled | disabled | absent
  deriving DecidableEq, Repr

/-- The AMF view used to decide whether to request an association. -/
structure AmfView where
  /-- The UE is Emergency Registered. -/
  emergency : Bool
  /-- An AM Policy Association already exists for the UE. -/
  existing : Bool
  /-- The PCF rejected or terminated an association before. -/
  refusedBefore : Bool
  /-- The local policy asks for PCF policies when the indicator is absent. -/
  localPolicy : Bool

/-- Whether the AMF establishes an association at registration: only for normally registered UEs
without an existing association, following the indicator, or local policy if there is none. -/
@[req "REQ-29507-4.2.2.1-002" "REQ-29507-4.2.2.1-003" "REQ-29507-4.2.2.1-004"]
def establish (i : Indicator) (v : AmfView) : Bool :=
  !v.emergency && !v.existing &&
  match i with
  | .enabled => true
  | .disabled => false
  | .absent => v.localPolicy

/-- When the indicator changes from disabled to enabled and the PCF did not reject or terminate
an association before, the AMF establishes it immediately. -/
@[req "REQ-29507-4.2.2.1-005"]
def establishOnChange (old new : Indicator) (v : AmfView) : Bool :=
  old == .disabled && new == .enabled && !v.refusedBefore && establish .enabled v

theorem disabled_never (v : AmfView) : establish .disabled v = false := by
  simp [establish]

theorem no_duplicate_association (i : Indicator) (v : AmfView) (h : v.existing = true) :
    establish i v = false := by
  simp [establish, h]

/-- The data the AMF may obtain from the UDM and NSSF before it decides. -/
@[req "REQ-29507-4.2.2.1-001"]
def obtainableFromUdm : List String :=
  ["Service Area Restrictions", "RFSP index", "UE-AMBR", "UE-Slice-MBR", "Energy Saving Indicator",
   "GPSI", "NWDAF instance IDs and Analytic IDs", "Allowed NSSAI", "Target NSSAI"]

/-! ## The request -/

/-- The part of the UE context that the AMF knows. -/
structure UeContext where
  supi : Supi
  via3gpp : Bool := true
  isAmf : Bool := true
  notificationUri : String
  gpsi : Option String := none
  accessType : Option String := none
  pei : Option String := none
  userLoc : Option String := none
  timeZone : Option String := none
  servingPlmn : Option String := none
  ratType : Option String := none
  accessTypes : List String := []
  ratTypes : List String := []
  servAreaRes : Option ServiceAreaRestriction := none
  rfsp : Option RfspIndex := none
  groupIds : List String := []
  guami : Option String := none
  serviceName : Option String := none
  altNotifIpv4Addrs : List String := []
  altNotifIpv6Addrs : List String := []
  altNotifFqdns : List String := []
  traceReq : Option String := none
  allowedSnssais : List Snssai := []
  partAllowedNssai : List Snssai := []
  mappingSnssais : List (Snssai × Snssai) := []
  snssaisPartRejected : List Snssai := []
  rejectedSnssais : List Snssai := []
  pendingNssai : List Snssai := []
  ueAmbr : Option Ambr := none
  ueSliceMbrs : List (Snssai × Ambr) := []
  nwdafDatas : List String := []
  targetSnssais : Option (List Snssai) := none
  enrgSavInd : Option Bool := none

/-- `PolicyAssociationRequest`: the request body. -/
structure Request extends UeContext where
  suppFeat : Features := []

/-- Keeps `x` only if the condition holds. -/
def gate {α : Type} (c : Bool) (x : Option α) : Option α := if c then x else none

/-- Keeps the list only if the condition holds. -/
def gateL {α : Type} (c : Bool) (l : List α) : List α := if c then l else []

/-- The request that an NF service consumer with the features `s` sends: the mandatory
Notification URI and SUPI, the available optional data, and the feature dependent attributes. -/
@[req "REQ-29507-4.2.2.1-006" "REQ-29507-4.2.2.1-007" "REQ-29507-4.2.2.1-008"
  "REQ-29507-4.2.2.1-009"]
def buildRequest (s : Features) (u : UeContext) : Request :=
  let has (f : Feature) := s.contains f
  let slices := (has .sliceSupport || has .dnnReplacementControl || has .netSliceRepl) && u.via3gpp
  let part := (has .partNetSliceSupport || has .netSliceRepl) && u.via3gpp
  let partOnly := has .partNetSliceSupport && u.via3gpp
  { u with
    suppFeat := s
    accessType := gate (!has .multipleAccessTypes) u.accessType
    ratType := gate (!has .multipleAccessTypes) u.ratType
    accessTypes := gateL (has .multipleAccessTypes) u.accessTypes
    ratTypes := gateL (has .multipleAccessTypes) u.ratTypes
    guami := gate u.isAmf u.guami
    serviceName := gate u.isAmf u.serviceName
    allowedSnssais := gateL slices u.allowedSnssais
    partAllowedNssai := gateL part u.partAllowedNssai
    mappingSnssais := gateL (has .dnnReplacementControl) u.mappingSnssais
    snssaisPartRejected := gateL partOnly u.snssaisPartRejected
    rejectedSnssais := gateL partOnly u.rejectedSnssais
    pendingNssai := gateL partOnly u.pendingNssai
    ueAmbr := gate (has .ueAmbrAuthorization) u.ueAmbr
    ueSliceMbrs := gateL (has .ueSliceMbrAuthorization) u.ueSliceMbrs
    nwdafDatas := gateL (has .eneNa) u.nwdafDatas
    targetSnssais := if has .targetNssai then u.targetSnssais else none
    enrgSavInd := gate (has .energy) u.enrgSavInd }

/-- The available optional attributes are forwarded unchanged. -/
@[req "REQ-29507-4.2.2.1-010" "REQ-29507-4.2.2.1-011" "REQ-29507-4.2.2.1-012"
  "REQ-29507-4.2.2.1-013"]
theorem buildRequest_forwards (s : Features) (u : UeContext) :
    (buildRequest s u).gpsi = u.gpsi ∧ (buildRequest s u).pei = u.pei ∧
      (buildRequest s u).userLoc = u.userLoc ∧ (buildRequest s u).timeZone = u.timeZone := by
  simp [buildRequest]

@[req "REQ-29507-4.2.2.1-014"]
theorem buildRequest_servingPlmn (s : Features) (u : UeContext) :
    (buildRequest s u).servingPlmn = u.servingPlmn := rfl

/-- With the feature "MultipleAccessTypes" the single access and RAT type are not sent. -/
theorem multipleAccess_no_single_type (u : UeContext) :
    (buildRequest [.multipleAccessTypes] u).accessType = none ∧
      (buildRequest [.multipleAccessTypes] u).ratType = none := by
  constructor <;> simp [buildRequest, gate]

/-- The method and resource URI of the creation. -/
def createUri (apiRoot : String) : String := apiRoot ++ "/npcf-am-policy-control/v1/policies"

/-! ## The PCF -/

/-- The inputs of the PCF decision: operator data and information from other functions. -/
structure PcfData where
  knownSupis : List Supi
  /-- The request has the information the decision needs. -/
  complete : Bool := true
  /-- The PCF rejects the establishment for its own reasons. -/
  refuses : Bool := false
  features : Features
  /-- Authorization of the values received in the request. -/
  authorizeSar : ServiceAreaRestriction → ServiceAreaRestriction := id
  authorizeRfsp : RfspIndex → RfspIndex := id
  authorizeUeAmbr : Ambr → Ambr := id
  authorizeSliceMbrs : List (Snssai × Ambr) → List (Snssai × Ambr) := id
  rfspPolicy : RfspPolicy := { table := [], epsPriority := [] }
  /-- Policy Control Request Triggers the PCF wants to be notified of. -/
  wantedTriggers : List Trigger := []
  /-- Presence reporting areas for which reporting is wanted. -/
  wantedPras : List String := []
  smfSelection : SmfSelectionData := {}
  rfspForTarget : List Snssai → Option RfspIndex := fun _ => none
  charging : ChargingPolicy := { sameChf := false }
  roaming : Bool := false
  /-- Time distribution parameters received from the TSCTSF. -/
  timeRequests : TimeRequests := []
  onDemand : Snssai → Option Nat := fun _ => none
  /-- Requested slice replacement retrieved from the UDR. -/
  sliceReplReq : Option String := none
  /-- Operator policy: the PCF for the UE subscribes with the PCF of the PDU session. -/
  amInfluence : Option (String × List (String × Snssai)) := none

/-- `PolicyAssociation`: the response body. -/
structure Association where
  request : Request
  suppFeat : Features := []
  servAreaRes : Option ServiceAreaRestriction := none
  rfsp : Option RfspIndex := none
  rfspValTime : Option Nat := none
  targetRfsp : Option RfspIndex := none
  ueAmbr : Option Ambr := none
  ueSliceMbrs : List (Snssai × Ambr) := []
  triggers : List Trigger := []
  pras : List String := []
  smfSelInfo : Option SmfSelectionData := none
  pcfUeInfo : Option String := none
  matchPdus : List (String × Snssai) := []
  asTimeDisParam : Option TimeAttribute := none
  sliceUsgCtrlInfoSets : List SliceUsageCtrl := []
  sliceReplReq : Option String := none
  charging : ChargingProvision := {}

/-- The triggers the PCF provisions: the wanted ones usable with the negotiated features. -/
def provisionTriggers (s : Features) (wanted : List Trigger) : List Trigger :=
  wanted.filter fun t => t.applicable s

/-- The PCF determines the applicable policy, possibly modifying the values received. -/
@[req "REQ-29507-4.2.2.1-017"]
def decidePolicy (d : PcfData) (r : Request) : Association :=
  let s := negotiate r.suppFeat d.features
  let trig := provisionTriggers s d.wantedTriggers
  let rfsp := r.rfsp.map d.authorizeRfsp
  { request := r
    suppFeat := s
    servAreaRes := r.servAreaRes.map d.authorizeSar
    rfsp := rfsp
    rfspValTime := rfsp.bind fun i => TS29507.rfspValTime s d.rfspPolicy i
    targetRfsp := TS29507.targetRfsp s r.targetSnssais trig d.rfspForTarget
    ueAmbr := gate (s.contains .ueAmbrAuthorization) (r.ueAmbr.map d.authorizeUeAmbr)
    ueSliceMbrs := gateL (s.contains .ueSliceMbrAuthorization)
      (d.authorizeSliceMbrs r.ueSliceMbrs)
    triggers := trig
    pras := gateL (trig.contains .praCh) d.wantedPras
    smfSelInfo := gate (trig.contains .smfSelectCh) (some d.smfSelection)
    pcfUeInfo := gate (s.contains .amInfluence) (d.amInfluence.map Prod.fst)
    matchPdus := gateL (s.contains .amInfluence) ((d.amInfluence.map Prod.snd).getD [])
    asTimeDisParam := if s.contains .accessStratumTime && !d.timeRequests.isEmpty then
      some (timeAttribute d.timeRequests) else none
    sliceUsgCtrlInfoSets := sliceUsageInfo s r.allowedSnssais d.onDemand
    sliceReplReq := gate (s.contains .afNetSliceRepl) d.sliceReplReq
    charging := provisionCharging s d.roaming d.charging }

/-- The result of a creation. -/
inductive Result where
  /-- 201 Created, with the URI of the new resource in `Location`. -/
  | created (polAssoId : Nat) (body : Association)
  | rejected (error : AppError)

/-- Handling of the POST request: unknown user, incomplete information or refusal give 400 with
the cause; otherwise a new association identifier is assigned. -/
@[req "REQ-29507-4.2.2.1-015" "REQ-29507-4.2.2.1-016" "REQ-29507-4.2.2.1-024"
  "REQ-29507-4.2.2.1-025"]
def handle (d : PcfData) (next : Nat) (r : Request) : Result :=
  if !d.knownSupis.contains r.supi then .rejected .userUnknown
  else if !d.complete || d.refuses then .rejected .errorRequestParameters
  else .created next (decidePolicy d r)

theorem unknown_user_rejected (d : PcfData) (n : Nat) (r : Request)
    (h : r.supi ∉ d.knownSupis) : handle d n r = .rejected .userUnknown := by
  simp [handle, h]

/-- A creation succeeds only for a known user, and returns the next identifier. -/
theorem created_known {d : PcfData} {n id : Nat} {r : Request} {a : Association}
    (h : handle d n r = .created id a) : r.supi ∈ d.knownSupis ∧ id = n := by
  unfold handle at h
  split at h
  · simp at h
  · rename_i hk
    split at h
    · simp at h
    · simp only [Result.created.injEq] at h
      simp only [Bool.not_eq_true', Bool.not_eq_false, List.contains_iff_mem] at hk
      exact ⟨hk, h.1.symm⟩

/-- A response only carries an attribute that the request gave (service area restriction, RFSP,
UE-AMBR). -/
theorem no_unasked_policy (d : PcfData) (r : Request) :
    (r.servAreaRes = none → (decidePolicy d r).servAreaRes = none) ∧
    (r.rfsp = none → (decidePolicy d r).rfsp = none) ∧
    (r.ueAmbr = none → (decidePolicy d r).ueAmbr = none) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> simp [decidePolicy, gate, h]

/-- The PCF for the UE information carries the callback URI (and the binding information, if
available); the PCF provides it with "AMInfluence" and the operator policy. -/
structure PcfUeInfo where
  callbackUri : String
  bindingInfo : Option String := none
  deriving DecidableEq, Repr

@[req "REQ-29507-4.2.2.1-019"]
def amInfluenceApplies (s : Features) (influencedByPduTraffic policySaysSubscribe : Bool) : Bool :=
  s.contains .amInfluence && influencedByPduTraffic && policySaysSubscribe

@[req "REQ-29507-4.2.2.1-018"]
def rfspValidityAllowed (s : Features) (p : RfspPolicy) (index : RfspIndex) : Bool :=
  (TS29507.rfspValTime s p index).isSome

@[req "REQ-29507-4.2.2.1-020"]
def pcfUeInfoOf (callbackUri : String) (binding : Option String) : PcfUeInfo :=
  { callbackUri, bindingInfo := binding }

/-- The content of the response attributes that only exist under a condition. -/
@[req "REQ-29507-4.2.2.1-021" "REQ-29507-4.2.2.1-022" "REQ-29507-4.2.2.1-023"]
def responseRules : List R :=
  [shall "smfSelInfo" (F "smfSelectChTrigger"),
   permitted "chfInfo" (All [F "SLAMUP", F "sameChfPolicy"]),
   permitted "chfGroupId" (F "CHFGroup")]

/-- The NF service consumer policy after a rejection: the UDM one, else the operator's. -/
@[req "REQ-29507-4.2.2.1-026"]
def policyAfterRejection {α : Type} (fromUdm : Option α) (operator : α) : α :=
  fromUdm.getD operator

/-! ## Optional follow-up of the PCF -/

/-- The PCF may subscribe to GUAMI changes, and look for other AMFs of the set, when it got a
GUAMI. -/
@[req "REQ-29507-4.2.2.1-027"]
def guamiFollowUp : Duty := pMay (F "guamiReceived")
  "subscribe to AMFStatusChange and query the AMF set with Nnrf_NFDiscovery"
@[req "REQ-29507-4.2.2.1-028"]
def tracing : Duty := pShall (H "traceReq") "perform trace procedures of TS 32.422"
@[req "REQ-29507-4.2.2.1-029"]
def nwdafSelection : Duty := pMay (H "nwdafDatas") "select the reported NWDAF instances"
@[req "REQ-29507-4.2.2.1-030"]
def afRequirements : Duty := pMay T "retrieve and apply the AF requirements from the UDR"

/-- All duties of this block. -/
def duties : List Duty := [guamiFollowUp, tracing, nwdafSelection, afRequirements]

#guard establish .absent ⟨false, false, false, true⟩
#guard !establish .enabled ⟨true, false, false, true⟩

end FiveGLean.TS29507.Create
