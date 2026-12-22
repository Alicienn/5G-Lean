/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS29507.Types

/-!
# TS 23.503 clauses 6.1.2.1, 6.1.2.5, 6.1.2.6 and 6.5: access and mobility policy control

What the PCF can change in the AMF, the policy control request triggers that make the AMF come
back to the PCF, the requests of an AF, and the access and mobility related policy information.
The triggers are related to those of the Npcf_AMPolicyControl service
(`FiveGLean.TS29507.Trigger`).
-/

namespace FiveGLean.TS23503.Am

open FiveGLean.Spec

/-! ## Service area restrictions and RFSP index (6.1.2.1) -/

/-- Service area restrictions: an allowed list or a non allowed one, with an optional maximum
number of allowed tracking areas, or an unlimited area. -/
structure AreaRestriction where
  unlimited : Bool := false
  allowed : Option (List Nat) := none
  notAllowed : List Nat := []
  maxTais : Option Nat := none
  deriving DecidableEq, Repr

/-- Whether the UE may be served in a tracking area. -/
def AreaRestriction.permits (a : AreaRestriction) (tai : Nat) : Bool :=
  a.unlimited || (a.allowed.all (·.contains tai) && !a.notAllowed.contains tai)

/-- The ways the PCF enlarges the service area of a subscription. -/
inductive Widening where
  | addAllowed (tais : List Nat)
  | removeNotAllowed (tais : List Nat)
  | raiseMaximum (more : Nat)
  | unlimitedArea
  deriving DecidableEq, Repr

/-- Apply a modification of the PCF. -/
@[req "REQ-23503-6.1.2.1.1-001" "REQ-23503-6.1.2.1.1-004"]
def widen (a : AreaRestriction) : Widening → AreaRestriction
  | .addAllowed t => { a with allowed := a.allowed.map (· ++ t) }
  | .removeNotAllowed t => { a with notAllowed := a.notAllowed.filter (!t.contains ·) }
  | .raiseMaximum n => { a with maxTais := a.maxTais.map (· + n) }
  | .unlimitedArea => { a with unlimited := true }

/-- A modification never takes away a tracking area that the subscription permitted. -/
theorem widen_monotone (a : AreaRestriction) (w : Widening) (t : Nat) (h : a.permits t = true) :
    (widen a w).permits t = true := by
  unfold AreaRestriction.permits at h ⊢
  cases w with
  | addAllowed l =>
    cases ha : a.allowed with
    | none => simpa [widen, ha] using h
    | some xs =>
      simp only [widen, ha, Option.map_some, Option.all_some, Bool.or_eq_true,
        Bool.and_eq_true] at h ⊢
      rcases h with h | ⟨h1, h2⟩
      · exact .inl h
      · exact .inr ⟨by
          simp only [List.contains_iff_mem] at h1 ⊢
          exact List.mem_append_left _ h1, h2⟩
  | removeNotAllowed l =>
    simp only [widen, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_eq_eq_not,
      Bool.not_true] at h ⊢
    rcases h with h | ⟨h1, h2⟩
    · exact .inl h
    · refine .inr ⟨h1, ?_⟩
      rw [Bool.eq_false_iff] at h2 ⊢
      intro hc
      apply h2
      simp only [List.contains_iff_mem, List.mem_filter] at hc ⊢
      exact hc.1
  | raiseMaximum n => simpa [widen] using h
  | unlimitedArea => simp [widen]

theorem unlimited_permits (t : Nat) : (widen {} .unlimitedArea).permits t = true := rfl

/-- The data the operator policies of the PCF may depend on. -/
@[req "REQ-23503-6.1.2.1.1-002"]
structure PolicyInput where
  ueLocation : Option Nat := none
  hour : Nat := 0
  afCoverageRequest : Option (List Nat) := none
  analytics : List String := []
  deriving Repr

/-- The information the AMF reports to the PCF during registration or an AMF change, when
local policy enables access and mobility policy control: the subscribed restrictions, RFSP
index and UE-AMBR. -/
structure AmfReport where
  areaRestriction : Option AreaRestriction := none
  rfsp : Option Nat := none
  ueAmbr : Option (Nat × Nat) := none
  deriving DecidableEq, Repr

/-- The subscribed values the AMF got from the UDM. -/
@[req "REQ-23503-6.1.2.1.1-003" "REQ-23503-6.1.2.1.1-011" "REQ-23503-6.1.2.1.1-012"]
def amfReports (enabled registrationOrChange : Bool) (subscribed : AmfReport) : AmfReport :=
  if enabled && registrationOrChange then subscribed else {}

theorem amfReports_disabled (s : AmfReport) (b : Bool) : amfReports false b s = {} := rfl

/-- The inputs that the PCF may use to change the RFSP index. -/
@[req "REQ-23503-6.1.2.1.1-005" "REQ-23503-6.1.2.1.1-007"]
structure RfspInput where
  accumulatedUsage : Nat := 0
  sliceLoadHigh : Bool := false
  highThroughputApp : Bool := false
  allowedNssai : List String := []
  targetNssai : List String := []
  partiallyAllowed : List String := []
  partiallyRejected : List String := []
  rejected : List String := []
  alternative : List (String × String) := []
  pending : List String := []
  deriving Repr

/-- An RFSP index with the validity time of the index in use. -/
structure Rfsp where
  index : Nat
  prefersEps : Bool := false
  validitySeconds : Option Nat := none
  deriving DecidableEq, Repr

/-- When the new index prioritises EPC/E-UTRAN over 5G access, the PCF may add the time the
index stays in use. -/
@[req "REQ-23503-6.1.2.1.1-006"]
def withValidity (r : Rfsp) (policyDuration : Option Nat) : Rfsp :=
  if r.prefersEps then { r with validitySeconds := policyDuration } else r

theorem withValidity_only_eps (r : Rfsp) (d : Option Nat) (h : r.prefersEps = false) :
    withValidity r d = r := by
  simp [withValidity, h]

/-- The events at which operator policy can change access and mobility policy information. -/
@[req "REQ-23503-6.1.2.1.1-008" "REQ-23503-6.1.2.1.1-009" "REQ-23503-6.1.2.1.1-010"]
inductive ChangeCause where
  | appStart | appStop | smAssociationStart | smAssociationStop | immediately
  | spendingLimit | energySaving
  deriving DecidableEq, Repr

/-- The policy information the AMF holds. -/
structure AmState where
  rfsp : Option Nat := none
  area : Option AreaRestriction := none
  smfSelection : List String := []
  deriving DecidableEq, Repr

/-- The PCF applies the change that the operator configured for the event, if any. -/
def applyChange (table : List (ChangeCause × Nat)) (c : ChangeCause) (s : AmState) : AmState :=
  match table.lookup c with
  | some i => { s with rfsp := some i }
  | none => s

/-- The PCF may update the SMF selection management information on its own decision or on a
new allowed NSSAI. -/
@[req "REQ-23503-6.1.2.1.1-013"]
def updateSmfSelection (s : AmState) (dnns : List String) : AmState :=
  { s with smfSelection := dnns }

/-- The alternative S-NSSAI the AMF asks for, and the subscribed S-NSSAI of the VPLMN it may
give with it. -/
@[req "REQ-23503-6.1.2.1.1-014" "REQ-23503-6.1.2.1.1-017"]
structure AlternativeQuery where
  replaced : String
  vplmnSnssai : Option String := none
  deriving DecidableEq, Repr

/-- The slice replacement requests an AF, the NEF or the UDR send to the PCF. -/
@[req "REQ-23503-6.1.2.1.1-015"]
structure SliceReplacementRequest where
  replaced : String
  alternative : String
  policyDuration : Option Nat := none
  deriving DecidableEq, Repr

/-- The slices currently replaced for a UE, with the time at which the replacement ends. -/
abbrev Replacements := List (String × String × Option Nat)

/-- Start a replacement at time `now`. -/
def startReplacement (r : Replacements) (q : SliceReplacementRequest) (now : Nat) :
    Replacements :=
  (q.replaced, q.alternative, q.policyDuration.map (now + ·)) ::
    r.filter (·.1 != q.replaced)

/-- The AF may ask to end a replacement, so that the replaced slice is used again. -/
@[req "REQ-23503-6.1.2.1.1-016"]
def endReplacement (r : Replacements) (replaced : String) : Replacements :=
  r.filter (·.1 != replaced)

/-- The slice to use for `s` at time `now`: the alternative while the replacement lasts. -/
def effectiveSlice (r : Replacements) (now : Nat) (s : String) : String :=
  match r.find? (fun x => x.1 == s && x.2.2.all (now < ·)) with
  | some x => x.2.1
  | none => s

theorem endReplacement_restores (r : Replacements) (s : String) (now : Nat) :
    effectiveSlice (endReplacement r s) now s = s := by
  have : (endReplacement r s).find? (fun x => x.1 == s && x.2.2.all (now < ·)) = none := by
    rw [List.find?_eq_none]
    intro x hx
    have := (List.mem_filter.1 hx).2
    simp only [bne_iff_ne, ne_eq] at this
    simp [this]
  simp [effectiveSlice, this]

/-! ### Knowing when a PCF for the PDU session serves a DNN and S-NSSAI -/

/-- The two ways the PCF for the UE learns that a PCF for the PDU session serves a DNN and
S-NSSAI of a SUPI. -/
@[req "REQ-23503-6.1.2.1.1-018"]
inductive Discovery where
  | viaBsfSubscription (supi : Nat) (dnn snssai : String)
  | viaAmfPcfBinding (dnn snssai : String) (pcfAddress : String)
  deriving DecidableEq, Repr

/-- A BSF subscription carries the SUPI, DNN and S-NSSAI. -/
@[req "REQ-23503-6.1.2.1.1-019" "REQ-23503-6.1.2.1.1-020"]
def bsfSubscription (supi : Nat) (dnnSnssai : String × String) : Discovery :=
  .viaBsfSubscription supi dnnSnssai.1 dnnSnssai.2

/-- Otherwise the PCF for the UE gives its binding information to the AMF with the DNN and
S-NSSAI, and the AMF passes it to the SMF of every PDU session with them. -/
@[req "REQ-23503-6.1.2.1.1-021" "REQ-23503-6.1.2.1.1-022"]
def amfForwards (sessions : List (String × String × Nat)) : Discovery → List Nat
  | .viaAmfPcfBinding dnn snssai _ =>
    (sessions.filter fun s => s.1 == dnn && s.2.1 == snssai).map (·.2.2)
  | .viaBsfSubscription .. => []

theorem amfForwards_every {s ss d n a} (h : s ∈ ss) (hd : s.1 = d) (hn : s.2.1 = n) :
    s.2.2 ∈ amfForwards ss (.viaAmfPcfBinding d n a) := by
  unfold amfForwards
  exact List.mem_map.2 ⟨s, List.mem_filter.2 ⟨h, by simp [hd, hn]⟩, rfl⟩

/-- The PCF for the PDU session is then told with the trigger that requests reporting the
PCF binding information. -/
@[req "REQ-23503-6.1.2.1.1-023"]
def bindingTrigger : String := "PCF_BINDING"

/-- The PCF for the UE may subscribe to application start and stop, or decide when an SM
association to the DNN and S-NSSAI exists. -/
@[req "REQ-23503-6.1.2.1.1-024"]
def wantsAppEvents (hasSmAssociation : Bool) (appBased : Bool) : List String :=
  if appBased then ["APP_START_STOP"] else if hasSmAssociation then ["POLICY_DECISION"] else []

/-- The registration events the PCF for the UE is told of: the first association of a DNN and
S-NSSAI and the termination of the last one. -/
@[req "REQ-23503-6.1.2.1.1-025"]
def bsfReports (before after : Nat) : Option String :=
  if before == 0 && 0 < after then some "registration"
  else if 0 < before && after == 0 then some "deregistration"
  else none

theorem bsfReports_only_edges (a b : Nat) (ha : 0 < a) (hb : 0 < b) : bsfReports a b = none := by
  unfold bsfReports
  have h1 : (a == 0) = false := by simp; omega
  have h2 : (b == 0) = false := by simp; omega
  simp [h1, h2]

/-! ## Policy control request triggers of the AMF (6.1.2.5) -/

/-- The triggers of the AMF. -/
@[req "REQ-23503-6.1.2.5-001"]
inductive Trigger where
  | location | presenceArea | serviceAreaRestriction | rfspIndex | accessOrRatType
  | allowedNssai | targetNssai | partiallyAllowedNssai | partiallyRejectedSnssais
  | rejectedSnssais | pendingNssai | ueAmbr | ueSliceMbr | plmnChange | smfSelection
  | sliceReplacement | connectivityState | nwdafInfo | satelliteBackhaul | configuredNssai
  | lboInformation | sliceReplacementOutcome | energySaving
  deriving DecidableEq, Repr

/-- The corresponding trigger of the Npcf_AMPolicyControl service (those without one are
reported through the UE policy service or are not defined at stage 3 here). -/
def Trigger.toStage3 : Trigger → Option TS29507.Trigger
  | .location => some .locCh
  | .presenceArea => some .praCh
  | .serviceAreaRestriction => some .servAreaCh
  | .rfspIndex => some .rfspCh
  | .accessOrRatType => some .accessTypeCh
  | .allowedNssai => some .allowedNssaiCh
  | .targetNssai => some .targetNssai
  | .partiallyAllowedNssai => some .partiallyAllowedNssaiCh
  | .partiallyRejectedSnssais => some .snssaisPartiallyRejectedCh
  | .rejectedSnssais => some .rejectedSnssaisCh
  | .pendingNssai => some .pendingNssaiCh
  | .ueAmbr => some .ueAmbrCh
  | .ueSliceMbr => some .ueSliceMbrCh
  | .smfSelection => some .smfSelectCh
  | .sliceReplacement => some .sliceReplaceMgmt
  | .nwdafInfo => some .nwdafDataCh
  | .sliceReplacementOutcome => some .sliceReplaceOutcome
  | .energySaving => some .energySavIndCh
  | .plmnChange | .connectivityState | .satelliteBackhaul | .configuredNssai
  | .lboInformation => none

/-- Every trigger of the stage 3 service, other than feature renegotiation and the separate
RAT type value, comes from a stage 2 trigger. -/
theorem stage3_triggers_covered (t : TS29507.Trigger) (h1 : t ≠ .featReneg)
    (h2 : t ≠ .ratTypeCh) : ∃ s : Trigger, s.toStage3 = some t := by
  cases t <;> first
    | exact absurd rfl h1
    | exact absurd rfl h2
    | exact ⟨.location, rfl⟩ | exact ⟨.presenceArea, rfl⟩
    | exact ⟨.serviceAreaRestriction, rfl⟩ | exact ⟨.rfspIndex, rfl⟩
    | exact ⟨.accessOrRatType, rfl⟩ | exact ⟨.allowedNssai, rfl⟩
    | exact ⟨.targetNssai, rfl⟩ | exact ⟨.partiallyAllowedNssai, rfl⟩
    | exact ⟨.partiallyRejectedSnssais, rfl⟩ | exact ⟨.rejectedSnssais, rfl⟩
    | exact ⟨.pendingNssai, rfl⟩ | exact ⟨.ueAmbr, rfl⟩ | exact ⟨.ueSliceMbr, rfl⟩
    | exact ⟨.smfSelection, rfl⟩ | exact ⟨.sliceReplacement, rfl⟩
    | exact ⟨.nwdafInfo, rfl⟩ | exact ⟨.sliceReplacementOutcome, rfl⟩
    | exact ⟨.energySaving, rfl⟩

/-- A change in the AMF of something a trigger watches. -/
inductive AmfEvent where
  | location (tai : Nat) | presence (inArea : Bool) | subscribedDataChange (t : Trigger)
  | nssaiChange (t : Trigger) | unsupportedDnn (dnn : String) | listedDnn (dnn snssai : String)
  | sliceReplacementNeeded (snssai : String) (alternative : Option String)
  | connectivity (connected : Bool) | nwdafList | backhaul (satellite : Bool)
  | configured (mapping : List (String × String)) | lbo (dnns snssais : List String)
  | plmn (id : Nat) | energy (on : Bool)
  deriving Repr

/-- The trigger an event belongs to. -/
def AmfEvent.trigger : AmfEvent → Trigger
  | .location _ => .location
  | .presence _ => .presenceArea
  | .subscribedDataChange t | .nssaiChange t => t
  | .unsupportedDnn _ | .listedDnn .. => .smfSelection
  | .sliceReplacementNeeded .. => .sliceReplacement
  | .connectivity _ => .connectivityState
  | .nwdafList => .nwdafInfo
  | .backhaul _ => .satelliteBackhaul
  | .configured _ => .configuredNssai
  | .lbo .. => .lboInformation
  | .plmn _ => .plmnChange
  | .energy _ => .energySaving

/-- The AMF contacts the PCF when an armed trigger's condition is met: location, presence in
an area, changes of subscribed data, and changes of the NSSAIs. -/
@[req "REQ-23503-6.1.2.5-002" "REQ-23503-6.1.2.5-003" "REQ-23503-6.1.2.5-004"
  "REQ-23503-6.1.2.5-005"]
def amfContacts (armed : List Trigger) (e : AmfEvent) : Bool := armed.contains e.trigger

theorem amfContacts_unarmed (e : AmfEvent) : amfContacts [] e = false := rfl

/-- The changes of the NSSAIs trigger the AMF to interact with the PCF: allowed, target,
partially allowed, partially rejected, rejected and pending. -/
@[req "REQ-23503-6.1.2.5-007" "REQ-23503-6.1.2.5-009" "REQ-23503-6.1.2.5-011"
  "REQ-23503-6.1.2.5-013"]
theorem nssai_changes_reported (t : Trigger) (armed : List Trigger) (h : t ∈ armed) :
    amfContacts armed (.nssaiChange t) = true := by
  simpa [amfContacts, AmfEvent.trigger] using h

/-- On an allowed or partially allowed NSSAI the PCF may update the RFSP index, the SMF
selection information and the S-NSSAI availability. -/
@[req "REQ-23503-6.1.2.5-006" "REQ-23503-6.1.2.5-010"]
inductive AmItem where
  | rfsp | smfSelection | sliceAvailability
  deriving DecidableEq, Repr

/-- What an NSSAI change lets the PCF update. -/
def mayUpdate : Trigger → List AmItem
  | .allowedNssai => [.rfsp, .smfSelection, .sliceAvailability]
  | .partiallyAllowedNssai => [.rfsp, .sliceAvailability]
  | .targetNssai | .partiallyRejectedSnssais | .rejectedSnssais | .pendingNssai => [.rfsp]
  | _ => []

/-- The rejected, partially rejected, pending and target NSSAI may change the RFSP index. -/
@[req "REQ-23503-6.1.2.5-008" "REQ-23503-6.1.2.5-012" "REQ-23503-6.1.2.5-014"
  "REQ-23503-6.1.2.5-016"]
theorem rfsp_updates_on_nssai :
    ∀ t ∈ [Trigger.targetNssai, .partiallyRejectedSnssais, .rejectedSnssais, .pendingNssai],
      mayUpdate t = [.rfsp] := by decide

/-- A change of the pending NSSAI, of the UE-AMBR and of the slice UE MBR triggers the
AMF. -/
@[req "REQ-23503-6.1.2.5-015" "REQ-23503-6.1.2.5-020" "REQ-23503-6.1.2.5-021"]
theorem subscribed_rate_changes_reported (armed : List Trigger) (h1 : .ueAmbr ∈ armed)
    (h2 : .ueSliceMbr ∈ armed) (h3 : .pendingNssai ∈ armed) :
    amfContacts armed (.subscribedDataChange .ueAmbr) = true ∧
      amfContacts armed (.subscribedDataChange .ueSliceMbr) = true ∧
      amfContacts armed (.nssaiChange .pendingNssai) = true := by
  simp [amfContacts, AmfEvent.trigger, h1, h2, h3]

/-- The report of the configured NSSAI with the mapping of each S-NSSAI to HPLMN values. -/
@[req "REQ-23503-6.1.2.5-017"]
def configuredReport (mapping : List (String × String)) : List String × List String :=
  (mapping.map (·.1), mapping.map (·.2))

/-- What the PCF may update in the UE policy on a trigger: URSP or ANDSP, the latter for a
non-3GPP access. -/
@[req "REQ-23503-6.1.2.5-018" "REQ-23503-6.1.2.5-019"]
def uePolicyFollowUp (t : Trigger) (non3gpp : Bool) : List String :=
  match t with
  | .configuredNssai => if non3gpp then ["ANDSP"] else ["URSP"]
  | _ => []

/-- A PLMN change is reported, so that the V2X, ProSe, A2X and ranging authorization
parameters of the UE are updated. -/
@[req "REQ-23503-6.1.2.5-022"]
def plmnChangeUpdates : List String :=
  ["V2X", "ProSe", "A2X", "Ranging/Sidelink Positioning"]

/-- An S-NSSAI and the DNNs that have to be replaced, as the access and mobility policy
information tells the AMF. -/
structure DnnReplacement where
  replaceUnsupported : Bool := false
  listed : List (String × List String) := []
  deriving DecidableEq, Repr

/-- With SMF selection management the AMF contacts the PCF for an unsupported DNN when the
PCF asked for that, and for a listed DNN of the S-NSSAI. -/
@[req "REQ-23503-6.1.2.5-023" "REQ-23503-6.1.2.5-025" "REQ-23503-6.5-002" "REQ-23503-6.5-003"]
def needsDnnReplacement (p : DnnReplacement) (supported : List String) (snssai dnn : String) :
    Bool :=
  (p.replaceUnsupported && !supported.contains dnn) ||
    ((p.listed.lookup snssai).getD []).contains dnn

/-- The PCF selects a DNN and gives it to the AMF. -/
@[req "REQ-23503-6.1.2.5-024" "REQ-23503-6.1.2.5-026"]
def selectDnn (choose : String → Option String) (requested : String) : String :=
  (choose requested).getD requested

/-- A slice replacement trigger reports the S-NSSAIs that need replacement, with the
alternative S-NSSAI when known. -/
@[req "REQ-23503-6.1.2.5-027" "REQ-23503-6.1.2.5-028" "REQ-23503-6.1.2.5-029"]
def sliceReplacementReport (needed : List (String × Option String)) :
    List (String × Option String) := needed

theorem sliceReplacementReport_complete (n : List (String × Option String)) :
    (sliceReplacementReport n).map (·.1) = n.map (·.1) := rfl

/-- The connectivity state, NWDAF information, satellite backhaul category, LBO information
and energy saving changes are reported when armed. -/
@[req "REQ-23503-6.1.2.5-030" "REQ-23503-6.1.2.5-031" "REQ-23503-6.1.2.5-032"
  "REQ-23503-6.1.2.5-034"]
theorem other_changes_reported (armed : List Trigger) (e : AmfEvent) (h : e.trigger ∈ armed) :
    amfContacts armed e = true := by
  simpa [amfContacts] using h

/-- On a satellite backhaul category change the PCF may update the UE policy, and on an
energy saving indicator change the AM policy. -/
@[req "REQ-23503-6.1.2.5-033" "REQ-23503-6.1.2.5-035" "REQ-23503-6.1.2.5-036"]
def followUpPolicy : AmfEvent → Option String
  | .backhaul _ => some "UE policy"
  | .energy _ => some "AM policy"
  | _ => none

/-! ## Requests of an AF (6.1.2.6) -/

/-- An AF request about access and mobility policy. -/
structure AfRequest where
  target : String
  serviceArea : List Nat := []
  highThroughput : Bool := false
  applications : List String := []
  dnnSnssai : Option (String × String) := none
  transactionId : Nat := 0
  expiry : Option Nat := none
  correlationId : String := ""
  replaced : Option String := none
  alternative : Option String := none
  policyDuration : Option Nat := none
  deriving Repr

/-- The AF may give the service area coverage and the high throughput indication for UEs that
need not be registered yet, and ask for slice replacement. -/
@[req "REQ-23503-6.1.2.6.0-001" "REQ-23503-6.1.2.6.0-002"]
def AfRequest.meaningful (r : AfRequest) : Bool :=
  !r.serviceArea.isEmpty || r.highThroughput || r.replaced.isSome

/-- Without applications and DNN, the request applies whatever the application traffic. -/
def AfRequest.appliesTo (r : AfRequest) (app : Option String) (session : String × String) : Bool :=
  (r.applications.isEmpty && r.dnnSnssai.isNone) ||
    app.any r.applications.contains || r.dnnSnssai == some session

theorem appliesTo_all (r : AfRequest) (h1 : r.applications = []) (h2 : r.dnnSnssai = none)
    (a s) : r.appliesTo a s = true := by
  simp [AfRequest.appliesTo, h1, h2]

/-- The AF may ask to be told when a PCF for the UE is registered in the BSF, and then ask
that PCF directly or through the NEF for notifications on a change of service area coverage
or high throughput. -/
@[req "REQ-23503-6.1.2.6.1-001" "REQ-23503-6.1.2.6.1-002" "REQ-23503-6.1.2.6.1-003"]
def afSubscriptions (r : AfRequest) : List String :=
  "PcfForUeRegistration" ::
    (if r.serviceArea.isEmpty then [] else ["ServiceAreaCoverageOutcome"]) ++
    (if r.highThroughput then ["HighThroughputOutcome"] else [])

/-- The AF may ask for slice replacement, with the replaced and alternative S-NSSAI and the
policy duration, and later end it so that the replaced slice is used again. -/
@[req "REQ-23503-6.1.2.6.1-004" "REQ-23503-6.1.2.6.1-005" "REQ-23503-6.1.2.6.1-006"
  "REQ-23503-6.1.2.6.1-007"]
theorem replacement_then_end (r : Replacements) (q : SliceReplacementRequest) (t now : Nat)
    (h : q.policyDuration = none) :
    effectiveSlice (startReplacement r q t) now q.replaced = q.alternative ∧
      effectiveSlice (endReplacement (startReplacement r q t) q.replaced) now q.replaced =
        q.replaced := by
  refine ⟨?_, endReplacement_restores _ _ _⟩
  simp [startReplacement, effectiveSlice, h]

/-- The PCF for the UE may subscribe at the UDR to changes of application data and AM
influence information, for example at AM policy association establishment. -/
@[req "REQ-23503-6.1.2.6.2-001"]
def udrSubscriptions : List String := ["Application Data", "AM influence information"]

/-- The mappings the NEF performs on an AF request. -/
structure NefMappings where
  taOf : Nat → List Nat
  supiOf : String → Option Nat
  internalGroupOf : String → Option Nat

/-- The geographical area is mapped to a list of TAs, the GPSI to a SUPI, and external group
identifiers to internal ones. -/
@[req "REQ-23503-6.1.2.6.2-002" "REQ-23503-6.1.2.6.2-003" "REQ-23503-6.1.2.6.2-004"
  "REQ-23503-6.1.2.6.2-005"]
def nefMap (m : NefMappings) (areas : List Nat) (gpsi groups : List String) :
    List Nat × List Nat × List Nat :=
  (areas.flatMap m.taOf, gpsi.filterMap m.supiOf, groups.filterMap m.internalGroupOf)

/-- The AF may request the replacement of a slice for a UE through the NEF. -/
@[req "REQ-23503-6.1.2.6.2-006"]
def nefReplacement (r : AfRequest) : Option SliceReplacementRequest :=
  match r.replaced, r.alternative with
  | some a, some b => some ⟨a, b, r.policyDuration⟩
  | _, _ => none

/-- The access and mobility related policy information can be given by the PCF to the AMF so
that the decisions of 6.1.2.1 are enforced. -/
@[req "REQ-23503-6.5-001"]
structure PolicyInformation where
  ueAmbr : Option (Nat × Nat) := none
  area : Option AreaRestriction := none
  rfsp : Option Rfsp := none
  dnnReplacement : Option DnnReplacement := none
  deriving DecidableEq, Repr

end FiveGLean.TS23503.Am
