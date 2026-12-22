/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# The UE context a target eNB takes over at X2 handover (TS 36.423 clause 8.2.1.2)

The information elements of `HANDOVER REQUEST` that the target stores or acts on. Values the
target only stores are opaque numbers. `HoFeature` lists the "if supported" capabilities.
-/

namespace FiveGLean.TS36423.Mobility

/-- Capabilities behind the "shall, if supported" statements. -/
inductive HoFeature where
  | trace
  | mdtOnlySelection
  | maskedImeisv
  | additionalRrmPolicy
  | ueHistoryOptional
  | ueHistoryFromUe
  | mobilityInformation
  | sourceCRnti
  | expectedUeBehaviour
  | prose
  | v2x
  | nrV2x
  | nrSecurityCapabilities
  | aerialSubscription
  | subscriptionDifferentiation
  | epcRestriction
  | sidelinkAmbr
  | pc5Qos
  | radioCapabilityId
  | iab
  | imsFallback
  | sourceDlForwardingIp
  | managementMdt
  | snStatusFromSgnb
  deriving DecidableEq, Repr

/-- The optional information elements of the request that concern the UE context. -/
structure HoIes where
  managementMdtAllowed : Option Bool := none
  managementMdtPlmnList : Option (List Nat) := none
  maskedImeisv : Option Nat := none
  restrictionList : Option Nat := none
  locationReporting : Option Nat := none
  srvccPossible : Option Nat := none
  subscriberProfileId : Option Nat := none
  additionalRrmPolicyIndex : Option Nat := none
  ueHistory : Option Nat := none
  ueHistoryFromUe : Option Nat := none
  mobilityInformation : Option Nat := none
  sourceCRnti : Option Nat := none
  expectedUeBehaviour : Option Nat := none
  /-- The ProSe services set to "authorized". -/
  proseAuthorized : List Nat := []
  /-- The V2X services set to "authorized". -/
  v2xAuthorized : List Nat := []
  nrV2xAuthorized : List Nat := []
  nrSecurityCapabilities : Option Nat := none
  aerialSubscription : Option Nat := none
  subscriptionDifferentiation : Option Nat := none
  epcRestrictionContainer : Option Nat := none
  sidelinkAmbr : Option Nat := none
  nrSidelinkAmbr : Option Nat := none
  pc5Qos : Option Nat := none
  radioCapabilityId : Option Nat := none
  iabIndication : Bool := false
  imsVoiceFallback : Option Nat := none
  sourceDlForwardingIp : Option Nat := none
  deriving DecidableEq, Repr

/-- A value kept only when the feature is supported. -/
def kept {α : Type} (sup : HoFeature → Bool) (f : HoFeature) (v : Option α) : Option α :=
  if sup f then v else none

@[simp] theorem kept_unsupported {α : Type} (sup : HoFeature → Bool) (f : HoFeature)
    (v : Option α) (h : sup f = false) : kept sup f v = none := by
  simp [kept, h]

/-- What the target stores in the UE context. -/
structure HoContext where
  managementMdtAllowed : Option Bool
  managementMdtPlmnList : Option (List Nat)
  restrictionList : Option Nat
  srvccPossible : Option Nat
  subscriberProfileId : Option Nat
  additionalRrmPolicyIndex : Option Nat
  ueHistory : Option Nat
  ueHistoryFromUe : Option Nat
  mobilityInformation : Option Nat
  sourceCRnti : Option Nat
  expectedUeBehaviour : Option Nat
  proseAuthorized : Bool
  v2xAuthorized : Bool
  nrV2xAuthorized : Bool
  nrSecurityCapabilities : Option Nat
  aerialSubscription : Option Nat
  subscriptionDifferentiation : Option Nat
  epcRestrictionContainer : Option Nat
  sidelinkAmbr : Option Nat
  nrSidelinkAmbr : Option Nat
  pc5Qos : Option Nat
  radioCapabilityId : Option Nat
  iab : Bool
  imsVoiceFallback : Option Nat
  sourceDlForwardingIp : Option Nat
  maskedImeisv : Option Nat
  deriving DecidableEq, Repr

/-- The UE context built from a handover request. -/
@[req "REQ-36423-8.2.1.2-022" "REQ-36423-8.2.1.2-023" "REQ-36423-8.2.1.2-026"
  "REQ-36423-8.2.1.2-030"]
def storeContext (sup : HoFeature → Bool) (i : HoIes) : HoContext where
  managementMdtAllowed := kept sup .managementMdt i.managementMdtAllowed
  managementMdtPlmnList := kept sup .managementMdt i.managementMdtPlmnList
  maskedImeisv := kept sup .maskedImeisv i.maskedImeisv
  restrictionList := i.restrictionList
  srvccPossible := i.srvccPossible
  subscriberProfileId := i.subscriberProfileId
  additionalRrmPolicyIndex := kept sup .additionalRrmPolicy i.additionalRrmPolicyIndex
  ueHistory := i.ueHistory
  ueHistoryFromUe := kept sup .ueHistoryFromUe i.ueHistoryFromUe
  mobilityInformation := kept sup .mobilityInformation i.mobilityInformation
  sourceCRnti := kept sup .sourceCRnti i.sourceCRnti
  expectedUeBehaviour := kept sup .expectedUeBehaviour i.expectedUeBehaviour
  proseAuthorized := sup .prose && !i.proseAuthorized.isEmpty
  v2xAuthorized := sup .v2x && !i.v2xAuthorized.isEmpty
  nrV2xAuthorized := sup .nrV2x && !i.nrV2xAuthorized.isEmpty
  nrSecurityCapabilities := kept sup .nrSecurityCapabilities i.nrSecurityCapabilities
  aerialSubscription := kept sup .aerialSubscription i.aerialSubscription
  subscriptionDifferentiation := kept sup .subscriptionDifferentiation
    i.subscriptionDifferentiation
  epcRestrictionContainer := kept sup .epcRestriction i.epcRestrictionContainer
  sidelinkAmbr := kept sup .sidelinkAmbr i.sidelinkAmbr
  nrSidelinkAmbr := kept sup .sidelinkAmbr i.nrSidelinkAmbr
  pc5Qos := kept sup .pc5Qos i.pc5Qos
  radioCapabilityId := kept sup .radioCapabilityId i.radioCapabilityId
  iab := sup .iab && i.iabIndication
  imsVoiceFallback := kept sup .imsFallback i.imsVoiceFallback
  sourceDlForwardingIp := kept sup .sourceDlForwardingIp i.sourceDlForwardingIp

/-- Without a `Handover Restriction List` no restriction applies to the UE. -/
@[req "REQ-36423-8.2.1.2-028"]
theorem storeContext_no_restriction (sup : HoFeature → Bool) (i : HoIes)
    (h : i.restrictionList = none) : (storeContext sup i).restrictionList = none := h

/-- The IEs that are only stored: the SRVCC indication, subscriber profile and UE history. -/
@[req "REQ-36423-8.2.1.2-033" "REQ-36423-8.2.1.2-035" "REQ-36423-8.2.1.2-037"
  "REQ-36423-8.2.1.2-038"]
theorem storeContext_history (sup : HoFeature → Bool) (i : HoIes)
    (hm : sup .mobilityInformation = true) (hr : sup .sourceCRnti = true) :
    (storeContext sup i).subscriberProfileId = i.subscriberProfileId ∧
    (storeContext sup i).ueHistory = i.ueHistory ∧
    (storeContext sup i).mobilityInformation = i.mobilityInformation ∧
    (storeContext sup i).sourceCRnti = i.sourceCRnti := by
  simp [storeContext, kept, hm, hr]

/-- Supported features keep the policy, expected behaviour and UE history from the UE. -/
@[req "REQ-36423-8.2.1.2-034" "REQ-36423-8.2.1.2-036" "REQ-36423-8.2.1.2-039"
  "REQ-36423-8.2.1.2-063"]
theorem storeContext_supported (sup : HoFeature → Bool) (i : HoIes) (h : ∀ f, sup f = true) :
    (storeContext sup i).additionalRrmPolicyIndex = i.additionalRrmPolicyIndex ∧
    (storeContext sup i).ueHistoryFromUe = i.ueHistoryFromUe ∧
    (storeContext sup i).expectedUeBehaviour = i.expectedUeBehaviour ∧
    (storeContext sup i).radioCapabilityId = i.radioCapabilityId := by
  simp [storeContext, kept, h]

/-- A service is authorized when at least one IE is set to "authorized". -/
@[req "REQ-36423-8.2.1.2-040" "REQ-36423-8.2.1.2-041" "REQ-36423-8.2.1.2-060"
  "REQ-36423-8.2.1.2-064"]
theorem storeContext_authorized (sup : HoFeature → Bool) (i : HoIes) (h : ∀ f, sup f = true) :
    ((storeContext sup i).proseAuthorized ↔ i.proseAuthorized ≠ []) ∧
    ((storeContext sup i).v2xAuthorized ↔ i.v2xAuthorized ≠ []) ∧
    ((storeContext sup i).nrV2xAuthorized ↔ i.nrV2xAuthorized ≠ []) ∧
    (storeContext sup i).iab = i.iabIndication := by
  simp [storeContext, h]

/-- The NR security capabilities are stored, to be sent to peer nodes later. -/
@[req "REQ-36423-8.2.1.2-051" "REQ-36423-8.2.1.2-052" "REQ-36423-8.2.1.2-053"
  "REQ-36423-8.2.1.2-059"]
theorem storeContext_later (sup : HoFeature → Bool) (i : HoIes) (h : ∀ f, sup f = true) :
    (storeContext sup i).nrSecurityCapabilities = i.nrSecurityCapabilities ∧
    (storeContext sup i).aerialSubscription = i.aerialSubscription ∧
    (storeContext sup i).subscriptionDifferentiation = i.subscriptionDifferentiation ∧
    (storeContext sup i).epcRestrictionContainer = i.epcRestrictionContainer := by
  simp [storeContext, kept, h]

/-- Sidelink bit rates, PC5 QoS, IMS voice fallback and the source forwarding address. -/
@[req "REQ-36423-8.2.1.2-050" "REQ-36423-8.2.1.2-061" "REQ-36423-8.2.1.2-062"
  "REQ-36423-8.2.1.2-065"]
theorem storeContext_sidelink (sup : HoFeature → Bool) (i : HoIes) (h : ∀ f, sup f = true) :
    (storeContext sup i).sidelinkAmbr = i.sidelinkAmbr ∧
    (storeContext sup i).nrSidelinkAmbr = i.nrSidelinkAmbr ∧
    (storeContext sup i).pc5Qos = i.pc5Qos ∧
    (storeContext sup i).imsVoiceFallback = i.imsVoiceFallback := by
  simp [storeContext, kept, h]

/-- The source DL forwarding address is stored only if supported. -/
@[req "REQ-36423-8.2.1.2-066"]
theorem storeContext_source_ip (sup : HoFeature → Bool) (i : HoIes)
    (h : sup .sourceDlForwardingIp = false) :
    (storeContext sup i).sourceDlForwardingIp = none := by
  simp [storeContext, h]

/-! ## Trace and location reporting -/

/-- `MDT Activation` of the `MDT Configuration`. -/
inductive MdtActivation where
  | immediateMdtAndTrace
  | immediateMdtOnly
  | loggedMdt
  deriving DecidableEq, Repr

/-- What the target starts for a `Trace Activation`. -/
structure TraceSessionStart where
  trace : Bool
  mdt : Bool
  /-- `Interfaces To Trace` and `Trace Depth` are ignored. -/
  ignoresTraceScope : Bool
  deriving DecidableEq, Repr

/-- The sessions started for a `Trace Activation` IE with the given MDT activation. -/
@[req "REQ-36423-8.2.1.2-018" "REQ-36423-8.2.1.2-019" "REQ-36423-8.2.1.2-020"]
def startTrace (supported : Bool) (mdt : Option MdtActivation) : Option TraceSessionStart :=
  if !supported then none
  else match mdt with
    | some .immediateMdtOnly => some { trace := false, mdt := true, ignoresTraceScope := true }
    | some .immediateMdtAndTrace =>
      some { trace := true, mdt := true, ignoresTraceScope := false }
    | _ => some { trace := true, mdt := false, ignoresTraceScope := false }

/-- A trace request for "Immediate MDT Only" starts no trace session. -/
theorem startTrace_mdt_only :
    startTrace true (some .immediateMdtOnly) =
      some { trace := false, mdt := true, ignoresTraceScope := true } := rfl

/-- The MDT NR configuration to forward to the SgNB, when the target has configured EN-DC. -/
@[req "REQ-36423-8.2.1.2-021"]
def mdtNrForSgnb (endcConfigured : Bool) (mdtNr : Option Nat) : Option Nat :=
  if endcConfigured then mdtNr else none

/-- The target should initiate the requested location reporting. -/
@[req "REQ-36423-8.2.1.2-029"]
def locationReportingStarted (i : HoIes) : Option Nat := i.locationReporting

/-- The expected arrival of the UE, which a target may use to allocate resources for a
conditional handover. -/
@[req "REQ-36423-8.2.1.2-057" "REQ-36423-8.2.1.2-058"]
def arrivalHint (probability time : Option Nat) : Option (Nat × Option Nat) :=
  probability.map (fun p => (p, time))

/-! ## What the source eNB includes -/

/-- The management based MDT IEs that the source eNB puts into the request: with a PLMN list
both IEs unless the chosen target PLMN is not in it; without a list the allowed indication
unless the serving PLMN changes. -/
@[req "REQ-36423-8.2.1.2-024" "REQ-36423-8.2.1.2-025"]
def managementMdtToInclude (supported : Bool) (allowed : Option Bool) (list : Option (List Nat))
    (sourcePlmn targetPlmn : Nat) : Option Bool × Option (List Nat) :=
  if !supported then (none, none)
  else match list with
    | some l => if l.contains targetPlmn then (allowed, some l) else (none, none)
    | none => if sourcePlmn == targetPlmn then (allowed, none) else (none, none)

/-- Nothing is included when the target PLMN is not in the list. -/
theorem managementMdt_excluded (allowed : Option Bool) (l : List Nat) (s t : Nat)
    (h : t ∉ l) : managementMdtToInclude true allowed (some l) s t = (none, none) := by
  simp [managementMdtToInclude, h]

/-- The source includes the subscriber profile ID whenever it has one. -/
@[req "REQ-36423-8.2.1.2-032"]
def subscriberProfileToInclude (available : Option Nat) : Option Nat := available

/-- Whether the target uses the handover restriction list for a mobility action: not for a
UE with an E-RAB of the exempting ARP value. -/
@[req "REQ-36423-8.2.1.2-027"]
def restrictionApplies (arps : List Nat) (exemptArp : Nat) : Bool := !arps.contains exemptArp

/-- The GUMMEI the source may include is one of the source MME node. -/
@[req "REQ-36423-8.2.1.2-005"]
def gummeiOfSource (sourceMmeGummeis : List Nat) (chosen : Option Nat) : Option Nat :=
  chosen.filter sourceMmeGummeis.contains

/-- The UE context kept at a SeNB, WT or SgNB: the source expects the matching indicator when it
sends the reference. -/
@[req "REQ-36423-8.2.1.2-042" "REQ-36423-8.2.1.2-044" "REQ-36423-8.2.1.2-046"]
def expectsContextKept (referenceSent keptIndicator : Bool) : Bool :=
  referenceSent && keptIndicator

/-- The kept indication of each reference. -/
@[req "REQ-36423-8.2.1.2-043" "REQ-36423-8.2.1.2-045" "REQ-36423-8.2.1.2-047"]
theorem expectsContextKept_needs_reference (k : Bool) : expectsContextKept false k = false := rfl

/-- The SN status of the SgNB that the source forwards to the target when the SgNB context is
kept and E-RABs moved back to the MeNB. -/
@[req "REQ-36423-8.2.1.2-070"]
def forwardedSnStatus (supported contextKept erabsToMnb : Bool) (status : Option Nat) :
    Option Nat :=
  if supported && contextKept && erabsToMnb then status else none

end FiveGLean.TS36423.Mobility
