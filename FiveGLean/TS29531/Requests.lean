/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29531.Selection

/-!
# TS 29.531: the NF service consumer of `Nnssf_NSSelection`

Who invokes the Get operation and what it retrieves (clause 5.2.2.2.1), and how
an AMF, a vNSSF, an SMF+PGW-C or an NWDAF builds the query parameters from the
context it holds (clauses 5.2.2.2.2 to 5.2.2.2.6, 6.1.3.2 and 6.1.6.2). Each
presence condition of the tables is a property of these builders.
-/

namespace FiveGLean.TS29531

open FiveGLean.Spec
open FiveGLean.TS29571.Part2.Sub2Deps (Snssai PlmnId Tai)

/-! ## Invokers and retrieved information (clause 5.2.2.2.1) -/

inductive Invoker where
  | amf | vnssf | smfPgwc | nwdaf
  deriving DecidableEq, Repr

inductive Procedure where
  | registration | mapping | pduSession | ueCu | pdnConnection | otherPurpose
  deriving DecidableEq, Repr

inductive Info where
  | allowedNssai | configuredNssai | targetAmf | mappingAllowed | mappingConfigured | nsiIds
  | nrfOfSlice | nrfAmfSet | rejection | targetNssai | nsag | hNrf | sliceMapping
  deriving DecidableEq, Repr

/-- What the AMF retrieves during registration. -/
@[req "REQ-29531-5.2.2.2.1-001" "REQ-29531-5.2.2.2.1-002"]
def amfRegistrationInfo : List Info :=
  [.allowedNssai, .configuredNssai, .targetAmf, .mappingAllowed, .mappingConfigured, .nsiIds,
    .nrfAmfSet, .rejection, .targetNssai, .nsag]

@[req "REQ-29531-5.2.2.2.1-003" "REQ-29531-5.2.2.2.1-004" "REQ-29531-5.2.2.2.1-005" "REQ-29531-5.2.2.2.1-006"]
theorem amfRegistration_mappings :
    Info.mappingAllowed ∈ amfRegistrationInfo ∧ Info.mappingConfigured ∈ amfRegistrationInfo ∧
      Info.nsiIds ∈ amfRegistrationInfo ∧ Info.nrfAmfSet ∈ amfRegistrationInfo := by decide

@[req "REQ-29531-5.2.2.2.1-007" "REQ-29531-5.2.2.2.1-008" "REQ-29531-5.2.2.2.1-009"]
theorem amfRegistration_rejection :
    Info.rejection ∈ amfRegistrationInfo ∧ Info.targetNssai ∈ amfRegistrationInfo ∧
      Info.nsag ∈ amfRegistrationInfo := by decide

/-- The information each invoker retrieves in each procedure; `[]` when the
invoker does not use the operation there. -/
def retrieves : Invoker → Procedure → List Info
  | .amf, .registration => amfRegistrationInfo
  | .amf, .mapping => [.sliceMapping]
  | .amf, .pduSession => [.nrfOfSlice, .nsiIds]
  | .amf, .ueCu => [.allowedNssai, .configuredNssai, .targetNssai, .nsag]
  | .vnssf, .pduSession => [.hNrf, .nsiIds]
  | .smfPgwc, .pdnConnection => [.sliceMapping]
  | .nwdaf, .otherPurpose => [.nsiIds]
  | _, _ => []

/-- The slice instance NRF for a PDU session, and the slice mapping, also for
Indirect Network Sharing. -/
@[req "REQ-29531-5.2.2.2.1-010" "REQ-29531-5.2.2.2.1-011"]
theorem retrieves_pdu_and_mapping :
    Info.nrfOfSlice ∈ retrieves .amf .pduSession ∧ Info.sliceMapping ∈ retrieves .amf .mapping := by
  decide

@[req "REQ-29531-5.2.2.2.1-012" "REQ-29531-5.2.2.2.1-013"]
theorem retrieves_vnssf : retrieves .vnssf .pduSession = [.hNrf, .nsiIds] := rfl

@[req "REQ-29531-5.2.2.2.1-014" "REQ-29531-5.2.2.2.1-015"]
theorem retrieves_smf : retrieves .smfPgwc .pdnConnection = [.sliceMapping] := rfl

@[req "REQ-29531-5.2.2.2.1-016" "REQ-29531-5.2.2.2.1-017"]
theorem retrieves_nwdaf : retrieves .nwdaf .otherPurpose = [.nsiIds] := rfl

/-! ## Consumer context and query builders -/

/-- What the consumer knows about the UE and the procedure. -/
structure UeContext where
  homePlmnId : PlmnId
  servingPlmnId : PlmnId
  indirectSharing : Bool := false
  /-- The request goes to an NSSF of the serving PLMN. -/
  towardServing : Bool := true
  tai : Tai
  subscribed : List SubscribedSnssai := []
  requested : List Snssai := []
  allowedCurrent : Option AllowedNssai := none
  allowedOther : Option AllowedNssai := none
  /-- Initial registration, or mobility update with a native 5G-GUTI. -/
  nativeContext : Bool := true
  registeredOtherAccess : Bool := false
  defaultConfiguredIndication : Bool := false
  nssci : Bool := false
  /-- HPLMN S-NSSAIs of sessions handed over from EPS or another AMF. -/
  handedOverHome : List Snssai := []
  mapping : List MappingOfSnssai := []
  /-- EPS-to-5GS or 5GS mobility, or Indirect Network Sharing, needing a mapping. -/
  needsMapping : Bool := false
  /-- `some` when the UE indicated NSSRG support or lack of it. -/
  nssrgSupport : Option Bool := none
  suppressNssrg : Bool := false
  nsagSupport : Bool := false
  rejectedRa : List Snssai := []
  supports : List SelFeature := []
  deriving Repr

def UeContext.roaming (c : UeContext) : Bool := decide (c.homePlmnId ≠ c.servingPlmnId)

def buildRegistration (c : UeContext) : SliceInfoForRegistration :=
  { subscribedNssai := c.subscribed,
    allowedNssaiCurrentAccess := if c.nativeContext then c.allowedCurrent else none,
    allowedNssaiOtherAccess :=
      if c.nativeContext && c.registeredOtherAccess then c.allowedOther else none,
    requestMapping := c.needsMapping,
    sNssaiForMapping := if c.needsMapping then c.handedOverHome else [],
    requestedNssai := c.requested,
    defaultConfiguredSnssaiInd := c.defaultConfiguredIndication || c.nssci,
    mappingOfNssai := if c.roaming then c.mapping else [],
    ueSupNssrgInd := if c.towardServing then c.nssrgSupport else none,
    suppressNssrgInd :=
      if c.towardServing && decide (c.nssrgSupport = some false) && c.suppressNssrg
      then some true else none,
    nsagSupported := c.nsagSupport }

/-- Subscribed S-NSSAIs, with their default indication, are sent. -/
@[req "REQ-29531-6.1.6.2.10-001" "REQ-29531-6.1.6.2.10-002" "REQ-29531-6.1.6.2.10-003" "REQ-29531-6.1.6.2.10-004"]
theorem buildRegistration_subscribed (c : UeContext) :
    (buildRegistration c).subscribedNssai = c.subscribed := rfl

/-- The Allowed NSSAI of the current access goes with a native context. -/
@[req "REQ-29531-6.1.6.2.10-005"]
theorem buildRegistration_current (c : UeContext) (h : c.nativeContext = true) :
    (buildRegistration c).allowedNssaiCurrentAccess = c.allowedCurrent := by
  simp [buildRegistration, h]

/-- That of the other access too, when the UE registered there. -/
@[req "REQ-29531-6.1.6.2.10-006"]
theorem buildRegistration_other (c : UeContext) (h : c.nativeContext = true)
    (h2 : c.registeredOtherAccess = true) :
    (buildRegistration c).allowedNssaiOtherAccess = c.allowedOther := by
  simp [buildRegistration, h, h2]

/-- A mapping request lists the S-NSSAIs to map, and only then. -/
@[req "REQ-29531-6.1.6.2.10-007" "REQ-29531-6.1.6.2.10-008"]
theorem buildRegistration_mapping (c : UeContext) :
    (buildRegistration c).sNssaiForMapping =
      if (buildRegistration c).requestMapping then c.handedOverHome else [] := rfl

/-- The VPLMN to HPLMN mapping goes with roaming requests only. -/
@[req "REQ-29531-6.1.6.2.10-009" "REQ-29531-6.1.6.2.10-010" "REQ-29531-6.1.6.2.10-011" "REQ-29531-6.1.6.2.10-012"]
theorem buildRegistration_mappingOfNssai (c : UeContext) :
    (buildRegistration c).mappingOfNssai = if c.roaming then c.mapping else [] := rfl

/-- The requested S-NSSAIs are those of the UE, in serving-PLMN values. -/
@[req "REQ-29531-6.1.6.2.10-013" "REQ-29531-6.1.6.2.10-014" "REQ-29531-6.1.6.2.10-015"]
theorem buildRegistration_requested (c : UeContext) :
    (buildRegistration c).requestedNssai = c.requested := rfl

/-- Default Configured NSSAI indication or a subscription change asks for the
Configured NSSAI. -/
@[req "REQ-29531-6.1.6.2.10-016"]
theorem buildRegistration_default (c : UeContext)
    (h : c.defaultConfiguredIndication = true ∨ c.nssci = true) :
    (buildRegistration c).defaultConfiguredSnssaiInd = true := by
  rcases h with h | h <;> simp [buildRegistration, h]

/-- `requestMapping` is set for mobility from EPS, within 5GS and for Indirect
Network Sharing, and asks for the VPLMN values. -/
@[req "REQ-29531-6.1.6.2.10-017" "REQ-29531-6.1.6.2.10-018"]
theorem buildRegistration_requestMapping (c : UeContext) :
    (buildRegistration c).requestMapping = c.needsMapping := rfl

/-- NSSRG support is reported to the serving PLMN NSSF. -/
@[req "REQ-29531-6.1.6.2.10-019" "REQ-29531-6.1.6.2.10-020" "REQ-29531-6.1.6.2.10-021"]
theorem buildRegistration_nssrg (c : UeContext) (h : c.towardServing = true) :
    (buildRegistration c).ueSupNssrgInd = c.nssrgSupport := by simp [buildRegistration, h]

/-- The UDM suppression indication is only sent with `true` for a UE without
NSSRG support. -/
@[req "REQ-29531-6.1.6.2.10-022" "REQ-29531-6.1.6.2.10-023" "REQ-29531-6.1.6.2.10-024"]
theorem buildRegistration_suppress (c : UeContext)
    (h : (buildRegistration c).suppressNssrgInd = some true) :
    (buildRegistration c).ueSupNssrgInd = some false := by
  have h' := h
  simp only [buildRegistration] at h' ⊢
  split at h'
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    simp [hc.1.1, hc.1.2]
  · cases h'

@[req "REQ-29531-6.1.6.2.10-025"]
theorem buildRegistration_nsag (c : UeContext) :
    (buildRegistration c).nsagSupported = c.nsagSupport := rfl

def buildUeCu (c : UeContext) : SliceInfoForUeCu :=
  { subscribedNssai := c.subscribed,
    allowedNssaiCurrentAccess := c.allowedCurrent,
    allowedNssaiOtherAccess := c.allowedOther,
    defaultConfiguredSnssaiInd := c.defaultConfiguredIndication || c.nssci,
    requestedNssai := c.requested,
    mappingOfNssai := if c.roaming then c.mapping else [],
    ueSupNssrgInd := if c.towardServing then c.nssrgSupport else none,
    suppressNssrgInd :=
      if c.towardServing && decide (c.nssrgSupport = some false) && c.suppressNssrg
      then some true else none,
    rejectedNssaiRa := c.rejectedRa,
    nsagSupported := c.nsagSupport }

@[req "REQ-29531-6.1.6.2.13-001" "REQ-29531-6.1.6.2.13-002"]
theorem buildUeCu_subscribed (c : UeContext) : (buildUeCu c).subscribedNssai = c.subscribed := rfl

@[req "REQ-29531-6.1.6.2.13-003" "REQ-29531-6.1.6.2.13-004" "REQ-29531-6.1.6.2.13-005" "REQ-29531-6.1.6.2.13-006"]
theorem buildUeCu_allowed (c : UeContext) :
    (buildUeCu c).allowedNssaiCurrentAccess = c.allowedCurrent ∧
      (buildUeCu c).allowedNssaiOtherAccess = c.allowedOther := ⟨rfl, rfl⟩

@[req "REQ-29531-6.1.6.2.13-007" "REQ-29531-6.1.6.2.13-008"]
theorem buildUeCu_requested (c : UeContext) :
    (buildUeCu c).requestedNssai = c.requested ∧
      (buildUeCu c).defaultConfiguredSnssaiInd =
        (c.defaultConfiguredIndication || c.nssci) := ⟨rfl, rfl⟩

@[req "REQ-29531-6.1.6.2.13-009" "REQ-29531-6.1.6.2.13-010"]
theorem buildUeCu_mapping (c : UeContext) :
    (buildUeCu c).mappingOfNssai = if c.roaming then c.mapping else [] := rfl

@[req "REQ-29531-6.1.6.2.13-011" "REQ-29531-6.1.6.2.13-012" "REQ-29531-6.1.6.2.13-013"]
theorem buildUeCu_nssrg (c : UeContext) (h : c.towardServing = true) :
    (buildUeCu c).ueSupNssrgInd = c.nssrgSupport := by simp [buildUeCu, h]

@[req "REQ-29531-6.1.6.2.13-014" "REQ-29531-6.1.6.2.13-015" "REQ-29531-6.1.6.2.13-016"]
theorem buildUeCu_suppress (c : UeContext) (h : (buildUeCu c).suppressNssrgInd = some true) :
    (buildUeCu c).ueSupNssrgInd = some false := by
  have h' := h
  simp only [buildUeCu] at h' ⊢
  split at h'
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    simp [hc.1.1, hc.1.2]
  · cases h'

/-- The rejected S-NSSAIs of the Registration Area allow a redirection to a
dedicated frequency band. -/
@[req "REQ-29531-6.1.6.2.13-017" "REQ-29531-6.1.6.2.13-018" "REQ-29531-6.1.6.2.13-019"]
theorem buildUeCu_rejected (c : UeContext) :
    (buildUeCu c).rejectedNssaiRa = c.rejectedRa ∧ (buildUeCu c).nsagSupported = c.nsagSupport :=
  ⟨rfl, rfl⟩

/-- Slice information of a PDU session. `home` is the HPLMN S-NSSAI mapped to the
serving one `s`. A vNSSF asking the hNSSF sends the HPLMN value. -/
def buildPduSession (s : Snssai) (home : Option Snssai) (ri : RoamingIndication)
    (fromVnssfToHnssf : Bool) : SliceInfoForPduSession :=
  if fromVnssfToHnssf then { sNssai := home.getD s, roamingIndication := ri }
  else { sNssai := s, roamingIndication := ri,
         homeSnssai := if ri = .homeRouted then home else none }

/-- The AMF sends the requested S-NSSAI to the serving NSSF; the vNSSF sends the
HPLMN one to the hNSSF. -/
@[req "REQ-29531-6.1.6.2.11-001" "REQ-29531-6.1.6.2.11-002"]
theorem buildPduSession_snssai (s h : Snssai) (ri : RoamingIndication) :
    (buildPduSession s (some h) ri false).sNssai = s ∧
      (buildPduSession s (some h) ri true).sNssai = h := by
  simp [buildPduSession]

/-- The roaming indication is always present; in home-routed roaming the AMF adds
the HPLMN S-NSSAI. -/
@[req "REQ-29531-6.1.6.2.11-003" "REQ-29531-6.1.6.2.11-004" "REQ-29531-6.1.6.2.11-005"]
theorem buildPduSession_home (s h : Snssai) :
    (buildPduSession s (some h) .homeRouted false).homeSnssai = some h ∧
      (buildPduSession s (some h) .homeRouted false).roamingIndication = .homeRouted := by
  simp [buildPduSession]

/-- The query common to all procedures. -/
def baseQuery (nfType : String) (nfId : NfInstanceId) (c : UeContext) : SelectionQuery :=
  { nfType, nfId,
    homePlmnId := if c.towardServing && (c.roaming || c.indirectSharing)
      then some c.homePlmnId else none,
    tai := if c.towardServing then some c.tai else none,
    supportedFeatures := if c.supports.isEmpty then none else some c.supports }

/-- The NF type and NF instance identifier are always sent. -/
@[req "REQ-29531-6.1.3.2.3.1-002" "REQ-29531-6.1.3.2.3.1-003"]
theorem baseQuery_nf (t i : String) (c : UeContext) :
    (baseQuery t i c).nfType = t ∧ (baseQuery t i c).nfId = i := ⟨rfl, rfl⟩

@[req "REQ-29531-6.1.3.2.3.1-010" "REQ-29531-6.1.3.2.3.1-011"]
theorem baseQuery_home (t i : String) (c : UeContext) (h : c.towardServing = true)
    (hr : c.roaming = true ∨ c.indirectSharing = true) :
    (baseQuery t i c).homePlmnId = some c.homePlmnId := by
  rcases hr with hr | hr <;> simp [baseQuery, h, hr]

@[req "REQ-29531-6.1.3.2.3.1-012" "REQ-29531-6.1.3.2.3.1-013" "REQ-29531-6.1.3.2.3.1-014"]
theorem baseQuery_tai (t i : String) (c : UeContext) (h : c.towardServing = true)
    (hs : c.supports ≠ []) :
    (baseQuery t i c).tai = some c.tai ∧ (baseQuery t i c).supportedFeatures = some c.supports := by
  have : c.supports.isEmpty = false := by simpa using hs
  simp [baseQuery, h, this]

/-- Registration query of an AMF. -/
def registrationQuery (nfId : NfInstanceId) (c : UeContext) : SelectionQuery :=
  { baseQuery "AMF" nfId c with registration := some (buildRegistration c) }

def pduSessionQuery (nfType : String) (nfId : NfInstanceId) (c : UeContext) (s : Snssai)
    (home : Option Snssai) (ri : RoamingIndication) (toHnssf : Bool) : SelectionQuery :=
  { baseQuery nfType nfId c with pduSession := some (buildPduSession s home ri toHnssf) }

def ueCuQuery (nfId : NfInstanceId) (c : UeContext) : SelectionQuery :=
  { baseQuery "AMF" nfId c with ueCu := some (buildUeCu c) }

/-- The SMF+PGW-C sends the subscribed S-NSSAIs and the PLMN of the SUPI. -/
def pdnQuery (nfId : NfInstanceId) (home : PlmnId) (l : List Snssai) : SelectionQuery :=
  { nfType := "SMF", nfId, pdnConnection := l, homePlmnId := some home,
    supportedFeatures := some [.rsipce] }

def otherPurposeQuery (nfId : NfInstanceId) (l : List Snssai) : SelectionQuery :=
  { nfType := "NWDAF", nfId, otherPurpose := l, supportedFeatures := some [.siop] }

/-! ## Each procedure carries exactly its query parameter -/

@[req "REQ-29531-6.1.3.2.3.1-004" "REQ-29531-5.2.2.2.2-002" "REQ-29531-5.2.2.2.2-003"]
theorem registrationQuery_shape (i : NfInstanceId) (c : UeContext) :
    (registrationQuery i c).registration.isSome = true ∧
      procedureCount (registrationQuery i c) = 1 := ⟨rfl, rfl⟩

/-- The content of a registration query. -/
@[req "REQ-29531-5.2.2.2.2-004" "REQ-29531-5.2.2.2.2-005" "REQ-29531-5.2.2.2.2-006" "REQ-29531-5.2.2.2.2-007"]
theorem registrationQuery_content (i : NfInstanceId) (c : UeContext) (h : c.towardServing = true) :
    (registrationQuery i c).registration = some (buildRegistration c) ∧
      (buildRegistration c).subscribedNssai = c.subscribed ∧
      (buildRegistration c).ueSupNssrgInd = c.nssrgSupport ∧
      (buildRegistration c).nsagSupported = c.nsagSupport :=
  ⟨rfl, rfl, buildRegistration_nssrg c h, rfl⟩

@[req "REQ-29531-5.2.2.2.2-008" "REQ-29531-5.2.2.2.2-009" "REQ-29531-5.2.2.2.2-010"]
theorem registrationQuery_mapping (i : NfInstanceId) (c : UeContext) (h : c.needsMapping = true) :
    (registrationQuery i c).registration.map (fun r => (r.requestMapping, r.sNssaiForMapping))
      = some (true, c.handedOverHome) := by
  simp [registrationQuery, buildRegistration, h]

/-- In both scenarios: PLMN of the SUPI when roaming, TAI, NF type and identity. -/
@[req "REQ-29531-5.2.2.2.2-011" "REQ-29531-5.2.2.2.2-012" "REQ-29531-5.2.2.2.2-013" "REQ-29531-5.2.2.2.2-014"]
theorem registrationQuery_common (i : NfInstanceId) (c : UeContext) (h : c.towardServing = true)
    (hr : c.roaming = true ∨ c.indirectSharing = true) :
    (registrationQuery i c).homePlmnId = some c.homePlmnId ∧
      (registrationQuery i c).tai = some c.tai ∧ (registrationQuery i c).nfType = "AMF" := by
  refine ⟨?_, ?_, rfl⟩
  · exact baseQuery_home "AMF" i c h hr
  · simp [registrationQuery, baseQuery, h]

@[req "REQ-29531-5.2.2.2.2-015"]
theorem registrationQuery_requester (i : NfInstanceId) (c : UeContext) :
    (registrationQuery i c).nfId = i := rfl

@[req "REQ-29531-6.1.3.2.3.1-005" "REQ-29531-5.2.2.2.3-001" "REQ-29531-5.2.2.2.3-002" "REQ-29531-5.2.2.2.3-003"]
theorem pduSessionQuery_shape (t i : String) (c : UeContext) (s : Snssai) (h : Option Snssai)
    (ri : RoamingIndication) (v : Bool) :
    procedureCount (pduSessionQuery t i c s h ri v) = 1 ∧
      (pduSessionQuery t i c s h ri v).pduSession.map (·.sNssai) =
        some (buildPduSession s h ri v).sNssai := ⟨rfl, rfl⟩

@[req "REQ-29531-5.2.2.2.3-004" "REQ-29531-5.2.2.2.3-005" "REQ-29531-5.2.2.2.3-006" "REQ-29531-5.2.2.2.3-007"]
theorem pduSessionQuery_content (t i : String) (c : UeContext) (s h : Snssai) :
    (pduSessionQuery t i c s (some h) .homeRouted false).pduSession =
        some { sNssai := s, roamingIndication := .homeRouted, homeSnssai := some h } ∧
      (pduSessionQuery t i c s (some h) .homeRouted false).nfType = t ∧
      (pduSessionQuery t i c s (some h) .homeRouted false).nfId = i := by
  simp [pduSessionQuery, buildPduSession, baseQuery]

@[req "REQ-29531-5.2.2.2.3-008"]
theorem pduSessionQuery_serving (t i : String) (c : UeContext) (s : Snssai)
    (h : c.towardServing = true) (hr : c.roaming = true) :
    (pduSessionQuery t i c s none .localBreakout false).homePlmnId = some c.homePlmnId ∧
      (pduSessionQuery t i c s none .localBreakout false).tai = some c.tai := by
  simp [pduSessionQuery, baseQuery, h, hr]

@[req "REQ-29531-6.1.3.2.3.1-006" "REQ-29531-5.2.2.2.4-001" "REQ-29531-5.2.2.2.4-002"]
theorem ueCuQuery_shape (i : NfInstanceId) (c : UeContext) :
    procedureCount (ueCuQuery i c) = 1 ∧ (ueCuQuery i c).ueCu = some (buildUeCu c) := ⟨rfl, rfl⟩

@[req "REQ-29531-5.2.2.2.4-003" "REQ-29531-5.2.2.2.4-004" "REQ-29531-5.2.2.2.4-005" "REQ-29531-5.2.2.2.4-006"]
theorem ueCuQuery_content (i : NfInstanceId) (c : UeContext) (h : c.towardServing = true) :
    (ueCuQuery i c).ueCu = some (buildUeCu c) ∧ (buildUeCu c).subscribedNssai = c.subscribed ∧
      (buildUeCu c).ueSupNssrgInd = c.nssrgSupport ∧ (buildUeCu c).rejectedNssaiRa = c.rejectedRa :=
  ⟨rfl, rfl, buildUeCu_nssrg c h, rfl⟩

@[req "REQ-29531-5.2.2.2.4-007" "REQ-29531-5.2.2.2.4-008" "REQ-29531-5.2.2.2.4-009" "REQ-29531-5.2.2.2.4-010"]
theorem ueCuQuery_common (i : NfInstanceId) (c : UeContext) (h : c.towardServing = true)
    (hr : c.roaming = true) :
    (ueCuQuery i c).homePlmnId = some c.homePlmnId ∧ (ueCuQuery i c).tai = some c.tai ∧
      (buildUeCu c).nsagSupported = c.nsagSupport ∧ (ueCuQuery i c).nfType = "AMF" := by
  simp [ueCuQuery, baseQuery, buildUeCu, h, hr]

@[req "REQ-29531-5.2.2.2.4-011"]
theorem ueCuQuery_requester (i : NfInstanceId) (c : UeContext) : (ueCuQuery i c).nfId = i := rfl

@[req "REQ-29531-6.1.3.2.3.1-007" "REQ-29531-6.1.3.2.3.1-008" "REQ-29531-5.2.2.2.5-001" "REQ-29531-5.2.2.2.5-002"]
theorem pdnQuery_shape (i : NfInstanceId) (home : PlmnId) (s : Snssai) (l : List Snssai) :
    procedureCount (pdnQuery i home (s :: l)) = 1 ∧
      (pdnQuery i home (s :: l)).pdnConnection = s :: l := ⟨rfl, rfl⟩

@[req "REQ-29531-5.2.2.2.5-003" "REQ-29531-5.2.2.2.5-004" "REQ-29531-5.2.2.2.5-005" "REQ-29531-5.2.2.2.5-006"]
theorem pdnQuery_content (i : NfInstanceId) (home : PlmnId) (l : List Snssai) :
    (pdnQuery i home l).homePlmnId = some home ∧ (pdnQuery i home l).nfType = "SMF" ∧
      (pdnQuery i home l).nfId = i := ⟨rfl, rfl, rfl⟩

@[req "REQ-29531-6.1.3.2.3.1-009" "REQ-29531-5.2.2.2.6-001" "REQ-29531-5.2.2.2.6-002" "REQ-29531-5.2.2.2.6-003"]
theorem otherPurposeQuery_shape (i : NfInstanceId) (s : Snssai) (l : List Snssai) :
    procedureCount (otherPurposeQuery i (s :: l)) = 1 ∧
      (otherPurposeQuery i (s :: l)).otherPurpose = s :: l := ⟨rfl, rfl⟩

@[req "REQ-29531-5.2.2.2.6-004" "REQ-29531-5.2.2.2.6-005" "REQ-29531-5.2.2.2.6-006"]
theorem otherPurposeQuery_content (i : NfInstanceId) (l : List Snssai) :
    (otherPurposeQuery i l).nfType = "NWDAF" ∧ (otherPurposeQuery i l).nfId = i := ⟨rfl, rfl⟩

/-- The single URI variable of `/network-slice-information`. -/
@[req "REQ-29531-6.1.3.2.2-001"]
def selectionResource : String × List String :=
  ("/network-slice-information", ["apiRoot"])

/-- GET with the query parameters of Table 6.1.3.2.3.1-1 and the responses of
Table 6.1.3.2.3.1-3. -/
@[req "REQ-29531-6.1.3.2.3.1-001"]
def selectionSuccessStatus : List Nat := [200]

/-- The causes of the 403 response are `SNSSAI_NOT_SUPPORTED` and
`NOT_AUTHORIZED`. -/
@[req "REQ-29531-6.1.3.2.3.1-015" "REQ-29531-6.1.3.2.3.1-016"]
theorem forbidden_causes :
    selectionCauseOk 403 "SNSSAI_NOT_SUPPORTED" = true ∧
      selectionCauseOk 403 "NOT_AUTHORIZED" = true := by decide

/-- An NF Service Consumer and an NSSF supporting a feature handle the matching
behaviour: Target NSSAI, PDN connection and other-purpose retrieval. -/
@[req "REQ-29531-6.1.8-005" "REQ-29531-6.1.8-006" "REQ-29531-6.1.8-007"]
def featureHandles : SelFeature → Procedure → Bool
  | .targetNssai, p => p == .registration || p == .ueCu
  | .rsipce, p => p == .pdnConnection
  | .siop, p => p == .otherPurpose
  | .es3xx, _ => true

end FiveGLean.TS29531
