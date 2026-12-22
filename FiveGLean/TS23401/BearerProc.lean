/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23401.RateControl

/-!
# TS 23.401 clauses 5.4.1 to 5.4.5 and 5.4.8: bearer activation, modification, deactivation

Computable decisions of the MME, P-GW and UE in the dedicated bearer activation,
bearer modification, HSS initiated QoS modification, bearer deactivation and UE
requested bearer resource modification procedures.
-/

namespace FiveGLean.TS23401

open FiveGLean.Spec

/-! ## Common elements of the PCC driven procedures -/

/-- Access technology of the UE. -/
inductive RatType where
  | wbEutran | nbIot | utran | geran
  deriving DecidableEq, Repr

/-- Dedicated bearer activation is not used over NB-IoT. -/
@[req "REQ-23401-5.4.1-001"]
def dedicatedActivationAllowed (r : RatType) : Bool := r != .nbIot

/-- PCC decision provision: what the P-GW is asked to report to the PCRF. -/
structure PccDecision where
  reportUli : Bool := false
  reportTimeZone : Bool := false
  qos : Option BearerQos := none
  deriving DecidableEq, Repr

/-- The information the P-GW must provide to the PCRF for a decision. -/
@[req "REQ-23401-5.4.1-002" "REQ-23401-5.4.2.1-001" "REQ-23401-5.4.3-002"
  "REQ-23401-5.4.4.1-002"]
def pcrfReportFields (d : PccDecision) : List String :=
  (if d.reportUli then ["ULI"] else []) ++ (if d.reportTimeZone then ["TimeZone"] else [])

/-- The same indication for the UE requested bearer resource modification. -/
@[req "REQ-23401-5.4.5-013"]
def pcrfReportFieldsUeRequested := pcrfReportFields

/-- Without dynamic PCC the P-GW may use a local QoS policy instead of a PCRF decision. -/
@[req "REQ-23401-5.4.1-003" "REQ-23401-5.4.2.1-002" "REQ-23401-5.4.3-003"
  "REQ-23401-5.4.4.1-003"]
def qosSource (dynamicPcc : Bool) (pcrf local_ : Option BearerQos) : Option BearerQos :=
  if dynamicPcc then pcrf else local_

/-- A requested change of authorised QoS, or of the service data flows of a bearer. -/
inductive PolicyOutcome where
  | noChange
  | qosChanged (q : BearerQos)
  | aggregate (sdf : Nat)
  | remove (sdf : Nat)
  deriving DecidableEq, Repr

/-- The P-GW uses the QoS policy to determine that the authorised QoS of a flow changed
or that a flow is aggregated to or removed from an active bearer. -/
@[req "REQ-23401-5.4.2.1-003" "REQ-23401-5.4.3-004"]
def evaluatePolicy (bearerSdfs : List Nat) (current : BearerQos) (sdfs : List Nat)
    (authorised : BearerQos) : PolicyOutcome :=
  match sdfs.find? (! bearerSdfs.contains ·), bearerSdfs.find? (! sdfs.contains ·) with
  | some s, _ => .aggregate s
  | none, some s => .remove s
  | none, none => if current = authorised then .noChange else .qosChanged authorised

theorem evaluatePolicy_noChange (l : List Nat) (q : BearerQos) :
    evaluatePolicy l q l q = .noChange := by
  have h : l.find? (! l.contains ·) = none := by
    rw [List.find?_eq_none]; intro x hx; simp [hx]
  simp only [evaluatePolicy, h, ↓reduceIte]

/-- Maximum Packet Loss Rate, only for QCI 1 bearers. -/
@[req "REQ-23401-5.4.1-005" "REQ-23401-5.4.2.1-004"]
def maxPacketLossRate (q : BearerQos) (configured : Option (Nat × Nat)) : Option (Nat × Nat) :=
  if q.qci = 1 then configured else none

/-- Protocol Configuration Options pass through MME and S-GW unchanged. -/
@[req "REQ-23401-5.4.1-004" "REQ-23401-5.4.5-010"]
def relayPco (pco : List UInt8) : List UInt8 := pco

/-- How the remaining steps of a network triggered change are executed. -/
inductive Execution where
  | combinedServiceRequest
  | standalone
  | skipServiceRequest
  deriving DecidableEq, Repr

/-- For an idle UE the radio steps are combined with or run alongside the network
triggered service request. -/
@[req "REQ-23401-5.4.1-006" "REQ-23401-5.4.2.1-005" "REQ-23401-5.4.3-006"]
def executeRadioSteps (combine : Bool) : Execution :=
  if combine then .combinedServiceRequest else .standalone

/-- An ARP only change for an idle UE skips the network triggered service request. -/
@[req "REQ-23401-5.4.2.1-006"]
def modifyIdle (old new : BearerQos) (combine : Bool) : Execution :=
  if { old with arp := new.arp } = new then .skipServiceRequest else executeRadioSteps combine

theorem modifyIdle_arp_only (q : BearerQos) (a : Arp) (c : Bool) :
    modifyIdle q { q with arp := a } c = .skipServiceRequest := by simp [modifyIdle]

/-- A Packet Flow Id is sent only if the UE supports BSS packet flow procedures. -/
@[req "REQ-23401-5.4.1-007" "REQ-23401-5.4.2.1-007"]
def packetFlowId (ueSupportsBssPfc : Bool) (pfi : Option Nat) : Option Nat :=
  if ueSupportsBssPfc then pfi else none

theorem packetFlowId_none (p : Option Nat) : packetFlowId false p = none := rfl

/-- The MME may tell the eNodeB whether the PDN connection may be offloaded to WLAN. -/
@[req "REQ-23401-5.4.1-008" "REQ-23401-5.4.2.1-009" "REQ-23401-5.4.3-009"]
def wlanOffloadIndication (mmeSends : Bool) (offloadAllowed : Bool) : Option Bool :=
  if mmeSends then some offloadAllowed else none

/-- On deactivation, the indication is sent only if the PDN connection remains. -/
@[req "REQ-23401-5.4.4.1-008"]
def wlanOffloadOnDeactivation (released sends allowed : Bool) : Option Bool :=
  if released then none else wlanOffloadIndication sends allowed

/-! ## UE behaviour -/

/-- GERAN/UTRAN parameters delivered in a Session Management Request. -/
structure LegacySmParams where
  qosNegotiated : Nat
  radioPriority : Nat
  packetFlowId : Option Nat
  ti : Option Nat
  deriving DecidableEq, Repr

/-- UE store of the legacy parameters and of the EPS QoS per bearer. -/
structure UeBearerStore where
  legacy : List (Nat × LegacySmParams) := []
  epsQos : List (Nat × BearerQos) := []

/-- The UE stores the GERAN/UTRAN parameters for later use. -/
@[req "REQ-23401-5.4.1-009" "REQ-23401-5.4.2.1-010"]
def ueStoreLegacy (s : UeBearerStore) (ebi : Nat) (p : LegacySmParams) : UeBearerStore :=
  { s with legacy := (ebi, p) :: s.legacy.filter (·.1 != ebi) }

theorem ueStoreLegacy_lookup (s : UeBearerStore) (e : Nat) (p : LegacySmParams) :
    (ueStoreLegacy s e p).legacy.lookup e = some p := by simp [ueStoreLegacy]

/-- The UE may hand the EPS bearer QoS to the application owning the traffic flow. -/
@[req "REQ-23401-5.4.1-010" "REQ-23401-5.4.2.1-011"]
def qosToApplication (s : UeBearerStore) (ebi : Nat) : Option BearerQos := s.epsQos.lookup ebi

/-- The answer of the UE to an RRC reconfiguration depends on radio configurability
only, never on the EPS bearer QoS of the Session Management Request. -/
@[req "REQ-23401-5.4.1-011" "REQ-23401-5.4.2.1-012"]
def ueAcceptReconfiguration (radioConfigOk : Bool) (_smQos : BearerQos) : Bool := radioConfigOk

theorem ueAccept_qos_independent (r : Bool) (q q' : BearerQos) :
    ueAcceptReconfiguration r q = ueAcceptReconfiguration r q' := rfl

/-- The MME accepts the eNodeB response and the Session Management Response in either
order: the procedure completes once both have arrived. -/
structure MmeWait where
  radioDone : Bool := false
  nasDone : Bool := false
  deriving DecidableEq, Repr

/-- Responses of the radio and NAS legs. -/
inductive MmeResponse where
  | radioBearerResponse | sessionManagementResponse
  deriving DecidableEq, Repr

/-- Accumulate a response. -/
@[req "REQ-23401-5.4.1-012" "REQ-23401-5.4.2.1-014"]
def mmeReceive (w : MmeWait) : MmeResponse → MmeWait
  | .radioBearerResponse => { w with radioDone := true }
  | .sessionManagementResponse => { w with nasDone := true }

theorem mmeReceive_commutes (w : MmeWait) (a b : MmeResponse) :
    mmeReceive (mmeReceive w a) b = mmeReceive (mmeReceive w b) a := by
  cases a <;> cases b <;> rfl

/-- Temporary Identifier used in Next update. -/
inductive Tin where
  | guti | ptmsi | ratRelatedTmsi
  deriving DecidableEq, Repr

/-- When a bearer established before ISR activation is modified, the UE sets the TIN
to "GUTI" (which deactivates ISR). -/
@[req "REQ-23401-5.4.2.1-013" "REQ-23401-5.4.3-010"]
def tinAfterModify (tin : Tin) (establishedBeforeIsr : Bool) : Tin :=
  if establishedBeforeIsr then .guti else tin

/-! ## UE-AMBR and HSS initiated subscribed QoS modification (clause 5.4.2.2) -/

/-- If the APN-AMBR changed, the MME may recompute the UE-AMBR (clause 4.7.3). -/
@[req "REQ-23401-5.4.2.1-008" "REQ-23401-5.4.3-008"]
def refreshUeAmbr (mmeUpdates : Bool) (old subscribed : Nat) (apns : List Nat) : Nat :=
  if mmeUpdates then ueAmbr subscribed apns else old

/-- If only the subscribed UE-AMBR changed, the MME computes the new UE-AMBR and may
signal it in an S1AP UE Context Modification. -/
@[req "REQ-23401-5.4.2.2-001"]
def onSubscribedUeAmbr (subscribed : Nat) (apns : List Nat) (current : Nat) (signal : Bool) :
    Option Nat :=
  let v := ueAmbr subscribed apns
  if signal && v != current then some v else none

/-- The PCRF may replace the APN-AMBR and the QCI/ARP of the default bearer in its
answer. -/
@[req "REQ-23401-5.4.2.2-002"]
def applyPcrfAnswer (ambr : Nat) (dflt : BearerQos) (newAmbr : Option Nat)
    (newQciArp : Option (Nat × Arp)) : Nat × BearerQos :=
  (newAmbr.getD ambr,
    match newQciArp with
    | some (q, a) => { dflt with qci := q, arp := a }
    | none => dflt)

/-- When the subscribed ARP changes, the P-GW moves every dedicated bearer that had the
old value, unless the PCRF decides otherwise. -/
@[req "REQ-23401-5.4.2.2-003"]
def rearpDedicated {π : Type} (old new : Arp) (pcrfKeeps : Nat → Bool)
    (bs : List (EpsBearer π)) : List (EpsBearer π) :=
  bs.map fun b =>
    if !b.isDefault && b.qos.arp == old && !pcrfKeeps b.ebi then
      { b with qos := { b.qos with arp := new } }
    else b

/-! ## Bearer modification without QoS change (clause 5.4.3) -/

/-- The modification may be triggered by a change of APN-AMBR from the PCRF or P-GW. -/
@[req "REQ-23401-5.4.3-001"]
def noQosModTriggered (oldAmbr newAmbr : Nat) : Bool := oldAmbr != newAmbr

/-- A UE triggered modification carrying a PS Data Off status is answered with the
support indication in the Update Bearer Request. -/
@[req "REQ-23401-5.4.3-005"]
def psDataOffSupportInUpdate (triggeredByUe : Bool) (statusInCommand : Option Bool)
    (supported : Bool) : Option Bool :=
  if triggeredByUe && statusInCommand.isSome then some supported else none

/-- The radio and NAS steps are skipped when PCO and TFT are absent and the APN-AMBR
is unchanged. -/
@[req "REQ-23401-5.4.3-007"]
def skipNasSteps (pco tft : Option (List UInt8)) (ambrChanged : Bool) : Bool :=
  pco.isNone && tft.isNone && !ambrChanged

/-! ## Bearer deactivation (clause 5.4.4) -/

/-- APN Rate Control status forwarded on release of the last bearer of the last PDN
connection of an APN. -/
@[req "REQ-23401-5.4.4.1-001"]
def forwardRateStatus (lastBearerLastPdnOfApn : Bool) (s : Option ApnRateStatus) :
    Option ApnRateStatus := if lastBearerLastPdnOfApn then s else none

/-- Delete Bearer Request. -/
structure DeleteBearerRequest where
  ebis : List Nat
  allBearersOfPdn : Bool := false
  deriving DecidableEq, Repr

/-- The request may announce that all bearers of the PDN connection are released. -/
@[req "REQ-23401-5.4.4.1-004" "REQ-23401-5.4.4.1-005" "REQ-23401-5.4.4.1-006"]
def mkDeleteBearer (pdnBearers release : List Nat) : DeleteBearerRequest :=
  { ebis := release, allBearersOfPdn := pdnBearers.all (release.contains ·) }

/-- The set of bearers released at the receiver: all of the PDN connection when the
indication is set. -/
def releasedBy (pdnBearers : List Nat) (m : DeleteBearerRequest) : List Nat :=
  if m.allBearersOfPdn then pdnBearers else m.ebis

/-- State of the MME relevant to deactivation. -/
structure MmeUeState where
  registered : Bool := true
  isrActive : Bool := false
  pdnConnections : List (List Nat) := []
  attachWithoutPdn : Bool := false
  emergencyOrRlos : Bool := false
  deriving DecidableEq, Repr

/-- Effects of releasing a whole PDN connection. -/
inductive DeactivationEffect where
  | isrDeactivated | deregistered | s1ReleaseCommand | mayDetach
  deriving DecidableEq, Repr

/-- Remove bearers and derive the effects: ISR is dropped when the last PDN connection
goes, a UE that cannot stay attached without PDN becomes EMM-DEREGISTERED and the S1
connection is released; an emergency or RLOS UE with no bearer may be detached. -/
@[req "REQ-23401-5.4.4.1-007" "REQ-23401-5.4.4.1-015" "REQ-23401-5.4.4.1-016"]
def mmeDeleteBearers (s : MmeUeState) (ebis : List Nat) :
    MmeUeState × List DeactivationEffect :=
  let pdns := (s.pdnConnections.map (·.filter (! ebis.contains ·))).filter (!·.isEmpty)
  if pdns.isEmpty && !s.pdnConnections.isEmpty then
    let isr := if s.isrActive then [DeactivationEffect.isrDeactivated] else []
    if s.emergencyOrRlos then
      ({ s with pdnConnections := [], isrActive := false }, isr ++ [.mayDetach])
    else if !s.attachWithoutPdn then
      ({ s with pdnConnections := [], isrActive := false, registered := false },
        isr ++ [.deregistered, .s1ReleaseCommand])
    else ({ s with pdnConnections := [], isrActive := false }, isr)
  else ({ s with pdnConnections := pdns }, [])

theorem mmeDeleteBearers_no_isr_after_last (s : MmeUeState) (ebis : List Nat)
    (h : (mmeDeleteBearers s ebis).1.pdnConnections = []) (h' : s.pdnConnections ≠ []) :
    (mmeDeleteBearers s ebis).1.isrActive = false := by
  unfold mmeDeleteBearers at h ⊢
  grind

/-- The MME accepts the NAS answers to a Delete Bearer Request in any order with respect
to a Detach Request. -/
inductive DeleteResponse where
  | smResponse | enbResponse | detachRequest
  deriving DecidableEq, Repr

/-- Collect answers. -/
@[req "REQ-23401-5.4.4.1-009"]
def collectDeleteResponses (seen : List DeleteResponse) (r : DeleteResponse) :
    List DeleteResponse := if seen.contains r then seen else r :: seen

/-- Location reported with NAS answers: the PSCell ID is added under dual connectivity. -/
structure UplinkLocation where
  ecgi : Nat
  psCellId : Option Nat
  deriving DecidableEq, Repr

/-- The eNodeB includes the PSCell ID in the uplink NAS transport under dual
connectivity. -/
@[req "REQ-23401-5.4.4.1-010"]
def uplinkNasLocation (ecgi : Nat) (dcPsCell : Option Nat) : UplinkLocation := ⟨ecgi, dcPsCell⟩

/-- Data the MME forwards in the Delete Bearer Response. -/
structure DeleteBearerResponse where
  secondaryRatUsage : Option Nat
  psCellId : Option Nat
  ranNasCause : Option Nat
  deriving DecidableEq, Repr

/-- The MME forwards Secondary RAT usage data and the PSCell ID received from the
eNodeB, and the RAN/NAS cause of a radio link failure release still deferred. -/
@[req "REQ-23401-5.4.4.1-011" "REQ-23401-5.4.4.1-012" "REQ-23401-5.4.4.1-013"]
def mkDeleteBearerResponse (usage psCell : Option Nat) (releasedForRlf : Option Nat) :
    DeleteBearerResponse := ⟨usage, psCell, releasedForRlf⟩

/-- The P-GW passes an available RAN/NAS release cause on to the PCRF. -/
@[req "REQ-23401-5.4.4.1-014"]
def pgwCauseToPcrf (r : DeleteBearerResponse) : Option Nat := r.ranNasCause

/-! ## eNodeB initiated bearer release (clause 5.4.4.2) -/

/-- Local radio reasons for the eNodeB to release radio bearers. -/
inductive LocalReleaseReason where
  | resourceLimitation | radioConditions | error
  deriving DecidableEq, Repr

/-- GBR bearers may be released for local reasons; Non-GBR bearers only on errors. -/
@[req "REQ-23401-5.4.4.2-001"]
def enbMayRelease (q : BearerQos) (r : LocalReleaseReason) : Bool :=
  q.gbr.isSome || r == .error

/-- Messages that can indicate the release of a bearer to the MME. -/
inductive ReleaseCarrier where
  | bearerReleaseRequest | initialContextSetupComplete | handoverRequestAck
  | ueContextResponse | pathSwitchRequest
  deriving DecidableEq, Repr

/-- Released bearers are reported in one of these messages. -/
@[req "REQ-23401-5.4.4.2-002"]
def releaseIndications (c : ReleaseCarrier) (released : List Nat) :
    ReleaseCarrier × List Nat := (c, released)

/-- The MME forwards usage data and PSCell ID of the release indication. -/
@[req "REQ-23401-5.4.4.2-003" "REQ-23401-5.4.4.2-004"]
def mmeForwardRelease (usage psCell : Option Nat) : DeleteBearerResponse :=
  mkDeleteBearerResponse usage psCell none

/-! ## UE requested bearer resource modification (clause 5.4.5) -/

/-- The procedure is also usable for other purposes such as header compression
re-negotiation. -/
inductive UeModPurpose where
  | trafficFlows | headerCompression
  deriving DecidableEq, Repr

/-- UE support for the procedure depends on what it needs it for. -/
@[req "REQ-23401-5.4.5-001"]
def ueNeedsProcedure (needsFlows cpCiotHc : Bool) : List UeModPurpose :=
  (if needsFlows then [.trafficFlows] else []) ++ (if cpCiotHc then [.headerCompression] else [])

/-- A UE supporting 15 EPS bearers must not ask for a ninth bearer without network
support, or after cause #65. -/
@[req "REQ-23401-5.4.5-002"]
def ueMayRequestNewBearer (established : Nat) (networkFifteen cause65 : Bool) : Bool :=
  established < 8 || (networkFifteen && !cause65)

theorem ue_ninth_needs_support (c : Bool) : ueMayRequestNewBearer 8 false c = false := by
  cases c <;> rfl

/-- Header compression re-negotiation stays in the MME. -/
@[req "REQ-23401-5.4.5-003"]
def mmeForwardsBearerCommand (p : UeModPurpose) : Bool := p == .trafficFlows

/-- Operation of a Traffic Aggregate Description. -/
inductive TadOp where
  | add (linkTo : Option Nat) (ulFilters dlFilters : Nat)
  | changeGbr (filterIds : List Nat)
  | changeFilters (filterIds : List Nat) (newInfo : Nat)
  | remove (filterIds : List Nat)
  deriving DecidableEq, Repr

/-- Well-formedness of a TAD operation as built by the UE. -/
def TadOp.wf : TadOp → Bool
  | .add (some _) _ _ => true
  | .add none ul _ => 0 < ul
  | .changeGbr ids => !ids.isEmpty
  | .changeFilters ids _ => !ids.isEmpty
  | .remove ids => !ids.isEmpty

/-- Adding flows: linking names an existing filter; otherwise at least one UL filter is
mandatory; a downlink only addition gets an UL filter that disallows useful packets. -/
@[req "REQ-23401-5.4.5-004" "REQ-23401-5.4.5-005" "REQ-23401-5.4.5-006"]
def ueBuildAdd (link : Option Nat) (ul dl : Nat) : TadOp :=
  match link with
  | some l => .add (some l) ul dl
  | none => .add none (if ul = 0 then 1 else ul) dl

theorem ueBuildAdd_wf (l : Option Nat) (u d : Nat) : (ueBuildAdd l u d).wf = true := by
  cases l <;> simp [ueBuildAdd, TadOp.wf]; split <;> omega

/-- A GBR or filter change names the existing filters it applies to. -/
@[req "REQ-23401-5.4.5-007" "REQ-23401-5.4.5-008"]
def ueBuildChange (ids : List Nat) (newInfo : Option Nat) : Option TadOp :=
  if ids.isEmpty then none
  else some (match newInfo with
    | some n => .changeFilters ids n
    | none => .changeGbr ids)

theorem ueBuildChange_wf (ids : List Nat) (n : Option Nat) (t : TadOp)
    (h : ueBuildChange ids n = some t) : t.wf = true := by
  unfold ueBuildChange at h
  split at h
  · cases h
  · rename_i hne
    cases n <;> simp at h <;> subst h <;> simpa [TadOp.wf] using hne

/-- The UE picks a PTI not used recently. -/
@[req "REQ-23401-5.4.5-009"]
def freshPti (recent : List Nat) : Option Nat :=
  ((List.range 254).map (· + 1)).find? (! recent.contains ·)

theorem freshPti_fresh (recent : List Nat) (p : Nat) (h : freshPti recent = some p) :
    recent.contains p = false := by
  have := List.find?_some h
  simpa using this

/-- When the P-GW supports PS Data Off, the UE reports whether it is activated. -/
@[req "REQ-23401-5.4.5-011"]
def uePsDataOff (pgwSupports activated : Bool) : Option Bool :=
  if pgwSupports then some activated else none

/-- The P-GW applies a local policy or asks the PCRF. -/
@[req "REQ-23401-5.4.5-012"]
def pgwDecide (askPcrf : Bool) (local_ pcrf : Option BearerQos) : Option BearerQos :=
  qosSource askPcrf pcrf local_

/-- A change of PS Data Off status is reported to online and offline charging. -/
@[req "REQ-23401-5.4.5-014"]
def chargingEvent (previous current : Bool) : Option Bool :=
  if previous = current then none else some current

/-- PCC rules for downlink traffic while PS Data Off is activated. -/
@[req "REQ-23401-5.4.5-015"]
def downlinkRules (psDataOff : Bool) (normal offRules : List Nat) : List Nat :=
  if psDataOff then offRules else normal

/-- The P-GW never changes the QoS requested by the UE: it accepts it as is or
rejects the request. -/
@[req "REQ-23401-5.4.5-016"]
def pgwUeQos (authorised : BearerQos → Bool) (requested : BearerQos) : Option BearerQos :=
  if authorised requested then some requested else none

theorem pgwUeQos_unchanged (a : BearerQos → Bool) (q r : BearerQos)
    (h : pgwUeQos a q = some r) : r = q := by
  unfold pgwUeQos at h
  split at h <;> simp_all

/-- A dedicated bearer TFT with only downlink filters gets an uplink filter that
disallows useful packets. -/
@[req "REQ-23401-5.4.5-017"]
def completeTft (isDedicated : Bool) (ul dl : Nat) : Nat × Nat :=
  if isDedicated && ul == 0 && 0 < dl then (1, dl) else (ul, dl)

theorem completeTft_has_ul (ul dl : Nat) (h : 0 < dl) : 0 < (completeTft true ul dl).1 := by
  by_cases hu : ul = 0 <;> simp [completeTft, hu, h]
  omega

/-- A request that cannot be granted, or whose TFT fails validation, is answered with a
Bearer Resource Failure Indication that reaches the UE. -/
@[req "REQ-23401-5.4.5-018"]
def bearerResourceAnswer (qosGranted tftValid : Bool) (cause : Nat) : Option Nat :=
  if qosGranted && tftValid then none else some cause

/-! ## Location change and CSG (clause 5.4.8) -/

/-- The eNodeB may act when the CSG membership returned by the MME differs from the one
reported by the UE. -/
@[req "REQ-23401-5.4.8-001"]
def csgMismatch (reportedByUe fromMme : Bool) : Bool := reportedByUe != fromMme

#guard ueMayRequestNewBearer 7 false true
#guard completeTft true 0 2 = (1, 2)
#guard (mmeDeleteBearers { pdnConnections := [[5]], isrActive := true } [5]).2
  = [.isrDeactivated, .deregistered, .s1ReleaseCommand]

end FiveGLean.TS23401
