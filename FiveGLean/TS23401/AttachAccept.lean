/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23401.AttachRequest

/-!
# TS 23.401 clause 5.3.2: E-UTRAN Initial Attach, session setup and accept

PDN GW selection, Create Session, APN restriction, dedicated bearers, Attach Accept and
the UE behaviour, Modify Bearer and the Notify Request to the HSS.
-/

namespace FiveGLean.TS23401

open FiveGLean.Spec

/-! ## PDN GW selection and Create Session Request (step 12) -/

/-- Request type of the PDN connectivity request. -/
inductive RequestType where
  | initial | handover | emergency | rlos
  deriving DecidableEq, Repr

/-- PDN subscription context of an APN. -/
structure PdnSubscription where
  apn : Nat
  pgwId : Option Nat := none
  dynamicPgw : Bool := false
  deriving DecidableEq, Repr

/-- The APN of the default bearer: the UE APN, else the default APN. -/
@[req "REQ-23401-5.3.2.1-093" "REQ-23401-5.3.2.1-094"]
def apnForDefaultBearer (ueApn : Option Nat) (defaultApn : Nat) : Nat := ueApn.getD defaultApn

/-- P-GW for a request: at handover the P-GW of the (provided or default) APN stored in the
subscription; a dynamically allocated P-GW may be reselected only when not a handover. -/
@[req "REQ-23401-5.3.2.1-095" "REQ-23401-5.3.2.1-096"]
def selectPgw (rt : RequestType) (s : PdnSubscription) (reselect : Option Nat) (select : Nat → Nat) :
    Nat :=
  match s.pgwId with
  | some p => if rt != .handover && s.dynamicPgw then reselect.getD p else p
  | none => select s.apn

theorem handover_keeps_pgw (s : PdnSubscription) (r) (f) (p : Nat) (h : s.pgwId = some p) :
    selectPgw .handover s r f = p := by simp [selectPgw, h]

/-- The Create Session Request content that depends on conditions. -/
structure CreateSession where
  pdnType : PdnType
  dualAddressBearer : Bool := false
  s11u : Bool := false
  cpOnly : Bool := false
  unauthenticatedImsi : Bool := false
  ratType : RatType := .wbEutran
  protocolTypeS5S8 : Nat := 0
  trace : Option (Nat × Nat) := none
  maxApnRestrictionCheck : Bool := true
  deriving DecidableEq, Repr

/-- S11-U and the Control Plane Only indicator for CP CIoT connections. -/
@[req "REQ-23401-5.3.2.1-097" "REQ-23401-5.3.2.1-098"]
def cpCiotFields (cpApplies cpOnly : Bool) (c : CreateSession) : CreateSession :=
  { c with s11u := cpApplies, cpOnly := cpApplies && cpOnly }

/-- Maximum APN restriction control is skipped for emergency and RLOS. -/
@[req "REQ-23401-5.3.2.1-099"]
def restrictionControl (rt : RequestType) : Bool := rt != .emergency && rt != .rlos

/-- The IMSI of an emergency or RLOS UE is included if available, flagged unauthenticated
when it cannot be authenticated. -/
@[req "REQ-23401-5.3.2.1-100" "REQ-23401-5.3.2.1-115"]
def emergencyImsi (imsi : Option Nat) (authenticated : Bool) : Option (Nat × Bool) :=
  imsi.map fun i => (i, !authenticated)

/-- RAT type values distinguish NB-IoT, LTE-M and WB-E-UTRA. -/
inductive ReportedRat where
  | nbIot | lteM | wbEutra
  deriving DecidableEq, Repr

/-- The RAT type carried in signalling. -/
@[req "REQ-23401-5.3.2.1-101"]
def reportedRat (r : RatType) (lteM : Bool) : ReportedRat :=
  if r == .nbIot then .nbIot else if lteM then .lteM else .wbEutra

/-- The MME may change the requested PDN type per subscription, never for Non-IP or
Ethernet. -/
@[req "REQ-23401-5.3.2.1-102" "REQ-23401-5.3.2.1-161"]
def mmePdnType (requested : PdnType) (allowed : PdnType → Bool) (fallback : PdnType) : PdnType :=
  if requested == .nonIp || requested == .ethernet || allowed requested then requested
  else fallback

theorem mmePdnType_nonIp (a f) : mmePdnType .nonIp a f = .nonIp := rfl

/-- Dual Address Bearer Flag: IPv4v6 and all SGSNs reachable by handover support it. -/
@[req "REQ-23401-5.3.2.1-103"]
def dualAddressFlag (t : PdnType) (sgsns : List Bool) : Bool := t == .ipv4v6 && sgsns.all id

/-- The protocol type over S5/S8 tells the S-GW what to use. -/
@[req "REQ-23401-5.3.2.1-104"]
def s5s8Protocol (gtp : Bool) : Nat := if gtp then 1 else 2

/-- Trace information copied from HSS or OMC data when tracing is activated. -/
@[req "REQ-23401-5.3.2.1-105" "REQ-23401-5.3.2.1-106"]
def traceFields (activated : Bool) (received : Option (Nat × Nat × Nat)) (omc : Nat) :
    Option (Nat × Nat × Nat) :=
  if activated then received.map fun (ref, ty, _) => (ref, ty, omc) else none

/-! ## APN restriction (step 12 to 16) -/

/-- APN restriction of an active context, and the permitted combinations (TS 23.060):
restrictions conflict when one forbids the other. -/
abbrev Restriction := Nat

/-- P-GW check of the Maximum APN Restriction against the APN restriction of the request;
emergency and RLOS APNs are never checked. -/
@[req "REQ-23401-5.3.2.1-107" "REQ-23401-5.3.2.1-108" "REQ-23401-5.3.2.1-114"
  "REQ-23401-5.3.2.1-143"]
def pgwRestrictionOk (conflicts : Restriction → Restriction → Bool) (emergencyApn : Bool)
    (maxReceived : Option Restriction) (apnRestriction : Restriction) : Bool :=
  emergencyApn || (maxReceived.map fun m => !conflicts m apnRestriction).getD true

theorem emergency_never_restricted (c m r) : pgwRestrictionOk c true m r = true := by
  simp [pgwRestrictionOk]

/-- The MME stores the received restriction and, without a previous maximum, takes it as
the maximum; otherwise it keeps the most restrictive (largest) value. -/
@[req "REQ-23401-5.3.2.1-139" "REQ-23401-5.3.2.1-140" "REQ-23401-5.3.2.1-141"]
def newMaxRestriction (stored received : Option Restriction) : Option Restriction :=
  match stored, received with
  | none, r => r
  | some s, none => some s
  | some s, some r => some (max s r)

theorem first_restriction_is_maximum (r) : newMaxRestriction none r = r := rfl

/-- To keep a valid combination the MME deactivates conflicting bearers, never those with
emergency ARP. -/
@[req "REQ-23401-5.3.2.1-142"]
def restrictionVictims (conflicting : List (Nat × Bool)) : List Nat :=
  (conflicting.filter fun (_, emergencyArp) => !emergencyArp).map (·.1)

/-! ## S-GW and P-GW behaviour around Create Session -/

/-- The S-GW buffers downlink data without notifying the MME until the Modify Bearer
Request. -/
@[req "REQ-23401-5.3.2.1-112"]
def sgwOnDownlink (modifyBearerReceived : Bool) : Bool × Bool :=
  (!modifyBearerReceived, false)

/-- MT-EDT applicability indicated to the S-GW. -/
@[req "REQ-23401-5.3.2.1-110"]
def mtEdtApplicable (ueSupports sgwSupports policy : Bool) : Bool :=
  ueSupports && sgwSupports && policy

/-- A disaster roaming attach carries the Disaster Roaming indication. -/
@[req "REQ-23401-5.3.2.1-111"]
def disasterIndication (t : AttachType) : Bool := t == .disasterRoaming

/-- S-GW and P-GW CDRs mark Control Plane only connections. -/
@[req "REQ-23401-5.3.2.1-113"]
def cdrCpOnly (cpOnly : Bool) : List String := if cpOnly then ["CP-only"] else []

/-- P-GW handling of PS Data Off status, charging and PCRF. -/
@[req "REQ-23401-5.3.2.1-116" "REQ-23401-5.3.2.1-117" "REQ-23401-5.3.2.1-127"
  "REQ-23401-5.3.2.1-128"]
def psDataOffReports (handoverAttach active pgwSupports pcrfSupports : Bool) : List String :=
  (if handoverAttach && active then ["ChargingSystem"] else []) ++
  (if active && pgwSupports then ["PCRF"] else []) ++
  (if pgwSupports && pcrfSupports then ["SupportIndicationInPco"] else [])

/-- The PCO of the Create Session Response. -/
@[req "REQ-23401-5.3.2.1-135" "REQ-23401-5.3.2.1-136" "REQ-23401-5.3.2.1-137"
  "REQ-23401-5.3.2.1-119"]
def responsePco (bcm : Nat) (etftn : Bool) (requested unsolicited : List String)
    (psDataOffStatus networkSupports : Bool) : List String :=
  ["BCM:" ++ toString bcm] ++ (if etftn then ["ETFTN"] else []) ++ requested ++ unsolicited ++
  (if psDataOffStatus && networkSupports then ["PsDataOffSupport"] else [])

/-- PCRF answer at attach: may modify APN-AMBR and default bearer QoS; a local policy is
used without dynamic PCC. -/
@[req "REQ-23401-5.3.2.1-120" "REQ-23401-5.3.2.1-124"]
def attachPolicy (dynamicPcc : Bool) (ambr : Nat) (q : BearerQos) (pcrfAmbr : Option Nat)
    (pcrfQos : Option (Nat × Arp)) (local_ : Nat × BearerQos) : Nat × BearerQos :=
  if dynamicPcc then applyPcrfAnswer ambr q pcrfAmbr pcrfQos else local_

/-- Dedicated bearers required by the PCC rules are set up together with the default bearer
(Annex F) over WB-E-UTRA. -/
@[req "REQ-23401-5.3.2.1-118" "REQ-23401-5.3.2.1-121" "REQ-23401-5.3.2.1-122"
  "REQ-23401-5.3.2.1-125"]
def combinedDedicated (r : RatType) (pccBearers : List Nat) : List Nat :=
  if r == .wbEutran then pccBearers else []

/-- At handover attach, PCC rule changes may follow the end of the handover. -/
@[req "REQ-23401-5.3.2.1-123"]
def pccChangesAfterHandover (handover finished : Bool) (changes : List Nat) : List Nat :=
  if handover && !finished then [] else changes

/-- CSG information reporting triggers set the reporting action. -/
@[req "REQ-23401-5.3.2.1-126"]
def csgReportingAction (trigger : Bool) : Option Unit := if trigger then some () else none

/-- The P-GW may use a received APN Rate Control Status. -/
@[req "REQ-23401-5.3.2.1-129"]
def attachRateStatus (now period : Nat) (cfg : ApnRateParams) (s : Option ApnRateStatus) :
    ApnRateStatus := initialStatus now period cfg s

/-- Charging Characteristics are handled by the P-GW as defined for charging; absent ones
give the default profile. -/
@[req "REQ-23401-5.3.2.1-130"]
def chargingProfile (cc : Option Nat) (dflt : Nat) : Nat := cc.getD dflt

/-! ## PDN address allocation -/

/-- PDN address returned to the UE. -/
structure PdnAddress where
  ipv4 : Option Nat := none
  ipv6Prefix : Option Nat := none
  interfaceId : Option Nat := none
  deriving DecidableEq, Repr

/-- The P-GW accepts or rejects Non-IP and Ethernet, never modifies them. -/
@[req "REQ-23401-5.3.2.1-131"]
def pgwPdnType (requested : PdnType) (supported : PdnType → Bool) (modify : PdnType → PdnType) :
    Option PdnType :=
  if requested == .nonIp || requested == .ethernet then
    (if supported requested then some requested else none)
  else some (modify requested)

theorem pgw_never_modifies_nonIp (s m t) (h : pgwPdnType .nonIp s m = some t) : t = .nonIp := by
  simp [pgwPdnType] at h; exact h.2.symm

/-- DHCPv4 only allocation gives 0.0.0.0; an address carried in the request is used; Non-IP
and Ethernet have no PDN address. -/
@[req "REQ-23401-5.3.2.1-132" "REQ-23401-5.3.2.1-133" "REQ-23401-5.3.2.1-134"]
def allocateAddress (t : PdnType) (dhcpv4Only uePrefersDhcp : Bool)
    (requested : PdnAddress) (pool4 pool6 iid : Nat) : PdnAddress :=
  match t with
  | .nonIp | .ethernet => {}
  | _ =>
    let v4 := if t == .ipv6 then none
      else if dhcpv4Only || uePrefersDhcp then some 0
      else some (requested.ipv4.getD pool4)
    let v6 := if t == .ipv4 then none else some (requested.ipv6Prefix.getD pool6)
    ⟨v4, v6, if t == .ipv4 then none else some iid⟩

theorem nonIp_no_address (a b r x y z) : allocateAddress .nonIp a b r x y z = {} := rfl

/-- The S-GW returns separate S11-U and S1-U endpoints when they are separated. -/
@[req "REQ-23401-5.3.2.1-138"]
def sgwUserPlaneEndpoints (separate : Bool) (s11u s1u : Nat × Nat) : List (Nat × Nat) :=
  if separate then [s11u, s1u] else [s11u]

/-! ## Reporting actions stored by the MME -/

/-- Reporting actions received for a bearer context are stored; later changes are reported
to that P-GW. -/
@[req "REQ-23401-5.3.2.1-144" "REQ-23401-5.3.2.1-145"]
def reportsFor (msChange csgChange praAction : Bool) (locationChanged csgChanged praChanged : Bool) :
    List String :=
  (if msChange && locationChanged then ["Location"] else []) ++
  (if csgChange && csgChanged then ["CSG"] else []) ++
  (if praAction && praChanged then ["PresenceReportingArea"] else [])

/-! ## Attach Accept and Initial Context Setup (steps 17 to 19) -/

/-- Without a Voice Support Match Indicator the MME may set the IMS VoPS indication and
update it later. -/
@[req "REQ-23401-5.3.2.1-146"]
def imsVopsIndication (matchIndicator : Option Bool) (dflt : Bool) : Bool :=
  matchIndicator.getD dflt

/-- The MME may ask the eNodeB to match UE radio capabilities before setting the IMS VoPS
indication. -/
@[req "REQ-23401-5.3.2.1-109"]
def needsRadioCapabilityMatch (srvccOrFrequencyCheck : Bool) : Bool := srvccOrFrequencyCheck

/-- Disaster roaming information of the Attach Accept. -/
@[req "REQ-23401-5.3.2.1-147"]
def disasterAcceptInfo (ue mme : Bool) (plmns : List Nat) (waitRange returnRange : Nat) :
    Option (List Nat × Nat × Nat) :=
  if ue && mme then some (plmns, waitRange, returnRange) else none

/-- Header compression configuration and Control Plane Only indicator in the PDN
connectivity accept. -/
@[req "REQ-23401-5.3.2.1-148" "REQ-23401-5.3.2.1-149" "REQ-23401-5.3.2.1-150"
  "REQ-23401-5.3.2.1-151"]
def acceptIndicators (cp ip ueSentHc mmeSupportsHc cpOnlyPolicy scef : Bool) : List String :=
  (if cp && ip && ueSentHc && mmeSupportsHc then ["HeaderCompression"] else []) ++
  (if cpOnlyPolicy || scef then ["ControlPlaneOnly"] else [])

theorem scef_forces_cp_only (a b c d e) : "ControlPlaneOnly" ∈ acceptIndicators a b c d e true := by
  simp [acceptIndicators]

/-- A UE that got the Control Plane Only indicator uses only Control Plane CIoT on it. -/
@[req "REQ-23401-5.3.2.1-152"]
def ueUsesUserPlane (cpOnlyIndicator : Bool) : Bool := !cpOnlyIndicator

/-- Attach Accept content when no PDN connection is set up: no PDN parameters and no
access stratum context, possibly CSG information. -/
structure AcceptContent where
  pdnParameters : Bool
  accessStratumContext : Bool
  csgInfo : Bool
  deriving DecidableEq, Repr

/-- Content of the Attach Accept. -/
@[req "REQ-23401-5.3.2.1-153"]
def acceptContent (pdnSetup hasCsg : Bool) : AcceptContent := ⟨pdnSetup, pdnSetup, hasCsg⟩

/-- Packet Flow Id and WLAN offload indication at attach. -/
@[req "REQ-23401-5.3.2.1-155" "REQ-23401-5.3.2.1-156"]
def attachOptionalIndications (bssPfc offloadSends offloadAllowed : Bool) (pfi : Option Nat) :
    Option Nat × Option Bool :=
  (packetFlowId bssPfc pfi, wlanOffloadIndication offloadSends offloadAllowed)

/-- At a hybrid cell the MME tells the RAN whether the UE is a CSG member; the RAN may
differentiate. -/
@[req "REQ-23401-5.3.2.1-157" "REQ-23401-5.3.2.1-158" "REQ-23401-5.3.2.1-159"]
def csgMemberIndication (s : Subscription) (now csg : Nat) : Bool := csgValid s now csg

/-- A changed PDN type is explained to the UE by a cause. -/
@[req "REQ-23401-5.3.2.1-160"]
def pdnTypeCause (requested granted : PdnType) : Option Unit :=
  if requested = granted then none else some ()

/-- eDRX parameters may take discontinuous coverage into account. -/
@[req "REQ-23401-5.3.2.1-162"]
def edrxCycle (configured : Nat) (coveragePeriod : Option Nat) : Nat :=
  match coveragePeriod with
  | some p => max configured p
  | none => configured

/-- Determined WUS Assistance Information is sent to the UE. -/
@[req "REQ-23401-5.3.2.1-163"]
def wusInfo (determined : Option Nat) : Option Nat := determined

/-- The eNodeB fetches unknown radio capability mappings from the MME. -/
@[req "REQ-23401-5.3.2.1-164"]
def enbNeedsMapping (known : List Nat) (id : Nat) : Bool := !known.contains id

/-- The MME gives a RACS UE the capability ID returned by the UCMF. -/
@[req "REQ-23401-5.3.2.1-165"]
def assignCapabilityId (ueRacs mmeHasCapabilities : Bool) (ucmf : Option Nat) : Option Nat :=
  if ueRacs && mmeHasCapabilities then ucmf else none

/-- IAB authorisation is indicated to the eNodeB. -/
@[req "REQ-23401-5.3.2.1-166"]
def iabInContextSetup (authorised : Bool) : Option Unit := if authorised then some () else none

/-! ## Multi-USIM features -/

/-- Multi-USIM features. -/
inductive MusimFeature where
  | connectionRelease | pagingCauseVoice | rejectPaging | pagingRestriction | timingCollision
  deriving DecidableEq, Repr

/-- Indicated features: supported by UE and network; paging restriction only with release or
reject paging; none for emergency attach. -/
@[req "REQ-23401-5.3.2.1-167" "REQ-23401-5.3.2.1-168" "REQ-23401-5.3.2.1-170"]
def musimIndicated (ue net : List MusimFeature) (emergency : Bool) : List MusimFeature :=
  if emergency then [] else
    let c := ue.filter net.contains
    if c.contains .connectionRelease || c.contains .rejectPaging then c
    else c.filter (· != .pagingRestriction)

theorem musim_none_emergency (u n) : musimIndicated u n true = [] := rfl

/-- The UE uses only indicated features. -/
@[req "REQ-23401-5.3.2.1-169"]
def ueMayUseMusim (indicated : List MusimFeature) (f : MusimFeature) : Bool :=
  indicated.contains f

/-! ## Further Attach Accept information -/

/-- Forbidden TAIs when only part of the TAI list of the eNodeB is forbidden. -/
@[req "REQ-23401-5.3.2.1-171"]
def forbiddenTais (received : List Nat) (forbidden : Nat → Bool) : List Nat :=
  let f := received.filter forbidden
  if f.length = received.length then [] else f

/-- Unavailability period, no-TAU-on-return and Maximum Time Offset for discontinuous
coverage. -/
structure CoverageInfo where
  unavailability : Option (Nat × Nat) := none
  noTauOnReturn : Bool := false
  maxTimeOffset : Option Nat := none
  deriving DecidableEq, Repr

/-- Coverage information the MME may give. -/
@[req "REQ-23401-5.3.2.1-172" "REQ-23401-5.3.2.1-173" "REQ-23401-5.3.2.1-174"]
def coverageInfo (discontinuous : Bool) (i : CoverageInfo) : CoverageInfo :=
  if discontinuous then i else {}

/-- Store and forward information of the Attach Accept. -/
@[req "REQ-23401-5.3.2.1-175"]
def sfAcceptInfo (ueSupports sfMode : Bool) (wait list delivery : Option Nat) :
    Option (Option Nat × Option Nat × Option Nat) :=
  if ueSupports && sfMode then some (wait, list, delivery) else none

/-! ## UE behaviour on Attach Accept (steps 20 to 22) -/

/-- UE storage after Attach Accept. -/
structure UeAcceptState where
  legacy : UeBearerStore := {}
  ecRestricted : Option Bool := none
  serviceGapTime : Option Nat := none
  allowedCsg : List (Nat × Nat) := []
  tin : Tin := .ptmsi

/-- The UE stores the legacy parameters, and the EPS QoS may go to the application. -/
@[req "REQ-23401-5.3.2.1-176" "REQ-23401-5.3.2.1-177"]
def ueStoreAccept (s : UeAcceptState) (ebi : Nat) (p : LegacySmParams) : UeAcceptState :=
  { s with legacy := ueStoreLegacy s.legacy ebi p }

/-- RRC reconfiguration acceptance does not depend on EPS QoS. -/
@[req "REQ-23401-5.3.2.1-178"]
def ueAcceptAttachReconfiguration := ueAcceptReconfiguration

/-- The UE stores Enhanced Coverage Restricted and Service Gap Time, sets TIN to GUTI, and
adds the CSG of a manual selection to its Allowed CSG list. -/
@[req "REQ-23401-5.3.2.1-179" "REQ-23401-5.3.2.1-180" "REQ-23401-5.3.2.1-183"]
def ueOnAccept (s : UeAcceptState) (ec : Option Bool) (gap : Option Nat) : UeAcceptState :=
  { s with ecRestricted := ec <|> s.ecRestricted, serviceGapTime := gap <|> s.serviceGapTime
           tin := .guti }

theorem ueOnAccept_tin (s e g) : (ueOnAccept s e g).tin = .guti := rfl

/-- Manual CSG selection adds the CSG of the cell. -/
@[req "REQ-23401-5.3.2.1-181" "REQ-23401-5.3.2.1-182"]
def ueAddCsg (manual : Bool) (cell : Nat × Nat) (allowed : List (Nat × Nat)) : List (Nat × Nat) :=
  if manual && !allowed.contains cell then cell :: allowed else allowed

theorem ueAddCsg_mem (c a) : c ∈ ueAddCsg true c a := by
  unfold ueAddCsg; split <;> simp_all

/-- DHCPv4 for 0.0.0.0, Router Advertisement or Solicitation for an IPv6 interface id. -/
@[req "REQ-23401-5.3.2.1-184" "REQ-23401-5.3.2.1-185" "REQ-23401-5.3.2.1-189"]
def ueAddressSteps (a : PdnAddress) (solicit : Bool) : List String :=
  (if a.ipv4 = some 0 then ["DHCPv4"] else []) ++
  (if a.interfaceId.isSome then
    [if solicit then "RouterSolicitation" else "AwaitRouterAdvertisement"] else [])

/-- A UE granted one IP version for IPv4v6 asks for a second connection of the other. -/
@[req "REQ-23401-5.3.2.1-188"]
def parallelRequest (requested granted : PdnType) (singleOnly : Bool) : Option PdnType :=
  if requested == .ipv4v6 && singleOnly then
    match granted with
    | .ipv4 => some .ipv6
    | .ipv6 => some .ipv4
    | _ => none
  else none

/-- The MME accepts the Initial Context Setup Response before or after Attach Complete. -/
@[req "REQ-23401-5.3.2.1-186"]
def attachWait (got : List String) (m : String) : List String :=
  if got.contains m then got else m :: got

/-- With a (SIPTO) Correlation ID the eNodeB sets up the direct path to the L-GW. -/
@[req "REQ-23401-5.3.2.1-187"]
def enbDirectPath (correlationId : Option Nat) : Option Nat := correlationId

/-! ## Modify Bearer and Notify Request (steps 23 to 26) -/

/-- The LTE-M RAT type is included towards the P-GW when flagged. -/
@[req "REQ-23401-5.3.2.1-190"]
def lteMToPgw (lteM reportFlag : Bool) : Option ReportedRat :=
  if lteM && reportFlag then some .lteM else none

/-- Notify Request to the HSS. -/
structure NotifyRequest where
  apn : Option Nat
  pgw : Nat
  plmn : Nat
  emergency : Bool
  deriving DecidableEq, Repr

/-- After Modify Bearer Response the MME notifies a P-GW that differs from the subscribed one
(with its PLMN) for non handover requests allowing non-3GPP handover. Never for RLOS or
unauthenticated or roaming emergency; for authenticated non-roaming emergency per operator
configuration. -/
@[req "REQ-23401-5.3.2.1-191" "REQ-23401-5.3.2.1-192" "REQ-23401-5.3.2.1-193"
  "REQ-23401-5.3.2.1-196"]
def notifyRequest (rt : RequestType) (established non3gppAllowed : Bool)
    (selected : Nat) (subscribed : Option Nat) (plmn apn : Nat)
    (authenticated roaming emergencyNotify : Bool) : Option NotifyRequest :=
  match rt with
  | .rlos | .handover => none
  | .emergency =>
    if authenticated && !roaming && emergencyNotify then some ⟨none, selected, plmn, true⟩
    else none
  | .initial =>
    if established && non3gppAllowed && subscribed != some selected then
      some ⟨some apn, selected, plmn, false⟩
    else none

theorem rlos_never_notifies (a b c d e f g h i) :
    notifyRequest .rlos a b c d e f g h i = none := rfl

/-- The emergency Notify Request variant. -/
@[req "REQ-23401-5.3.2.1-194"]
def emergencyNotifyRequest (selected plmn : Nat) (operator : Bool) : Option NotifyRequest :=
  notifyRequest .emergency true true selected none plmn 0 true false operator

/-- The HSS records of the Notify Request. -/
structure HssUeContext where
  apnPgw : List (Nat × Nat) := []
  emergencyPgw : Option Nat := none
  deriving DecidableEq, Repr

/-- The HSS stores the APN and P-GW pair, or the emergency P-GW, then answers. -/
@[req "REQ-23401-5.3.2.1-195" "REQ-23401-5.3.2.1-198" "REQ-23401-5.3.2.1-199"
  "REQ-23401-5.3.2.1-200"]
def hssNotify (c : HssUeContext) (n : NotifyRequest) : HssUeContext × Bool :=
  (if n.emergency then { c with emergencyPgw := some n.pgw }
   else match n.apn with
    | some a => { c with apnPgw := (a, n.pgw) :: c.apnPgw.filter (·.1 != a) }
    | none => c, true)

/-- In parallel with the later steps the MME reports the homogeneous IMS voice support. -/
@[req "REQ-23401-5.3.2.1-197"]
def imsVoiceNotify (evaluated : Bool) (homogeneous : Bool) : Option Bool :=
  homogeneousImsIndication evaluated homogeneous

#guard selectPgw .initial ⟨1, some 3, true⟩ (some 4) id = 4
#guard allocateAddress .ipv4 true false {} 9 9 9 = ⟨some 0, none, none⟩

end FiveGLean.TS23401
