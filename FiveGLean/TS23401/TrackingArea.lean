/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23401.DetachSubscriber

/-!
# TS 23.401 clauses 5.3.3.0, 5.3.3.0A, 5.3.3.1 and 5.3.3.1A: Tracking Area Update

Common TAU rules, the E-UTRAN TAU with Serving GW change: identity and security between
old and new MME, session relocation, TAU Accept, and forwarding of buffered data.
-/

namespace FiveGLean.TS23401

open FiveGLean.Spec

/-! ## Common rules (clauses 5.3.3.0 and 5.3.3.0A) -/

/-- SIPTO: re-evaluate the PDN GW location, deactivate with reactivation requested at the
end of the update if relocation is needed. -/
@[req "REQ-23401-5.3.3.0-001" "REQ-23401-5.3.3.0-002"]
def siptoReevaluate (siptoAllowed relocationNeeded : Bool) : Option String :=
  if siptoAllowed && relocationNeeded then some "reactivation requested" else none

/-- SIPTO at the local network is released: after the TAU for intra MME mobility, before the
Context Response for inter node mobility. -/
@[req "REQ-23401-5.3.3.0-003" "REQ-23401-5.3.3.0-004"]
def siptoLocalRelease (interMme : Bool) : String :=
  if interMme then "release before Context Response" else "release after TAU"

/-- A LIPA connection is not transferred; its core resources are released before the Context
Response or after the TAU Request for intra MME mobility. -/
@[req "REQ-23401-5.3.3.0-005"]
def transferredPdns (pdns : List PdnBearers) : List PdnBearers := pdns.filter (!·.lipa)

theorem lipa_not_transferred (l : List PdnBearers) : ∀ p ∈ transferredPdns l, p.lipa = false := by
  simp [transferredPdns]

/-- During relocation the old MME may reject PDN GW requests as temporary. -/
@[req "REQ-23401-5.3.3.0-006"]
def rejectDuringTau (relocation rejects : Bool) : Option String :=
  if relocation && rejects then some "temporarily rejected: mobility" else none

/-- The PDN GW retries after completion, failure or the guard timer, up to a limit. -/
@[req "REQ-23401-5.3.3.0-009"]
def pgwRetryAfterTau (maxTries tries : Nat) (done timerExpired : Bool) : Bool :=
  pgwRetry maxTries tries done timerExpired

/-- Satellite access: the MME may verify the location and reject, the UE selects a PLMN. -/
@[req "REQ-23401-5.3.3.0-007" "REQ-23401-5.3.3.0-008" "REQ-23401-5.3.3.1-010"
  "REQ-23401-5.3.3.1-011"]
def tauSatelliteCheck (verify : Bool) (operatesAt : Nat → Bool) (loc : Nat) : Admission :=
  admitSatellite verify operatesAt loc

/-- A Multi-USIM UE may run a TAU to send a Requested IMSI Offset. -/
@[req "REQ-23401-5.3.3.0-010"]
def tauForImsiOffset (wanted : Option Nat) : Bool := wanted.isSome

/-- Every uplink NAS transport carries the TAI and ECGI, and the PSCell ID under dual
connectivity. -/
@[req "REQ-23401-5.3.3.0A-001" "REQ-23401-5.3.3.0A-002"]
def uplinkNasTransport (tai ecgi : Nat) (dcPsCell : Option Nat) : Nat × UplinkLocation :=
  (tai, uplinkNasLocation ecgi dcPsCell)

/-! ## TAU Request (clause 5.3.3.1, steps 1 and 2) -/

/-- UE side inputs of the TAU Request. -/
structure TauUe where
  oldGuti : Option (Nat × Bool) := none
  ptmsiSignature : Option Nat := none
  connectedInUtran : Bool := false
  lastTai : Option Nat := none
  securityValid : Bool := false
  serviceGapRunning : Bool := false
  regulatoryAccess : Bool := false
  nonIpOrEthernetPdn : Bool := false
  wus : Option Nat := none
  discontinuous : Option (Nat × Nat) := none
  disasterPlmn : Option Nat := none
  deriving DecidableEq, Repr

/-- TAU Request content. -/
structure TauRequest where
  oldGutiType : Option GutiType
  ptmsiSignature : Option Nat
  lastTai : Option Nat
  integrityProtected : Bool
  activeFlag : Bool
  signallingActive : Bool
  bearerStatus : Bool
  wus : Option Nat
  unavailability : Option (Nat × Nat)
  disasterPlmn : Option Nat
  deriving DecidableEq, Repr

/-- GUTI type, signature for a mapped GUTI, last TAI, integrity protection, flags withheld
under a running Service Gap timer, bearer status for non-IP or Ethernet connections. -/
@[req "REQ-23401-5.3.3.1-001" "REQ-23401-5.3.3.1-003" "REQ-23401-5.3.3.1-005"
  "REQ-23401-5.3.3.1-006"]
def mkTauRequest (u : TauUe) (active signalling disasterUpdate : Bool) : TauRequest :=
  let allowFlags := !u.serviceGapRunning || u.regulatoryAccess
  { oldGutiType := u.oldGuti.map fun g => if g.2 then .mapped else .native
    ptmsiSignature := if (u.oldGuti.map (·.2)).getD false then u.ptmsiSignature else none
    lastTai := u.lastTai, integrityProtected := u.securityValid
    activeFlag := active && allowFlags, signallingActive := signalling && allowFlags
    bearerStatus := u.nonIpOrEthernetPdn, wus := u.wus, unavailability := u.discontinuous
    disasterPlmn := if disasterUpdate then u.disasterPlmn else none }

@[req "REQ-23401-5.3.3.1-007" "REQ-23401-5.3.3.1-008" "REQ-23401-5.3.3.1-009"
  "REQ-23401-5.3.3.1-012"]
theorem gap_timer_clears_flags (u : TauUe) (a s d : Bool) (h : u.serviceGapRunning = true)
    (hr : u.regulatoryAccess = false) :
    (mkTauRequest u a s d).activeFlag = false ∧ (mkTauRequest u a s d).signallingActive = false ∧
    (mkTauRequest u a s d).bearerStatus = u.nonIpOrEthernetPdn ∧
    (mkTauRequest u a s d).unavailability = u.discontinuous := by
  simp [mkTauRequest, h, hr]

/-- A connected UTRAN UE reselecting E-UTRAN sets TIN to P-TMSI; the disaster update may name
the PLMN with disaster condition. -/
@[req "REQ-23401-5.3.3.1-002"]
def tinOnReselection (connectedInUtran : Bool) (tin : Tin) : Tin :=
  if connectedInUtran then .ptmsi else tin

@[req "REQ-23401-5.3.3.1-013"]
def tauDisasterPlmn := disasterPlmnField .disasterRoaming

/-- A pool configured eNodeB may also serve separate nodes, avoiding node changes on inter
RAT mobility. -/
@[req "REQ-23401-5.3.3.1-004"]
def combinedPool (samePool : Bool) (node candidate : Nat) : Nat :=
  if samePool then node else candidate

/-! ## Admission, context request and security (steps 3 to 6) -/

/-- Admission of the TAU at the new MME. -/
@[req "REQ-23401-5.3.3.1-014" "REQ-23401-5.3.3.1-016" "REQ-23401-5.3.3.1-017"]
def tauAdmission (csgId : Option Nat) (mode : Option Bool) (disasterUpdate disasterServed
    sfMode sfReject ueSf : Bool) : Bool × Admission :=
  (isCsgCell csgId mode,
    if sfMode && sfReject then .reject .storeAndForward ueSf
    else if disasterUpdate && !disasterServed then .reject .disasterNotProvided false
    else .accept)

/-- Coarse location over satellite NB-IoT. -/
@[req "REQ-23401-5.3.3.1-015" "REQ-23401-5.3.3.1-034" "REQ-23401-5.3.3.1-035"]
def tauCoarseLocation := coarseLocation

/-- Context Request with UE Validated sent once the new MME has authenticated the UE. -/
structure ContextRequest where
  imsi : Nat
  mme : Nat
  ueValidated : Bool
  deriving DecidableEq, Repr

/-- Security functions start in the new MME; a failure rejects the TAU and tells the old MME,
which continues as if nothing happened. -/
@[req "REQ-23401-5.3.3.1-018" "REQ-23401-5.3.3.1-019" "REQ-23401-5.3.3.1-037"
  "REQ-23401-5.3.3.1-038"]
def securityAtNewMme (authenticated : Bool) (imsi mme : Nat) : Option ContextRequest × Bool :=
  if authenticated then (some ⟨imsi, mme, true⟩, false) else (none, true)

/-- The ME identity is fetched when neither received nor stored. -/
@[req "REQ-23401-5.3.3.1-020"]
def needImei (inContext stored : Option Nat) : Bool := inContext.isNone && stored.isNone

/-- Unauthenticated IMSIs of emergency and RLOS UEs are marked. -/
@[req "REQ-23401-5.3.3.1-021" "REQ-23401-5.3.3.1-022"]
def markImsi (emergencyOrRlos authenticated : Bool) : Bool := emergencyOrRlos && !authenticated

/-- Emergency only UEs may skip or fail authentication; RLOS UEs continue regardless. -/
@[req "REQ-23401-5.3.3.1-029" "REQ-23401-5.3.3.1-030"]
def tauContinues (emergencyOnly rlosAllowed authenticated : Bool) : Bool :=
  authenticated || emergencyOnly || rlosAllowed

/-- Authentication is delayed until after TAU Complete for a connected UE whose TAI PLMN
differs from its GUTI PLMN. -/
@[req "REQ-23401-5.3.3.1-028"]
def delayAuthentication (connected : Bool) (taiPlmn gutiPlmn : Nat) : Bool :=
  connected && taiPlmn != gutiPlmn

/-- Radio capability ID: dropped on inter PLMN mobility, or requested and returned in the
Security Mode Command exchange. -/
@[req "REQ-23401-5.3.3.1-025" "REQ-23401-5.3.3.1-031" "REQ-23401-5.3.3.1-032"]
def tauRadioCapId (interPlmn policyKeeps enquire : Bool) (old ueId : Option Nat) : Option Nat :=
  match radioCapIdAfterMove interPlmn policyKeeps old with
  | some i => some i
  | none => if enquire then ueId else none

/-- The NAS messages are ciphered when a GUTI is allocated and ciphering is supported. -/
@[req "REQ-23401-5.3.3.1-027"]
def cipherNas (gutiAllocation ciphering : Bool) : Bool := gutiAllocation && ciphering

/-! ## Contexts and session relocation (steps 6 to 12) -/

/-- EPS bearer context of a PDN connection passed between nodes. -/
structure PdnContext where
  pdn : Nat
  transferred : Bool
  siptoLocalHomeNetwork : Option Nat := none
  emergency : Bool := false
  restriction : Option Restriction := none
  deriving DecidableEq, Repr

/-- The old node includes the Local Home Network ID for stand-alone SIPTO, and the disaster
roaming indication with the disaster PLMN. -/
@[req "REQ-23401-5.3.3.1-023" "REQ-23401-5.3.3.1-026"]
def contextExtras (p : PdnContext) (standAlone : Bool) (homeNetwork : Nat)
    (disasterPlmn : Option Nat) : PdnContext × Option Nat :=
  (if standAlone then { p with siptoLocalHomeNetwork := some homeNetwork } else p, disasterPlmn)

/-- Connections not transferred are treated as failed and released. -/
@[req "REQ-23401-5.3.3.1-024"]
def failedPdns (l : List PdnContext) : List Nat := (l.filter (!·.transferred)).map (·.pdn)

/-- The new MME may relocate the Serving GW for a longer serving or shorter path. -/
@[req "REQ-23401-5.3.3.1-036"]
def relocateSgw (longerServing betterPath colocated : Bool) : Bool :=
  longerServing || betterPath || colocated

/-- Create Session Request content specific to TAU. -/
structure TauCreateSession where
  protocolS5S8 : Nat
  uli : Option Nat
  s11u : Bool
  moCounter : Option Nat
  cpOnly : Bool
  disaster : Bool
  deriving DecidableEq, Repr

/-- Protocol type, ULI after SGSN to MME mobility, S11-U for Control Plane CIoT, MO exception
counter, Control Plane Only and Disaster Roaming indications. -/
@[req "REQ-23401-5.3.3.1-039" "REQ-23401-5.3.3.1-040" "REQ-23401-5.3.3.1-041"
  "REQ-23401-5.3.3.1-042"]
def tauCreateSession (gtp fromSgsn mmeLocationReporting : Bool) (uli : Nat) (cpCiot cpOnlyUsed
    disaster : Bool) (counter : Option Nat) : TauCreateSession :=
  { protocolS5S8 := s5s8Protocol gtp
    uli := if fromSgsn && mmeLocationReporting then some uli else none
    s11u := cpCiot, moCounter := counter, cpOnly := cpCiot && cpOnlyUsed, disaster }

@[req "REQ-23401-5.3.3.1-043" "REQ-23401-5.3.3.1-044"]
theorem tau_cp_only_flag (g f m : Bool) (u : Nat) (c d : Bool) (n : Option Nat) :
    (tauCreateSession g f m u c true d n).cpOnly = c ∧
    (tauCreateSession g f m u c true d n).disaster = d := by
  cases c <;> simp [tauCreateSession]

/-- LTE-M RAT type to the PDN GW and policy from the roaming agreement. -/
@[req "REQ-23401-5.3.3.1-045" "REQ-23401-5.3.3.1-046"]
def tauPgwIndications (lteM flag roamingPolicy : Bool) : Option ReportedRat × Bool :=
  (lteMToPgw lteM flag, roamingPolicy)

/-- With dynamic PCC and a RAT change the PDN GW informs the PCRF, and provides the MS Info
Change Reporting Action when location reporting is required. -/
@[req "REQ-23401-5.3.3.1-047" "REQ-23401-5.3.3.1-048"]
def ratChangeActions (dynamicPcc ratToEutran reportingRequired : Bool) : List String :=
  (if dynamicPcc && ratToEutran then ["IpCanSessionModification"] else []) ++
  (if ratToEutran && reportingRequired then ["MsInfoChangeReportingAction"] else [])

/-- End markers on a Serving GW relocation: sent by the PDN GW, discarded by the S-GW without
downlink user plane, otherwise forwarded to the source. -/
@[req "REQ-23401-5.3.3.1-049" "REQ-23401-5.3.3.1-050" "REQ-23401-5.3.3.1-051"]
def sgwEndMarker (hasDownlink : Bool) : Option String :=
  if hasDownlink then some "forward to source" else none

/-- S11-U and S1-U endpoints when separated. -/
@[req "REQ-23401-5.3.3.1-052"]
def tauUserPlaneEndpoints := sgwUserPlaneEndpoints

/-! ## Update Location and subscription (steps 12 to 17) -/

/-- Update Location content: registration flag from an MME, IMS voice after evaluation,
disaster indication. -/
structure TauUpdateLocation where
  updateMmeRegistration : Bool
  homogeneousIms : Option Bool
  disaster : Bool
  deriving DecidableEq, Repr

/-- Build it, unless all bearers are emergency bearers and the MME skips it. -/
@[req "REQ-23401-5.3.3.1-053" "REQ-23401-5.3.3.1-054" "REQ-23401-5.3.3.1-055"
  "REQ-23401-5.3.3.1-033"]
def tauUpdateLocation (allEmergency skip evaluated homogeneous disaster : Bool) :
    Option TauUpdateLocation :=
  if allEmergency && skip then none
  else some ⟨true, homogeneousImsIndication evaluated homogeneous, disaster⟩

@[req "REQ-23401-5.3.3.1-056"]
def tauDisasterUpdate (disaster : Bool) : Bool := disaster

/-- Optional subscription parameters delivered at TAU. -/
@[req "REQ-23401-5.3.3.1-057" "REQ-23401-5.3.3.1-058" "REQ-23401-5.3.3.1-059"
  "REQ-23401-5.3.3.1-060"]
def tauSubscriptionFields := optionalSubscriptionFields

@[req "REQ-23401-5.3.3.1-061"]
def tauTimeReference (s : Subscription) : Bool := s.timeReference.getD false

/-- Delete Session towards the old Serving GW: the Operation Indication flag is not set, so no
delete goes to the PDN GW; with ISR the cause deletes the bearers of the other node. -/
@[req "REQ-23401-5.3.3.1-062" "REQ-23401-5.3.3.1-063" "REQ-23401-5.3.3.1-068"
  "REQ-23401-5.3.3.1-069"]
def oldSgwDelete (operationIndication isr : Bool) : List String :=
  (if operationIndication then ["DeleteSession to PGW"] else []) ++
  (if isr then ["DeleteBearer to other CN node"] else [])

theorem relocation_keeps_pgw_session (isr : Bool) : "DeleteSession to PGW" ∉ oldSgwDelete false isr := by
  cases isr <;> simp [oldSgwDelete]

/-- CSG cell access control at TAU, none for emergency services. -/
@[req "REQ-23401-5.3.3.1-064" "REQ-23401-5.3.3.1-065" "REQ-23401-5.3.3.1-067"]
def tauCsgCheck (emergency : Bool) (s : Subscription) (now csg : Nat) : Admission :=
  if emergency || csgValid s now csg then .accept else .reject .csgNotAllowed false

@[req "REQ-23401-5.3.3.1-066"]
def tauUeRemoveCsg := ueRemoveCsg

/-! ## Paging restriction, user plane and TAU Accept (steps 17 to 20) -/

/-- Paging Restriction Information stored or deleted per the TAU Request. -/
@[req "REQ-23401-5.3.3.1-070" "REQ-23401-5.3.3.1-071"]
def tauRestriction (s : PagingState) (restriction : Option Nat) (policy : Nat → Bool) :
    PagingState :=
  match restriction with
  | some r => if policy r then ⟨some r⟩ else s
  | none => ⟨none⟩

/-- Handover Restriction List with the active flag; the user plane can be set up for waiting
downlink data even without it, like a service request. -/
@[req "REQ-23401-5.3.3.1-072" "REQ-23401-5.3.3.1-073" "REQ-23401-5.3.3.1-074"]
def userPlaneSetup (activeFlag connected downlinkPending : Bool) (restriction : Nat) :
    Option (List String × Option Nat) :=
  if activeFlag || (connected && downlinkPending) then
    some (["ServiceRequest from bearer establishment"],
      if activeFlag then some restriction else none)
  else none

/-- With a running Service Gap timer the MME ignores the active flags unless for emergency or
high priority access. -/
@[req "REQ-23401-5.3.3.1-076"]
def mmeHonoursFlags (gapRunning emergency highPriority : Bool) : Bool :=
  !gapRunning || emergency || highPriority

/-- The signalling active flag keeps the NAS connection for Control Plane CIoT. -/
@[req "REQ-23401-5.3.3.1-101"]
def releaseAfterTau (signallingActive : Bool) : Bool := !signallingActive

/-- Fields of the TAU Accept. -/
structure TauAccept where
  bearerStatus : Option (List Nat) := none
  serviceGap : Option Nat := none
  forbiddenTais : List Nat := []
  disaster : Option (List Nat × Nat × Nat) := none
  wus : Option Nat := none
  multiUsim : List MusimFeature := []
  deriving DecidableEq, Repr

/-- Bearer status is echoed, Service Gap Time given to capable UEs, forbidden TAIs, disaster
information and WUS information. -/
@[req "REQ-23401-5.3.3.1-075" "REQ-23401-5.3.3.1-077" "REQ-23401-5.3.3.1-078"
  "REQ-23401-5.3.3.1-097"]
def mkTauAccept (statusInRequest : Bool) (status received : List Nat) (gapCapable : Bool)
    (gap : Option Nat) (ueDisaster mmeDisaster : Bool) (plmns : List Nat) (wait ret : Nat)
    (forbidden : Nat → Bool) (wus : Option Nat) : TauAccept :=
  { bearerStatus := if statusInRequest then some status else none
    serviceGap := if gapCapable then gap else none
    forbiddenTais := forbiddenTais received forbidden
    disaster := disasterAcceptInfo ueDisaster mmeDisaster plmns wait ret, wus := wus }

@[req "REQ-23401-5.3.3.1-085"]
theorem tau_wus (a s r g gap u m p w t f x) :
    (mkTauAccept a s r g gap u m p w t f x).wus = x := rfl

/-- Multi-USIM features and their constraints, none for an emergency attached UE. -/
@[req "REQ-23401-5.3.3.1-093" "REQ-23401-5.3.3.1-094" "REQ-23401-5.3.3.1-096"]
def tauMusim := musimIndicated

@[req "REQ-23401-5.3.3.1-095"]
def tauUeMusim := ueMayUseMusim

/-- IMS voice indication with radio capability match, and its report to the HSS. -/
@[req "REQ-23401-5.3.3.1-081" "REQ-23401-5.3.3.1-082" "REQ-23401-5.3.3.1-083"]
def tauImsVoice (matchIndicator : Option Bool) (dflt evaluated homogeneous : Bool) :
    Bool × Option Bool :=
  (imsVopsIndication matchIndicator dflt, homogeneousImsIndication evaluated homogeneous)

/-- Discontinuous coverage information and DRX parameters, and S&F information. -/
@[req "REQ-23401-5.3.3.1-084" "REQ-23401-5.3.3.1-098" "REQ-23401-5.3.3.1-099"
  "REQ-23401-5.3.3.1-100"]
def tauCoverage (discontinuous ueSf sfMode : Bool) (i : CoverageInfo) (drx : Nat)
    (period wait list delivery : Option Nat) :=
  (edrxCycle drx period, coverageInfo discontinuous i, sfAcceptInfo ueSf sfMode wait list delivery)

/-- UE storage on TAU Accept: TIN set to GUTI without ISR, CSG added on manual selection,
Service Gap Time and Enhanced Coverage Restricted stored. -/
@[req "REQ-23401-5.3.3.1-079" "REQ-23401-5.3.3.1-086" "REQ-23401-5.3.3.1-087"
  "REQ-23401-5.3.3.1-090"]
def ueOnTauAccept (s : UeAcceptState) (isr manual : Bool) (cell : Nat × Nat)
    (ec : Option Bool) (gap : Option Nat) : UeAcceptState :=
  { s with ecRestricted := ec <|> s.ecRestricted, serviceGapTime := gap <|> s.serviceGapTime
           tin := if isr then s.tin else .guti
           allowedCsg := ueAddCsg manual cell s.allowedCsg }

/-- Header compression stops on bearers whose context can no longer be used. -/
@[req "REQ-23401-5.3.3.1-080"]
def headerCompressionBearers (compressed unusable : List Nat) : List Nat :=
  compressed.filter (! unusable.contains ·)

/-- Hybrid cell membership is sent with user plane setup and RAN may differentiate; missing
capability mappings are fetched. -/
@[req "REQ-23401-5.3.3.1-088" "REQ-23401-5.3.3.1-089" "REQ-23401-5.3.3.1-091"
  "REQ-23401-5.3.3.1-092"]
def tauRanInfo (hybrid userPlane member : Bool) (known : List Nat) (id ucmf : Option Nat)
    (racs has : Bool) : Option Bool × Bool × Option Nat :=
  (if hybrid && userPlane then some member else none,
   (id.map (enbNeedsMapping known)).getD false, assignCapabilityId racs has ucmf)

/-! ## Rejection, APN restriction and bearer handling -/

/-- A rejected TAU should not build an MM context; subscription data received from the HSS
may be kept. -/
@[req "REQ-23401-5.3.3.1-102" "REQ-23401-5.3.3.1-103"]
def contextAfterReject (restrictionReject subscriberData : Bool) : Bool × Bool :=
  (!restrictionReject, subscriberData)

/-- Reject with cause and S1 release; then the idle behaviour of TS 23.122; repeated failures
or a reject lead to EMM-DEREGISTERED. -/
@[req "REQ-23401-5.3.3.1-104" "REQ-23401-5.3.3.1-105" "REQ-23401-5.3.3.1-111"]
def ueAfterTauFailure (rejected : Bool) (failures maxFailures : Nat) : List String :=
  if rejected || maxFailures ≤ failures then ["S1 release", "PLMN selection", "EMM-DEREGISTERED"]
  else []

/-- The new MME takes the Maximum APN restriction from the received contexts. -/
@[req "REQ-23401-5.3.3.1-106"]
def maxRestrictionOfContexts (l : List PdnContext) : Option Restriction :=
  l.foldl (fun a p => newMaxRestriction a p.restriction) none

/-- Contexts it cannot keep are first updated in the PDN GWs and then deactivated, never
emergency ones; this does not reject the update. -/
@[req "REQ-23401-5.3.3.1-107" "REQ-23401-5.3.3.1-108" "REQ-23401-5.3.3.1-109"
  "REQ-23401-5.3.3.1-110"]
def bearerCapacity (capacity : Nat) (ordered : List PdnContext) : List String × Bool :=
  let drop := (ordered.drop capacity).filter (!·.emergency)
  (["UpdateAll"] ++ drop.map (fun p => "Deactivate " ++ toString p.pdn), false)

/-- Losing all connections makes the MME ask for detach with reattach unless the UE supports
attach without PDN connectivity. -/
@[req "REQ-23401-5.3.3.1-112"]
def detachAfterAllDisconnected (remaining : Nat) (attachWithoutPdn : Bool) : Bool :=
  remaining == 0 && !attachWithoutPdn

/-! ## Buffered data forwarding (clause 5.3.3.1A) -/

/-- The old node sets its timer to forward the buffered data before releasing the old S-GW. -/
@[req "REQ-23401-5.3.3.1A-001"]
def releaseTimerOk (timer forwardingTime : Nat) : Bool := forwardingTime ≤ timer

/-- Buffered data in the old MME is discarded after expiry; in the old S-GW the new MME sets up
S11-U and forwards. -/
@[req "REQ-23401-5.3.3.1A-002" "REQ-23401-5.3.3.1A-003"]
def bufferedData (inOldSgw waiting expired : Bool) : Option String :=
  if inOldSgw && waiting then some "setup S11-U and forward"
  else if expired then some "discard" else none

/-- Context Acknowledge carries the forwarding F-TEID (indirect tunnel or eNodeB), possibly
through another Serving GW than the anchor. -/
@[req "REQ-23401-5.3.3.1A-004" "REQ-23401-5.3.3.1A-005" "REQ-23401-5.3.3.1A-006"
  "REQ-23401-5.3.3.1A-007"]
def contextAckFteid (indirect enb : Option Nat) : Option (Nat × Bool) :=
  (indirect <|> enb).map (·, true)

#guard contextAckFteid none (some 3) = some (3, true)

end FiveGLean.TS23401
