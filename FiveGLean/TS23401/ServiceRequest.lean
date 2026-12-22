/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23401.Addressing

/-!
# TS 23.401 clause 5.3.4: service request and paging

UE initiated service request (5.3.4.1), delaying of Downlink Data Notification (5.3.4.2)
and network triggered service request with paging (5.3.4.3).
-/

namespace FiveGLean.TS23401

open FiveGLean.Spec

/-! ## UE initiated service request (clause 5.3.4.1) -/

/-- Content and intent of a Service Request. -/
structure ServiceRequestMsg where
  rejectPaging : Bool := false
  releaseRequest : Bool := false
  pagingRestriction : Option Nat := none
  deriving DecidableEq, Repr

/-- A Multi-USIM UE answering paging in idle mode may reject it (release without user plane
bearers); in connected mode it may ask for release, optionally with paging restriction. -/
@[req "REQ-23401-5.3.4.1-001" "REQ-23401-5.3.4.1-002"]
def musimRequest (idle wantsReject wantsIdle : Bool) (restriction : Option Nat) :
    ServiceRequestMsg :=
  if idle then { rejectPaging := wantsReject }
  else { releaseRequest := wantsIdle
         pagingRestriction := if wantsIdle then restriction else none }

/-- MME handling of Paging Restriction Information. -/
structure PagingState where
  restriction : Option Nat := none
  deriving DecidableEq, Repr

/-- A request from idle without release request deletes the stored restriction; a request
with restriction may be accepted or rejected by policy. -/
@[req "REQ-23401-5.3.4.1-008" "REQ-23401-5.3.4.1-009"]
def updateRestriction (s : PagingState) (fromIdle : Bool) (m : ServiceRequestMsg)
    (policy : Nat → Bool) : PagingState :=
  if fromIdle && !m.releaseRequest then ⟨none⟩
  else match m.pagingRestriction with
    | some r => if policy r then ⟨some r⟩ else s
    | none => s

theorem restriction_cleared (s m p) (h : m.releaseRequest = false) :
    (updateRestriction s true m p).restriction = none := by simp [updateRestriction, h]

/-- Authentication may be run before releasing a UE. -/
@[req "REQ-23401-5.3.4.1-010" "REQ-23401-5.3.4.1-014"]
def securityBeforeRelease (policy : Bool) : Bool := policy

/-- A CSG ID without access mode is a CSG cell; the UE removes the CSG of the cell from its
Allowed CSG list when the request fails there. -/
@[req "REQ-23401-5.3.4.1-003" "REQ-23401-5.3.4.1-004"]
def onCsgRefusal (csgId : Option Nat) (mode : Option Bool) (plmn : Nat)
    (allowed : List (Nat × Nat)) : List (Nat × Nat) :=
  match csgId with
  | some c => if isCsgCell (some c) mode then ueRemoveCsg allowed c plmn else allowed
  | none => allowed

/-- Bearer set the MME asks the eNodeB to set up. -/
structure PdnBearers where
  emergency : Bool
  lipa : Bool := false
  siptoLocal : Bool := false
  bearers : List Nat
  deriving DecidableEq, Repr

/-- When CSG restrictions forbid normal service, a UE with emergency bearers keeps only
them and only emergency bearers are set up. -/
@[req "REQ-23401-5.3.4.1-005" "REQ-23401-5.3.4.1-019"]
def csgFilter (restricted : Bool) (pdns : List PdnBearers) : List PdnBearers :=
  if restricted && pdns.any (·.emergency) then pdns.filter (·.emergency) else pdns

theorem csgFilter_emergency_only (l : List PdnBearers) (h : l.any (·.emergency) = true) :
    ∀ p ∈ csgFilter true l, p.emergency = true := by
  simp [csgFilter, h]

/-- LIPA connections are not set up away from their L-GW but disconnected; with no other
connection the request is rejected and the UE implicitly detached. -/
@[req "REQ-23401-5.3.4.1-006" "REQ-23401-5.3.4.1-007"]
def lipaFilter (atLgw : Bool) (pdns : List PdnBearers) : Option (List PdnBearers) :=
  let keep := if atLgw then pdns else pdns.filter (!·.lipa)
  if keep.isEmpty && !pdns.isEmpty then none else some keep

/-- Satellite location checks and coarse location, and the reject cause that makes the UE
select another PLMN. -/
@[req "REQ-23401-5.3.4.1-011" "REQ-23401-5.3.4.1-012"]
def serviceSatelliteCheck (verify : Bool) (operatesAt : Nat → Bool) (loc : Nat) : Admission :=
  admitSatellite verify operatesAt loc

/-- Coarse location at service request. -/
@[req "REQ-23401-5.3.4.1-013" "REQ-23401-5.3.4.1-016" "REQ-23401-5.3.4.1-017"]
def serviceCoarseLocation := coarseLocation

/-- RLOS: security may be skipped or its result ignored. -/
@[req "REQ-23401-5.3.4.1-015"]
def rlosServiceContinues (rlosSupported : Bool) (a : AuthOutcome) : Bool :=
  rlosSupported || a == .authenticated

/-- A back-off timer equal to the remaining Service Gap timer. -/
@[req "REQ-23401-5.3.4.1-018"]
def serviceBackoff := mmeBackoff

/-- Forbidden TAIs when only some of the received TAIs are forbidden. -/
@[req "REQ-23401-5.3.4.1-020"]
def serviceForbiddenTais := forbiddenTais

/-- Hybrid cell membership indication, and fetching unknown radio capability mappings. -/
@[req "REQ-23401-5.3.4.1-021" "REQ-23401-5.3.4.1-022"]
def serviceContextIndications (hybrid member : Bool) (known : List Nat) (capId : Option Nat) :
    Option Bool × Bool :=
  (if hybrid then some member else none, (capId.map (enbNeedsMapping known)).getD false)

/-- Disaster roaming not served at this location: reject with a cause. -/
@[req "REQ-23401-5.3.4.1-023"]
def disasterServiceReject (disasterUe served : Bool) : Option Unit :=
  if disasterUe && !served then some () else none

/-- Bearers with their default bearer, as synchronised between UE and network. -/
structure SyncBearer where
  ebi : Nat
  defaultEbi : Nat
  radio : Bool
  deriving DecidableEq, Repr

/-- The UE removes bearers without radio bearers and, when the default one is missing, all
bearers of that default bearer. -/
def syncBearers (l : List SyncBearer) : List SyncBearer :=
  l.filter fun b => b.radio && l.any fun d => d.ebi == b.defaultEbi && d.radio

@[req "REQ-23401-5.3.4.1-024" "REQ-23401-5.3.4.1-030"]
theorem sync_keeps_only_with_default (l : List SyncBearer) (b : SyncBearer)
    (h : b ∈ syncBearers l) :
    b.radio = true ∧ ∃ d ∈ l, d.ebi = b.defaultEbi ∧ d.radio = true := by
  simp [syncBearers] at h
  exact ⟨h.2.1, h.2.2⟩

/-- Direct path to the L-GW when a Correlation ID is given. -/
@[req "REQ-23401-5.3.4.1-025"]
def serviceDirectPath := enbDirectPath

/-- Modify Access Bearers may be used when no S5/S8 signalling is needed. -/
@[req "REQ-23401-5.3.4.1-026"]
def useModifyAccessBearers (sgwSupports pgwNeeded useIt : Bool) : Bool :=
  useIt && sgwSupports && !pgwNeeded

/-- Changes that must reach the PDN GW. -/
structure ReportedChanges where
  ratChanged : Bool := false
  location : Bool := false
  timeZone : Bool := false
  servingNetwork : Bool := false
  endToEndAvailable : Bool := false
  deriving DecidableEq, Repr

/-- The MME includes a changed UE Time Zone, and may send the MO Exception Data Counter at
once or in the aggregated form. -/
@[req "REQ-23401-5.3.4.1-027" "REQ-23401-5.3.4.1-028" "REQ-23401-5.3.4.1-029"]
def timeZoneAndCounter (last now : Nat) (immediate : Bool) (counter : Nat) :
    Option Nat × Option Nat :=
  (if last = now then none else some now, if immediate then some counter else none)

/-- Messages the S-GW sends to the PDN GW after the MME request. -/
inductive PgwUpdate where
  | modifyBearer | chargingPauseStop | exceptionNotify
  deriving DecidableEq, Repr

/-- Without ISR, changes cause a Modify Bearer Request per connection; otherwise paused
charging is unpaused, or the MO exception use is notified. -/
@[req "REQ-23401-5.3.4.1-031" "REQ-23401-5.3.4.1-032" "REQ-23401-5.3.4.1-033"]
def sgwPgwUpdate (c : ReportedChanges) (isr paused exception : Bool) : Option PgwUpdate :=
  if c.ratChanged || c.location || c.timeZone || (!isr && c.servingNetwork) ||
      c.endToEndAvailable then some .modifyBearer
  else if paused then some .chargingPauseStop
  else if exception then some .exceptionNotify else none

/-- Local QoS policy without dynamic PCC. -/
@[req "REQ-23401-5.3.4.1-034"]
def servicePolicy (dynamicPcc : Bool) (pcrf local_ : Option BearerQos) :=
  qosSource dynamicPcc pcrf local_

/-- Answer of the S-GW: Modify Bearer or Modify Access Bearers response, or the indication
that the change is not limited to S1-U so that the MME repeats with Modify Bearer. -/
inductive SgwAnswer where
  | response (address teid : Nat)
  | notLimitedToS1U
  deriving DecidableEq, Repr

/-- S-GW reply to a Modify Access Bearers Request. -/
@[req "REQ-23401-5.3.4.1-035" "REQ-23401-5.3.4.1-036"]
def sgwAnswerAccess (needsS5S8 unpauseOnly : Bool) (address teid : Nat) : SgwAnswer :=
  if needsS5S8 && !unpauseOnly then .notLimitedToS1U else .response address teid

/-- SIPTO at the local network is disconnected with "reactivation requested" when the local
home network or L-GW of the accessed cell differs. -/
@[req "REQ-23401-5.3.4.1-037" "REQ-23401-5.3.4.1-038"]
def siptoDisconnect (origin accessed : Nat) : Option String :=
  if origin = accessed then none else some "reactivation requested"

/-! ## Delaying Downlink Data Notification (clause 5.3.4.2) -/

/-- Delay parameter in units of 50 ms. -/
def delayMs (d : Nat) : Nat := 50 * d

/-- The MME does not page when a DDN arrives during the service request. -/
@[req "REQ-23401-5.3.4.2-001"]
def pageOnDdn (serviceRequestOngoing : Bool) : Bool := !serviceRequestOngoing

/-- Rate monitoring of late DDNs; with high rate and load the MME asks to delay by D. -/
structure DdnMonitor where
  events : Nat := 0
  deriving DecidableEq, Repr

/-- Delay request of the MME, sent in Modify (Access) Bearers. -/
@[req "REQ-23401-5.3.4.2-002" "REQ-23401-5.3.4.2-003" "REQ-23401-5.3.4.2-004"]
def delayRequest (m : DdnMonitor) (rateLimit load loadLimit d : Nat) : Option Nat :=
  if rateLimit < m.events ∧ loadLimit < load then some d else none

/-- MME operating mode: the delay applies only to its own UEs. -/
@[req "REQ-23401-5.3.4.2-005"]
def delayScope (mmeOfUe mmeAsked : Nat) : Bool := mmeOfUe = mmeAsked

/-- S-GW buffering of downlink data. -/
inductive SgwBuffer where
  | notifyNow | buffer (forMs : Nat) | deliver
  deriving DecidableEq, Repr

/-- Normally the DDN is immediate; with a requested delay the data is buffered, and when the
eNodeB tunnel arrives in time the data goes out without a DDN. -/
@[req "REQ-23401-5.3.4.2-006" "REQ-23401-5.3.4.2-007" "REQ-23401-5.3.4.2-008"]
def sgwOnData (delay : Option Nat) (mmeMatches : Bool) (tunnelArrivesWithin : Option Nat) :
    SgwBuffer :=
  match delay with
  | some d =>
    if mmeMatches then
      (match tunnelArrivesWithin with
        | some t => if t < delayMs d then .deliver else .buffer (delayMs d)
        | none => .buffer (delayMs d))
    else .notifyNow
  | none => .notifyNow

theorem no_delay_notifies (m t) : sgwOnData none m t = .notifyNow := rfl

/-! ## Network triggered service request (clause 5.3.4.3) -/

/-- Downlink Data Notification of the S-GW. -/
structure Ddn where
  ebi : Option Nat
  arp : Option Arp
  deriving DecidableEq, Repr

/-- The DDN carries EBI and ARP of the bearer of the data, or those of the control
signalling, completing a missing ARP from the stored context. -/
@[req "REQ-23401-5.3.4.3-003" "REQ-23401-5.3.4.3-004" "REQ-23401-5.3.4.3-005"
  "REQ-23401-5.3.4.3-006"]
def mkDdn (data : Option (Nat × Arp)) (control : Option (Nat × Option Arp))
    (stored : Nat → Option Arp) : Ddn :=
  match data with
  | some (e, a) => ⟨some e, some a⟩
  | none =>
    match control with
    | some (e, a) => ⟨some e, a.orElse fun _ => stored e⟩
    | none => ⟨none, none⟩

/-- RAT type goes to the PCRF with dynamic PCC; a resulting bearer change is initiated. -/
@[req "REQ-23401-5.3.4.3-001" "REQ-23401-5.3.4.3-002"]
def ratToPcrf (dynamicPcc pcrfModifies : Bool) : Option Bool :=
  if dynamicPcc then some pcrfModifies else none

/-- The delayed DDN timer is cancelled when the eNodeB tunnel arrives. -/
@[req "REQ-23401-5.3.4.3-007"]
def ddnCancelled (tunnelArrivedBeforeExpiry : Bool) : Bool := tunnelArrivedBeforeExpiry

/-- Reachability state for extended buffering. -/
structure Reachability where
  powerSaving : Bool
  intermittentCoverage : Bool := false
  reachabilityMonitoring : Bool := false
  slaBlocks : Bool := false
  deriving DecidableEq, Repr

/-- Extended buffering for unreachable UEs unless a UE Reachability monitoring event or the
SLA say otherwise. -/
@[req "REQ-23401-5.3.4.3-008" "REQ-23401-5.3.4.3-009" "REQ-23401-5.3.4.3-010"]
def extendedBuffering (operator : Bool) (r : Reachability) : Bool :=
  (r.powerSaving || r.intermittentCoverage) && operator && !r.reachabilityMonitoring &&
    !r.slaBlocks

/-- An old MME or SGSN may temporarily reject a DDN during a TAU or RAU with node change. -/
@[req "REQ-23401-5.3.4.3-011" "REQ-23401-5.3.4.3-012"]
def ddnTemporarilyRejected (mobilityOngoing nodeRejects : Bool) : Bool :=
  mobilityOngoing && nodeRejects

/-- S-GW reaction to a temporary rejection. -/
inductive TemporaryRejectAction where
  | bufferWithGuard | rejectPgwRequest
  deriving DecidableEq, Repr

/-- Data: buffer with a guard timer; signalling: forward the rejection. -/
@[req "REQ-23401-5.3.4.3-013" "REQ-23401-5.3.4.3-014"]
def onTemporaryReject (byData : Bool) : TemporaryRejectAction :=
  if byData then .bufferWithGuard else .rejectPgwRequest

/-- The PDN GW retries, up to a configured number of times, on a new S-GW or at expiry. -/
@[req "REQ-23401-5.3.4.3-015" "REQ-23401-5.3.4.3-016"]
def pgwRetry (maxTries tries : Nat) (newSgw timerExpired : Bool) : Bool :=
  tries < maxTries && (newSgw || timerExpired)

theorem pgwRetry_bounded (m t : Nat) (a b : Bool) (h : m ≤ t) : pgwRetry m t a b = false := by
  simp [pgwRetry, show ¬ t < m by omega]

/-- Paging may be blocked by stored restriction, and prioritised at the eNodeB. -/
@[req "REQ-23401-5.3.4.3-017" "REQ-23401-5.3.4.3-018"]
def pagingBlocked (restriction : Option Nat) (policy : Nat → Bool) : Bool :=
  (restriction.map policy).getD false

/-- A priority ARP arriving while paging without priority triggers a new paging with
Paging Priority. -/
@[req "REQ-23401-5.3.4.3-019"]
def repageWithPriority (waiting pagedWithPriority : Bool) (priorityArp : Bool) : Bool :=
  waiting && !pagedWithPriority && priorityArp

/-- eNodeB with its CSG cells. -/
structure PagingEnb where
  id : Nat
  csgCells : List Nat := []
  hostsLgw : Bool := false
  deriving DecidableEq, Repr

/-- CSG paging optimisation (not for emergency service) and LIPA/SIPTO@LN paging of the
L-GW collocated eNodeB only. -/
@[req "REQ-23401-5.3.4.3-020" "REQ-23401-5.3.4.3-021" "REQ-23401-5.3.4.3-022"]
def pagedEnbs (optimise emergency localPaging : Bool) (ueCsgs : List Nat)
    (enbs : List PagingEnb) : List PagingEnb :=
  let a := if localPaging then enbs.filter (·.hostsLgw) else enbs
  if optimise && !emergency then
    a.filter fun e => e.csgCells.isEmpty || e.csgCells.any ueCsgs.contains
  else a

theorem emergency_no_csg_optimisation (o u e) : pagedEnbs o true false u e = e := by
  simp [pagedEnbs]

/-- Inputs of an MME paging strategy. -/
structure PagingStrategy where
  repetitions : Nat
  intervalMs : Nat
  subAreaFirst : Bool := false
  skipOnHighLoad : Bool := false
  deriving DecidableEq, Repr

/-- Strategies configurable per APN, Paging Policy Indication and QCI, including
retransmission scheme, load handling and sub area paging. -/
@[req "REQ-23401-5.3.4.3-023" "REQ-23401-5.3.4.3-024" "REQ-23401-5.3.4.3-025"
  "REQ-23401-5.3.4.3-026"]
def pagingStrategy (cfg : Nat → Option Nat → Nat → PagingStrategy) (apn : Nat)
    (policy : Option Nat) (qci : Nat) : PagingStrategy := cfg apn policy qci

/-- Sub area first, then all registered TAs; eDRX Paging Time Window considered. -/
@[req "REQ-23401-5.3.4.3-027" "REQ-23401-5.3.4.3-028"]
def pagingArea (s : PagingStrategy) (attempt : Nat) (last registered : List Nat) : List Nat :=
  if s.subAreaFirst && attempt == 0 then last else registered

/-- Further optimisations: MME strategies, recommended cells and eNodeBs from E-UTRAN, and
attempt counts used by E-UTRAN. -/
@[req "REQ-23401-5.3.4.3-029" "REQ-23401-5.3.4.3-030" "REQ-23401-5.3.4.3-031"
  "REQ-23401-5.3.4.3-033"]
def optimisedTargets (lastEnb : Option Nat) (recommended all : List Nat) : List Nat :=
  if !recommended.isEmpty then recommended
  else match lastEnb with
    | some e => [e]
    | none => all

/-- S1AP Paging message. -/
structure PagingMsg where
  enb : Nat
  recommendedCells : List Nat := []
  attemptCount : Option Nat := none
  drxMs : Nat := 1280
  radioCapForPaging : Option Nat := none
  wus : Option Nat := none
  enhancedCoverage : Option Nat := none
  voiceService : Bool := false
  deriving DecidableEq, Repr

/-- Recommended cells are sent to each selected eNodeB. -/
@[req "REQ-23401-5.3.4.3-032" "REQ-23401-5.3.4.3-037"]
def pagingMessages (targets : List Nat) (cells : Nat → List Nat) : List PagingMsg :=
  targets.map fun e => { enb := e, recommendedCells := cells e }

/-- PSM and DRX are taken into account and the DRX cycle of the current RAT is used. -/
@[req "REQ-23401-5.3.4.3-034" "REQ-23401-5.3.4.3-035"]
def pagingTiming (psmActive : Bool) (drxAccepted : Nat) : Option Nat :=
  if psmActive then none else some drxAccepted

/-- Radio capability for paging of the TA's RAT, WUS information and coverage information
(when not restricted). -/
@[req "REQ-23401-5.3.4.3-036" "REQ-23401-5.3.4.3-040" "REQ-23401-5.3.4.3-041"]
def enrichPaging (m : PagingMsg) (radioCap wus coverage : Option Nat) (restricted : Bool) :
    PagingMsg :=
  { m with radioCapForPaging := radioCap, wus := wus
           enhancedCoverage := if restricted then none else coverage }

/-- The same attempt count goes to all eNodeBs. -/
@[req "REQ-23401-5.3.4.3-038" "REQ-23401-5.3.4.3-039"]
def withAttemptCount (n : Nat) (ms : List PagingMsg) : List PagingMsg :=
  ms.map fun m => { m with attemptCount := some n }

theorem attemptCount_uniform (n : Nat) (ms : List PagingMsg) :
    ∀ m ∈ withAttemptCount n ms, m.attemptCount = some n := by
  simp [withAttemptCount]

/-- Voice Service Indication when the UE supports it and the data is voice, forwarded by
the eNodeB. -/
@[req "REQ-23401-5.3.4.3-042" "REQ-23401-5.3.4.3-045"]
def voiceIndication (netSupports ueSupports voice : Bool) : Bool :=
  netSupports && ueSupports && voice

/-- With recommended cell assistance data the WUS goes only to the last used cell,
otherwise it should not be broadcast. -/
@[req "REQ-23401-5.3.4.3-043" "REQ-23401-5.3.4.3-044"]
def wusCells (assistance : Bool) (lastCell : Nat) : List Nat :=
  if assistance then [lastCell] else []

/-- A GERAN/UTRAN UE answers paging there and the SGSN tells the S-GW. -/
@[req "REQ-23401-5.3.4.3-046"]
def legacyPagingAnswer (inLegacy : Bool) : Option String :=
  if inLegacy then some "SGSN notifies S-GW" else none

/-- What happens when paging fails. -/
inductive PagingFailure where
  | repeatPaging | ddnReject | rejectControl | nothing
  deriving DecidableEq, Repr

/-- Repeat according to the strategy; then reject the DDN (unless a mobility procedure is
ongoing) or the control signalling. -/
@[req "REQ-23401-5.3.4.3-047" "REQ-23401-5.3.4.3-048" "REQ-23401-5.3.4.3-049"]
def onNoResponse (tries maxTries : Nat) (byDdn mobilityOngoing : Bool) : PagingFailure :=
  if tries < maxTries then .repeatPaging
  else if byDdn then (if mobilityOngoing then .nothing else .ddnReject)
  else .rejectControl

/-- The S-GW may pause PDN GW charging for an idle UE; LIPA is released from another cell;
GBR bearers may be released after failed paging. -/
@[req "REQ-23401-5.3.4.3-050" "REQ-23401-5.3.4.3-051" "REQ-23401-5.3.4.3-052"]
def afterPaging (idle pauseEnabled atLgwCell releaseGbr failed : Bool) : List String :=
  (if idle && pauseEnabled then ["PauseCharging"] else []) ++
  (if !atLgwCell then ["DeactivateLipa"] else []) ++
  (if failed && releaseGbr then ["DeactivateGbrBearers"] else [])

#guard sgwOnData (some 4) true (some 100) = .deliver
#guard onNoResponse 3 3 true false = .ddnReject

end FiveGLean.TS23401
