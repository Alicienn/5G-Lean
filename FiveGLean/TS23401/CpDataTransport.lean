/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23401.ServiceRequest

/-!
# TS 23.401 clause 5.3.4B: data transport in Control Plane CIoT EPS Optimisation

Data in NAS PDUs, mobile originated and terminated transfer, release assistance, header
compression, establishment of S1-U on request and MT-EDT.
-/

namespace FiveGLean.TS23401

open FiveGLean.Spec

/-! ## General rules (5.3.4B.1) -/

/-- Transport of a PDU of a PDN connection. -/
inductive CpTransport where
  | nas (ebi : Nat) | s1u
  deriving DecidableEq, Repr

/-- NAS PDUs carry the EBI; once an S1-U bearer exists it is used. -/
@[req "REQ-23401-5.3.4B.1-001"]
def cpTransport (s1uEstablished : Bool) (ebi : Nat) : CpTransport :=
  if s1uEstablished then .s1u else .nas ebi

/-- SMS and EPC location requests use Data Transport, not the service request. -/
@[req "REQ-23401-5.3.4B.1-002"]
def usesDataTransport (cpCiot : Bool) (smsOrLocation : Bool) : Bool := cpCiot && smsOrLocation

/-- ROHC header compression may be applied to IP data. -/
@[req "REQ-23401-5.3.4B.1-003"]
def rohcApplies (ip configured : Bool) : Bool := ip && configured

/-- Security procedures complete before the HSS, MSC or S-GW are alerted and before
downlink NAS data. -/
@[req "REQ-23401-5.3.4B.1-004"]
def mayStartDownlink (securityPending : Bool) : Bool := !securityPending

/-! ## Release Assistance Information and header compression -/

/-- What the UE expects after its uplink data. -/
inductive ReleaseAssistance where
  | noFurther | oneDownlink
  deriving DecidableEq, Repr

/-- The UE may indicate it, at any time without user plane bearers. -/
@[req "REQ-23401-5.3.4B.2-002" "REQ-23401-5.3.4B.2-031" "REQ-23401-5.3.4B.3-031"]
def releaseAssistance (noUserPlane : Bool) (r : Option ReleaseAssistance) :
    Option ReleaseAssistance := if noUserPlane then r else none

/-- Header compression by sender, decompression by receiver: the round trip restores the
header for any compressor and decompressor that are inverse. -/
structure Rohc (H C : Type) where
  compress : H → C
  decompress : C → H
  inv : ∀ h, decompress (compress h) = h

/-- The UE and MME compress uplink and downlink headers before putting data in NAS and
decompress on reception. -/
@[req "REQ-23401-5.3.4B.2-001" "REQ-23401-5.3.4B.3-032" "REQ-23401-5.3.4B.2-033"
  "REQ-23401-5.3.4B.3-025"]
def Rohc.send {H C : Type} (r : Rohc H C) (configured : Bool) (h : H) : H ⊕ C :=
  if configured then .inr (r.compress h) else .inl h

/-- Receiver side. -/
@[req "REQ-23401-5.3.4B.2-009" "REQ-23401-5.3.4B.3-034" "REQ-23401-5.3.4B.3-028"]
def Rohc.receive {H C : Type} (r : Rohc H C) : H ⊕ C → H
  | .inl h => h
  | .inr c => r.decompress c

theorem rohc_round_trip {H C : Type} (r : Rohc H C) (b : Bool) (h : H) :
    r.receive (r.send b h) = h := by
  cases b <;> simp [Rohc.send, Rohc.receive, r.inv]

/-- UE and MME keep the ROHC context for the next ECM-CONNECTED period. -/
@[req "REQ-23401-5.3.4B.2-044" "REQ-23401-5.3.4B.3-035"]
def keepRohcContext {X : Type} (stored : Option X) (current : X) (entering : Bool) : Option X :=
  if entering then stored <|> some current else stored

/-! ## eNodeB side of establishment -/

/-- The eNodeB may fetch the negotiated QoS profile for NB-IoT if it has none. -/
@[req "REQ-23401-5.3.4B.2-003" "REQ-23401-5.3.4B.3-008"]
def fetchQosProfile (nbIot configured cached : Bool) : Bool := nbIot && configured && !cached

/-- MME codes are unique in overlapping pools of sharing operators. -/
@[req "REQ-23401-5.3.4B.2-004" "REQ-23401-5.3.4B.3-009"]
def mmecsUnique (pool : List Nat) : Bool := decide pool.Nodup

/-- The eNodeB may prioritise requests and fetch extra parameters such as radio
capabilities. -/
@[req "REQ-23401-5.3.4B.2-005" "REQ-23401-5.3.4B.3-010" "REQ-23401-5.3.4B.2-006"
  "REQ-23401-5.3.4B.3-011"]
def prioritise (priority : Nat → Nat) (requests : List Nat) : List Nat :=
  requests.mergeSort fun a b => priority b ≤ priority a

theorem prioritise_perm (p l) : (prioritise p l).Perm l := List.mergeSort_perm ..

/-- Coarse location over satellite NB-IoT. -/
@[req "REQ-23401-5.3.4B.2-007" "REQ-23401-5.3.4B.2-026" "REQ-23401-5.3.4B.3-015"]
def cpCoarseLocation := coarseLocation

/-- The eNodeB may use the location and may report the coverage level. -/
@[req "REQ-23401-5.3.4B.2-040" "REQ-23401-5.3.4B.3-027" "REQ-23401-5.3.4B.2-032"
  "REQ-23401-5.3.4B.3-033"]
def enbReports (needed changed : Bool) (level : Nat) : Option Nat :=
  if needed || changed then some level else none

/-- A back-off timer with the remaining Service Gap timer. -/
@[req "REQ-23401-5.3.4B.2-008"]
def cpBackoff := mmeBackoff

/-- The MME finishes EMM and ESM procedures before the steps that follow them. -/
@[req "REQ-23401-5.3.4B.2-010" "REQ-23401-5.3.4B.3-014"]
def dataStepsReady (pendingProcedures : Nat) : Bool := pendingProcedures == 0

/-- A store and forward MME may reject the NAS PDU, giving S&F information. -/
@[req "REQ-23401-5.3.4B.2-011" "REQ-23401-5.3.4B.2-039"]
def sfNasInfo (sfMode ueSupports : Bool) (wait list delivery : Option Nat) :=
  sfAcceptInfo ueSupports sfMode wait list delivery

/-- S11-U endpoint of the MME for downlink forwarding. -/
@[req "REQ-23401-5.3.4B.2-012" "REQ-23401-5.3.4B.3-016"]
def s11uEndpoint (address teid : Nat) : Nat × Nat := (address, teid)

/-- Radio capability sent down and stored by the eNodeB. -/
@[req "REQ-23401-5.3.4B.2-034"]
def storeRadioCap (current received : Option Nat) : Option Nat := received <|> current

/-! ## Reporting to the PDN GW -/

/-- Changes of location, CSG, serving network or time zone send a Modify Bearer Request
with the corresponding information. -/
structure ModifyInfo where
  location : Option Nat := none
  csg : Option Nat := none
  servingNetwork : Option Nat := none
  timeZone : Option Nat := none
  deriving DecidableEq, Repr

/-- Build the information to report; `none` when nothing changed. -/
@[req "REQ-23401-5.3.4B.2-013" "REQ-23401-5.3.4B.3-017" "REQ-23401-5.3.4B.2-014"
  "REQ-23401-5.3.4B.3-018"]
def modifyInfo (requested : Bool) (old new : ModifyInfo) : Option ModifyInfo :=
  let m : ModifyInfo :=
    { location := if requested && old.location != new.location then new.location else none
      csg := if requested && old.csg != new.csg then new.csg else none
      servingNetwork := if old.servingNetwork != new.servingNetwork then new.servingNetwork
        else none
      timeZone := if old.timeZone != new.timeZone then new.timeZone else none }
  if m = {} then none else some m

theorem modifyInfo_unchanged (r : Bool) (m) : modifyInfo r m m = none := by
  simp [modifyInfo]

/-- A changed time zone is reported. -/
@[req "REQ-23401-5.3.4B.2-015" "REQ-23401-5.3.4B.3-019"]
def reportsTimeZone (old new : Nat) : Bool := old != new

/-- NB-IoT is a RAT type of its own. -/
@[req "REQ-23401-5.3.4B.2-016" "REQ-23401-5.3.4B.3-020"]
def reportedRatCp (r : RatType) : ReportedRat := reportedRat r false

theorem nbIot_distinct : reportedRatCp .nbIot ≠ reportedRatCp .wbEutran := by decide

/-- MO Exception Data Counter: sent at once or aggregated. -/
@[req "REQ-23401-5.3.4B.2-017" "REQ-23401-5.3.4B.2-018" "REQ-23401-5.3.4B.2-020"
  "REQ-23401-5.3.4B.2-021"]
def sendCounter (immediate : Bool) (counter : Nat) : Option Nat :=
  if immediate then some counter else none

/-- NB-IoT "MO exception data" establishment cause is notified to the S-GW. -/
@[req "REQ-23401-5.3.4B.2-019"]
def notifyExceptionCause (nbIot moException : Bool) : Bool := nbIot && moException

/-- The S-GW updates the PDN GW: changes, LTE-M reporting, or pause stop / exception. -/
@[req "REQ-23401-5.3.4B.2-022" "REQ-23401-5.3.4B.3-021" "REQ-23401-5.3.4B.2-023"
  "REQ-23401-5.3.4B.3-022"]
def cpSgwUpdate (changes : ReportedChanges) (lteM flag : Bool) :
    Option PgwUpdate × Option ReportedRat :=
  (sgwPgwUpdate changes false false false, lteMToPgw lteM flag)

/-- Pause stop when no other update is due; otherwise exception notification. -/
@[req "REQ-23401-5.3.4B.2-024" "REQ-23401-5.3.4B.3-023" "REQ-23401-5.3.4B.2-025"]
def cpSgwFallback (sent paused exception : Bool) : Option PgwUpdate :=
  if sent then none
  else if paused then some .chargingPauseStop
  else if exception then some .exceptionNotify else none

/-- A Modify Bearer Request is answered with the uplink endpoint of the S-GW. -/
@[req "REQ-23401-5.3.4B.2-027" "REQ-23401-5.3.4B.3-024"]
def cpModifyResponse (sent : Bool) (address teid : Nat) : Option (Nat × Nat) :=
  if sent then some (address, teid) else none

/-- Without a Modify Bearer Request, downlink data still flows P-GW, S-GW, MME. -/
@[req "REQ-23401-5.3.4B.2-028"]
def downlinkPath : List String := ["PGW", "SGW", "MME"]

/-! ## Delivery and release -/

/-- After NAS transfer: skip the later steps without downlink data; the eNodeB releases on
inactivity; more NAS PDUs may flow while RRC is up. -/
@[req "REQ-23401-5.3.4B.2-029" "REQ-23401-5.3.4B.2-030"]
def laterSteps (downlinkData rrcActive : Bool) : List String :=
  (if downlinkData then ["DownlinkNas", "Delivery"] else []) ++
  (if rrcActive then ["MoreNasPdus"] else [])

/-- With downlink data announced as the last, the MME releases the S1 context right after it
unless more MT traffic is pending or S1-U exists. -/
@[req "REQ-23401-5.3.4B.2-035"]
def releaseAfterData (r : Option ReleaseAssistance) (morePending s1u : Bool) : Bool :=
  r == some .oneDownlink && !morePending && !s1u

/-- End Indication "no further data" for EDT sessions or MT-EDT. -/
@[req "REQ-23401-5.3.4B.2-036" "REQ-23401-5.3.4B.2-037" "REQ-23401-5.3.4B.6-004"]
def endIndication (edtSession downlinkData : Bool) : Bool := edtSession || downlinkData

/-- With End Indication the eNodeB may send RRCEarlyDataComplete with the NAS payload. -/
@[req "REQ-23401-5.3.4B.2-041"]
def earlyDataComplete (endIndicated : Bool) (nas : List UInt8) : Option (List UInt8) :=
  if endIndicated then some nas else none

/-- NAS retransmission timers set for the worst delay in NB-IoT or CE mode B. -/
@[req "REQ-23401-5.3.4B.2-038" "REQ-23401-5.3.4B.3-026"]
def nasTimer (nbIot ceModeB ceRestricted : Bool) (normal worst : Nat) : Nat :=
  if nbIot || (ceModeB && !ceRestricted) then max normal worst else normal

theorem nasTimer_ge (a b c : Bool) (n w : Nat) : n ≤ nasTimer a b c n w := by
  unfold nasTimer; split <;> omega

/-- Delivery result from the eNodeB: retry then report failure to the SCEF, or confirm. -/
inductive DeliveryOutcome where
  | resend | reportFailure | reportSuccess | none_
  deriving DecidableEq, Repr

/-- Non delivery and delivery indications (T6a data). -/
@[req "REQ-23401-5.3.4B.2-042" "REQ-23401-5.3.4B.3-029" "REQ-23401-5.3.4B.2-043"
  "REQ-23401-5.3.4B.3-030"]
def onDelivery (delivered reachedAgain t6a : Bool) : DeliveryOutcome :=
  if delivered then (if t6a then .reportSuccess else .none_)
  else if reachedAgain then .resend
  else if t6a then .reportFailure else .none_

/-! ## Mobile terminated data transport (5.3.4B.3) -/

/-- The buffering timer is cancelled when the S1 endpoint arrives in time. -/
@[req "REQ-23401-5.3.4B.3-001"]
def mtTimerCancelled (endpointArrivedBeforeExpiry : Bool) : Bool := endpointArrivedBeforeExpiry

/-- Extended buffering in the MME for UEs in power saving, honouring the SLA. -/
@[req "REQ-23401-5.3.4B.3-002" "REQ-23401-5.3.4B.3-005" "REQ-23401-5.3.4B.3-003"]
def mtExtendedBuffering (operator : Bool) (r : Reachability) : Bool := extendedBuffering operator r

/-- Guard timer at the S-GW after a temporary rejection of a data DDN. -/
@[req "REQ-23401-5.3.4B.3-004"]
def mtGuard (byData : Bool) : TemporaryRejectAction := onTemporaryReject byData

/-- Paging repetition and failure handling. -/
@[req "REQ-23401-5.3.4B.3-006" "REQ-23401-5.3.4B.3-012"]
def mtNoResponse := onNoResponse

/-- Paging Restriction Information accepted or rejected by policy. -/
@[req "REQ-23401-5.3.4B.3-007"]
def mtRestriction := updateRestriction

/-- Charging pause while idle. -/
@[req "REQ-23401-5.3.4B.3-013"]
def mtPause (idle enabled : Bool) : Bool := idle && enabled

/-! ## Establishment of user plane (5.3.4B.4) -/

/-- A UE asks for user plane bearers with a Control Plane Service Request with active
flag; the MME sets up S1-U or rejects. -/
@[req "REQ-23401-5.3.4B.4-001" "REQ-23401-5.3.4B.4-002" "REQ-23401-5.3.4B.4-003"]
def cpServiceRequest (activeFlag canHandle : Bool) : Option Bool :=
  if activeFlag then some canHandle else none

/-- CSG checks at the cell: rejected without valid subscription, the UE then drops it. -/
@[req "REQ-23401-5.3.4B.4-004" "REQ-23401-5.3.4B.4-005"]
def cpCsgCheck (s : Subscription) (now : Nat) (csgId : Option Nat) (mode : Option Bool) : Bool :=
  match csgId with
  | some c => !isCsgCell (some c) mode || csgValid s now c
  | none => true

/-- Remaining uplink data goes over S11-U, then S11-U bearers are released. -/
@[req "REQ-23401-5.3.4B.4-006"]
def releaseS11u (pendingUl : List Nat) (release : Bool) : List String :=
  (pendingUl.map fun p => "ul:" ++ toString p) ++ (if release then ["ReleaseAccessBearers"] else [])

/-- Hybrid cell membership indication. -/
@[req "REQ-23401-5.3.4B.4-007"]
def cpMembership (hybrid member : Bool) : Option Bool := if hybrid then some member else none

/-- A bearer of the CP to UP switch. -/
structure CpBearer where
  ebi : Nat
  defaultEbi : Nat
  radio : Bool
  cpOnly : Bool
  deriving DecidableEq, Repr

/-- The UE keeps Control Plane Only bearers without radio bearers, removes other bearers
without radio and those of a default bearer lacking radio. -/
def cpSync (l : List CpBearer) : List CpBearer :=
  l.filter fun b => (b.radio || b.cpOnly) &&
    l.any fun d => d.ebi == b.defaultEbi && (d.radio || d.cpOnly)

@[req "REQ-23401-5.3.4B.4-008" "REQ-23401-5.3.4B.4-009"]
theorem cpSync_radio_or_cpOnly (l : List CpBearer) (b : CpBearer) (h : b ∈ cpSync l) :
    b.radio = true ∨ b.cpOnly = true := by
  simp [cpSync] at h
  exact h.2.1

/-- Data goes over user plane bearers except for Control Plane Only bearers. -/
@[req "REQ-23401-5.3.4B.4-010"]
def bearerPath (b : CpBearer) : CpTransport :=
  if b.radio && !b.cpOnly then .s1u else .nas b.ebi

theorem cpOnly_stays_nas (b : CpBearer) (h : b.cpOnly = true) : bearerPath b = .nas b.ebi := by
  simp [bearerPath, h]

/-- Modify Access Bearers may be used; answers as in the service request. -/
@[req "REQ-23401-5.3.4B.4-011" "REQ-23401-5.3.4B.4-012" "REQ-23401-5.3.4B.4-013"]
def cpModifyAccess (sgwSupports pgwNeeded useIt unpauseOnly : Bool) (address teid : Nat) :
    Bool × SgwAnswer :=
  (useModifyAccessBearers sgwSupports pgwNeeded useIt,
    sgwAnswerAccess pgwNeeded unpauseOnly address teid)

/-! ## Intra NB-IoT relocation and MT-EDT (5.3.4B.5 and 5.3.4B.6) -/

/-- eNodeB CP Relocation Indication for intra NB-IoT mobility. -/
@[req "REQ-23401-5.3.4B.5-001"]
def usesCpRelocation (intraNbIot cpCiot : Bool) : Bool := intraNbIot && cpCiot

/-- Downlink data size reported by the S-GW, carried in paging and used by the eNodeB. -/
@[req "REQ-23401-5.3.4B.6-001" "REQ-23401-5.3.4B.6-002" "REQ-23401-5.3.4B.6-003"]
def mtEdtSize (applicable : Bool) (size : Nat) : Option Nat :=
  if applicable then some size else none

#guard releaseAfterData (some .oneDownlink) false false
#guard onDelivery false false true = .reportFailure

end FiveGLean.TS23401
