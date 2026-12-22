/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38300.Ntn

/-!
# TS 38.300 clauses 16.15 to 22: XR, ECN and TSN transport, aerial UEs, air-to-ground, AI/ML,
multi-path, ambient IoT, interference management, small data transmission, MUSIM, QoE and AI/ML
for the air interface
-/

namespace FiveGLean.TS38300

open FiveGLean.Spec

/-! ## XR: PDU sets and bursts (16.15) -/

/-- PDU Set QoS parameters, optionally given by the SMF in the QoS profile. -/
structure PduSetQos where
  /-- Upper bound from the reception of the first PDU to the reception of all PDUs of the set. -/
  delayBudgetMs : Nat
  errorRate : Nat
  deriving DecidableEq, Repr

@[req "REQ-38300-16.15.2-001" "REQ-38300-16.15.2-002" "REQ-38300-16.15.2-003"]
def withinDelayBudget (q : PduSetQos) (firstMs lastMs : Nat) : Bool :=
  lastMs - firstMs ≤ q.delayBudgetMs

/-- PDU Set information the UPF may put in the GTP-U header. -/
structure PduSetInfo where
  sequenceNumber : Nat
  endPdu : Bool
  pduSequenceNumber : Nat
  sizeBytes : Nat
  importance : Nat
  deriving DecidableEq, Repr

@[req "REQ-38300-16.15.2-004" "REQ-38300-16.15.2-005" "REQ-38300-16.15.2-006"
  "REQ-38300-16.15.2-007"]
def pduSetMarking (setSn index total size importance : Nat) : PduSetInfo :=
  ⟨setSn, index + 1 == total, index, size, importance⟩

theorem last_pdu_marked (s n sz i : Nat) : (pduSetMarking s n (n + 1) sz i).endPdu = true := by
  simp [pduSetMarking]

@[req "REQ-38300-16.15.2-008" "REQ-38300-16.15.2-009"]
def importantFirst (sets : List PduSetInfo) : List PduSetInfo :=
  sets.mergeSort fun a b => a.importance ≤ b.importance

theorem importance_keeps_sets (l : List PduSetInfo) : (importantFirst l).length = l.length := by
  simp [importantFirst]

/-- Traffic assistance information (TSCAI, for GBR and non-GBR flows). -/
structure XrTscai where
  periodicityDl : Option Nat := none
  periodicityUl : Option Nat := none
  n6Jitter : Option (Nat × Nat) := none
  deriving DecidableEq, Repr

@[req "REQ-38300-16.15.2-010" "REQ-38300-16.15.2-011" "REQ-38300-16.15.2-012"]
def xrAssistance (dl ul : Option Nat) (jitter : Option (Nat × Nat)) : XrTscai := ⟨dl, ul, jitter⟩

/-- Burst information in the downlink GTP-U header, usable to send the UE back to sleep and to
schedule, and the Multi-modal Service ID. -/
structure XrBurst where
  endOfDataBurst : Bool := false
  burstSize : Option Nat := none
  timeToNextBurst : Option Nat := none
  mmsid : Option Nat := none
  deriving DecidableEq, Repr

@[req "REQ-38300-16.15.2-013" "REQ-38300-16.15.2-014" "REQ-38300-16.15.2-015"
  "REQ-38300-16.15.2-016"]
def sleepUntil (b : XrBurst) (now : Nat) : Option Nat :=
  if b.endOfDataBurst then b.timeToNextBurst.map (now + ·) else none

@[req "REQ-38300-16.15.2-017"]
def withMmsid (b : XrBurst) (id : Nat) : XrBurst := { b with mmsid := some id }

/-- DRX cycles with rational periods (in milliseconds, numerator and denominator) match frame
rates such as 60 fps (50/3 ms). -/
@[req "REQ-38300-16.15.3-001"]
def drxForFrameRate (fps : Nat) : Nat × Nat :=
  (1000 / Nat.gcd 1000 fps, fps / Nat.gcd 1000 fps)

example : drxForFrameRate 60 = (50, 3) := by decide

/-- Configured grants may be used without monitoring grants for their UL retransmissions. -/
@[req "REQ-38300-16.15.3-002"]
def monitorCgRetx (skipConfigured : Bool) : Bool := !skipConfigured

/-- At handover the target may use the burst arrival time of the source with its SFN offset. -/
@[req "REQ-38300-16.15.4.2.1-001"]
def targetBurstArrival (sourceArrival sfnOffset : Nat) : Nat := sourceArrival + sfnOffset

/-- With PSIHI set, the loss of one PDU makes the rest of the set discardable. -/
@[req "REQ-38300-16.15.4.2.2-001"]
def discardableAfterLoss (psihi : Bool) (lost : Nat) (set : List Nat) : List Nat :=
  if psihi && set.contains lost then set.filter (· != lost) else []

/-- Discard of PDU sets: the UE may be configured per DRB; the gNB may discard downlink by its own
choice from delay budget, importance and PSIHI, and by importance under congestion. -/
@[req "REQ-38300-16.15.4.2.2-002" "REQ-38300-16.15.4.2.2-003" "REQ-38300-16.15.4.2.2-004"]
def congestionDiscard (threshold : Nat) (congested : Bool) (sets : List PduSetInfo) :
    List PduSetInfo :=
  if congested then sets.filter (·.importance < threshold) else sets

theorem no_discard_without_congestion (t : Nat) (s : List PduSetInfo) :
    congestionDiscard t false s = s := rfl

/-- A logical channel may get an additional priority when buffered data is close to its discard
time. -/
@[req "REQ-38300-16.15.4.2.3-001"]
def effectivePriority (base : Nat) (additional : Option Nat) (remaining : List Nat)
    (threshold : Nat) : Nat :=
  if remaining.any (· < threshold) then additional.getD base else base

/-- Retransmission of an RLC SDU may be triggered below the remaining-time threshold. -/
@[req "REQ-38300-16.15.4.2.4-001"]
def urgentRetransmit (remaining threshold : Nat) : Bool := remaining < threshold

/-- The 5GC may mark a QoS flow as allowing uplink rate adaptation. -/
@[req "REQ-38300-16.15.4.2.5-001"]
def rateAdaptable (flag : Option Bool) : Bool := flag.getD false

/-- At a change to a node supporting PDU Set handling, marked and unmarked PDUs of the same flow
may arrive; their handling is up to implementation. -/
@[req "REQ-38300-16.15.5-001"]
def mergeMarked (handling : List (Option PduSetInfo) → List (Option PduSetInfo))
    (forwarded fromUpf : List (Option PduSetInfo)) : List (Option PduSetInfo) :=
  handling (forwarded ++ fromUpf)

/-- A measurement gap occasion may be cancelled by DCI, and the UE may recommend a ratio. -/
@[req "REQ-38300-16.15.6-001" "REQ-38300-16.15.6-002"]
def gapActive (occasion : Nat) (cancelled : List Nat) : Bool := !cancelled.contains occasion

/-! ## ECN, TSN transport, aerial UEs, air-to-ground (16.16 - 16.19) -/

/-- With L4S marking enabled the gNB should set the CE codepoint in SDAP SDUs, per the IETF
recommendations: only ECN-capable packets are marked when congested. -/
@[req "REQ-38300-16.16-001"]
def markEcn (enabled congested : Bool) (ecn : Fin 4) : Fin 4 :=
  if enabled && congested && ecn.val == 1 then 3 else ecn

theorem no_marking_of_not_ect (e c : Bool) : markEcn e c 0 = 0 := by
  unfold markEcn; simp

/-- A TSN-enabled transport network may be supported. -/
@[req "REQ-38300-16.17-001"]
def tsnTransport (supported : Bool) : String := if supported then "TSN" else "IP"

/-- The UAV frequency priority (from SIB2 or SIB4) may apply to an aerial UE, optionally only in
an altitude range; the gNB should report flight information with time stamps. -/
@[req "REQ-38300-16.18.10-001" "REQ-38300-16.18.10-002"]
def uavFrequencyPreferred (aerial : Bool) (range : Option (Int × Int)) (altitude : Int) : Bool :=
  aerial && range.all fun r => r.1 ≤ altitude && altitude ≤ r.2

@[req "REQ-38300-16.18.11-001"]
def flightReport (received : Option (List Int)) (time : Nat) : Option (List Int × Nat) :=
  received.map (·, time)

/-- ATG: the UE needs GNSS position and gNB location, pre-compensates the gNB round trip, keeps TA
updated in connected mode and may report it. -/
@[req "REQ-38300-16.19.2.2-001" "REQ-38300-16.19.2.2-002" "REQ-38300-16.19.2.2-003"
  "REQ-38300-16.19.2.2-004"]
def atgTa (gnss gnbLocation : Option (Int × Int)) (rttOfDistance : Int × Int → Int × Int → Nat) :
    Option Nat :=
  match gnss, gnbLocation with
  | some u, some g => some (rttOfDistance u g)
  | _, _ => none

theorem atg_needs_positions (f : Int × Int → Int × Int → Nat) (g : Option (Int × Int)) :
    atgTa none g f = none := rfl

/-- ATG conditional handover: event A4 and location conditions. -/
@[req "REQ-38300-16.19.3.2.2-001" "REQ-38300-16.19.3.2.2-002" "REQ-38300-16.19.3.2.2-003"]
def atgChoTriggers : List ExtraChoTrigger := [.a4, .locationBased]

theorem atg_subset_ntn : atgChoTriggers ⊆ ntnChoTriggers := by
  intro x hx
  simp [atgChoTriggers] at hx
  rcases hx with rfl | rfl <;> simp [ntnChoTriggers]

/-! ## AI/ML for NG-RAN (16.20) -/

/-- Placement of model training and inference. -/
structure AiPlacement where
  trainingInOam : Bool
  inferenceInRan : Bool := true
  deriving DecidableEq, Repr

@[req "REQ-38300-16.20.2-001" "REQ-38300-16.20.2-002" "REQ-38300-16.20.2-003"]
def aiScenarios : List AiPlacement := [⟨true, true⟩, ⟨false, true⟩]

theorem inference_in_ran : ∀ s ∈ aiScenarios, s.inferenceInRan = true := by decide

/-- A node may predict coverage issues and future coverage states, notify neighbours with cause
and time, and cancel earlier notifications. -/
structure FutureCoverage where
  cell : Nat
  state : Nat
  cause : Nat
  time : Nat
  deriving DecidableEq, Repr

@[req "REQ-38300-16.20.3-001" "REQ-38300-16.20.3-002" "REQ-38300-16.20.3-003"]
def updatePredictions (pending predicted : List FutureCoverage) (cancelled : List Nat) :
    List FutureCoverage :=
  pending.filter (!cancelled.contains ·.cell) ++ predicted

/-- OAM may configure Continuous Management-based MDT towards NG-RAN. -/
@[req "REQ-38300-16.20.4-001"]
def continuousMdt (configured : Bool) : Option String := if configured then some "M-based MDT" else none

/-! ## Multi-path relaying (16.21) -/

/-- Direct and indirect paths of a multi-path remote UE. -/
structure MultiPath where
  directGnb : Nat
  indirectGnb : Nat
  relayState : UeRrc
  deriving DecidableEq, Repr

/-- Both paths are in the same gNB. -/
@[req "REQ-38300-16.21.3.1-001"]
def multiPathValid (m : MultiPath) : Bool := m.directGnb == m.indirectGnb

/-- A relay in IDLE or INACTIVE is triggered to CONNECTED after a path addition or change
command. -/
@[req "REQ-38300-16.21.3.1-002" "REQ-38300-16.21.3.1-003"]
def triggerRelay (m : MultiPath) : MultiPath := { m with relayState := .connected }

theorem relay_connected (m : MultiPath) : (triggerRelay m).relayState = .connected := rfl

/-- The remote UE may report measurements; failure of a direct path addition or change triggers
re-establishment. -/
@[req "REQ-38300-16.21.3.1-004" "REQ-38300-16.21.3.1-005"]
def onDirectPathResult (success : Bool) (measurements : List Int) : String × List Int :=
  (if success then "continue" else "RRCReestablishment", measurements)

/-! ## Ambient IoT (16.23) -/

/-- An A-IoT area identity: a PLMN (possibly with a NID) and an area code. -/
structure AiotAreaId where
  plmn : Nat
  nid : Option Nat := none
  areaCode : Nat
  deriving DecidableEq, Repr

@[req "REQ-38300-16.23.2-007"]
def aiotAreaId (plmn : Nat) (nid : Option Nat) (code : Nat) : AiotAreaId := ⟨plmn, nid, code⟩

/-- A reader served by a gNB and its area. -/
structure Reader where
  id : Nat
  area : AiotAreaId
  deriving DecidableEq, Repr

/-- What the AIOTF asks for: nothing, areas, or readers. -/
structure RequestedArea where
  areas : List AiotAreaId := []
  readers : List Nat := []
  deriving DecidableEq, Repr

/-- A gNB may support A-IoT radio; an area may gather readers of one or several gNBs; the AIOTF may
ask for an area by A-IoT Areas or reader lists. -/
@[req "REQ-38300-16.23.2-001" "REQ-38300-16.23.2-002" "REQ-38300-16.23.2-003"
  "REQ-38300-16.23.2-004"]
def requestedArea (areas : List AiotAreaId) (readers : List Nat) : RequestedArea := ⟨areas, readers⟩

/-- Readers selected for inventory: all when nothing is requested, those of the areas, or those of
the reader list. -/
@[req "REQ-38300-16.23.6-001" "REQ-38300-16.23.6-002" "REQ-38300-16.23.6-003"]
def selectReaders (served : List Reader) (req : RequestedArea) : List Reader :=
  if req.areas.isEmpty && req.readers.isEmpty then served
  else served.filter fun r => req.areas.contains r.area || req.readers.contains r.id

theorem no_request_selects_all (s : List Reader) : selectReaders s {} = s := rfl

theorem selected_are_served (s : List Reader) (q : RequestedArea) : selectReaders s q ⊆ s := by
  unfold selectReaders
  split
  · exact List.Subset.refl _
  · exact List.filter_sublist.subset

/-- The AIOTF may know reader locations from OAM and use device locations. -/
@[req "REQ-38300-16.23.2-005" "REQ-38300-16.23.2-006" "REQ-38300-16.23.10-001"]
def readerLocation (oam : List (Nat × Nat)) (reader : Nat) : Option Nat := oam.lookup reader

/-- Channel coding may be omitted on an A-IoT physical channel. -/
@[req "REQ-38300-16.23.4.3.1-001"]
def channelCoding (code : Option (List Bool → List Bool)) (bits : List Bool) : List Bool :=
  (code.map (· bits)).getD bits

/-- A-IoT paging: zero or one identifier, addressing one device or a group. -/
inductive PagingIdentity where
  | permanent (id : Nat)
  | temporary (id : Nat)
  | filtering (mask value : Nat)
  deriving DecidableEq, Repr

@[req "REQ-38300-16.23.5.2-001" "REQ-38300-16.23.5.2-002"]
def aiotAddressed (identity : Option PagingIdentity) (permanent temporary : Nat) : Bool :=
  match identity with
  | none => true
  | some (.permanent i) => i == permanent
  | some (.temporary i) => i == temporary
  | some (.filtering m v) => permanent &&& m == v

/-- A-IoT random access: monitor the access trigger, send MSG1 in the selected occasion, re-access
after a failed contention resolution or a NACK on the same transaction, and use the dedicated
resource in contention-free access. -/
inductive AiotAction where
  | msg1
  | reaccess
  | dedicatedData
  | wait
  deriving DecidableEq, Repr

@[req "REQ-38300-16.23.5.3-001" "REQ-38300-16.23.5.3-002" "REQ-38300-16.23.5.3-003"
  "REQ-38300-16.23.5.4.1-001"]
def aiotOnPaging (transaction : Nat) (failed : Option Nat) (dedicated : Bool) : AiotAction :=
  if failed == some transaction then .reaccess
  else if dedicated then .dedicatedData else .msg1

theorem reaccess_same_transaction (t : Nat) (d : Bool) : aiotOnPaging t (some t) d = .reaccess := by
  simp [aiotOnPaging]

/-- A reader without an upper-layer answer yet may schedule another D2R transmission later. -/
@[req "REQ-38300-16.23.5.4.1-002"]
def followUp (answerAvailable : Bool) : Option String :=
  if answerAvailable then none else some "R2D follow-up"

/-- Inventory assistance and follow-on command indication; several reports may be sent. -/
@[req "REQ-38300-16.23.6-004" "REQ-38300-16.23.6-005" "REQ-38300-16.23.6-006"]
def inventoryReports (deviceIds : List Nat) (perReport : Nat) : List (List Nat) :=
  if _h : perReport = 0 ∨ deviceIds.length ≤ perReport then [deviceIds]
  else deviceIds.take perReport :: inventoryReports (deviceIds.drop perReport) perReport
termination_by deviceIds.length
decreasing_by
  simp only [List.length_drop]; omega

theorem reports_cover_devices (l : List Nat) (n : Nat) : (inventoryReports l n).flatten = l := by
  fun_induction inventoryReports l n <;> simp_all

/-! ## Remote and cross-link interference (17) -/

/-- Remote interference management involves victim and aggressor cells coordinated by their
gNBs. -/
@[req "REQ-38300-17.1-001"]
def rimCells (victims aggressors : List Nat) : List Nat := victims ++ aggressors

/-- Cross-link interference: UE-to-UE between neighbour cells with different TDD patterns or
within an SBFD cell, and gNB-to-gNB; directions of a slot in two cells. -/
@[req "REQ-38300-17.2-001" "REQ-38300-17.2-002" "REQ-38300-17.2-005"]
def cliPossible (uplinkA downlinkB : Bool) : Bool := uplinkA && downlinkB

/-- A victim gNB may ask neighbours for SRS resources; they may return them, and should evaluate
and mitigate. -/
@[req "REQ-38300-17.2-003" "REQ-38300-17.2-004" "REQ-38300-17.2-006"]
def srsReportRequest (victimAsks : Bool) (srs : List Nat) : List Nat :=
  if victimAsks then srs else []

/-! ## Small data transmission (18) -/

/-- The network should not reject a resume when DL data on an SDT bearer is transmitted. -/
@[req "REQ-38300-18.0-001"]
def sdtResponse (dlDataOnSdtBearer wantsReject : Bool) : String :=
  if wantsReject && !dlDataOnSdtBearer then "RRCReject" else "RRCRelease or RRCResume"

theorem no_reject_with_dl_data (w : Bool) : sdtResponse true w ≠ "RRCReject" := by
  cases w <;> decide

/-- ROHC continuity may be configured for the PCell of release or a cell of the RNA; CG-SDT may be
limited by a maximum time to the next occasion. -/
@[req "REQ-38300-18.0-002" "REQ-38300-18.0-003"]
def cgSdtAllowed (nextOccasionIn : Nat) (maxWait : Option Nat) : Bool :=
  maxWait.all (nextOccasionIn ≤ ·)

/-- The receiving gNB may give SDT assistance information, ask to end the session, give DL
forwarding addresses, and release a partial context. -/
@[req "REQ-38300-18.1-001" "REQ-38300-18.1-002" "REQ-38300-18.2-001" "REQ-38300-18.2-002"]
def sdtTermination (morePackets radioProblem : Bool) : Option String :=
  if !morePackets || radioProblem then some "UE Context Retrieve Confirmation" else none

@[req "REQ-38300-18.3-001"]
def releasePartialContext (partialContexts : List Nat) (ue : Nat) : List Nat :=
  partialContexts.filter (· != ue)

/-- The state after `RRCRelease`: INACTIVE with suspension, or CONNECTED after a resume. -/
@[req "REQ-38300-18.3-002"]
def stateAfterSdtRelease (suspend resumeInitiated : Bool) : UeRrc :=
  if resumeInitiated then .connected else if suspend then .inactive else .idle

/-- MT-SDT: the last serving gNB may spread the information in RAN paging, and the UE may resume
with the MT-SDT cause. -/
@[req "REQ-38300-18.4-001" "REQ-38300-18.4-002"]
def mtSdtCause (paged ueDecides : Bool) : Option String :=
  if paged && ueDecides then some "mt-SDT" else none

/-! ## MUSIM (20) -/

/-- MUSIM enhancements. -/
inductive Musim where
  | pagingCollisionAvoidance
  | switchingNotification
  | capabilityRestriction
  deriving DecidableEq, Repr

@[req "REQ-38300-20.1-001" "REQ-38300-20.1-002" "REQ-38300-20.1-003" "REQ-38300-20.1-004"]
def musimEnhancements : List Musim :=
  [.pagingCollisionAvoidance, .switchingNotification, .capabilityRestriction]

/-- A device may detect and avoid paging collisions. -/
@[req "REQ-38300-20.2-001"]
def pagingCollision (posA posB : List Nat) : Bool := posA.any posB.contains

/-- Before switching from network A, the device should say whether it leaves or stays in
CONNECTED; it may give preference for periodic gap priorities, and A should give at least one of
the requested gap patterns or none. -/
@[req "REQ-38300-20.3-001" "REQ-38300-20.3-002"]
def switchNotice (stayConnected : Bool) : String :=
  if stayConnected then "stay in RRC_CONNECTED" else "leave RRC_CONNECTED"

@[req "REQ-38300-20.3-003"]
def grantedGaps (requested granted : List Nat) : Bool :=
  granted.all requested.contains

@[req "REQ-38300-20.3-004"]
def gapsWithPriority (gaps : List Nat) (priority : Nat → Nat) : List (Nat × Nat) :=
  gaps.map fun g => (g, priority g)

theorem every_gap_has_priority (g : List Nat) (p : Nat → Nat) :
    (gapsWithPriority g p).map (·.1) = g := by
  simp [gapsWithPriority, Function.comp_def]

/-- Temporary capability restriction, or removal of it, may be indicated, only after the network
signals that it is allowed. -/
@[req "REQ-38300-20.4-001" "REQ-38300-20.4-002"]
def restrictionRequest (allowed needed : Bool) : Bool := allowed && needed

theorem no_restriction_without_permission (n : Bool) : restrictionRequest false n = false := rfl

/-! ## Application layer (QoE) measurements (21) -/

/-- Reports larger than a PDCP SDU may be segmented; the UE may report session start and stop. -/
@[req "REQ-38300-21.2.1-001" "REQ-38300-21.2.1-002"]
def qoeSegments (segmentation : Bool) (maxSdu : Nat) (report : List UInt8) : List (List UInt8) :=
  if segmentation then rrcSegments maxSdu report else [report]

theorem qoe_segments_reassemble (s : Bool) (m : Nat) (r : List UInt8) :
    (qoeSegments s m r).flatten = r := by
  cases s <;> simp [qoeSegments, rrcSegments_reassemble]

/-- OAM assistance may drive pause and resume in overload. -/
@[req "REQ-38300-21.2.3-001"]
def qoePaused (overload lowPriority : Bool) : Bool := overload && lowPriority

/-- MBS broadcast QoE may continue in INACTIVE and IDLE, with stored configuration; the UE should
not connect only to send reports; the gNB should keep a signalling-based configuration rather
than replace it by a management-based one; collection continues across delivery mode changes. -/
@[req "REQ-38300-21.2.4-001" "REQ-38300-21.2.4-002" "REQ-38300-21.2.4-003"
  "REQ-38300-21.2.4-004"]
def keepQoeConfig (signalling managementArrives : Bool) : Bool := signalling || !managementArrives

@[req "REQ-38300-21.2.4-005"]
def connectForReports (otherReason : Bool) (_storedReports : Nat) : Bool := otherReason

/-- At handover the source may transmit the configurations, and the target decides which to keep
for signalling-based QoE. -/
@[req "REQ-38300-21.3-001" "REQ-38300-21.3-002"]
def keptAtTarget (fromSource : List Nat) (keep : Nat → Bool) : List Nat := fromSource.filter keep

/-- A RAN visible QoE configuration is modified by release and new configuration with the same
reference. -/
@[req "REQ-38300-21.4-001"]
def reconfigureRanQoe (configs : List (Nat × Nat)) (ref config : Nat) : List (Nat × Nat) :=
  (ref, config) :: configs.filter (·.1 != ref)

theorem one_config_per_reference (c : List (Nat × Nat)) (r v : Nat) :
    (reconfigureRanQoe c r v).filter (·.1 == r) = [(r, v)] := by
  simp [reconfigureRanQoe, List.filter_filter]

/-- QoE analysis may use immediate MDT, activated and deactivated by OAM, for instance at session
stop. -/
@[req "REQ-38300-21.5-001" "REQ-38300-21.5-002" "REQ-38300-21.5-003"]
def mdtActive (activated sessionStopped : Bool) : Bool := activated && !sessionStopped

/-! ## AI/ML for the air interface (22) -/

/-- Temporal-domain beam prediction: predict one beam set from past measurements of another. -/
@[req "REQ-38300-22.2.1-001"]
def predictBeams (model : List (List Int) → List Int) (history : List (List Int)) : List Int :=
  model history

/-- Functionality management: the gNB may ask for UE capabilities and give inference
configuration with an associated ID, deactivates or releases a functionality the UE reports as
inapplicable, and the UE may get the target's configuration in the handover command. -/
structure Inference where
  functionality : Nat
  associatedId : Nat
  active : Bool
  deriving DecidableEq, Repr

@[req "REQ-38300-22.2.3-001" "REQ-38300-22.2.3-002" "REQ-38300-22.2.3-004"]
def inferenceFromHandover (command : Option Inference) (current : Option Inference) :
    Option Inference := command.or current

@[req "REQ-38300-22.2.3-003"]
def onInapplicable (configs : List Inference) (f : Nat) : List Inference :=
  configs.map fun c => if c.functionality == f then { c with active := false } else c

theorem inapplicable_deactivated (l : List Inference) (f : Nat) (c : Inference)
    (h : c ∈ onInapplicable l f) (hf : c.functionality = f) : c.active = false := by
  simp [onInapplicable] at h
  obtain ⟨a, _, ha⟩ := h
  split at ha
  · subst ha; rfl
  · next hn => subst ha; exact absurd hf hn

/-- On low power state the gNB should release the data collection configuration of the network
side model; it may tell the UE whether to keep logged data at handover. -/
@[req "REQ-38300-22.5.1-001" "REQ-38300-22.5.1-002"]
def dataCollectionAfter (lowPower keepLogged : Bool) (config : Option Nat) (logged : List Nat) :
    Option Nat × List Nat :=
  (if lowPower then none else config, if keepLogged then logged else [])

end FiveGLean.TS38300
