/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36300.HomeNodes

/-!
# TS 36.300 clauses 7 and 9.1: RRC states, NAS transport, early data transmission and system
information

The CB-Msg3 early data transmission is a small state machine (the UE has at most one ongoing
attempt) with the answers the network may give; preconfigured uplink resources (PUR) and
secondary cell states are modelled the same way.
-/

namespace FiveGLean.TS36300

open FiveGLean.Spec

/-! ## RRC states (7.2) -/

inductive RrcState where
  /-- `identity` is the identifier unique in the tracking area. -/
  | idle (identity : Nat)
  | connected (identity : Nat)
  deriving DecidableEq, Repr

/-- The UE in idle mode has been given an identity unique in its tracking area. -/
@[req "REQ-36300-7.2-001"]
def assignIdentity (used : List Nat) (candidate : Nat) : Option RrcState :=
  if used.contains candidate then none else some (.idle candidate)

theorem assigned_is_unique (used : List Nat) (c : Nat) (s : RrcState)
    (h : assignIdentity used c = some s) : s = .idle c ∧ c ∉ used := by
  unfold assignIdentity at h
  split at h
  · simp at h
  · simp_all

/-- The eNB keeps no RRC context for an idle UE, except for a UE using a user plane CIoT
optimisation, whose context is kept for resumption. -/
@[req "REQ-36300-7.2-002"]
def idleContextStored (userPlaneCiot : Bool) (context : Nat) : Option Nat :=
  if userPlaneCiot then some context else none

theorem no_context_without_ciot (c : Nat) : idleContextStored false c = none := rfl

/-! ## NAS messages (7.3) -/

inductive NasTrigger where
  | bearerEstablishment | bearerRelease | bearerModification (needsRadioChange : Bool)
  | earlyData
  deriving DecidableEq, Repr

/-- Should the NAS message be concatenated with the associated RRC message? -/
@[req "REQ-36300-7.3-001" "REQ-36300-7.3-002"]
def concatenateNas : NasTrigger → Bool
  | .bearerEstablishment | .bearerRelease | .earlyData => true
  | .bearerModification r => r

/-- The NAS messages of an RRC message are in the order of the S1AP or NGAP message. -/
@[req "REQ-36300-7.3-003"]
def nasInRrc (ofS1 : List (Nat × Nat)) : List Nat := ofS1.map Prod.snd

theorem nas_order_preserved (l m : List (Nat × Nat)) (h : l.Sublist m) :
    (nasInRrc l).Sublist (nasInRrc m) := h.map Prod.snd

/-- What the (ng-)eNB asks for when it suspends the connection. -/
structure SuspendRelease where
  releaseCause : String := "rrc-Suspend"
  resumeId : Nat
  ncc : Nat
  drbContinueRohc : Bool
  retainAsContext : Bool := true
  deriving DecidableEq, Repr

/-- Release with suspension: the UE retains the AS context, including its capabilities, and
stores the resume identity, the NCC and the ROHC continuation. -/
@[req "REQ-36300-7.3-004" "REQ-36300-7.3-020" "REQ-36300-7.3-041"]
def suspendRelease (resumeId ncc : Nat) (rohc : Bool) : SuspendRelease :=
  { resumeId, ncc, drbContinueRohc := rohc }

theorem suspend_cause (i n : Nat) (r : Bool) :
    (suspendRelease i n r).releaseCause = "rrc-Suspend" ∧
      (suspendRelease i n r).retainAsContext = true := ⟨rfl, rfl⟩

/-! ## Early data transmission with CB-Msg3 (7.3) -/

/-- Contents of a CB-Msg4 the eNB may send. -/
inductive CbMsg4 where
  | contentionResolution (ueId : Nat)
  | withEarlyDataComplete (ueId : Nat)
  | withCRnti (ueId cRnti : Nat)
  | withRelease (ueId : Nat) (release : SuspendRelease)
  deriving DecidableEq, Repr

def CbMsg4.ueId : CbMsg4 → Nat
  | .contentionResolution u | .withEarlyDataComplete u | .withCRnti u _ | .withRelease u _ => u

/-- A UE has at most one ongoing CB-Msg3 early data procedure. -/
structure EdtUe where
  ongoing : Option Nat := none
  deriving DecidableEq, Repr

/-- Start a CB-Msg3 transmission with contention identity `ueId`, refused while one is
ongoing. -/
@[req "REQ-36300-7.3-006"]
def EdtUe.start (u : EdtUe) (ueId : Nat) : Option EdtUe :=
  match u.ongoing with
  | some _ => none
  | none => some { ongoing := some ueId }

theorem edt_one_at_a_time (u v : EdtUe) (i j : Nat) (h : u.start i = some v) :
    v.start j = none := by
  unfold EdtUe.start at h
  split at h
  · simp at h
  · simp only [Option.some.injEq] at h
    subst h
    rfl

/-- One CB-Msg4 may answer several UEs, each monitoring PDCCH for its contention identity. -/
@[req "REQ-36300-7.3-005"]
def cbMsg4ForUe (answers : List CbMsg4) (ueId : Nat) : Option CbMsg4 :=
  answers.find? (·.ueId = ueId)

theorem cbMsg4_matches (a : List CbMsg4) (u : Nat) (m : CbMsg4) (h : cbMsg4ForUe a u = some m) :
    m.ueId = u := by
  simpa [cbMsg4ForUe] using List.find?_some h

/-- The answers allowed in the first variant of the procedure: a matching contention
identity alone, with `RRCEarlyDataComplete`, or with a C-RNTI. -/
@[req "REQ-36300-7.3-011" "REQ-36300-7.3-012" "REQ-36300-7.3-013" "REQ-36300-7.3-014"]
def msg4Allowed : CbMsg4 → Bool
  | .contentionResolution _ | .withEarlyDataComplete _ | .withCRnti _ _ => true
  | .withRelease _ _ => false

/-- In the variant that ends with `RRCConnectionRelease` the CB-Msg4 carries it or only the
C-RNTI. -/
@[req "REQ-36300-7.3-018" "REQ-36300-7.3-019" "REQ-36300-7.3-021"]
def msg4AllowedRelease : CbMsg4 → Bool
  | .withRelease _ _ | .withCRnti _ _ => true
  | _ => false

/-- After a CB-Msg4 with only the identity and a C-RNTI, the eNB may still send
`RRCEarlyDataComplete`, or release to keep the UE in RRC_IDLE. -/
@[req "REQ-36300-7.3-015" "REQ-36300-7.3-016" "REQ-36300-7.3-022"]
def followUpAllowed (first : CbMsg4) : Bool :=
  match first with
  | .withCRnti _ _ => true
  | _ => false

theorem no_follow_up_after_complete (u : Nat) : followUpAllowed (.withEarlyDataComplete u) = false :=
  rfl

/-- Release Assistance Information indicated by the UE. -/
inductive Rai where | noFurtherData | singleDownlink
  deriving DecidableEq, Repr

/-- The UE may indicate Release Assistance Information, in EPS when the cell enables it and in
5GS. -/
@[req "REQ-36300-7.3-007" "REQ-36300-7.3-017" "REQ-36300-7.3-023"]
def raiSent (core5g enabledInCell : Bool) (rai : Rai) : Option Rai :=
  if core5g || enabledInCell then some rai else none

/-- The eNB may tell the core that the connection is triggered for early data. -/
@[req "REQ-36300-7.3-008"]
def initialUeForEdt (edtTriggered : Bool) : Bool := edtTriggered

/-- How downlink data received from the S-GW or SMF reach the eNB, with the indication of more
data. -/
inductive DlDelivery where
  | dlNasTransport (furtherData : Bool)
  | connectionEstablishmentIndication (furtherData : Bool)
  deriving DecidableEq, Repr

@[req "REQ-36300-7.3-009" "REQ-36300-7.3-010"]
def deliverDownlink (hasData furtherData : Bool) : DlDelivery :=
  if hasData then .dlNasTransport furtherData else .connectionEstablishmentIndication furtherData

/-- What the ng-eNB does when it got the Release Assistance Information and possibly a suspend
indication of the AMF. -/
inductive EdtNext where
  | requestSuspendNow | waitForDownlink | proceed
  deriving DecidableEq, Repr

@[req "REQ-36300-7.3-024" "REQ-36300-7.3-025"]
def ngEnbEdtNext (rai : Option Rai) (amfSuspendIndication : Bool) : EdtNext :=
  match rai with
  | some .noFurtherData => .requestSuspendNow
  | some .singleDownlink => if amfSuspendIndication then .proceed else .waitForDownlink
  | none => .proceed

theorem single_downlink_waits : ngEnbEdtNext (some .singleDownlink) false = .waitForDownlink := rfl

/-- On downlink data the S-GW may give the MME the size of the data for mobile-terminated
early data. -/
@[req "REQ-36300-7.3-026" "REQ-36300-7.3-029"]
def mtEdtSizeInfo (mtEdtSupported : Bool) (size : Nat) : Option Nat :=
  if mtEdtSupported then some size else none

/-- When the procedure falls back to connection establishment, the downlink data may go in
`RRCConnectionSetup`. -/
@[req "REQ-36300-7.3-027" "REQ-36300-7.3-028"]
def setupWithData (fallback : Bool) (data : Option (List Nat)) : Option (List Nat) :=
  if fallback then data else none

/-- The MME may announce pending data in the UE Context Resume Response; the eNB may use it to
decide whether to release the UE. -/
@[req "REQ-36300-7.3-030" "REQ-36300-7.3-031"]
def releaseAfterResume (pendingDataIndication : Bool) (noMoreUplink : Bool) : Bool :=
  !pendingDataIndication && noMoreUplink

theorem pending_data_no_release (b : Bool) : releaseAfterResume true b = false := rfl

/-! ## Preconfigured uplink resources (7.3) -/

/-- What a UE asks for in `PURConfigurationRequest`: a resource with a requested shape, or the
release of the configured one. -/
inductive PurRequest where
  | setup (occurrences periodicity timeOffset tbs : Nat) (rrcAck : Bool)
  | release
  deriving DecidableEq, Repr

structure PurConfig where
  id : Option Nat
  periodicity : Nat
  tbs : Nat
  deriving DecidableEq, Repr

/-- A connected UE may ask for a PUR configuration or for its release, by
`PURConfigurationRequest`. -/
@[req "REQ-36300-7.3-032" "REQ-36300-7.3-034" "REQ-36300-7.3-035"]
def purRequestAllowed (connected : Bool) (_r : PurRequest) : Bool := connected

/-- The (ng-)eNB decides on the request, the subscription and local policy, both while the UE
stays connected and when it moves it to idle. -/
@[req "REQ-36300-7.3-033" "REQ-36300-7.3-036"]
def purDecision (request : Option PurRequest) (subscribed policy : Bool) (current : Option PurConfig)
    (offered : PurConfig) : Option PurConfig :=
  match request with
  | some .release => none
  | some (.setup ..) => if subscribed && policy then some offered else current
  | none => if subscribed && policy then current else none

theorem release_removes (s p : Bool) (c : Option PurConfig) (o : PurConfig) :
    purDecision (some .release) s p c o = none := rfl

/-- A UE using a control plane CIoT optimisation may get a PUR configuration identity with the
configuration. -/
@[req "REQ-36300-7.3-037"]
def purConfigId (controlPlaneCiot : Bool) (id : Nat) (c : PurConfig) : PurConfig :=
  { c with id := if controlPlaneCiot then some id else none }

/-- Without downlink data the eNB may end a PUR transmission with a layer 1 acknowledgement
(maybe with a time advance), a MAC time advance command or `RRCEarlyDataComplete`. -/
inductive PurEnd where
  | layer1Ack (timeAdvance : Option Nat) | macTimeAdvance (ta : Nat) | earlyDataComplete
  | layer1Fallback | downlinkData (bytes : List Nat)
  deriving DecidableEq, Repr

@[req "REQ-36300-7.3-038"]
def purEndWithoutData : PurEnd → Bool
  | .layer1Ack _ | .macTimeAdvance _ | .earlyDataComplete => true
  | _ => false

/-- The eNB may ask the UE to abort the PUR transmission with a layer 1 fallback
indication. -/
@[req "REQ-36300-7.3-039" "REQ-36300-7.3-040"]
def purAborted : PurEnd → Bool
  | .layer1Fallback => true
  | _ => false

theorem fallback_is_not_completion : purEndWithoutData .layer1Fallback = false ∧
    purAborted .layer1Fallback = true := ⟨rfl, rfl⟩

/-! ## System information (7.4) -/

/-- SIB1-MBMS may go in the extra non-MBSFN subframes that MIB-MBMS indicates, besides its
fixed one. -/
@[req "REQ-36300-7.4-001"]
def sib1MbmsSubframes (fixed : Nat) (indicated : List Nat) : List Nat := fixed :: indicated

/-- Except for NB-IoT, other logical channels may share the subframe of BCCH and BR-BCCH. -/
@[req "REQ-36300-7.4-002"]
def mayShareBcchSubframe (nbIot : Bool) : Bool := !nbIot

/-- An NB-IoT, BL or CE UE need not watch SIB changes while connected; the network can release it
to make it read the new SIBs. -/
@[req "REQ-36300-7.4-003"]
def releaseForSib (lowComplexity connected sibChanged mustKnow : Bool) : Bool :=
  lowComplexity && connected && sibChanged && mustKnow

/-- Except for NB-IoT, system information may also come by dedicated signalling. -/
@[req "REQ-36300-7.4-004"]
def dedicatedSystemInformation (nbIot : Bool) (handover : Bool) : Bool := !nbIot && handover

/-! ## Carrier aggregation configuration (7.5) -/

inductive SCellState where | deactivated | dormant | activated
  deriving DecidableEq, Repr

/-- An SCell may be configured to start in any of the three states; without indication it
starts deactivated. -/
@[req "REQ-36300-7.5-001"]
def sCellInitial (configured : Option SCellState) : SCellState := configured.getD .deactivated

/-- When resuming, the network decides to keep or release the SCells stored in the UE
context. -/
@[req "REQ-36300-7.5-002"]
def resumeSCells (keep : Nat → Bool) (stored : List Nat) : List Nat := stored.filter keep

theorem resume_keeps_subset (k : Nat → Bool) (l : List Nat) : (resumeSCells k l).Sublist l :=
  List.filter_sublist

/-- The dedicated configuration of an SCell may be completed by a common one for several
SCells; the addition signalling carries all the system information of the SCell, so a connected
UE does not read it from the cell. -/
@[req "REQ-36300-7.5-003" "REQ-36300-7.5-004"]
def sCellConfiguration (common dedicated : List (Nat × Nat)) (field : Nat) : Option Nat :=
  match dedicated.lookup field with
  | some v => some v
  | none => common.lookup field

theorem dedicated_wins (c d : List (Nat × Nat)) (f v : Nat) (h : d.lookup f = some v) :
    sCellConfiguration c d f = some v := by
  simp [sCellConfiguration, h]

/-! ## Dual connectivity in RRC (7.6) -/

/-- The MeNB keeps the RRM measurement configuration and may ask a SeNB for resources on a
measurement report, traffic or bearer type. -/
inductive AddTrigger where | measurementReport | traffic | bearerType
  deriving DecidableEq, Repr

@[req "REQ-36300-7.6-001" "REQ-36300-7.6-004"]
def senbRequest (triggers : List AddTrigger) (latestResults : List Nat) : Option (List Nat) :=
  if triggers.isEmpty then none else some latestResults

/-- The SeNB answers with a container that adds serving cells, or says that it has no
resources. -/
inductive SenbReply where
  | container (cells : List Nat)
  | noResources
  deriving DecidableEq, Repr

@[req "REQ-36300-7.6-002"]
def senbAnswer (free requested : List Nat) : SenbReply :=
  let ok := requested.filter free.contains
  if ok.isEmpty then .noResources else .container ok

theorem senb_grants_only_free (f r : List Nat) (cells : List Nat)
    (h : senbAnswer f r = .container cells) : ∀ c ∈ cells, c ∈ f ∧ c ∈ r := by
  intro c hc
  simp only [senbAnswer] at h
  split at h
  · simp at h
  · cases h
    simp [List.mem_filter] at hc
    exact ⟨hc.2, hc.1⟩

/-- The SeNB may start a reconfiguration of its own serving cells, for example a PUCCH towards
it. -/
@[req "REQ-36300-7.6-003"]
def senbReconfigure (senbCells : List Nat) (cell : Nat) : Bool := senbCells.contains cell

/-! ## Segmentation of RRC messages (7.7) and HARQ feedback (9.1) -/

/-- A message larger than the maximum PDCP SDU size is segmented. -/
@[req "REQ-36300-7.7-001"]
def segmentRrc (maxSdu : Nat) (pdu : List Nat) : List (List Nat) := fragment maxSdu pdu

theorem segments_reassemble (m : Nat) (p : List Nat) : (segmentRrc m p).flatten = p :=
  fragment_flatten m p

theorem segments_fit (m : Nat) (h : 0 < m) (p : List Nat) : ∀ s ∈ segmentRrc m p, s.length ≤ m :=
  fragment_le m h p

/-- BL and CE UEs may get the downlink ACK of an uplink transmission in the DCI scheduling
MPDCCH with C-RNTI or SPS C-RNTI. -/
@[req "REQ-36300-9.1-001"]
def ackByDci (blOrCe : Bool) (rntiIsCOrSps : Bool) : Bool := blOrCe && rntiIsCOrSps

end FiveGLean.TS36300
