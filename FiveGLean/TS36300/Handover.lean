/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36300.Idle

/-!
# TS 36.300 clauses 10.1.2 and 10.2.2: handover and data forwarding

The central model is the target eNB after a path switch: forwarded packets (over X2) come before
the packets of the new S1 path, which it holds until the end marker arrives. For any interleaving
of the two paths the UE receives the forwarded packets first and then the new ones, in order.
The source side forwards unacknowledged downlink SDUs and the uplink receive status.
-/

namespace FiveGLean.TS36300

open FiveGLean.Spec

/-! ## Using the procedures with the 5G core (10.1.2.0) -/

/-- Architecture terms of this specification. -/
inductive Term where | enb | epc | s1 | x2 | mme | servingGw | erabQos
  deriving DecidableEq, Repr

/-- When the radio node is an ng-eNB connected to the 5GC, each EPS term stands for its 5GS
counterpart, and PDU session information and the QoS flow to DRB mapping go to the target. -/
@[req "REQ-36300-10.1.2.0-002" "REQ-36300-10.1.2.0-003" "REQ-36300-10.1.2.0-004"]
def fiveGcName : Term → String
  | .enb => "ng-eNB"
  | .epc => "5GC"
  | .s1 => "NG"
  | .x2 => "Xn"
  | .mme => "AMF"
  | .servingGw => "UPF"
  | .erabQos => "PDU session information"

@[req "REQ-36300-10.1.2.0-005" "REQ-36300-10.1.2.0-006"]
def usesQosFlowMapping (core5g : Bool) (t : Term) : String :=
  if core5g then fiveGcName t else
    match t with
    | .mme => "MME"
    | .servingGw => "S-GW"
    | .erabQos => "E-RAB QoS"
    | .enb => "eNB"
    | .epc => "EPC"
    | .s1 => "S1"
    | .x2 => "X2"

theorem core5g_uses_amf : usesQosFlowMapping true .mme = "AMF" := rfl

/-- With the 5GC the data forwarding is that of the NG-RAN, with its QoS flow mapping, instead of
the E-RAB based forwarding of this clause. -/
inductive ForwardingClause where | erabBased | qosFlowBased
  deriving DecidableEq, Repr

@[req "REQ-36300-10.1.2.0-007"]
def forwardingClause (core5g : Bool) : ForwardingClause :=
  if core5g then .qosFlowBased else .erabBased

/-! ## Handover preparation (10.1.2.1.1) -/

/-- The source eNB's measurements help to control mobility, and it may ask for DAPS handover of
some E-RABs. A CHO configuration may also be part of the procedure. -/
structure HoRequest where
  erabs : List (Nat × Nat)
  daps : List Nat := []
  measurements : List (Nat × Int) := []
  cho : Bool := false
  deriving Repr

@[req "REQ-36300-10.1.2.0-001" "REQ-36300-10.1.2.1.1-001" "REQ-36300-10.1.2.1.1-002"]
def mkHoRequest (erabs : List (Nat × Nat)) (dapsWanted : Nat → Bool)
    (measurements : List (Nat × Int)) (cho : Bool) : HoRequest :=
  { erabs, daps := (erabs.map Prod.fst).filter dapsWanted, measurements, cho }

theorem daps_subset (e : List (Nat × Nat)) (w : Nat → Bool) (m : List (Nat × Int)) (c : Bool) :
    ∀ i ∈ (mkHoRequest e w m c).daps, i ∈ e.map Prod.fst := by
  intro i hi
  simp only [mkHoRequest] at hi
  exact (List.mem_filter.mp hi).1

/-- Admission control by the target on the QoS (here: rate demand) of the E-RABs: accept each in
turn while resources suffice. -/
@[req "REQ-36300-10.1.2.1.1-003"]
def admit (free : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | (i, d) :: rest => if d ≤ free then (i, d) :: admit (free - d) rest else admit free rest

theorem admit_within (l : List (Nat × Nat)) (free : Nat) : ((admit free l).map Prod.snd).sum ≤ free := by
  induction l generalizing free with
  | nil => simp [admit]
  | cons a t ih =>
    obtain ⟨i, d⟩ := a
    unfold admit
    split
    · have := ih (free - d)
      simp only [List.map_cons, List.sum_cons]
      omega
    · exact ih free

theorem admit_sublist (l : List (Nat × Nat)) (free : Nat) : (admit free l).Sublist l := by
  induction l generalizing free with
  | nil => simp [admit]
  | cons a t ih =>
    obtain ⟨i, d⟩ := a
    unfold admit
    split
    · exact (ih _).cons_cons _
    · exact (ih _).cons _

/-- The transparent container for the UE: new C-RNTI, security algorithms, optionally a
dedicated preamble, and for RACH-less handover the timing adjustment and maybe a preallocated
grant. -/
structure HoContainer where
  cRnti : Nat
  securityAlgorithms : Nat
  preamble : Option Nat
  rachless : Option (Nat × Option Nat)
  deriving Repr

/-- The acknowledgement may also carry forwarding tunnel information. -/
@[req "REQ-36300-10.1.2.1.1-004" "REQ-36300-10.1.2.1.1-005"]
def hoAck (cRnti algorithms : Nat) (preamble : Option Nat) (rachless : Option (Nat × Option Nat))
    (forwardingTunnels : List Nat) : HoContainer × Option (List Nat) :=
  (⟨cRnti, algorithms, preamble, rachless⟩,
   if forwardingTunnels.isEmpty then none else some forwardingTunnels)

/-- A RACH-less UE without a preallocated grant monitors PDCCH of the target for one. -/
@[req "REQ-36300-10.1.2.1.1-006"]
def monitorForGrant (c : HoContainer) : Bool :=
  match c.rachless with
  | some (_, grant) => grant.isNone
  | none => false

theorem preallocated_grant_no_monitoring (r a t g : Nat) (p : Option Nat) :
    monitorForGrant ⟨r, a, p, some (t, some g)⟩ = false := rfl

/-! ## Sequence number status (10.1.2.1.1 and 10.1.2.1.2) -/

/-- The UL PDCP SN receiver status: the first missing SN and the receive status of those that
follow. -/
structure UlStatus where
  firstMissing : Nat
  outOfSequence : List Nat
  deriving DecidableEq, Repr

private def firstMissingFrom (received : List Nat) (n : Nat) : Nat → Nat
  | 0 => n
  | k + 1 => if received.contains n then firstMissingFrom received (n + 1) k else n

private theorem firstMissingFrom_below (r : List Nat) (k n : Nat) :
    ∀ m, n ≤ m → m < firstMissingFrom r n k → m ∈ r := by
  induction k generalizing n with
  | zero =>
    intro m h1 h2
    simp only [firstMissingFrom] at h2
    omega
  | succ k ih =>
    intro m h1 h2
    unfold firstMissingFrom at h2
    split at h2
    · rename_i h
      by_cases hm : m = n
      · simpa [hm] using h
      · exact ih (n + 1) m (by omega) h2
    · omega

@[req "REQ-36300-10.1.2.1.1-007" "REQ-36300-10.1.2.1.2-008"]
def ulStatus (received : List Nat) : UlStatus :=
  let first := firstMissingFrom received 0 received.length
  ⟨first, received.filter (first < ·)⟩

/-- Everything below the first missing SN has been received. -/
theorem below_first_missing (r : List Nat) (m : Nat) (h : m < (ulStatus r).firstMissing) :
    m ∈ r := by
  exact firstMissingFrom_below r _ 0 m (Nat.zero_le _) h

/-- The DL transmitter status: the next PDCP SN the target assigns to new SDUs. -/
@[req "REQ-36300-10.1.2.1.1-008"]
def nextDlSn (assigned : List Nat) : Nat := assigned.foldr (fun s n => max (s + 1) n) 0

theorem nextDlSn_fresh (l : List Nat) (s : Nat) (h : s ∈ l) : s < nextDlSn l := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    have hc : nextDlSn (a :: t) = max (a + 1) (nextDlSn t) := rfl
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h
      omega

/-- The status transfer is omitted when no E-RAB of the UE keeps its PDCP status. -/
@[req "REQ-36300-10.1.2.1.1-009"]
def snStatusNeeded (statusPreserved : List Bool) : Bool := statusPreserved.any id

theorem no_preservation_no_message (l : List Bool) (h : ∀ b ∈ l, b = false) :
    snStatusNeeded l = false := by
  simp only [snStatusNeeded, List.any_eq_false, id_eq, Bool.not_eq_true]
  exact h

/-- Ongoing forwarding goes on while the source still has data to forward. -/
@[req "REQ-36300-10.1.2.1.1-010" "REQ-36300-10.1.2.1.2-002" "REQ-36300-10.1.2.1.2-003"]
def keepForwarding (receivingFromSgw bufferEmpty : Bool) : Bool := receivingFromSgw || !bufferEmpty

theorem forward_until_drained : keepForwarding false true = false := rfl

/-- The reason and target of a UE context release request sent by a source HeNB behind a GW
during an X2 handover. -/
structure UeContextReleaseRequest where
  gwContextReleaseIndication : Bool
  deriving DecidableEq, Repr

@[req "REQ-36300-10.1.2.1.1-011"]
def henbReleaseRequest (x2WithHenbs sourceBehindGw : Bool) : Option UeContextReleaseRequest :=
  if x2WithHenbs && sourceBehindGw then some ⟨true⟩ else none

/-! ## User plane at the source and the target (10.1.2.1.2, 10.1.2.3) -/

/-- A downlink PDCP SDU buffered at the source. -/
structure DlSdu where
  sn : Nat
  acked : Bool
  transmitted : Bool
  deriving DecidableEq, Repr

/-- RLC-AM: the source forwards, in order, every SDU that the UE has not acknowledged. -/
@[req "REQ-36300-10.1.2.3.1-001"]
def forwardAm (buffer : List DlSdu) : List DlSdu := buffer.filter (!·.acked)

/-- No unacknowledged SDU is lost, and the order is that of the source. -/
theorem forwardAm_complete (b : List DlSdu) (s : DlSdu) (hs : s ∈ b) (ha : s.acked = false) :
    s ∈ forwardAm b := by
  simp [forwardAm, List.mem_filter, hs, ha]

theorem forwardAm_order (b : List DlSdu) : (forwardAm b).Sublist b := List.filter_sublist

/-- RLC-UM: the SDUs not yet transmitted may be forwarded, so a transmitted one may be lost. -/
@[req "REQ-36300-10.1.2.3.2-001" "REQ-36300-10.1.2.1.2-006"]
def forwardUm (buffer : List DlSdu) : List DlSdu := buffer.filter (!·.transmitted)

theorem um_may_lose (s : DlSdu) (h : s.transmitted = true) : s ∉ forwardUm [s] := by
  simp [forwardUm, h]

/-- Fresh downlink data from S1 may also be forwarded, without a PDCP SN. -/
@[req "REQ-36300-10.1.2.3.1-002" "REQ-36300-10.1.2.3.2-002"]
def forwardFresh (fresh : List (List Nat)) : List (Option Nat × List Nat) :=
  fresh.map fun d => (none, d)

/-- With forwarding tunnels, the target uses the PDCP SN carried in the GTP-U packet, if there
is one, and assigns the next one otherwise. -/
@[req "REQ-36300-10.1.2.3.1-007"]
def targetSn (carried : Option Nat) (next : Nat) : Nat := carried.getD next

/-- The target may choose not to send SDUs whose delivery the source already attempted. -/
@[req "REQ-36300-10.1.2.3.1-008"]
def targetSendsAttempted (attemptedBySource alsoSend : Bool) : Bool :=
  !attemptedBySource || alsoSend

theorem not_attempted_always_sent (b : Bool) : targetSendsAttempted false b = true := rfl

/-- At the handover command the source stops delivering uplink SDUs to the S-GW and discards the
remaining RLC PDUs; out-of-sequence SDUs are forwarded when the target requested it and the
source accepted, else discarded. -/
structure UlSource where
  delivering : Bool := true
  rlcPdus : List Nat := []
  outOfSequence : List Nat := []
  deriving Repr

@[req "REQ-36300-10.1.2.3.1-003" "REQ-36300-10.1.2.3.1-004"]
def UlSource.stop (s : UlSource) : UlSource := { s with delivering := false, rlcPdus := [] }

@[req "REQ-36300-10.1.2.3.1-005" "REQ-36300-10.1.2.3.1-006"]
def UlSource.outOfSequenceToTarget (s : UlSource) (requested accepted : Bool) : List Nat :=
  if requested && accepted then s.outOfSequence else []

theorem ul_forward_iff (s : UlSource) (r a : Bool) (h : s.outOfSequence ≠ []) :
    s.outOfSequenceToTarget r a ≠ [] ↔ r = true ∧ a = true := by
  cases r <;> cases a <;> simp [UlSource.outOfSequenceToTarget, h]

/-- The target gives priority to the forwarded SDUs, except those the UE's PDCP status report
acknowledges. -/
@[req "REQ-36300-10.1.2.1.2-005" "REQ-36300-10.1.2.1.2-007"]
def targetQueue (forwarded s1 : List Nat) (ackedByReport : List Nat) : List Nat :=
  forwarded.filter (!ackedByReport.contains ·) ++ s1

theorem forwarded_first (f s a : List Nat) :
    ∃ front, targetQueue f s a = front ++ s ∧ ∀ x ∈ front, x ∈ f ∧ x ∉ a := by
  refine ⟨f.filter (!a.contains ·), rfl, ?_⟩
  intro x hx
  simpa [List.mem_filter] using hx

/-- A status report may be configured per bearer, and the UE sends it first when it gets a
grant in the target cell. -/
@[req "REQ-36300-10.1.2.1.2-004"]
def statusReportsFirst (bearerConfigured : List Bool) (granted : Bool) : List Nat :=
  if granted then (bearerConfigured.zipIdx.filter Prod.fst).map Prod.snd else []

/-- The forwarding itself is service and deployment dependent. -/
@[req "REQ-36300-10.1.2.1.2-001"]
def forwardingPolicy (implementationAllows : Nat → Bool) (service : List Nat) : List Nat :=
  service.filter implementationAllows

/-! ## Path switch and end marker (10.1.2.2.1) -/

/-- What the target eNB receives: a packet forwarded over X2, one on the new S1 path, or the end
marker of the old path (which travels after the forwarded data on X2). -/
inductive TargetEvent where
  | x2 (pdu : Nat)
  | endMarker
  | s1 (pdu : Nat)
  deriving DecidableEq, Repr

structure TargetState where
  delivered : List Nat := []
  held : List Nat := []
  ended : Bool := false
  deriving Repr

/-- The target delivers forwarded packets at once, holds those of the new path until the end
marker, discards the marker and releases them. -/
@[req "REQ-36300-10.1.2.2.1-001" "REQ-36300-10.1.2.2.1-002" "REQ-36300-10.1.2.2.1-007"]
def TargetState.step (s : TargetState) : TargetEvent → TargetState
  | .x2 p => { s with delivered := s.delivered ++ [p] }
  | .s1 p =>
    if s.ended then { s with delivered := s.delivered ++ [p] }
    else { s with held := s.held ++ [p] }
  | .endMarker => { delivered := s.delivered ++ s.held, held := [], ended := true }

def x2Packets (l : List TargetEvent) : List Nat :=
  l.filterMap fun | .x2 p => some p | _ => none

def s1Packets (l : List TargetEvent) : List Nat :=
  l.filterMap fun | .s1 p => some p | _ => none

private theorem before_marker (l : List TargetEvent) (s : TargetState) (he : s.ended = false)
    (hm : TargetEvent.endMarker ∉ l) :
    (l.foldl TargetState.step s).delivered = s.delivered ++ x2Packets l ∧
    (l.foldl TargetState.step s).held = s.held ++ s1Packets l ∧
    (l.foldl TargetState.step s).ended = false := by
  induction l generalizing s with
  | nil => simp [x2Packets, s1Packets, he]
  | cons a t ih =>
    have ht : TargetEvent.endMarker ∉ t := fun h => hm (List.mem_cons_of_mem _ h)
    cases a with
    | x2 p =>
      obtain ⟨h1, h2, h3⟩ := ih (s.step (.x2 p)) (by simp [TargetState.step, he]) ht
      refine ⟨?_, ?_, h3⟩
      · rw [List.foldl_cons, h1]
        simp [TargetState.step, x2Packets]
      · rw [List.foldl_cons, h2]
        simp [TargetState.step, s1Packets]
    | s1 p =>
      obtain ⟨h1, h2, h3⟩ := ih (s.step (.s1 p)) (by simp [TargetState.step, he]) ht
      refine ⟨?_, ?_, h3⟩
      · rw [List.foldl_cons, h1]
        simp [TargetState.step, he, x2Packets]
      · rw [List.foldl_cons, h2]
        simp [TargetState.step, he, s1Packets]
    | endMarker => exact absurd List.mem_cons_self hm

private theorem after_marker (l : List TargetEvent) (s : TargetState) (he : s.ended = true)
    (hx : ∀ e ∈ l, ∃ p, e = .s1 p) :
    (l.foldl TargetState.step s).delivered = s.delivered ++ s1Packets l := by
  induction l generalizing s with
  | nil => simp [s1Packets]
  | cons a t ih =>
    obtain ⟨p, rfl⟩ := hx a List.mem_cons_self
    rw [List.foldl_cons, ih (s.step (.s1 p)) (by simp [TargetState.step, he])
      (fun e h => hx e (List.mem_cons_of_mem _ h))]
    simp [TargetState.step, he, s1Packets]

/-- In-sequence delivery across the path switch: however the packets of the two paths interleave
before the end marker, the UE gets all forwarded packets first and then the new ones. -/
theorem in_sequence_delivery (before after : List TargetEvent)
    (hm : TargetEvent.endMarker ∉ before) (hx : ∀ e ∈ after, ∃ p, e = .s1 p) :
    ((before ++ .endMarker :: after).foldl TargetState.step {}).delivered =
      x2Packets before ++ s1Packets before ++ s1Packets after := by
  obtain ⟨h1, h2, _⟩ := before_marker before {} rfl hm
  rw [List.foldl_append, List.foldl_cons]
  rw [after_marker after _ (by rfl) hx]
  simp only [TargetState.step, h1, h2]
  simp

/-- The GTP-U end marker carries no user data. -/
structure EndMarker where
  erab : Nat
  userData : List Nat := []
  deriving DecidableEq, Repr

/-- Immediately after switching the path the S-GW sends end markers for each E-RAB on the old
path, and no more user data there. -/
structure SgwPath where
  newPath : Bool := false
  oldEndMarkers : List EndMarker := []
  deriving Repr

@[req "REQ-36300-10.1.2.2.1-003" "REQ-36300-10.1.2.2.1-004" "REQ-36300-10.1.2.2.1-005"]
def SgwPath.switch (_s : SgwPath) (erabs : List Nat) : SgwPath :=
  ⟨true, erabs.map fun e => { erab := e }⟩

theorem one_marker_per_bearer (s : SgwPath) (e : List Nat) :
    (s.switch e).oldEndMarkers.map (·.erab) = e := by
  simp [SgwPath.switch, Function.comp_def]

theorem markers_carry_no_data (s : SgwPath) (e : List Nat) :
    ∀ m ∈ (s.switch e).oldEndMarkers, m.userData = [] := by
  intro m hm
  simp only [SgwPath.switch, List.mem_map] at hm
  obtain ⟨_, _, rfl⟩ := hm
  rfl

/-- After the switch all user data goes to the new path. -/
def SgwPath.dataPath (s : SgwPath) : Bool := s.newPath

/-- The source forwards an end marker for a bearer with forwarding, and the target may then
release the forwarding resources. -/
@[req "REQ-36300-10.1.2.2.1-006" "REQ-36300-10.1.2.2.1-008"]
def sourceOnEndMarker (forwardingActive : Bool) (m : EndMarker) : Option EndMarker :=
  if forwardingActive then some m else none

/-- The core network may move the uplink tunnel end point with the path switch, keeping the old
one long enough to avoid losses and unintended E-RAB releases. -/
@[req "REQ-36300-10.1.2.2.1-009" "REQ-36300-10.1.2.2.1-010"]
def oldUlEndpointKept (elapsedMs holdMs : Nat) : Bool := decide (elapsedMs < holdMs)

/-! ## DC and DAPS forwarding (10.1.2.3.4, 10.1.2.3.5) -/

inductive BearerOption where | mcg | scg | split
  deriving DecidableEq, Repr

/-- DC activities may need forwarding of the E-RABs on the SCG or split bearer options. -/
@[req "REQ-36300-10.1.2.3.4-001"]
def dcForwardingCandidates (bearers : List (Nat × BearerOption)) : List Nat :=
  (bearers.filter fun b => b.2 != .mcg).map Prod.fst

/-- With DAPS the source forwards SDUs with the SNs it assigned and may later tell the target to
discard the ones the source delivered. -/
@[req "REQ-36300-10.1.2.3.5-001" "REQ-36300-10.1.2.3.5-002"]
def dapsDiscard (targetBuffer : List Nat) (deliveredBySource : List Nat) : List Nat :=
  targetBuffer.filter (!deliveredBySource.contains ·)

theorem daps_no_redelivery (b d : List Nat) (x : Nat) (h : x ∈ d) : x ∉ dapsDiscard b d := by
  simp [dapsDiscard, h]

/-! ## Conditional handover (10.1.2.1.2) -/

inductive TriggerEvent where | a3 | a5
  deriving DecidableEq, Repr

/-- The UE may get, from the measurement configuration of the source, one or two trigger
conditions for a candidate cell. -/
structure ChoCondition where
  events : List TriggerEvent
  deriving DecidableEq, Repr

@[req "REQ-36300-10.1.2.1.2-009" "REQ-36300-10.1.2.1.2-010"]
def ChoCondition.valid (c : ChoCondition) : Bool :=
  decide (1 ≤ c.events.length) && decide (c.events.length ≤ 2)

def ChoCondition.holds (c : ChoCondition) (met : TriggerEvent → Bool) : Bool := c.events.all met

theorem empty_condition_invalid : ChoCondition.valid ⟨[]⟩ = false := rfl

/-! ## Timing advance (10.1.2.7) -/

/-- Time alignment of the primary and a secondary TAG in one cell group. -/
structure TaState where
  pTagRunning : Bool
  sTagRunning : Bool
  reference : Nat
  deriving DecidableEq, Repr

/-- The sTAG timer never runs while the pTAG timer is stopped. -/
@[req "REQ-36300-10.1.2.7-002"]
def TaState.stopPrimary (s : TaState) : TaState := { s with pTagRunning := false, sTagRunning := false }

def TaState.Inv (s : TaState) : Prop := s.sTagRunning = true → s.pTagRunning = true

theorem stopPrimary_inv (s : TaState) : s.stopPrimary.Inv := by
  simp [TaState.Inv, TaState.stopPrimary]

/-- A UE may use any activated SCell of the sTAG as timing reference, but keeps the current one
as long as it stays activated. -/
@[req "REQ-36300-10.1.2.7-001"]
def timingReference (current : Nat) (activated : List Nat) : Nat :=
  if activated.contains current then current else activated.head?.getD current

theorem reference_kept (c : Nat) (a : List Nat) (h : c ∈ a) : timingReference c a = c := by
  simp [timingReference, h]

/-- With a dedicated PRACH signature the UE does the random access whatever its layer 1
synchronisation state. -/
@[req "REQ-36300-10.1.2.7-003"]
def performRa (dedicatedSignature synchronised needed : Bool) : Bool :=
  dedicatedSignature || (needed && !synchronised)

theorem dedicated_forces_ra (s n : Bool) : performRa true s n = true := rfl

/-! ## Handover between E-UTRAN and other systems (10.2.2) -/

/-- Information prepared for the target system travels through the source untouched. -/
@[req "REQ-36300-10.2.2-001"]
def relayThroughSource (container : List Nat) : List Nat := container

theorem relay_transparent (c : List Nat) : relayThroughSource c = c := rfl

/-- Kinds of handover sharing one procedure shape. -/
inductive HoKind where
  | realTime | nonRealTime | interRat | intraLteNodeChange | interSystem
  deriving DecidableEq, Repr

inductive HoStep where | preparation | execution | completion
  deriving DecidableEq, Repr

/-- Every kind of handover follows preparation, execution and completion. -/
@[req "REQ-36300-10.2.2-003" "REQ-36300-10.2.2-004"]
def hoSteps : HoKind → List HoStep := fun _ => [.preparation, .execution, .completion]

theorem same_shape (a b : HoKind) : hoSteps a = hoSteps b := rfl

/-- Data can flow in the target system without any signalling between UE and core network. -/
@[req "REQ-36300-10.2.2-002"]
def dataMayStart (radioAccessDone ueCoreSignalling : Bool) : Bool :=
  radioAccessDone || ueCoreSignalling

theorem no_core_signalling_needed : dataMayStart true false = true := rfl

/-- On a handover the eNB may forward all unacknowledged, or all untransmitted, downlink SDUs
and fresh S1 data. -/
@[req "REQ-36300-10.2.2-005" "REQ-36300-10.2.2-006" "REQ-36300-10.2.2-008"
  "REQ-36300-10.2.2-009"]
def interRatForward (unackedPolicy : Bool) (buffer : List DlSdu) (fresh : List Nat) :
    List Nat :=
  (if unackedPolicy then forwardAm buffer else forwardUm buffer).map (·.sn) ++ fresh

theorem fresh_included (u : Bool) (b : List DlSdu) (f : List Nat) :
    ∀ x ∈ f, x ∈ interRatForward u b f := by
  intro x hx
  exact List.mem_append_right _ hx

/-- The eNB may send the successfully received uplink SDUs to the S-GW and discards the remaining
uplink RLC PDUs. -/
@[req "REQ-36300-10.2.2-007" "REQ-36300-10.2.2-010"]
def interRatUplink (received _rlcRemainder : List Nat) : List Nat := received

end FiveGLean.TS36300
