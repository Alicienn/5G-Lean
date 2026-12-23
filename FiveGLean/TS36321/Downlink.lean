/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36321.Pdu
import FiveGLean.TS36321.PduOther
import FiveGLean.TS36321.Uplink

/-!
# TS 36.321 clauses 5.3, 5.5, 5.6 and 5.12: downlink, PCH, BCH and MCH

In plain words: the network announces each downlink block on the control
channel (an **assignment**), which goes to one of the HARQ processes. The
process keeps what it received, combines retransmissions until the block
decodes, answers ACK or NACK, and hands a decoded block up exactly once.

Decoding itself is physical layer: the models take as input whether the
(combined) data decodes. `dlRun_delivers_once` shows that a block is delivered
once per new transmission.
-/

namespace FiveGLean.TS36321

open FiveGLean.Core FiveGLean.Core.Bytes FiveGLean.Spec

/-! ## Downlink assignment reception (5.3.1) -/

/-- Whether an assignment for the C-RNTI counts as toggled: forced after an SPS
or configured assignment on the same process. -/
@[req "REQ-36321-5.3.1-003"]
def dlNdiToggledCRnti (prevWasSpsOrConfigured receivedToggled : Bool) : Bool :=
  prevWasSpsOrConfigured || receivedToggled

/-- First assignment for a Temporary C-RNTI, for a PUR-RNTI, or for CB-RNTI
counts as toggled. -/
@[req "REQ-36321-5.3.1-002"]
def dlFirstNdiToggled (firstTempCrnti firstPur cbRnti : Bool) : Bool :=
  firstTempCrnti || firstPur || cbRnti

inductive DlAct where
  | ndiNotToggled
  | ndiToggled
  /-- Indicate an assignment and deliver the HARQ information to the HARQ
  entity. -/
  | indicate
  | clearConfigured
  | ackSpsRelease
  | storeConfigured
  | initConfigured
  | setHarqId (id : Nat)
  deriving DecidableEq, Repr

/-- An assignment on the PDCCH for the SPS C-RNTI: with NDI 1 it is a
retransmission; with NDI 0 a release (acknowledged only while the TAG timer
runs) or an activation. -/
@[req "REQ-36321-5.3.1-005" "REQ-36321-5.3.1-007" "REQ-36321-5.3.1-008" "REQ-36321-5.3.1-009"]
def dlSpsActions (ndi release tatRunning : Bool) (harqId : Nat) : List DlAct :=
  if ndi then [.ndiNotToggled, .indicate]
  else if release then
    [.clearConfigured] ++ (if tatRunning then [.ackSpsRelease] else [])
  else [.storeConfigured, .initConfigured, .setHarqId harqId, .ndiToggled, .indicate]

@[req "REQ-36321-5.3.1-010" "REQ-36321-5.3.1-011" "REQ-36321-5.3.1-012" "REQ-36321-5.3.1-013"]
theorem dlSpsActions_activation (t : Bool) (i : Nat) :
    dlSpsActions false false t i =
      [.storeConfigured, .initConfigured, .setHarqId i, .ndiToggled, .indicate] := rfl

/-- A release is acknowledged only when the timer of the TAG runs. -/
theorem dlSpsActions_ack (n r t : Bool) (i : Nat) (h : DlAct.ackSpsRelease ∈ dlSpsActions n r t i) :
    n = false ∧ r = true ∧ t = true := by
  cases n <;> cases r <;> cases t <;> simp_all [dlSpsActions]

/-- A configured assignment is used when there is no measurement gap and no
sidelink discovery gap, and not in an MBSFN subframe unless in tm9 or tm10. -/
@[req "REQ-36321-5.3.1-014" "REQ-36321-5.3.1-015" "REQ-36321-5.3.1-016" "REQ-36321-5.3.1-017"]
def dlConfiguredUse (measGap slGap mbsfn tm9or10 : Bool) (harqId : Nat) : List DlAct :=
  if !measGap && !slGap && (!mbsfn || tm9or10) then [.setHarqId harqId, .ndiToggled, .indicate]
  else []

theorem dlConfiguredUse_gap (s m t : Bool) (i : Nat) : dlConfiguredUse true s m t i = [] := by
  simp [dlConfiguredUse]

/-- HARQ process of a configured assignment:
`floor(CURRENT_TTI / interval) mod processes`. -/
def dlConfHarqId (currentTti interval processes : Nat) : Nat := currentTti / interval % processes

/-! ### Redundancy version of broadcast messages -/

/-- `RVK = ceiling(3 k / 2) mod 4`. -/
@[req "REQ-36321-5.3.1-020" "REQ-36321-5.3.1-025"]
def broadcastRv (k : Nat) : Nat := (3 * k + 1) / 2 % 4

/-- For `k` modulo 4 this is the redundancy version sequence 0, 2, 3, 1. -/
theorem broadcastRv_sequence (k : Fin 4) : broadcastRv k.val = redundancyVersion k := by
  revert k
  decide

/-- `k` of `SystemInformationBlockType1-BR` for 4, 8 or 16 PDSCH repetitions. -/
def sib1BrK (repetitions sfn i : Nat) : Nat :=
  if repetitions = 4 then sfn / 2 % 4
  else if repetitions = 8 then sfn % 4
  else (sfn * 10 + i) % 4

/-- `k` of `SystemInformationBlockType1`. -/
def sib1K (sfn : Nat) : Nat := sfn / 2 % 4

/-- `k` of other system information: the subframe number within the SI window
modulo 4. -/
def siK (indexInWindow : Nat) : Nat := indexInWindow % 4

/-! ## HARQ entity and process (5.3.2) -/

/-- The broadcast process of a HARQ entity, and the others. -/
inductive DlProcId where
  | broadcast
  | dedicated (n : Nat)
  deriving DecidableEq, Repr

/-- A TB goes to the broadcast process for BCCH, otherwise to the process of the
HARQ information. -/
@[req "REQ-36321-5.3.2.1-002" "REQ-36321-5.3.2.1-003" "REQ-36321-5.3.2.1-004"]
def dlAllocate (bcch : Bool) (harqProcessId : Nat) : DlProcId :=
  if bcch then .broadcast else .dedicated harqProcessId

/-- The number of transmissions of a bundle of `DL_REPETITION_NUMBER`: the
initial one and the repetitions. -/
def bundleRetransmissions (dlRepetitionNumber : Nat) : Nat := dlRepetitionNumber - 1

structure DlProc where
  /-- There was a transmission for this TB. -/
  seen : Bool := false
  /-- The data was successfully decoded. -/
  decoded : Bool := false
  deriving DecidableEq, Repr

/-- How the feedback of a transmission is handled. -/
structure FeedbackFacts where
  /-- Temporary C-RNTI transmission and contention not yet resolved. -/
  unresolvedTemp : Bool
  /-- The TAG timer for the feedback cell is stopped and the process is not for
  PUR or CB-RNTI. -/
  tatStopped : Bool
  cbRnti : Bool
  /-- Contention resolution on CB-RNTI succeeded and the CMR has a HARQ-ACK
  resource. -/
  cbResolvedWithResource : Bool
  disabled : Bool
  /-- First SPS transmission after activation with
  `harq-FeedbackEnablingforSPSactive`. -/
  spsFirstEnabled : Bool

structure DlRx where
  /-- The NDI was toggled (or there is no previous NDI). -/
  toggled : Bool
  /-- The combined data decodes. -/
  decodes : Bool
  feedback : FeedbackFacts

inductive DlOut where
  | deliver
  /-- ACK (`true`) or NACK sent to the physical layer. -/
  | feedback (ack : Bool)
  | feedbackWithResource (ack : Bool)
  deriving DecidableEq, Repr

/-- Whether the transmission is new: the NDI toggled, the first transmission of
the TB, or (broadcast) the first one of the system information schedule. -/
@[req "REQ-36321-5.3.2.2-001" "REQ-36321-5.3.2.2-002" "REQ-36321-5.3.2.2-003"]
def dlIsNew (p : DlProc) (r : DlRx) : Bool := r.toggled || !p.seen

/-- The feedback indication of a decoding result. -/
@[req "REQ-36321-5.3.2.2-012" "REQ-36321-5.3.2.2-013"
  "REQ-36321-5.3.2.2-016" "REQ-36321-5.3.2.2-017"]
def dlFeedback (broadcast : Bool) (f : FeedbackFacts) (ack : Bool) : List DlOut :=
  if f.unresolvedTemp || broadcast || f.tatStopped then []
  else if f.cbRnti then
    if f.cbResolvedWithResource && ack then [.feedbackWithResource ack] else []
  else if f.disabled then
    if f.spsFirstEnabled then [.feedback ack] else []
  else [.feedback ack]

@[req "REQ-36321-5.3.2.2-014" "REQ-36321-5.3.2.2-015"]
theorem dlFeedback_broadcast (f : FeedbackFacts) (a : Bool) : dlFeedback true f a = [] := by
  simp [dlFeedback]

/-- One transmission for a TB of the process. -/
@[req "REQ-36321-5.3.2.2-005" "REQ-36321-5.3.2.2-006"
  "REQ-36321-5.3.2.2-008" "REQ-36321-5.3.2.2-011"]
def dlReceive (broadcast : Bool) (p : DlProc) (r : DlRx) : DlProc × List DlOut :=
  let fresh := dlIsNew p r
  let already := !fresh && p.decoded
  let ok := already || r.decodes
  let out :=
    if ok then
      (if broadcast || !already then [.deliver] else []) ++ dlFeedback broadcast r.feedback true
    else dlFeedback broadcast r.feedback false
  ({ seen := true, decoded := ok }, out)

def dlRun (broadcast : Bool) (p : DlProc) : List DlRx → DlProc × List DlOut
  | [] => (p, [])
  | r :: rs =>
    let a := dlReceive broadcast p r
    let b := dlRun broadcast a.1 rs
    (b.1, a.2 ++ b.2)

theorem dlFeedback_no_deliver (b : Bool) (f : FeedbackFacts) (a : Bool) :
    DlOut.deliver ∉ dlFeedback b f a := by
  unfold dlFeedback
  repeat' split
  all_goals simp

/-- A retransmission after a successful decode delivers nothing and keeps the
data decoded. -/
theorem dlReceive_done (p : DlProc) (r : DlRx) (hs : p.seen = true) (hd : p.decoded = true)
    (ht : r.toggled = false) :
    DlOut.deliver ∉ (dlReceive false p r).2 ∧ (dlReceive false p r).1 = ⟨true, true⟩ := by
  have hn : dlIsNew p r = false := by simp [dlIsNew, hs, ht]
  refine ⟨?_, ?_⟩
  · simp [dlReceive, hn, hd, dlFeedback_no_deliver]
  · simp [dlReceive, hn, hd]

theorem dlRun_done (p : DlProc) (hs : p.seen = true) (hd : p.decoded = true) (rs : List DlRx)
    (h : ∀ r ∈ rs, r.toggled = false) : (dlRun false p rs).2.count .deliver = 0 := by
  induction rs generalizing p with
  | nil => rfl
  | cons r rs ih =>
    have hr := dlReceive_done p r hs hd (h r List.mem_cons_self)
    simp only [dlRun, List.count_append]
    rw [List.count_eq_zero.2 hr.1, Nat.zero_add]
    rw [hr.2]
    exact ih ⟨true, true⟩ rfl rfl (fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- While the NDI is not toggled again, a dedicated process delivers a TB at
most once. -/
theorem dlRun_delivers_once (p : DlProc) (rs : List DlRx) (h : ∀ r ∈ rs, r.toggled = false)
    (hp : p.seen = true) : (dlRun false p rs).2.count .deliver ≤ 1 := by
  induction rs generalizing p with
  | nil => exact Nat.zero_le _
  | cons r rs ih =>
    have hr := h r List.mem_cons_self
    have htl : ∀ x ∈ rs, x.toggled = false := fun x hx => h x (List.mem_cons_of_mem _ hx)
    cases hd : p.decoded
    · cases hok : r.decodes
      · have e : (dlReceive false p r).2 = dlFeedback false r.feedback false := by
          simp [dlReceive, dlIsNew, hr, hp, hd, hok]
        have e1 : (dlReceive false p r).1 = ⟨true, false⟩ := by
          simp [dlReceive, dlIsNew, hr, hp, hd, hok]
        simp only [dlRun, List.count_append, e, e1]
        rw [List.count_eq_zero.2 (dlFeedback_no_deliver _ _ _), Nat.zero_add]
        exact ih _ htl rfl
      · have e1 : (dlReceive false p r).1 = ⟨true, true⟩ := by
          simp [dlReceive, dlIsNew, hr, hp, hd, hok]
        have e : (dlReceive false p r).2 = .deliver :: dlFeedback false r.feedback true := by
          simp [dlReceive, dlIsNew, hr, hp, hd, hok]
        simp only [dlRun, List.count_append, e, e1, List.count_cons_self]
        rw [List.count_eq_zero.2 (dlFeedback_no_deliver _ _ _),
          dlRun_done ⟨true, true⟩ rfl rfl rs htl]
        exact Nat.le_refl 1
    · have hdone := dlReceive_done p r hp hd hr
      simp only [dlRun, List.count_append]
      rw [List.count_eq_zero.2 hdone.1, Nat.zero_add, hdone.2,
        dlRun_done ⟨true, true⟩ rfl rfl rs htl]
      exact Nat.zero_le _

/-- A new transmission for a TB is delivered when it decodes. -/
theorem dlReceive_new_delivers (p : DlProc) (r : DlRx) (h : r.toggled = true)
    (hd : r.decodes = true) : .deliver ∈ (dlReceive false p r).2 := by
  simp [dlReceive, dlIsNew, h, hd]

/-! ## Disassembly (5.3.3) -/

/-- A DL-SCH MAC PDU is disassembled as in clause 6.1.2, or as CB-Msg4 (6.1.7)
on the CB-RNTI. -/
@[req "REQ-36321-5.3.3-001"]
def disassemble (cbRnti : Bool) (bs : Bytes) : Option (List SubPdu) :=
  if cbRnti then none else decodePdu .dl bs

theorem disassemble_roundTrip (l : List SubPdu) (h : PduWf .dl l) :
    disassemble false (encodePdu .dl l) = some l := by
  simp [disassemble, decodePdu_encodePdu .dl l h]

/-! ## PCH and BCH (5.5, 5.6) -/

/-- PCH and BCH: an assigned and decoded TB goes to upper layers as is. -/
@[req "REQ-36321-5.5-001" "REQ-36321-5.5-002" "REQ-36321-5.5-003"]
def pchReceive (assigned : Bool) (decoded : Option Bytes) : Option Bytes :=
  if assigned then decoded.map transparentPdu else none

@[req "REQ-36321-5.6-001" "REQ-36321-5.6-002" "REQ-36321-5.6-003"]
def bchReceive (decoded : Option Bytes) : Option Bytes := decoded.map transparentPdu

theorem pchReceive_transparent (b : Bytes) : pchReceive true (some b) = some b := rfl

/-! ## MCH (5.12) -/

/-- Earliest start subframe of an MTCH after the previous one stops in subframe
`prevStop`: the same subframe, or the next one with time interleaving. -/
@[req "REQ-36321-5.12-002" "REQ-36321-5.12-007"]
def mtchEarliestStart (timeInterleaved : Bool) (prevStop : Nat) : Nat :=
  if timeInterleaved then prevStop + 1 else prevStop

/-- Reception on MCH: attempt to decode; deliver the SDUs of a decoded TB; no
ACK or NACK is sent. Time interleaving combines with the soft buffer and stops
once decoded. -/
@[req "REQ-36321-5.12-004" "REQ-36321-5.12-005" "REQ-36321-5.12-010" "REQ-36321-5.12-011"]
def mchReceive (timeInterleaved alreadyDecoded decodes : Bool) : Bool :=
  decodes && !(timeInterleaved && alreadyDecoded)

theorem mchReceive_once (d : Bool) : mchReceive true true d = false := by
  simp [mchReceive]

/-! ## Assignments, case by case (5.3.1) -/

/-- Assignments are read on each serving cell for the RNTIs the UE holds. -/
@[req "REQ-36321-5.3.1-001"]
def assignmentsRead (hasRnti : Bool) (assignments : List Nat) : List Nat :=
  if hasRnti then assignments else []

/-- A dynamic assignment and an SPS retransmission both reach the HARQ
entity. -/
@[req "REQ-36321-5.3.1-004" "REQ-36321-5.3.1-006"]
theorem dlSps_retransmission_indicates (rel tat : Bool) (h : Nat) :
    .indicate ∈ dlSpsActions true rel tat h := by
  simp [dlSpsActions]

/-- A PDCCH for the C-RNTI is reported to the upper layers. -/
@[req "REQ-36321-5.3.1-018"]
def pdcchReported (forCRnti : Bool) : Bool := forCRnti

inductive BroadcastAct where
  | decode
  | deliver
  | indicateRv (rv : Nat)
  deriving DecidableEq, Repr

/-- BCCH scheduled by RRC: the dedicated broadcast HARQ process gets the
assignment with its redundancy version. -/
@[req "REQ-36321-5.3.1-019" "REQ-36321-5.3.1-024" "REQ-36321-5.3.1-026"]
def bcchAssignment (k : Nat) : List BroadcastAct := [.indicateRv (broadcastRv k)]

/-- MCCH and MTCH of SC-PTM: decode, and deliver what decodes. -/
@[req "REQ-36321-5.3.1-021" "REQ-36321-5.3.1-022" "REQ-36321-5.3.1-023"]
def scPtmReceive (scheduled decodes : Bool) : List BroadcastAct :=
  if scheduled then .decode :: (if decodes then [.deliver] else []) else []

/-! ## HARQ feedback and soft buffer (5.3.2) -/

/-- Feedback of a process may be disabled by the bitmap, unless lower layers
reverse it. -/
@[req "REQ-36321-5.3.2.1-001"]
def harqFeedbackEnabled (disabledByBitmap disabledByLowerLayers reversed : Bool) : Bool :=
  if reversed then disabledByBitmap && !disabledByLowerLayers
  else !disabledByBitmap && !disabledByLowerLayers

/-- After an attempt: deliver and acknowledge, or keep the data and do not. -/
@[req "REQ-36321-5.3.2.2-004" "REQ-36321-5.3.2.2-007"
  "REQ-36321-5.3.2.2-009" "REQ-36321-5.3.2.2-010"]
def decodeOutcome (decodes : Bool) (attempted stored : Bytes) : Bytes × Bool × Bool :=
  if decodes then (stored, true, true) else (attempted, false, false)

/-- The soft buffer holds what was last attempted while decoding fails. -/
theorem decodeOutcome_failed (a s : Bytes) : (decodeOutcome false a s).1 = a := rfl

/-- NDI values of assignments for the Temporary C-RNTI are ignored for the
C-RNTI comparison; `(true, n)` marks one. -/
@[req "REQ-36321-5.3.2.2-018"]
def dlNdiReference (history : List (Bool × Bool)) : Option Bool :=
  (history.find? (fun x => !x.1)).map Prod.snd

end FiveGLean.TS36321
