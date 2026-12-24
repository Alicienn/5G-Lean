/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38331.Resume

/-!
# TS 38.331: message segments, application layer reports and other small procedures

Segmented RRC messages in both directions (5.7.6, 5.7.7), application layer
measurement reporting (5.7.16), pathloss for TA validation (5.7.17),
satellite switch with resynchronisation (5.7.19) and a few general rules.
-/

namespace FiveGLean.TS38331.SmallProc

open FiveGLean.Spec

/-! ## Uplink message segments (5.7.7) -/

structure Segment (α : Type) where
  number : Nat
  last : Bool
  part : α
  deriving Repr, DecidableEq

/-- Segments numbered from 0, the last one marked, in ascending order. -/
@[req "REQ-38331-5.7.7.3-003" "REQ-38331-5.7.7.3-004" "REQ-38331-5.7.7.3-005"
  "REQ-38331-5.7.7.3-006"]
def segments {α : Type} (parts : List α) : List (Segment α) :=
  parts.mapIdx fun i p => ⟨i, i + 1 == parts.length, p⟩

theorem segments_numbered {α : Type} (parts : List α) :
    (segments parts).map (·.number) = List.range parts.length := by
  apply List.ext_getElem
  · simp [segments]
  · simp [segments]

theorem segments_keep_content {α : Type} (parts : List α) :
    (segments parts).map (·.part) = parts := by
  apply List.ext_getElem
  · simp [segments]
  · simp [segments]

/-- Cut into the fewest pieces of at most `maxSdu` elements. -/
def cut {α : Type} (maxSdu : Nat) (h : 0 < maxSdu) (pdu : List α) : List (List α) :=
  if pdu.length ≤ maxSdu then [pdu]
  else pdu.take maxSdu :: cut maxSdu h (pdu.drop maxSdu)
termination_by pdu.length
decreasing_by simp; omega

theorem cut_flatten {α : Type} (m : Nat) (h : 0 < m) (pdu : List α) :
    (cut m h pdu).flatten = pdu := by
  induction pdu using cut.induct m h with
  | case1 l hl => rw [cut]; simp [hl]
  | case2 l hl ih => rw [cut]; simp [hl, ih]

theorem cut_fits {α : Type} (m : Nat) (h : 0 < m) (pdu : List α) :
    ∀ p ∈ cut m h pdu, p.length ≤ m := by
  induction pdu using cut.induct m h with
  | case1 l hl => rw [cut]; simp [hl]
  | case2 l hl ih =>
    rw [cut]
    simp only [hl, ite_false, List.mem_cons]
    rintro p (rfl | hp)
    · exact List.length_take_le _ _
    · exact ih p hp

/-- The segments of a PDU, as few as possible; nothing if they would exceed the
number of segments allowed. -/
@[req "REQ-38331-5.7.7.3-001" "REQ-38331-5.7.7.3-002"]
def segmentPdu {α : Type} (maxSdu : Nat) (h : 0 < maxSdu) (maxSegments : Option Nat)
    (pdu : List α) : Option (List (List α)) :=
  let parts := cut maxSdu h pdu
  if maxSegments.all (parts.length ≤ ·) then some parts else none

@[req "REQ-38331-5.7.7.2-002"]
def transferUl {α : Type} (maxSdu : Nat) (h : 0 < maxSdu) (maxSegments : Option Nat)
    (pdu : List α) : Option (List (Segment (List α))) :=
  (segmentPdu maxSdu h maxSegments pdu).map segments

/-! ## Downlink segments (5.7.6) -/

@[req "REQ-38331-5.7.6.3-002"]
def store {α : Type} (stored : List (Segment (List α))) (s : Segment (List α)) :
    List (Segment (List α)) :=
  stored ++ [s]

inductive SegmentedMessage where
  | rrcReconfiguration
  | rrcResume
  deriving Repr, DecidableEq

/-- All segments have been received: the last one is there and none before it
is missing. -/
def complete {α : Type} (stored : List (Segment (List α))) : Bool :=
  stored.any (·.last) && stored.map (·.number) == List.range stored.length

/-- Once all segments have come, the message is assembled and processed by
clause 5.3.5.3 or 5.3.13.4, and the segments are discarded. The two decoders
read the assembled PDU. The result is the processing to run, if any, and what
stays stored. -/
@[req "REQ-38331-5.7.6.3-003" "REQ-38331-5.7.6.3-004"]
def assemble {α : Type} (reconfiguration : List α → Option Reception.Message)
    (resume : List α → Option Resume.Message) (c : Reception.Ctx) (kind : SegmentedMessage)
    (stored : List (Segment (List α))) :
    Option Reception.Stage × List (Segment (List α)) :=
  if complete stored then
    let pdu := stored.flatMap (·.part)
    (match kind with
      | .rrcReconfiguration => (reconfiguration pdu).map (Reception.receive c)
      | .rrcResume => (resume pdu).map (Resume.receive c), [])
  else (none, stored)

theorem foldl_store {α : Type} (l acc : List (Segment (List α))) :
    l.foldl store acc = acc ++ l := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih => simp [List.foldl_cons, ih, store]

/-- What is cut and sent is complete and gives back the PDU. -/
theorem assembles_after_transfer {α : Type} (m : Nat) (h : 0 < m) (pdu : List α)
    (l : List (Segment (List α))) (ht : transferUl m h none pdu = some l) :
    complete (l.foldl store []) = true ∧ (l.foldl store []).flatMap (·.part) = pdu := by
  have hl : l = segments (cut m h pdu) := by
    simpa [transferUl, segmentPdu, eq_comm] using ht
  subst hl
  have hne : cut m h pdu ≠ [] := by rw [cut]; split <;> simp
  have hlast : (segments (cut m h pdu)).any (·.last) = true := by
    have hpos : 0 < (cut m h pdu).length := List.length_pos_iff.mpr hne
    apply List.any_eq_true.mpr
    refine ⟨⟨(cut m h pdu).length - 1, true, (cut m h pdu)[(cut m h pdu).length - 1]⟩, ?_, rfl⟩
    refine List.mem_mapIdx.mpr ⟨(cut m h pdu).length - 1, by omega, ?_⟩
    simp only [Segment.mk.injEq, true_and, and_true, beq_iff_eq]
    omega
  have hnum : (segments (cut m h pdu)).map (·.number)
      = List.range (segments (cut m h pdu)).length := by
    rw [segments_numbered]
    simp [segments]
  have hparts : (segments (cut m h pdu)).flatMap (·.part) = pdu := by
    rw [List.flatMap_def, segments_keep_content, cut_flatten]
  simp [complete, foldl_store, hlast, hnum, hparts]

/-! ## Application layer measurement reporting (5.7.16) -/

inductive AppSrb where
  | srb4
  | srb5
  deriving Repr, DecidableEq

structure AppConfig where
  id : Nat
  idleConfigSent : Bool := true
  storedIdleConfig : Option Nat := none
  statusReporting : Bool := false
  lastStatus : Option Bool := none
  containers : List Nat := []
  suspended : Bool := false
  deriving Repr, DecidableEq

structure AppReport where
  id : Nat
  idleConfig : Option Nat
  /-- `true` for a started session. -/
  status : Option Bool
  containers : List Nat
  deriving Repr, DecidableEq

/-- A capable UE in connected state may report once a configuration and SRB4
or SRB5 exist. -/
@[req "REQ-38331-5.7.16.2-001"]
def mayReport (capable connected configured srb4 srb5 : Bool) : Bool :=
  capable && connected && configured && (srb4 || srb5)

/-- The idle configuration not yet sent, with the latest session status (stop
if none came). -/
@[req "REQ-38331-5.7.16.2-003" "REQ-38331-5.7.16.2-004" "REQ-38331-5.7.16.2-005"]
def idlePart (c : AppConfig) : Option (Nat × Option Bool) :=
  if c.idleConfigSent then none
  else c.storedIdleConfig.map fun v =>
    (v, if c.statusReporting then some (c.lastStatus.getD false) else none)

/-- The containers not yet sent of a configuration that is not suspended, with
its identity. -/
@[req "REQ-38331-5.7.16.2-006" "REQ-38331-5.7.16.2-007"]
def containerReport (c : AppConfig) : Option (Nat × List Nat) :=
  if c.suspended || c.containers.isEmpty then none else some (c.id, c.containers)

theorem suspended_sends_no_container (c : AppConfig) (h : c.suspended = true) :
    containerReport c = none := by
  simp [containerReport, h]

/-! ## Pathloss reference for TA validation (5.7.17) -/

/-- The beam value used: the highest one, or the average (here of the linear
power values) of up to `n` beams above the threshold. -/
def pathlossRsrp (nBeams threshold : Option Nat) (beams : List Nat) : Nat :=
  let best := beams.max?.getD 0
  match nBeams, threshold with
  | some n, some t =>
    if best ≤ t then best
    else
      let chosen := ((beams.filter (t < ·)).mergeSort fun a b => b ≤ a).take n
      chosen.sum / chosen.length
  | _, _ => best

inductive TaValidation where
  | srsForPositioning
  | cgSdt
  deriving Repr, DecidableEq

/-- What the UE does for a pathloss reference request of lower layers. -/
structure PathlossAnswer where
  acquireSib2 : Bool
  rsrp : Nat
  deriving Repr, DecidableEq

/-- A request for TA validation of SRS for positioning or of CG-SDT is served
in RRC_INACTIVE. -/
@[req "REQ-38331-5.7.17-002" "REQ-38331-5.7.17-003" "REQ-38331-5.7.17-004"]
def onPathlossRequest (request : Option TaValidation) (inactive storedSib2Valid : Bool)
    (nBeams threshold : Option Nat) (beams : List Nat) : Option PathlossAnswer :=
  if request.isSome && inactive then
    some ⟨!storedSib2Valid, pathlossRsrp nBeams threshold beams⟩
  else none

theorem without_consolidation_highest (t : Option Nat) (b : List Nat) :
    pathlossRsrp none t b = b.max?.getD 0 := rfl

#guard pathlossRsrp (some 2) (some 10) [20, 30, 5, 40] = 35
#guard pathlossRsrp (some 2) (some 50) [20, 30] = 30

/-! ## Satellite switch with resynchronisation (5.7.19) -/

structure Switch where
  serviceStart : Option Nat := none
  serviceEnd : Nat
  validity : Nat
  epoch : Nat
  deriving Repr, DecidableEq

/-- A soft switch capable UE may synchronise to the new satellite between the
start time and `t-Service`; otherwise at `t-Service`. -/
@[req "REQ-38331-5.7.19-002"]
def syncWindow (s : Switch) (softCapable : Bool) : Nat × Nat :=
  match softCapable, s.serviceStart with
  | true, some t => (t, s.serviceEnd)
  | _, _ => (s.serviceEnd, s.serviceEnd)

inductive SwitchAction where
  | stopT430
  | ulSyncLost
  | synchroniseDl
  | startT430 (expiry : Nat)
  | ulSyncObtained
  deriving Repr, DecidableEq

/-- At `t-Service`: T430 is stopped, the loss of uplink synchronisation told,
the downlink of the new satellite synchronised unless it already was, and T430
restarted from its epoch. -/
@[req "REQ-38331-5.7.19-003" "REQ-38331-5.7.19-004" "REQ-38331-5.7.19-005"
  "REQ-38331-5.7.19-006"]
def atServiceEnd (s : Switch) (t430Running synchronised : Bool) : List SwitchAction :=
  (if t430Running then [.stopT430] else []) ++ [.ulSyncLost]
    ++ (if synchronised then [] else [.synchroniseDl])
    ++ [.startT430 (s.epoch + s.validity)]

/-- Uplink synchronisation regained after the switch is told to lower
layers. -/
@[req "REQ-38331-5.7.19-007"]
def onUplinkSync (switching obtained : Bool) : Option SwitchAction :=
  if switching && obtained then some .ulSyncObtained else none

/-! ## General rules -/

/-- Messages are handled one at a time, in order of arrival. -/
@[req "REQ-38331-5.1.2-002"]
def process {σ μ : Type} (handle : σ → μ → σ) (s : σ) (messages : List μ) : σ :=
  messages.foldl handle s

theorem process_in_order {σ μ : Type} (h : σ → μ → σ) (s : σ) (a b : List μ) :
    process h s (a ++ b) = process h (process h s a) b :=
  List.foldl_append ..

/-- What may renew the reference SS-RSRP of the low mobility criterion. -/
inductive ReferenceEvent where
  /-- The low mobility criterion configuration was received. -/
  | criterionReceived
  /-- A random access of the CG after a reconfiguration with sync
  succeeded. -/
  | randomAccess (criterionConfigured : Bool)
  /-- A RACH-less handover or an LTM cell switch of the CG was completed. -/
  | switched (criterionConfigured : Bool)
  | measured
  | notMetForSearchDeltaP
  deriving Repr, DecidableEq

def ReferenceEvent.restarts : ReferenceEvent → Bool
  | .criterionReceived => true
  | .randomAccess c => c
  | .switched c => c
  | .measured => false
  | .notMetForSearchDeltaP => true

/-- The reference takes the current value on a restarting event or when the
signal rises above it. -/
@[req "REQ-38331-5.7.13.1-001"]
def rsrpReference (e : ReferenceEvent) (current reference : Int) : Int :=
  if e.restarts || decide (reference < current) then current else reference

structure ReducedMimoFr22 where
  dl : Nat
  ul : Nat
  deriving Repr, DecidableEq

/-- The FR2-2 MIMO layer preference of an overheating report for the SCG. -/
@[req "REQ-38331-5.7.4.3-063" "REQ-38331-5.7.4.3-064" "REQ-38331-5.7.4.3-065"]
def fr22Layers (initiated : Bool) (preferred : Option (Nat × Nat)) : Option ReducedMimoFr22 :=
  if initiated then preferred.map fun p => ⟨p.1, p.2⟩ else none

/-! ## Sidelink remainder (5.8.9) -/

/-- What the UE holds for one sidelink destination. -/
structure SidelinkDestination where
  /-- The configuration received in `RRCReconfigurationSidelink`. -/
  peerConfig : Option Nat := none
  drbs : List Nat := []
  additionalBearer : Option Nat := none
  /-- The sidelink MAC has been reset. -/
  macReset : Bool := false
  deriving Repr, DecidableEq

/-- On a sidelink reset, the configuration received from the peer, the sidelink
DRBs and the additional RLC bearer go, and the sidelink MAC is reset except for
an end-to-end L2 U2U connection. -/
@[req "REQ-38331-5.8.9.1.10-002" "REQ-38331-5.8.9.1.10-003" "REQ-38331-5.8.9.1.10-004"
  "REQ-38331-5.8.9.1.10-005"]
def sidelinkReset (endToEndU2u : Bool) (d : SidelinkDestination) : SidelinkDestination :=
  { peerConfig := none, drbs := [], additionalBearer := none,
    macReset := d.macReset || !endToEndU2u }

theorem end_to_end_reset_keeps_mac (d : SidelinkDestination) :
    (sidelinkReset true d).macReset = d.macReset := by simp [sidelinkReset]

/-- The PC5 Relay RLC channel procedures to run, one list of channel identities
for each. -/
structure ChannelProcedures where
  release : List Nat
  add : List Nat
  modify : List Nat
  deriving Repr, DecidableEq

/-- Compare the configured channels, as pairs of identity and configuration,
before and after a change. -/
@[req "REQ-38331-5.8.9.7.0-002"]
def channelProcedures (old new : List (Nat × Nat)) : ChannelProcedures :=
  { release := (old.filter fun c => !new.any (·.1 == c.1)).map (·.1),
    add := (new.filter fun c => !old.any (·.1 == c.1)).map (·.1),
    modify := (new.filter fun c => old.any fun o => o.1 == c.1 && o.2 != c.2).map (·.1) }

#guard channelProcedures [(1, 0), (2, 0)] [(2, 5), (3, 0)] = ⟨[1], [3], [2]⟩
#guard channelProcedures [(1, 0)] [(1, 0)] = ⟨[], [], []⟩

end FiveGLean.TS38331.SmallProc
