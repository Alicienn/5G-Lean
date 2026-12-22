/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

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

/-- The message is cut into the fewest pieces of at most `maxSdu` elements. -/
@[req "REQ-38331-5.7.7.3-001" "REQ-38331-5.7.7.3-002"]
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

@[req "REQ-38331-5.7.7.2-001" "REQ-38331-5.7.7.2-002"]
def transferUl {α : Type} (maxSdu : Nat) (h : 0 < maxSdu) (pdu : List α) :
    List (Segment (List α)) :=
  segments (cut maxSdu h pdu)

/-! ## Downlink segments (5.7.6) -/

/-- Store each segment, and once all have come assemble the message and drop
them. -/
@[req "REQ-38331-5.7.6.3-001" "REQ-38331-5.7.6.3-002"]
def store {α : Type} (stored : List (Segment (List α))) (s : Segment (List α)) :
    List (Segment (List α)) :=
  stored ++ [s]

@[req "REQ-38331-5.7.6.3-003" "REQ-38331-5.7.6.3-004"]
def assemble {α : Type} (stored : List (Segment (List α))) :
    Option (List α) × List (Segment (List α)) :=
  if stored.any (·.last) then (some (stored.flatMap (·.part)), []) else (none, stored)

/-- What is cut and sent is what is assembled. -/
theorem assemble_after_transfer {α : Type} (m : Nat) (h : 0 < m) (pdu : List α) :
    (assemble ((transferUl m h pdu).foldl store [])).1 = some pdu := by
  have hfold : ∀ (l acc : List (Segment (List α))), l.foldl store acc = acc ++ l := by
    intro l
    induction l with
    | nil => simp
    | cons a as ih => intro acc; simp [ih, store]
  have hne : cut m h pdu ≠ [] := by rw [cut]; split <;> simp
  have hlast : (transferUl m h pdu).any (·.last) = true := by
    have hpos : 0 < (cut m h pdu).length := List.length_pos_iff.mpr hne
    apply List.any_eq_true.mpr
    refine ⟨⟨(cut m h pdu).length - 1, true, (cut m h pdu)[(cut m h pdu).length - 1]⟩, ?_, rfl⟩
    refine List.mem_mapIdx.mpr ⟨(cut m h pdu).length - 1, by omega, ?_⟩
    simp only [Segment.mk.injEq, true_and, and_true, beq_iff_eq]
    omega
  have hparts : (transferUl m h pdu).flatMap (·.part) = pdu := by
    rw [List.flatMap_def, show (transferUl m h pdu).map (·.part) = cut m h pdu from
      segments_keep_content _, cut_flatten]
  simp [assemble, hfold, hlast, hparts]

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

/-- The reporting starts once a configuration and SRB4 or SRB5 exist. -/
@[req "REQ-38331-5.7.16.2-001"]
def mayReport (configured srb4 srb5 : Bool) : Bool := configured && (srb4 || srb5)

/-- The idle configuration not yet sent, with the latest session status (stop
if none came). -/
@[req "REQ-38331-5.7.16.2-002" "REQ-38331-5.7.16.2-003" "REQ-38331-5.7.16.2-004"
  "REQ-38331-5.7.16.2-005"]
def idlePart (c : AppConfig) : Option Nat × Option Bool :=
  if c.idleConfigSent then (none, none)
  else (c.storedIdleConfig, if c.statusReporting then some (c.lastStatus.getD false) else none)

@[req "REQ-38331-5.7.16.2-006" "REQ-38331-5.7.16.2-007"]
def report (c : AppConfig) : AppReport :=
  ⟨c.id, (idlePart c).1, (idlePart c).2, if c.suspended then [] else c.containers⟩

theorem suspended_sends_no_container (c : AppConfig) (h : c.suspended = true) :
    (report c).containers = [] := by
  simp [report, h]

/-! ## Pathloss reference for TA validation (5.7.17) -/

/-- The beam value used: the highest one, or the average (here of the linear
power values) of up to `n` beams above the threshold. -/
@[req "REQ-38331-5.7.17-001" "REQ-38331-5.7.17-003" "REQ-38331-5.7.17-004"]
def pathlossRsrp (nBeams threshold : Option Nat) (beams : List Nat) : Nat :=
  let best := beams.max?.getD 0
  match nBeams, threshold with
  | some n, some t =>
    if best ≤ t then best
    else
      let chosen := ((beams.filter (t < ·)).mergeSort fun a b => b ≤ a).take n
      chosen.sum / chosen.length
  | _, _ => best

@[req "REQ-38331-5.7.17-002"]
def needsSib2 (storedValid : Bool) : Bool := !storedValid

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
@[req "REQ-38331-5.7.19-001" "REQ-38331-5.7.19-002" "REQ-38331-5.7.19-005"]
def syncWindow (s : Switch) (softCapable : Bool) : Nat × Nat :=
  match softCapable, s.serviceStart with
  | true, some t => (t, s.serviceEnd)
  | _, _ => (s.serviceEnd, s.serviceEnd)

/-- At `t-Service`: T430 restarts from the epoch of the new satellite, and the
lower layers are told that uplink synchronisation is lost. -/
@[req "REQ-38331-5.7.19-003" "REQ-38331-5.7.19-004" "REQ-38331-5.7.19-006"
  "REQ-38331-5.7.19-007"]
def atServiceEnd (s : Switch) : List String × Nat :=
  (["stop T430", "uplink synchronisation lost", "uplink synchronisation obtained"],
    s.epoch + s.validity)

/-! ## General rules -/

/-- Messages are handled one at a time, in order of arrival. -/
@[req "REQ-38331-5.1.2-001" "REQ-38331-5.1.2-002"]
def process {σ μ : Type} (handle : σ → μ → σ) (s : σ) (messages : List μ) : σ :=
  messages.foldl handle s

theorem process_in_order {σ μ : Type} (h : σ → μ → σ) (s : σ) (a b : List μ) :
    process h s (a ++ b) = process h (process h s a) b :=
  List.foldl_append ..

/-- An SI message may be repeated in its window, and a connected UE may get
the segments of a positioning SIB by dedicated signalling. -/
@[req "REQ-38331-5.2.1-001" "REQ-38331-5.2.1-002"]
def siRepetitions (times : Nat) (content : Nat) : List Nat := List.replicate times content

/-- While ETWS or CMAS starts or stops, the positioning SI may change, and the
UE cannot count on combining across the change. -/
@[req "REQ-38331-5.2.2.2.2-006"]
def positioningSiStable (warningChanging : Bool) : Bool := !warningChanging

/-- The reference SS-RSRP is the current one of the SpCell. -/
@[req "REQ-38331-5.7.13.1-001"]
def rsrpReference (current : Int) : Int := current

/-- The FR2-2 MIMO layer preference of an overheating report. -/
@[req "REQ-38331-5.7.4.3-063" "REQ-38331-5.7.4.3-064" "REQ-38331-5.7.4.3-065"]
def fr22Layers (preferred : Option (Nat × Nat)) : List (String × Nat) :=
  preferred.elim [] fun p =>
    [("reducedMIMO-LayersFR2-2-DL", p.1), ("reducedMIMO-LayersFR2-2-UL", p.2)]

/-! ## Sidelink remainder (5.8.9) -/

/-- On a sidelink reset, the configuration received from the peer, the
sidelink DRBs, the additional RLC bearer and the sidelink MAC go, the MAC
being kept for an end-to-end L2 U2U connection. -/
@[req "REQ-38331-5.8.9.1.10-001" "REQ-38331-5.8.9.1.10-002" "REQ-38331-5.8.9.1.10-003"
  "REQ-38331-5.8.9.1.10-004"]
def sidelinkResetActions (additionalBearer : Bool) : List String :=
  ["release peer configuration", "release sidelink DRBs"]
    ++ (if additionalBearer then ["release additional RLC bearer"] else [])

@[req "REQ-38331-5.8.9.1.10-005"]
def resetsSidelinkMac (endToEndU2u : Bool) : Bool := !endToEndU2u

/-- Whether a unicast UE in the given state reports its sidelink
configuration. -/
@[req "REQ-38331-5.8.9.6.3-002" "REQ-38331-5.8.9.7.0-002"]
def relayRlcChannelAction (configured modified released : Bool) : List String :=
  (if released then ["release"] else []) ++ (if configured then ["add"] else [])
    ++ (if modified then ["modify"] else [])

end FiveGLean.TS38331.SmallProc
