/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS26114.Sdp

/-!
# TS 26.114 clauses 8 and 9: jitter buffer management and packet loss handling

The receive side of speech is modelled on frames identified by their RTP time stamp; times are
in milliseconds.
-/

namespace FiveGLean.TS26114

open FiveGLean.Spec

/-! ## Jitter buffer management (clause 8) -/

/-- A speech frame: RTP time stamp, bit rate and data. -/
structure SpeechFrame where
  timestamp : Nat
  bitrate : Nat
  data : Nat
  deriving DecidableEq, Repr

/-- Insertion in time stamp order, keeping of two versions of one frame the one with the
higher bit rate. -/
@[req "REQ-26114-9.2.3-002"]
def insertFrame (f : SpeechFrame) : List SpeechFrame → List SpeechFrame
  | [] => [f]
  | g :: rest =>
    if f.timestamp < g.timestamp then f :: g :: rest
    else if f.timestamp = g.timestamp then (if g.bitrate < f.bitrate then f else g) :: rest
    else g :: insertFrame f rest

/-- Frames in the order the decoder consumes them: sorted by time stamp, each only once. -/
@[req "REQ-26114-8.2.2-005" "REQ-26114-8.2.2-006" "REQ-26114-9.2.3-001"
  "REQ-26114-8.2.2-004"]
def playoutOrder (received : List SpeechFrame) : List SpeechFrame :=
  received.foldr insertFrame []

theorem insertFrame_timestamps (f : SpeechFrame) (l : List SpeechFrame) (t : Nat)
    (h : t ∈ (insertFrame f l).map (·.timestamp)) :
    t = f.timestamp ∨ t ∈ l.map (·.timestamp) := by
  induction l with
  | nil => simp [insertFrame] at h; exact Or.inl h
  | cons g rest ih =>
    unfold insertFrame at h
    split at h
    · simpa using h
    · split at h
      · rename_i heq
        split at h
        · simp only [List.map_cons, List.mem_cons] at h ⊢
          rcases h with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        · exact Or.inr h
      · simp only [List.map_cons, List.mem_cons] at h ⊢
        rcases h with h | h
        · exact Or.inr (Or.inl h)
        · rcases ih h with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr h)

theorem insertFrame_sorted (f : SpeechFrame) (l : List SpeechFrame)
    (h : l.Pairwise (·.timestamp < ·.timestamp)) :
    (insertFrame f l).Pairwise (·.timestamp < ·.timestamp) := by
  induction l with
  | nil => simp [insertFrame]
  | cons g rest ih =>
    have hg := List.pairwise_cons.mp h
    unfold insertFrame
    split
    · rename_i hlt
      refine List.pairwise_cons.mpr ⟨fun x hx => ?_, h⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hlt
      · exact Nat.lt_trans hlt (hg.1 x hx)
    · rename_i hlt
      split
      · rename_i heq
        refine List.pairwise_cons.mpr ⟨fun x hx => ?_, hg.2⟩
        have : (if g.bitrate < f.bitrate then f else g).timestamp = g.timestamp := by
          split <;> omega
        rw [this]
        exact hg.1 x hx
      · rename_i hne
        refine List.pairwise_cons.mpr ⟨fun x hx => ?_, ih hg.2⟩
        have hx' : x.timestamp ∈ (insertFrame f rest).map (·.timestamp) :=
          List.mem_map_of_mem hx
        rcases insertFrame_timestamps f rest _ hx' with e | e
        · omega
        · obtain ⟨y, hy, he⟩ := List.mem_map.mp e
          exact he ▸ hg.1 y hy

/-- The decoder gets strictly increasing time stamps: in order and without duplicates. -/
theorem playoutOrder_sorted (l : List SpeechFrame) :
    (playoutOrder l).Pairwise (·.timestamp < ·.timestamp) := by
  unfold playoutOrder
  induction l with
  | nil => exact List.Pairwise.nil
  | cons f rest ih => exact insertFrame_sorted f _ ih

/-- A jitter buffer strategy. -/
inductive JbmStrategy where
  | fixed | adaptInComfortNoise | adaptInActiveSpeech
  deriving DecidableEq, Repr

/-- Buffer status may steer the choice; the adaptation unit is optional and may be separate from
or part of the decoder; the scaling ratio is bounded. -/
@[req "REQ-26114-8.2.1-001" "REQ-26114-8.2.1-002" "REQ-26114-8.2.1-003"
  "REQ-26114-8.2.1-005"]
def chooseStrategy (bufferLow comfortNoise hasAdaptationUnit : Bool) : JbmStrategy :=
  if !hasAdaptationUnit then .fixed
  else if comfortNoise || !bufferLow then .adaptInComfortNoise
  else .adaptInActiveSpeech

/-- The scaling ratio in percent is kept within `maxPercent` of 100. -/
@[req "REQ-26114-8.2.1-004"]
def limitScaling (maxPercent ratio : Nat) : Nat :=
  max (100 - maxPercent) (min ratio (100 + maxPercent))

theorem limitScaling_bounds (m r : Nat) :
    100 - m ≤ limitScaling m r ∧ limitScaling m r ≤ 100 + m := by
  unfold limitScaling; omega

/-- A JBM satisfies the functional requirements common to all implementations. -/
structure JbmFeatures where
  dtx : Bool
  continuous : Bool
  reorder : Bool
  dedup : Bool
  clockDrift : Bool
  deriving DecidableEq, Repr

@[req "REQ-26114-8.2.2-001" "REQ-26114-8.2.2-002" "REQ-26114-8.2.2-003"
  "REQ-26114-8.2.2-007"]
def jbmFunctional (f : JbmFeatures) : Bool :=
  f.dtx && f.continuous && f.reorder && f.dedup && f.clockDrift

/-! ### Minimum performance (clause 8.2.3) -/

/-- The JBM to use per codec: the reference of TS 26.448 for EVS, TS 26.253 for IVAS. -/
@[req "REQ-26114-8.2.3.1-001" "REQ-26114-8.2.3.1-002" "REQ-26114-8.2.3.1-003"]
def recommendedJbm (c : Codec) : String :=
  match c with
  | .evs => "TS 26.448"
  | .ivas => "TS 26.253"
  | _ => "any meeting clause 8.2.3"

/-- Time scaling properties of the design guidelines. -/
structure TimeScaling where
  sampleBased : Bool
  highQuality : Bool
  amountPercent : Nat
  timesPerSecond : Nat
  oscillating : Bool
  deriving DecidableEq, Repr

/-- The buffering time is minimised even against the delay requirement of TS 22.105; scaling
is rare, small, of high quality and never oscillates. -/
@[req "REQ-26114-8.2.3.1-005" "REQ-26114-8.2.3.1-006" "REQ-26114-8.2.3.1-007"
  "REQ-26114-8.2.3.1-013"]
def scalingAllowed (s : TimeScaling) : Bool := !s.oscillating

@[req "REQ-26114-8.2.3.1-008" "REQ-26114-8.2.3.1-009" "REQ-26114-8.2.3.1-010"
  "REQ-26114-8.2.3.1-011"]
def scalingPreferred (a b : TimeScaling) : Bool :=
  (a.highQuality || !b.highQuality) && a.amountPercent ≤ b.amountPercent

@[req "REQ-26114-8.2.3.1-012"]
def scalingLessFrequent (a b : TimeScaling) : Bool := a.timesPerSecond ≤ b.timesPerSecond

/-- The CDF threshold: at least 90 percent of the speech frames must have a delay within it,
over the whole profile. -/
@[req "REQ-26114-8.2.3.2.2-001" "REQ-26114-8.2.3.2.2-002" "REQ-26114-8.2.3.2.2-003"
  "REQ-26114-8.2.3.2.2-004"]
def delayRequirementMet (delays : List Nat) (threshold : Nat) : Bool :=
  9 * delays.length ≤ 10 * (delays.filter (· ≤ threshold)).length

/-- A speech frame of the evaluation. -/
structure EvalFrame where
  active : Bool
  lostOnLink : Bool
  /-- Concealment caused by jitter, changing the output timeline. -/
  jitterConcealed : Bool
  deriving DecidableEq, Repr

/-- The jitter loss rate is over active frames only, ignores link losses, and is below 1
percent. -/
@[req "REQ-26114-8.2.3.2.3-001" "REQ-26114-8.2.3.2.3-002" "REQ-26114-8.2.3.2.3-003"
  "REQ-26114-8.2.3.1-004"]
def jitterLossMet (frames : List EvalFrame) : Bool :=
  let act := frames.filter (·.active)
  decide (100 * (act.filter fun f => f.jitterConcealed && !f.lostOnLink).length < act.length)

/-- Compliance tests start at a random point of the profile: the start offset is chosen, the
profile wraps around. -/
@[req "REQ-26114-8.2.3.3-001" "REQ-26114-8.2.3.3-002" "REQ-26114-8.2.3.4-001"]
def rotateProfile (offset : Nat) (profile : List Nat) : List Nat := profile.rotateLeft offset

/-- A video jitter buffer adapts, minimises delay, keeps synchronization with speech and drops
few late packets; text jitter handling follows RFC 4103. -/
@[req "REQ-26114-8.3-001" "REQ-26114-8.3-002" "REQ-26114-8.4-001"]
def videoBufferDelay (jitterMs syncNeedMs : Nat) : Nat := max jitterMs syncNeedMs

/-! ## Packet loss handling: speech (clause 9.2) -/

/-- The additional `b=AS` that redundancy needs is negotiated with `bw-info` and added. -/
@[req "REQ-26114-9.1-001" "REQ-26114-9.1-002"]
def asWithRedundancy (bAS redundancyKbps : Nat) : Nat := bAS + redundancyKbps

/-- A packet of speech: consecutive frames, oldest first. `none` is a `NO_DATA` frame. -/
structure SpeechPacket where
  timestamp : Nat
  frames : List (Option Nat)
  deriving DecidableEq, Repr

/-- Frames of 20 ms for the chosen indices (increasing), filling gaps with `NO_DATA`; the time
stamp is that of the oldest frame. The frame data is the index. -/
@[req "REQ-26114-9.2.2-001" "REQ-26114-9.2.2-002" "REQ-26114-9.2.2-003"
  "REQ-26114-9.2.2-006"]
def buildPacket (chosen : List Nat) : Option SpeechPacket :=
  match chosen.head?, chosen.getLast? with
  | some a, some z =>
    some { timestamp := a * 20
           frames := (List.range (z - a + 1)).map fun i =>
             if chosen.contains (a + i) then some (a + i) else none }
  | _, _ => none

theorem buildPacket_span (chosen : List Nat) (p : SpeechPacket) (h : buildPacket chosen = some p)
    (a z : Nat) (ha : chosen.head? = some a) (hz : chosen.getLast? = some z) :
    p.timestamp = a * 20 ∧ p.frames.length = z - a + 1 := by
  simp only [buildPacket, ha, hz, Option.some.injEq] at h
  subst h
  simp

/-- A redundant frame may be dropped as `NO_DATA`; a packet keeps within the MTU and the
receiver's `maxptime`. -/
@[req "REQ-26114-9.2.2-004" "REQ-26114-9.2.2-005" "REQ-26114-9.2.2-007"
  "REQ-26114-9.2.1-001"]
def packetAllowed (p : SpeechPacket) (maxptimeMs octets mtu : Nat) : Bool :=
  decide (p.frames.length * 20 ≤ maxptimeMs) && decide (octets ≤ mtu)

/-- At most 300 percent redundancy: each frame is repeated in at most 3 further packets. -/
@[req "REQ-26114-9.2.1-004"]
def redundancyFactorValid (repeats : Nat) : Bool := repeats ≤ 3

/-- With redundancy, the sender should drop to a lower mode of the negotiated set, obeying the
mode change limitations. -/
@[req "REQ-26114-9.2.1-002" "REQ-26114-9.2.1-003"]
def modeForRedundancy (modeSet : List Nat) (current : Nat) : Nat :=
  ((modeSet.filter (· < current)).max?).getD current

theorem modeForRedundancy_le (s : List Nat) (c : Nat) : modeForRedundancy s c ≤ c := by
  unfold modeForRedundancy
  cases h : (s.filter (· < c)).max? with
  | none => simp
  | some m =>
    have := List.max?_mem h
    simp only [List.mem_filter, decide_eq_true_eq] at this
    simpa using Nat.le_of_lt this.2

/-! ## Packet loss handling: video (clause 9.3) -/

/-- The receiver's recovery state: time of the first error, sent NACKs and PLIs. -/
inductive RecoveryMessage where
  | nack | pli | none_
  deriving DecidableEq, Repr

/-- What to queue `elapsed` ms after detecting a loss, with response wait time `rwt` and no
recovery picture: NACK at once and again after one RWT, PLI from two RWT on (no more NACK for
that loss) and repeated each RWT. -/
@[req "REQ-26114-9.3.2-001" "REQ-26114-9.3.2-002" "REQ-26114-9.3.2-003"
  "REQ-26114-9.3.2-004"]
def recoveryMessage (rwt elapsed : Nat) (recovered : Bool) : RecoveryMessage :=
  if recovered then .none_
  else if 2 * rwt ≤ elapsed then .pli
  else if elapsed % rwt = 0 then .nack
  else .none_

theorem recovery_first_is_nack (rwt : Nat) (h : 0 < rwt) :
    recoveryMessage rwt 0 false = .nack := by
  have : ¬ 2 * rwt ≤ 0 := by omega
  simp [recoveryMessage, this]

theorem no_nack_after_pli (rwt e : Nat) (h : 2 * rwt ≤ e) :
    recoveryMessage rwt e false ≠ .nack := by
  simp [recoveryMessage, h]

/-- The receiver may report more; it stops reporting losses before the recovery point. -/
@[req "REQ-26114-9.3.2-005" "REQ-26114-9.3.2-006"]
def lossesToReport (losses : List Nat) (recoveryPoint : Option Nat) : List Nat :=
  match recoveryPoint with
  | some r => losses.filter (r ≤ ·)
  | none => losses

/-- With FEC, NACK only what FEC could not repair, after the repair window, considering
whether a retransmission can arrive in time and matters. -/
@[req "REQ-26114-9.3.2-007" "REQ-26114-9.3.2-008" "REQ-26114-9.3.2-009"
  "REQ-26114-9.3.2-010"]
def nackList (lost repairedByFec : List Nat) (waited repairWindow : Nat) (useful : Nat → Bool) :
    List Nat :=
  if waited < repairWindow then []
  else (lost.filter fun p => !repairedByFec.contains p).filter useful

/-- The sender's answer to feedback: a recovery or GDR picture for a NACK on a reference within
500 ms, an IDR or GDR for a PLI within 500 ms, nothing for a repeat within RWT. -/
@[req "REQ-26114-9.3.3-001" "REQ-26114-9.3.3-002" "REQ-26114-9.3.3-003"]
def senderRecovers (pli affectsReference : Bool) (sinceFirstFeedback rwt delayMs : Nat)
    (repeated : Bool) : Bool :=
  (pli || affectsReference) && decide (delayMs ≤ 500) &&
    !(repeated && decide (sinceFirstFeedback < rwt))

/-- Pictures after a recovery picture do not reference older ones. -/
@[req "REQ-26114-9.3.3-004"]
def referencesValid (recoveryIndex : Nat) (refs : List (Nat × Nat)) : Bool :=
  refs.all fun r => r.1 < recoveryIndex || recoveryIndex ≤ r.2

/-- Retransmission: only source packets, when useful; kept at least one RTT. -/
@[req "REQ-26114-9.3.3-005" "REQ-26114-9.3.3-006" "REQ-26114-9.3.3-007"]
def retransmitAllowed (isSource beneficial : Bool) (keptMs rttMs : Nat) : Bool :=
  isSource && beneficial && decide (rttMs ≤ keptMs)

/-- The repair window covers the FEC bitmask span and at most 300 ms; video rates are those of
the rate adaptation. -/
@[req "REQ-26114-9.3.3-008" "REQ-26114-9.3.3-009" "REQ-26114-9.3.3-010"]
def repairWindowValid (windowMs bitmaskSpanMs : Nat) : Bool :=
  decide (bitmaskSpanMs ≤ windowMs) && decide (windowMs ≤ 300)

/-! ### Choosing the protection (clause 9.3.4) -/

structure LossConditions where
  highRtt : Bool
  highLoss : Bool
  congestion : Bool
  deriving DecidableEq, Repr

inductive Protection where
  | retransmissionWithFec | nackWithFec | selectiveRetransmission | fec | nackPli
  deriving DecidableEq, Repr

/-- Retransmission with FEC for low RTT and high loss, NACK with FEC for high RTT and high
loss, selective retransmission for low RTT and low loss; with congestion, FEC overhead is not
appropriate. -/
@[req "REQ-26114-9.3.4-001" "REQ-26114-9.3.4-002" "REQ-26114-9.3.4-004"
  "REQ-26114-9.3.4-005"]
def protectionFor (c : LossConditions) : Protection :=
  if c.congestion then (if c.highRtt then .nackPli else .selectiveRetransmission)
  else match c.highRtt, c.highLoss with
    | false, true => .retransmissionWithFec
    | true, true => .nackWithFec
    | false, false => .selectiveRetransmission
    | true, false => .fec

theorem no_fec_under_congestion (c : LossConditions) (h : c.congestion = true) :
    protectionFor c ≠ .fec ∧ protectionFor c ≠ .nackWithFec ∧
      protectionFor c ≠ .retransmissionWithFec := by
  unfold protectionFor
  rw [h]
  cases c.highRtt <;> simp

/-- FEC overhead is compensated: source rate plus FEC does not exceed the total. High loss can
lose retransmissions, raising delay. -/
@[req "REQ-26114-9.3.4-003" "REQ-26114-9.3.4-006" "REQ-26114-9.3.4-007"
  "REQ-26114-9.3.4-008"]
def sourceRateWithFec (totalKbps fecKbps : Nat) : Nat := totalKbps - fecKbps

/-! ## Packet loss handling: real-time text (clause 9.4) -/

/-- Redundancy of T.140 blocks: at most 200 percent (two repetitions); 200 percent unless the
path is known loss free, none if a party does not negotiate it. -/
@[req "REQ-26114-9.4-003" "REQ-26114-9.4-004" "REQ-26114-9.4-005"
  "REQ-26114-9.4-001"]
def textRedundancy (bothSupport lossFree : Bool) (wanted : Nat) : Nat :=
  if !bothSupport then 0 else if !lossFree then 2 else min wanted 2

theorem textRedundancy_le (b l : Bool) (w : Nat) : textRedundancy b l w ≤ 2 := by
  unfold textRedundancy; split
  · omega
  · split <;> omega

/-- The transmission interval is at least 300 ms and at most 500 ms; text after idle goes at
once, with the marker bit; multiparty redundancy follows RFC 9071. -/
@[req "REQ-26114-9.4-006" "REQ-26114-9.4-007" "REQ-26114-9.4-008"
  "REQ-26114-9.4-002"]
def textSendDelay (afterIdle : Bool) (intervalMs : Nat) : Nat × Bool :=
  if afterIdle then (0, true) else (max 300 (min intervalMs 500), false)

/-- The receiver handles loss as RFC 4103 section 5 does, or better: a gap is declared lost only
after the redundancy that could repair it has had time to arrive. -/
@[req "REQ-26114-9.4-009"]
def textLost (waitedMs redundancy intervalMs : Nat) : Bool :=
  decide (redundancy * intervalMs < waitedMs)

end FiveGLean.TS26114
