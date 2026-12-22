/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS26114.Sdp

/-!
# TS 26.114 clause 5.1 and 5.2.1: media components and speech/audio codecs

Codec capability requirements are decision functions over a description of a client; the
ordering rules of the `m=` line are a sorting function with its correctness theorems.
-/

namespace FiveGLean.TS26114

open FiveGLean.Spec

/-! ## Media components (clause 5.1) -/

/-- The core media components of a multimedia telephony session. -/
inductive Component where
  | speech | video | text | data
  deriving DecidableEq, Repr

/-- The transport of a component: RTP for the first three, data channels (SCTP over DTLS)
for data. -/
inductive Transport where
  | rtp | dataChannel
  deriving DecidableEq, Repr

@[req "REQ-26114-5.1-003"]
def Component.transport : Component → Transport
  | .data => .dataChannel
  | _ => .rtp

/-- A session is a list of components; several components of one media type are allowed. -/
@[req "REQ-26114-5.1-001"]
def conversationalSession (cs : List Component) : Bool :=
  cs.any (fun c => c != .data)

theorem two_speech_components_allowed : conversationalSession [.speech, .speech] = true := by
  decide

/-- Where Processing Information (PI) data is carried. -/
inductive PiCarriage where
  | rtpWithFrames | dataChannel
  deriving DecidableEq, Repr

/-- PI data needs IVAS; it describes for instance how audio is rendered. -/
@[req "REQ-26114-5.1-002" "REQ-26114-5.2.1.6-007" "REQ-26114-5.2.1.6-008"]
def piCarriageAllowed (codec : Codec) (_c : PiCarriage) : Bool := codec == .ivas

/-! ## Required codec support (clauses 5.2.1.1 to 5.2.1.4) -/

/-- Audio bandwidths. -/
inductive AudioBw where
  | nb | wb | swb | fb
  deriving DecidableEq, Repr

def AudioBw.rank : AudioBw → Nat
  | .nb => 0 | .wb => 1 | .swb => 2 | .fb => 3

/-- Terminal classes of the speech requirements. -/
inductive TerminalClass where
  | normal | constrained
  deriving DecidableEq, Repr

/-- The speech capabilities of an MTSI client in terminal. -/
structure SpeechCaps where
  cls : TerminalClass
  bandwidths : List AudioBw
  codecs : List Codec
  /-- Number of AMR and AMR-WB modes implemented. -/
  amrModes : Nat
  amrWbModes : Nat
  /-- The AMR-WB implementation is EVS AMR-WB IO. -/
  amrWbByEvsIo : Bool := false
  dualMono : Bool := false
  immersive : Bool := false
  deriving DecidableEq, Repr

@[req "REQ-26114-5.2.1.1-001" "REQ-26114-5.2.1.1-002"]
def mandatoryBandwidths : TerminalClass → List AudioBw
  | .normal => [.nb, .wb, .swb]
  | .constrained => [.nb, .wb]

/-- What is only recommended: immersive audio for a terminal, super-wideband for a
constrained terminal. -/
structure Recommendation where
  immersive : Bool
  swb : Bool
  deriving DecidableEq, Repr

@[req "REQ-26114-5.2.1.1-001" "REQ-26114-5.2.1.1-002"]
def recommended : TerminalClass → Recommendation
  | .normal => ⟨true, true⟩
  | .constrained => ⟨false, true⟩

/-- AMR with all 8 modes is mandatory for speech. -/
@[req "REQ-26114-5.2.1.1-003" "REQ-26114-5.2.1.1-004"]
def amrSupport (c : SpeechCaps) : Bool := c.codecs.contains .amr && c.amrModes == 8

/-- A wideband client supports AMR-WB with all 9 modes, natively or through EVS AMR-WB IO. -/
@[req "REQ-26114-5.2.1.1-007" "REQ-26114-5.2.1.1-008" "REQ-26114-5.2.1.1-011"
  "REQ-26114-5.2.1.4-002"]
def amrWbSupport (c : SpeechCaps) : Bool :=
  !c.bandwidths.contains .wb ||
    (c.amrWbModes == 9 &&
      (c.codecs.contains .amrWb || (c.amrWbByEvsIo && c.codecs.contains .evs)))

/-- A super-wideband or fullband client supports EVS. -/
@[req "REQ-26114-5.2.1.1-012" "REQ-26114-5.2.1.1-013"]
def evsSupport (c : SpeechCaps) : Bool :=
  !(c.bandwidths.contains .swb || c.bandwidths.contains .fb) || c.codecs.contains .evs

/-- An immersive audio client supports IVAS; dual-mono from SWB/FB is optional. -/
@[req "REQ-26114-5.2.1.1-015" "REQ-26114-5.2.1.1-016"]
def ivasSupport (c : SpeechCaps) : Bool :=
  !c.immersive || c.codecs.contains .ivas

def SpeechCaps.conforms (c : SpeechCaps) : Bool :=
  (mandatoryBandwidths c.cls).all c.bandwidths.contains &&
    amrSupport c && amrWbSupport c && evsSupport c && ivasSupport c

/-- A client without EVS cannot conform as a normal terminal, since SWB is mandatory. -/
theorem normal_conforms_has_evs (c : SpeechCaps) (h : c.conforms = true)
    (hn : c.cls = .normal) : c.codecs.contains .evs = true := by
  simp only [SpeechCaps.conforms, hn, mandatoryBandwidths, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true, evsSupport, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨_, _, hs⟩, _⟩, _⟩, he⟩, _⟩ := h
  rcases he with he | he
  · rw [hs, Bool.true_or] at he; cases he
  · exact he

/-- Dual-mono coding with EVS is optional. -/
@[req "REQ-26114-5.2.1.4-001"]
def dualMonoPermitted (c : SpeechCaps) : Bool := c.codecs.contains .evs

/-! ## Codec mode changes (clauses 5.2.1.2 and 5.2.1.3) -/

/-- The sending-side restrictions negotiated for AMR or AMR-WB. Modes are numbered in
increasing bit rate; `modeSet` is the negotiated set in that order. -/
structure ModeControl where
  modeSet : List Nat
  /-- 1: any frame border; 2: every other frame border. -/
  period : Nat
  /-- Only changes to neighbouring modes of the mode set. -/
  neighbour : Bool
  deriving DecidableEq, Repr

/-- One step from position `cur` toward position `tgt`. -/
def stepToward (cur tgt : Nat) : Nat :=
  if cur < tgt then cur + 1 else if tgt < cur then cur - 1 else cur

/-- The position (in the mode set) used for frame `n`, when the sender wants `tgt`. -/
@[req "REQ-26114-5.2.1.2-001" "REQ-26114-5.2.1.2-002" "REQ-26114-5.2.1.3-001"
  "REQ-26114-5.2.1.3-002"]
def nextPosition (c : ModeControl) (n cur tgt : Nat) : Nat :=
  if n % c.period ≠ 0 then cur
  else if c.neighbour then stepToward cur tgt else tgt

theorem nextPosition_off_border (c : ModeControl) (n cur tgt : Nat) (h : n % c.period ≠ 0) :
    nextPosition c n cur tgt = cur := by simp [nextPosition, h]

theorem nextPosition_neighbour (c : ModeControl) (n cur tgt : Nat) (h : c.neighbour = true) :
    nextPosition c n cur tgt ≤ cur + 1 ∧ cur ≤ nextPosition c n cur tgt + 1 := by
  unfold nextPosition stepToward
  rw [h]
  simp only [ite_true]
  split
  · omega
  · split
    · omega
    · split <;> omega

theorem nextPosition_lt (c : ModeControl) (n cur tgt : Nat) (hc : cur < c.modeSet.length)
    (ht : tgt < c.modeSet.length) : nextPosition c n cur tgt < c.modeSet.length := by
  unfold nextPosition stepToward
  split
  · exact hc
  · split
    · split
      · omega
      · split <;> omega
    · exact ht

/-- A receiver accepts any mode of the set, whatever the frame and the previous mode. -/
@[req "REQ-26114-5.2.1.2-003" "REQ-26114-5.2.1.3-003"]
def receiverAccepts (c : ModeControl) (mode : Nat) : Bool := c.modeSet.contains mode

/-! ## Offering bandwidths (clause 5.2.1.5) -/

/-- Offering a bandwidth implies offering every lower one. -/
@[req "REQ-26114-5.2.1.5-001" "REQ-26114-5.2.1.5-002" "REQ-26114-5.2.1.5-003"]
def bandwidthClosed (offered : List AudioBw) : Bool :=
  offered.all fun b => [AudioBw.nb, .wb, .swb, .fb].all fun l =>
    decide (l.rank ≤ b.rank → l ∈ offered)

/-- The bandwidths to offer when the highest one wanted is `top`. -/
def offerUpTo (top : AudioBw) : List AudioBw :=
  [AudioBw.fb, .swb, .wb, .nb].filter (fun b => b.rank ≤ top.rank)

theorem offerUpTo_closed (top : AudioBw) : bandwidthClosed (offerUpTo top) = true := by
  cases top <;> decide

/-- One offered speech payload type. -/
structure SpeechFormat where
  codec : Codec
  /-- Highest bandwidth of the payload type. -/
  bw : AudioBw
  channels : Nat
  immersive : Bool := false
  deriving DecidableEq, Repr

/-- Dual-mono offers come with mono offers. -/
@[req "REQ-26114-5.2.1.5-004"]
def dualMonoHasMono (l : List SpeechFormat) : Bool :=
  l.all fun f => f.immersive || f.channels != 2 ||
    l.any fun g => !g.immersive && g.channels == 1

/-- Immersive offers come with mono offers of the same audio bandwidth. -/
@[req "REQ-26114-5.2.1.5-005"]
def immersiveHasMono (l : List SpeechFormat) : Bool :=
  l.all fun f => !f.immersive ||
    l.any fun g => !g.immersive && g.channels == 1 && g.bw == f.bw

/-! ## Order of the payload types on the `m=` line (clause 5.2.1.6) -/

/-- Ranking of a payload type, larger first: immersive, then bandwidth, then the client's
preference for dual-mono (only if `preferDualMono`), then EVS before other codecs. -/
def SpeechFormat.key (preferDualMono : Bool) (f : SpeechFormat) : Nat :=
  (if f.immersive then 100 else 0) + 10 * f.bw.rank +
    (if preferDualMono && f.channels == 2 then 2 else 0) +
    (if f.codec == .evs then 1 else 0)

def SpeechFormat.before (pdm : Bool) (a b : SpeechFormat) : Bool := decide (b.key pdm ≤ a.key pdm)

/-- The `m=` line order: wideband before narrowband, super-wideband before lower bandwidths,
EVS before the other codecs of the same bandwidth, immersive before mono and dual-mono. -/
@[req "REQ-26114-5.2.1.6-001" "REQ-26114-5.2.1.6-002" "REQ-26114-5.2.1.6-005"]
def orderPayloads (preferDualMono : Bool) (l : List SpeechFormat) : List SpeechFormat :=
  l.mergeSort (SpeechFormat.before preferDualMono)

theorem orderPayloads_perm (p : Bool) (l : List SpeechFormat) : (orderPayloads p l).Perm l :=
  List.mergeSort_perm _ _

theorem orderPayloads_sorted (p : Bool) (l : List SpeechFormat) :
    (orderPayloads p l).Pairwise (fun a b => b.key p ≤ a.key p) := by
  have h := List.pairwise_mergeSort (le := SpeechFormat.before p)
    (fun a b c hab hbc => by
      simp only [SpeechFormat.before, decide_eq_true_eq] at hab hbc ⊢; omega)
    (fun a b => by
      simp only [SpeechFormat.before, Bool.or_eq_true, decide_eq_true_eq]; omega) l
  exact h.imp fun hab => by simpa [SpeechFormat.before] using hab

/-- No mono or dual-mono payload type precedes an immersive one. -/
@[req "REQ-26114-5.2.1.6-006"]
theorem immersive_first (p : Bool) (l : List SpeechFormat) :
    (orderPayloads p l).Pairwise (fun a b => b.immersive = true → a.immersive = true) := by
  refine (orderPayloads_sorted p l).imp fun {a b} h hb => ?_
  cases ha : a.immersive
  · exfalso
    have hr : ∀ x : AudioBw, x.rank ≤ 3 := fun x => by cases x <;> decide
    have := hr a.bw
    simp only [SpeechFormat.key, ha, hb, Bool.false_eq_true, ite_false, ite_true] at h
    split at h <;> split at h <;> split at h <;> split at h <;> omega
  · rfl

/-- Among payload types of the same kind, an EVS one precedes the other codecs of its
bandwidth. -/
@[req "REQ-26114-5.2.1.6-003" "REQ-26114-5.2.1.6-004"]
theorem evs_first (l : List SpeechFormat) :
    (orderPayloads false l).Pairwise (fun a b =>
      a.immersive = b.immersive → a.bw = b.bw → b.codec = .evs → a.codec = .evs) := by
  refine (orderPayloads_sorted false l).imp fun {a b} h hi hbw hb => ?_
  cases ha : a.codec <;> first
    | rfl
    | (simp [SpeechFormat.key, ha, hb, hi, hbw] at h <;> omega)

end FiveGLean.TS26114
