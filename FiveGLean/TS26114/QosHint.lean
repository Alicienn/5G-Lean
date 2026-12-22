/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS26114.Bandwidth

/-!
# TS 26.114 clauses 6.2.7 to 6.2.9: QoS negotiation, QoS hints, delay budget and ANBR

QoS hint values are naturals: latency in milliseconds, loss in thousandths of a percent.
-/

namespace FiveGLean.TS26114

open FiveGLean.Spec

/-! ## Alignment of the bearer bit rates (clause 6.2.7.2) -/

/-- A media stream on a bearer: its sent media-level `b=AS` and whether it is received. -/
structure BearerStream where
  sentAs : Nat
  received : Bool
  deriving DecidableEq, Repr

/-- The `b=AS` total compared with the downlink MBR: the streams that are received (a send-only
stream is not considered). With one stream it is its `b=AS`, with several their sum. -/
@[req "REQ-26114-6.2.7.2-003" "REQ-26114-6.2.7.2-004" "REQ-26114-6.2.7.2-005"
  "REQ-26114-6.2.7.2-006"]
def comparedAs (streams : List BearerStream) : Nat :=
  ((streams.filter (·.received)).map (·.sentAs)).sum

theorem comparedAs_send_only (s : BearerStream) (l : List BearerStream) (h : s.received = false) :
    comparedAs (s :: l) = comparedAs l := by simp [comparedAs, h]

/-- The `b=AS` of a later offer: aligned to the downlink MBR and the receiving capability. -/
@[req "REQ-26114-6.2.7.2-001" "REQ-26114-6.2.7.2-002" "REQ-26114-6.2.7.2-007"]
def realignedAs (sentAs mbr capability : Nat) : Option Nat :=
  if sentAs = min mbr capability then none else some (min mbr capability)

theorem realignedAs_bounds (a m c v : Nat) (h : realignedAs a m c = some v) : v ≤ m ∧ v ≤ c := by
  unfold realignedAs at h
  split at h
  · cases h
  · cases h; omega

/-- Whether to renegotiate to align: preferably piggybacked on a renegotiation needed anyway; a
failed alignment is not retried unless a renegotiation is needed for another reason. The
client may also change codec parameters then. -/
@[req "REQ-26114-6.2.7.2-008" "REQ-26114-6.2.7.2-009" "REQ-26114-6.2.7.2-010"
  "REQ-26114-6.2.7.1-001"]
def alignNow (misaligned failedBefore otherReason : Bool) : Bool :=
  misaligned && (!failedBefore || otherReason)

/-- A new offer with new `b=AS` that is accepted gets an answer per clause 6.2, and later QoS
changes are signalled the same way. -/
@[req "REQ-26114-6.2.7.2-011" "REQ-26114-6.2.7.2-012"]
def signalQosChange (changed subjectToUpdate : Bool) : Bool := changed && subjectToUpdate

/-- The maximum sending rate after an uplink MBR indication: the smallest of the MBR, the last
`b=AS` and the preconfigured rate. A larger MBR raises it only if the session can adapt. -/
@[req "REQ-26114-6.2.7.2-013" "REQ-26114-6.2.7.2-014" "REQ-26114-6.2.7.2-015"
  "REQ-26114-6.2.7.2-016"]
def rateAfterMbr (current mbr : Nat) (bAS preconf : Option Nat) (canAdapt : Bool) : Nat :=
  let limit := maxSendingRate mbr bAS none preconf
  if limit < current then limit else if canAdapt then limit else current

@[req "REQ-26114-6.2.7.2-017"]
theorem rateAfterMbr_le_preconf (c m p : Nat) (a : Option Nat) :
    rateAfterMbr c m a (some p) true ≤ p := by
  cases a <;> simp [rateAfterMbr, maxSendingRate] <;> omega

/-! ## Alignment of `bw-info` with QoS (clauses 6.2.7.1 and 6.2.7.3) -/

/-- Transport QoS should be aligned with SDP, allowing for differences of encoding, units,
packetization overhead and RTCP, which `tolerance` stands for. -/
@[req "REQ-26114-6.2.7.1-002" "REQ-26114-6.2.7.1-003"]
def qosAligned (sdpKbps qosKbps tolerance : Nat) : Bool :=
  sdpKbps ≤ qosKbps + tolerance && qosKbps ≤ sdpKbps + tolerance

structure QosRates where
  mbrUl : Nat
  gbrUl : Nat
  mbrDl : Nat
  gbrDl : Nat
  deriving DecidableEq, Repr

/-- Maximum supported follows the MBR, minimum desired the GBR, per direction. -/
@[req "REQ-26114-6.2.7.3-001" "REQ-26114-6.2.7.3-002" "REQ-26114-6.2.7.3-003"
  "REQ-26114-6.2.7.3-004"]
def bwInfoMatchesQos (i : BwInfo) (q : QosRates) : Bool :=
  i.send.maxSupported == q.mbrUl && i.send.minDesired == q.gbrUl &&
    i.recvMaxSupported.all (· == q.mbrDl) && i.recvMinDesired == q.gbrDl

/-! ## QoS hints (clause 6.2.7.4) -/

/-- Properties of a hint. -/
inductive HintProp where
  | loss | latency | unknown (name : String)
  deriving DecidableEq, Repr

/-- One hint: property, optional end-to-end value and optional `local` split value (the
sender's part). -/
structure Hint where
  prop : HintProp
  value : Option Nat
  split : Option Nat := none
  deriving DecidableEq, Repr

/-- A property occurs once per line; a `3gpp-qos-hint` attribute once per media. -/
@[req "REQ-26114-6.2.7.4.2-001" "REQ-26114-6.2.7.4.1-002" "REQ-26114-6.2.7.4.1-001"
  "REQ-26114-6.2.7.4.3-001"]
def hintLineValid (line : List Hint) : Bool := (line.map (·.prop)).Nodup

/-- A property that is not listed expresses no preference. -/
@[req "REQ-26114-6.2.7.4.2-002"]
def hintFor (line : List Hint) (p : HintProp) : Option Hint := line.find? (·.prop == p)

/-- What the answerer requires or can support for a property: the end-to-end value it can
support at least (`floor`), the value it requires at most, and its own local part. -/
structure AnswererQos where
  /-- Lowest end-to-end value it can support. -/
  floor : Nat
  /-- Value it needs, when lower than the offered one. -/
  required : Option Nat := none
  /-- Its own local need. -/
  localNeed : Nat
  deriving DecidableEq, Repr

/-- End-to-end value of the answer: kept when accepted, raised when it cannot be supported,
lowered to what the answerer requires. -/
@[req "REQ-26114-6.2.7.4.4-004" "REQ-26114-6.2.7.4.4-005" "REQ-26114-6.2.7.4.4-006"
  "REQ-26114-6.2.7.4.4-008"]
def answerValue (offered : Nat) (q : AnswererQos) : Nat :=
  if offered < q.floor then q.floor
  else match q.required with
    | some r => min offered r
    | none => offered

@[req "REQ-26114-6.2.7.4.4-009"]
theorem answerValue_lowered (o r : Nat) (q : AnswererQos) (h : q.required = some r)
    (hf : ¬ o < q.floor) : answerValue o q ≤ r := by
  simp only [answerValue, h, ite_eq_right hf]; exact Nat.min_le_right ..

/-- Split of the answer. Without an explicit offered split, accepting the default states none.
An explicit split is answered by the complement of the offerer's part; a smaller or larger
need gives the answerer's own value (0 if insignificant, at most half of the answer value when
it replaces a default split). When the end-to-end value was lowered, the answer value minus
the offered part is used. -/
@[req "REQ-26114-6.2.7.4.4-014" "REQ-26114-6.2.7.4.4-015" "REQ-26114-6.2.7.4.4-016"
  "REQ-26114-6.2.7.4.4-018"]
def answerSplit (offeredValue : Nat) (offeredSplit : Option Nat) (value : Nat)
    (preferOwn : Option Nat) : Option Nat :=
  match offeredSplit with
  | none => preferOwn.map fun n => min n (value / 2)
  | some s =>
    if value < offeredValue then some (value - s)
    else match preferOwn with
      | some n => some (min n (value / 2))
      | none => some (value - s)

@[req "REQ-26114-6.2.7.4.4-017" "REQ-26114-6.2.7.4.4-019" "REQ-26114-6.2.7.4.4-020"
  "REQ-26114-6.2.7.4.4-013"]
theorem answerSplit_half (ov v n s : Nat) (h : answerSplit ov none v (some n) = some s) :
    s ≤ v / 2 := by
  simp only [answerSplit, Option.map_some, Option.some.injEq] at h
  omega

/-- One answered hint, or none: unknown properties are dropped, and so are known ones without
a supported value. -/
@[req "REQ-26114-6.2.7.4.4-002" "REQ-26114-6.2.7.4.4-007" "REQ-26114-6.2.7.4.4-010"
  "REQ-26114-6.2.7.4.4-012"]
def answerHint (capability : HintProp → Option AnswererQos) (prefer : Option Nat) (h : Hint) :
    Option Hint :=
  match h.prop, capability h.prop with
  | .unknown _, _ => none
  | _, none => none
  | p, some q =>
    match h.value with
    | none => some { prop := p, value := none }
    | some v =>
      let v' := answerValue v q
      some { prop := p, value := some v', split := answerSplit v h.split v' prefer }

/-- The answered line: only offered properties, omitted when nothing is left, and absent when
the offer had none. -/
@[req "REQ-26114-6.2.7.4.4-001" "REQ-26114-6.2.7.4.4-003" "REQ-26114-6.2.7.4.4-011"]
def answerHintLine (capability : HintProp → Option AnswererQos) (prefer : Option Nat)
    (offer : Option (List Hint)) : Option (List Hint) :=
  offer.bind fun l =>
    let a := l.filterMap (answerHint capability prefer)
    if a.isEmpty then none else some a

theorem answerHintLine_no_offer (c : HintProp → Option AnswererQos) (p : Option Nat) :
    answerHintLine c p none = none := rfl

theorem answerHint_prop (c : HintProp → Option AnswererQos) (p : Option Nat) (h a : Hint)
    (he : answerHint c p h = some a) : a.prop = h.prop := by
  unfold answerHint at he
  split at he
  · cases he
  · cases he
  · split at he <;> · cases he; rfl

/-! ### What the offerer reads in the answer (clause 6.2.7.4.5) -/

inductive Reading where
  | notUsed
  /-- Equal value: the budget is shared equally. -/
  | equalShare
  /-- Larger value: the offered split cannot be met. -/
  | relaxed
  /-- Smaller value: the answerer needs a stricter bound. -/
  | stricter
  deriving DecidableEq, Repr

/-- Unknown hints in the answer are ignored; a missing line means hints are not used. -/
@[req "REQ-26114-6.2.7.4.5-001" "REQ-26114-6.2.7.4.5-002" "REQ-26114-6.2.7.4.5-009"]
def readLine (answer : Option (List Hint)) : List Hint :=
  (answer.getD []).filter fun h => match h.prop with | .unknown _ => false | _ => true

@[req "REQ-26114-6.2.7.4.5-003" "REQ-26114-6.2.7.4.5-004" "REQ-26114-6.2.7.4.5-005"
  "REQ-26114-6.2.7.4.5-006"]
def readValue (offered : Nat) (answered : Option Nat) : Reading :=
  match answered with
  | none => .notUsed
  | some a => if a = offered then .equalShare else if offered < a then .relaxed else .stricter

@[req "REQ-26114-6.2.7.4.5-007" "REQ-26114-6.2.7.4.5-008"]
theorem readValue_cases (o a : Nat) :
    (a = o → readValue o (some a) = .equalShare) ∧
      (o < a → readValue o (some a) = .relaxed) ∧
      (a < o → readValue o (some a) = .stricter) := by
  unfold readValue
  refine ⟨fun h => by simp [h], fun h => ?_, fun h => ?_⟩
  · have : a ≠ o := by omega
    simp [this, h]
  · have : a ≠ o := by omega
    have : ¬ o < a := by omega
    simp [*]

/-! ## Delay budget information and ANBR signalling (clauses 6.2.8 and 6.2.9) -/

/-- DBI is offered with `rtcp-fb ... 3gpp-delay-budget` and the wildcard payload type on every
speech line, optionally on video lines. -/
@[req "REQ-26114-6.2.8-001" "REQ-26114-6.2.8-002" "REQ-26114-6.2.8-003"
  "REQ-26114-6.2.8-004"]
def dbiLines (supports : Bool) (media : List MediaKind) (onVideo : Bool) : List MediaKind :=
  if supports then media.filter fun m => m == .audio || (onVideo && m == .video) else []

@[req "REQ-26114-6.2.8-005" "REQ-26114-6.2.8-006"]
def dbiAttribute : String × String := ("rtcp-fb", "* 3gpp-delay-budget")

/-- What the `anbr` attribute requires. -/
structure AnbrConditions where
  supportsAnbrAdaptation : Bool
  ranAssistedAdaptation : Bool
  /-- For NR, the UE can query and receive ANBR from its gNB. -/
  nrAccessCanQuery : Bool
  pcscfSupportsAttribute : Bool
  deriving DecidableEq, Repr

/-- `a=anbr` is signalled only if all conditions hold. -/
@[req "REQ-26114-6.2.9-001" "REQ-26114-6.2.9-002" "REQ-26114-6.2.9-003"
  "REQ-26114-6.2.9-004"]
def maySignalAnbr (nr : Bool) (c : AnbrConditions) : Bool :=
  c.supportsAnbrAdaptation && c.ranAssistedAdaptation && (!nr || c.nrAccessCanQuery) &&
    c.pcscfSupportsAttribute

@[req "REQ-26114-6.2.9-005"]
theorem anbr_needs_pcscf (nr : Bool) (c : AnbrConditions) (h : c.pcscfSupportsAttribute = false) :
    maySignalAnbr nr c = false := by simp [maySignalAnbr, h]

end FiveGLean.TS26114
