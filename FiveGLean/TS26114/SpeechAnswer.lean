/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS26114.SpeechOffer

/-!
# TS 26.114 clause 6.2.2.3: the speech SDP answer

The answerer is a function from the offered payload types to the answered one (tables 6.3 to
6.7). Choices the text leaves open (preferred mode sets, `ptime`, `maxptime`, `max-red`) are
arguments.
-/

namespace FiveGLean.TS26114

open FiveGLean.Spec

/-! ## AMR and AMR-WB (table 6.3) -/

/-- An offered AMR or AMR-WB payload type. -/
structure AmrOffer where
  wideband : Bool
  octetAlign : Bool := false
  modeSet : Option (List Nat) := none
  modeChangePeriod : Option Nat := none
  modeChangeCapability : Option Nat := none
  modeChangeNeighbor : Bool := false
  maxptime : Option Nat := none
  ptime : Option Nat := none
  maxRed : Option Nat := none
  channels : Option Nat := none
  crc : Bool := false
  robustSorting : Bool := false
  interleaving : Bool := false
  deriving DecidableEq, Repr

/-- Whether the answerer can operate a payload type: only options it does not implement
(CRC, robust sorting, interleaving, several channels) can rule it out. -/
@[req "REQ-26114-6.2.2.3-029" "REQ-26114-6.2.2.3-030" "REQ-26114-6.2.2.3-031"
  "REQ-26114-6.2.2.3-041"]
def AmrOffer.usable (multiChannel : Bool) (o : AmrOffer) : Bool :=
  !o.crc && !o.robustSorting && !o.interleaving && (multiChannel || o.channels.all (· ≤ 1))

/-- No payload type is rejected purely because of its format variant, mode set, mode change
parameters or packetization. -/
@[req "REQ-26114-6.2.2.3-004" "REQ-26114-6.2.2.3-007" "REQ-26114-6.2.2.3-011"
  "REQ-26114-6.2.2.3-014"]
theorem usable_ignores_tuning (m : Bool) (o o' : AmrOffer) (hc : o'.crc = o.crc)
    (hr : o'.robustSorting = o.robustSorting) (hi : o'.interleaving = o.interleaving)
    (hn : o'.channels = o.channels) : o'.usable m = o.usable m := by
  simp [AmrOffer.usable, hc, hr, hi, hn]

@[req "REQ-26114-6.2.2.3-018" "REQ-26114-6.2.2.3-022" "REQ-26114-6.2.2.3-032"]
theorem usable_ignores_packetization (m : Bool) (o : AmrOffer) (n : Bool) (t : Option Nat) :
    AmrOffer.usable m { o with modeChangeNeighbor := n, maxptime := t, ptime := t } =
      AmrOffer.usable m o := rfl

/-- Number of mode adaptation choices: all 8 or 9 modes when no mode set restricts them. -/
def AmrOffer.freedom (o : AmrOffer) : Nat :=
  match o.modeSet with
  | some s => s.length
  | none => if o.wideband then 9 else 8

/-- Modes of a mode set that are also preferred. -/
def closeness (preferred : List Nat) (o : AmrOffer) : Nat :=
  match o.modeSet with
  | some s => (s.filter preferred.contains).length
  | none => preferred.length

/-- The default preferred mode sets: AMR {4.75, 5.9, 7.4, 12.2} is modes 0, 2, 4, 7 and AMR-WB
{6.60, 8.85, 12.65} is modes 0, 1, 2. -/
@[req "REQ-26114-6.2.2.3-006"]
def defaultModeSet (wideband : Bool) (configured : Option (List Nat)) : List Nat :=
  configured.getD (if wideband then [0, 1, 2] else [0, 2, 4, 7])

/-- Preference between two usable payload types: wideband first, unless the offer says
otherwise (`narrowFirst`), then bandwidth-efficient, then the largest adaptation freedom, then
closeness to the preferred mode set. -/
@[req "REQ-26114-6.2.2.3-001" "REQ-26114-6.2.2.3-005" "REQ-26114-6.2.2.3-009"]
def better (narrowFirst : Bool) (pref : Bool → List Nat) (a b : AmrOffer) : Bool :=
  if a.wideband != b.wideband then a.wideband != narrowFirst
  else if a.octetAlign != b.octetAlign then !a.octetAlign
  else if a.freedom != b.freedom then decide (b.freedom < a.freedom)
  else decide (closeness (pref b.wideband) b < closeness (pref a.wideband) a)

def bestOf (narrowFirst : Bool) (pref : Bool → List Nat) : List AmrOffer → Option AmrOffer
  | [] => none
  | a :: rest =>
    match bestOf narrowFirst pref rest with
    | none => some a
    | some b => some (if better narrowFirst pref b a then b else a)

/-- The single speech payload type of the answer. An AMR-NB only client ignores AMR-WB. -/
@[req "REQ-26114-6.2.2.3-002" "REQ-26114-6.2.2.3-003"]
def selectAmr (supportsWideband narrowFirst : Bool) (pref : Bool → List Nat)
    (offers : List AmrOffer) : Option AmrOffer :=
  bestOf narrowFirst pref
    (offers.filter fun o => o.usable false && (supportsWideband || !o.wideband))

theorem bestOf_mem (n : Bool) (p : Bool → List Nat) :
    ∀ (l : List AmrOffer) (a : AmrOffer), bestOf n p l = some a → a ∈ l := by
  intro l
  induction l with
  | nil => intro a h; cases h
  | cons x xs ih =>
    intro a h
    unfold bestOf at h
    split at h
    · cases h; exact List.mem_cons_self
    · rename_i b hb
      cases h
      split
      · exact List.mem_cons_of_mem _ (ih b hb)
      · exact List.mem_cons_self

theorem selectAmr_narrow_only (n : Bool) (p : Bool → List Nat) (l : List AmrOffer)
    (a : AmrOffer) (h : selectAmr false n p l = some a) : a.wideband = false := by
  have := bestOf_mem _ _ _ _ h
  simp only [List.mem_filter, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at this
  exact this.2.2

/-- The choice of the answered format parameters. -/
structure AnswerChoice where
  /-- Modes the answerer intends to use when the offer has no mode set. -/
  intendedModes : Option (List Nat) := none
  ptime : Nat := 20
  maxptime : Nat := 240
  maxRed : Nat := 220
  /-- ECN is accepted in the SDP answer. -/
  ecnAccept : Bool := false
  deriving DecidableEq, Repr

/-- `ptime`, `maxptime` and `max-red` are multiples of 20 with `ptime ≤ maxptime`. -/
@[req "REQ-26114-6.2.2.3-024" "REQ-26114-6.2.2.3-027" "REQ-26114-6.2.2.3-036"
  "REQ-26114-6.2.2.3-039"]
def AnswerChoice.valid (c : AnswerChoice) : Bool :=
  c.ptime % 20 == 0 && c.maxptime % 20 == 0 && decide (c.ptime ≤ c.maxptime) &&
    c.maxRed % 20 == 0

/-- The answered payload type. -/
structure AmrAnswer where
  wideband : Bool
  octetAlign : Bool
  modeSet : Option (List Nat)
  modeChangePeriod : Option Nat
  modeChangeCapability : Nat
  modeChangeNeighbor : Bool
  maxptime : Nat
  ptime : Nat
  maxRed : Nat
  channels : Option Nat
  ecn : Bool
  deriving DecidableEq, Repr

/-- Builds the answer for the selected payload type: the offered mode set is kept, otherwise
the intended modes may be listed; `mode-change-capability=2` and no `mode-change-period` or
`mode-change-neighbor`; accepted multi-channel audio states its channels. -/
@[req "REQ-26114-6.2.2.3-008" "REQ-26114-6.2.2.3-010" "REQ-26114-6.2.2.3-013"
  "REQ-26114-6.2.2.3-017"]
def answerAmr (o : AmrOffer) (c : AnswerChoice) : AmrAnswer :=
  { wideband := o.wideband
    octetAlign := o.octetAlign
    modeSet := o.modeSet.orElse fun _ => c.intendedModes
    modeChangePeriod := none
    modeChangeCapability := 2
    modeChangeNeighbor := false
    maxptime := c.maxptime
    ptime := c.ptime
    maxRed := c.maxRed
    channels := o.channels.filter (1 < ·)
    ecn := c.ecnAccept }

/-- The answer never offers a mode change period of 2 to a peer whose capability is 1, and
states no neighbour limitation. -/
@[req "REQ-26114-6.2.2.3-015" "REQ-26114-6.2.2.3-016" "REQ-26114-6.2.2.3-020"]
theorem answer_no_mode_change_limits (o : AmrOffer) (c : AnswerChoice) :
    (answerAmr o c).modeChangePeriod = none ∧ (answerAmr o c).modeChangeNeighbor = false :=
  ⟨rfl, rfl⟩

/-- Single-channel answers omit the channels (or say 1); multi-channel answers state them. -/
@[req "REQ-26114-6.2.2.3-040" "REQ-26114-6.2.2.3-042" "REQ-26114-6.2.2.3-043"]
theorem answer_channels (o : AmrOffer) (c : AnswerChoice) :
    (o.channels.getD 1 ≤ 1 → (answerAmr o c).channels = none) ∧
      (∀ n, o.channels = some n → 1 < n → (answerAmr o c).channels = some n) := by
  refine ⟨fun h => ?_, fun n hn h1 => ?_⟩
  · cases ho : o.channels with
    | none => simp [answerAmr, ho]
    | some n =>
      have : ¬ 1 < n := by simp [ho] at h; omega
      simp [answerAmr, ho, Option.filter, this]
  · simp [answerAmr, hn, Option.filter, h1]

/-! ## What the answerer's own transmission follows -/

/-- The sender restrictions that the offer imposes on the answerer. -/
@[req "REQ-26114-6.2.2.3-012" "REQ-26114-6.2.2.3-019"]
def senderControl (o : AmrOffer) (modes : List Nat) : ModeControl :=
  { modeSet := o.modeSet.getD modes
    period := if o.modeChangePeriod = some 2 then 2 else 1
    neighbour := o.modeChangeNeighbor }

/-- The offered `maxptime` and `ptime` control how the answerer packetizes: at most
`maxptime / 20` frames, and the requested `ptime` even beyond 80 ms. -/
@[req "REQ-26114-6.2.2.3-023" "REQ-26114-6.2.2.3-033" "REQ-26114-6.2.2.3-034"
  "REQ-26114-6.2.2.3-035"]
def framesPerPacket (o : AmrOffer) : Nat :=
  let p := o.ptime.getD 20 / 20
  match o.maxptime with
  | some m => min p (m / 20)
  | none => p

theorem framesPerPacket_le_maxptime (o : AmrOffer) (m : Nat) (h : o.maxptime = some m) :
    framesPerPacket o * 20 ≤ m := by
  unfold framesPerPacket; rw [h]; simp only; omega

/-- The answerer may set `maxptime` to 240 or derive it from `ptime + max-red`; the latter is
rounded up so that it never drops below `ptime`. -/
@[req "REQ-26114-6.2.2.3-025" "REQ-26114-6.2.2.3-026" "REQ-26114-6.2.2.3-028"
  "REQ-26114-6.2.2.3-021"]
def suggestMaxptime (derive : Bool) (o : AmrOffer) : Nat :=
  if derive then (o.ptime.getD 20 + o.maxRed.getD 220) / 20 * 20 else 240

/-- `max-red` may be 220 or derived from the offered `maxptime - ptime`. -/
@[req "REQ-26114-6.2.2.3-044" "REQ-26114-6.2.2.3-045" "REQ-26114-6.2.2.3-047"
  "REQ-26114-6.2.2.3-048"]
def suggestMaxRed (derive : Bool) (o : AmrOffer) : Nat :=
  if derive then min 220 ((o.maxptime.getD 240 - o.ptime.getD 20) / 20 * 20) else 220

theorem suggestMaxRed_valid (d : Bool) (o : AmrOffer) :
    suggestMaxRed d o % 20 = 0 ∧ suggestMaxRed d o ≤ 220 := by
  unfold suggestMaxRed; split <;> omega

/-- The `ptime` of the answer may copy the offered one or follow table 7.1 (20 ms). -/
@[req "REQ-26114-6.2.2.3-037" "REQ-26114-6.2.2.3-038" "REQ-26114-6.2.2.3-046"
  "REQ-26114-6.2.2.3-049"]
def suggestPtime (copyOffer : Bool) (o : AmrOffer) : Nat :=
  if copyOffer then o.ptime.getD 20 / 20 * 20 else 20

/-! ## Answer tables 6.4 and 6.6 -/

/-- Table 6.4: answer to another MTSI client in terminal. -/
def table64 : Table :=
  [("octet-align", .absent), ("mode-change-period", .absent),
    ("mode-change-capability", .optionalEquals 2), ("mode-change-neighbor", .absent),
    ("maxptime", .equals 240), ("crc", .absent), ("robust-sorting", .absent),
    ("interleaving", .absent), ("channels", .optionalEquals 1), ("max-red", .atMost 220)]

/-- Table 6.6: answer to an MTSI media gateway; `octet-align` follows the offer. -/
@[req "REQ-26114-6.2.2.3-071" "REQ-26114-6.2.2.3-072"]
def table66 (offerOctetAlign : Bool) : Table :=
  [("octet-align", if offerOctetAlign then .equals 1 else .absent),
    ("mode-change-period", .absent), ("mode-change-capability", .optionalEquals 2),
    ("mode-change-neighbor", .absent), ("maxptime", .equals 240),
    ("channels", .optionalEquals 1), ("max-red", .atMost 220)]

def AmrAnswer.fmtp (a : AmrAnswer) : Fmtp :=
  (if a.octetAlign then [("octet-align", 1)] else []) ++
    [("mode-change-capability", a.modeChangeCapability), ("maxptime", a.maxptime),
      ("max-red", a.maxRed)]

/-- A client supports the answers of tables 6.4 and 6.6 to offers in the configurations of
tables 6.1, 6.2 and 6.5. -/
@[req "REQ-26114-6.2.2.3-050" "REQ-26114-6.2.2.3-068" "REQ-26114-6.2.2.3-069"
  "REQ-26114-6.2.2.3-070"]
def answersTable (o : AmrOffer) (a : AmrAnswer) (t : Table) : Bool :=
  a.wideband == o.wideband && t.holds a.fmtp

theorem default_answer_table64 (o : AmrOffer) (h : o.octetAlign = false) :
    answersTable o (answerAmr o {}) table64 = true := by
  cases o; simp only at h; subst h
  simp [answersTable, answerAmr, AmrAnswer.fmtp, table64, Table.holds, Fmtp.get,
    ParamRule.holds]

theorem default_answer_table66 (o : AmrOffer) :
    answersTable o (answerAmr o {}) (table66 o.octetAlign) = true := by
  cases o with
  | mk w oa ms mcp mcc mcn mp pt mr ch crc rs il =>
    cases oa <;> simp [answersTable, answerAmr, AmrAnswer.fmtp, table66, Table.holds,
      Fmtp.get, ParamRule.holds]

/-! ## EVS (tables 6.3a to 6.3c) -/

/-- Who sends an offer or answer and when, for the `evs-mode-switch` and `dtx` rules. -/
@[req "REQ-26114-6.2.2.3-051" "REQ-26114-6.2.2.3-055" "REQ-26114-6.2.2.3-057"]
def terminalOfferParamsValid (initial : Bool) (params : List String) : Bool :=
  (!initial || (!params.contains "evs-mode-switch" && !params.contains "dtx")) &&
    !params.contains "dtx-recv"

/-- An MTSI media gateway may add `dtx` or `dtx-recv` to disable DTX. -/
@[req "REQ-26114-6.2.2.3-056" "REQ-26114-6.2.2.3-058"]
def mgwDisableDtx (params : List (String × Nat)) (recvDirection : Bool) : List (String × Nat) :=
  params ++ [(if recvDirection then "dtx-recv" else "dtx", 0)]

/-- The EVS operating modes. -/
inductive EvsMode where
  | primary | amrWbIo
  deriving DecidableEq, Repr

/-- `evs-mode-switch` requests the mode used at the start of the session by whoever receives
it: the offerer for its own offer (during a session), the answerer for its answer, the offerer
for a received answer. Without the parameter the mode is unchanged. -/
@[req "REQ-26114-6.2.2.3-052" "REQ-26114-6.2.2.3-053" "REQ-26114-6.2.2.3-054"]
def startMode (switch : Option Bool) (current : EvsMode) : EvsMode :=
  match switch with
  | some true => .amrWbIo
  | some false => .primary
  | none => current

/-- What a codec mode request value asks for. -/
inductive CmrValue where
  | noReq | amrWbIoRate (i : Nat) | primaryRate (i : Nat)
  deriving DecidableEq, Repr

/-- With `cmr=-1`, no CMR is sent in EVS Primary mode, and only AMR-WB IO rates or NO_REQ in
AMR-WB IO mode. -/
@[req "REQ-26114-6.2.2.3-059" "REQ-26114-6.2.2.3-060"]
def cmrAllowed (cmr : Int) (mode : EvsMode) (v : CmrValue) : Bool :=
  if cmr ≠ -1 then true
  else match mode, v with
    | .primary, _ => false
    | .amrWbIo, .primaryRate _ => false
    | .amrWbIo, _ => true

@[req "REQ-26114-6.2.2.3-061"]
def evsBrAnswerValid (full supported answered : List Nat) : Bool :=
  brOfferValid full supported answered

/-- The negotiated audio bandwidth range and the choice at the start or after an update: the
maximum of the range that the initial bit-rate supports. -/
@[req "REQ-26114-6.2.2.3-062" "REQ-26114-6.2.2.3-063" "REQ-26114-6.2.2.3-064"]
def startBandwidth (negotiated : List AudioBw) (supportedByRate : AudioBw → Bool) :
    Option AudioBw :=
  [AudioBw.fb, .swb, .wb, .nb].find? fun b => negotiated.contains b && supportedByRate b

theorem startBandwidth_negotiated (n : List AudioBw) (s : AudioBw → Bool) (b : AudioBw)
    (h : startBandwidth n s = some b) : b ∈ n := by
  have := List.find?_some h
  simp only [Bool.and_eq_true] at this
  exact List.contains_iff_mem.mp this.1

/-- Channel-aware partial redundancy at the start of the session: the offset to use, if any.
`declared` is the `ch-aw-recv` value of the accepted payload type. -/
@[req "REQ-26114-6.2.2.3-065" "REQ-26114-6.2.2.3-066"]
def initialPartialRedundancy (declared : Option Int) : Option Nat :=
  match declared with
  | some 2 => some 2
  | some 3 => some 3
  | some 5 => some 5
  | some 7 => some 7
  | _ => none

/-- `ch-aw-recv=-1` forbids channel-aware mode for the whole session. -/
@[req "REQ-26114-6.2.2.3-067"]
def channelAwareAllowedInSession (declared : Option Int) : Bool := declared != some (-1)

theorem channelAware_minus_one (d : Option Int) (h : channelAwareAllowedInSession d = false) :
    initialPartialRedundancy d = none := by
  have : d = some (-1) := by simpa [channelAwareAllowedInSession] using h
  subst this; rfl

/-! ## IVAS (table 6.7) -/

/-- An accepted IVAS payload type answers for immersive audio and both EVS modes. -/
@[req "REQ-26114-6.2.2.3-073"]
def ivasAnswerHasModes (immersive evsPrimary amrWbIo : Bool) : Bool :=
  immersive && evsPrimary && amrWbIo

/-- `cf-recv` of the answer: all offered formats, in the offerer's preference order. The offer
may have been changed by the network, so the formats are those received. -/
@[req "REQ-26114-6.2.2.3-074" "REQ-26114-6.2.2.3-075" "REQ-26114-6.2.2.3-076"]
def answerCfRecv (received : List String) : List String := received

/-- `cf-send` of the answer: the formats the answerer is prepared to send, ordered by the
offerer's preference. -/
@[req "REQ-26114-6.2.2.3-078" "REQ-26114-6.2.2.3-079"]
def answerCfSend (offered willing : List String) : List String :=
  offered.filter willing.contains

theorem answerCfSend_sublist (o w : List String) : (answerCfSend o w).Sublist o :=
  List.filter_sublist

/-- The first answered format is used at the start, unless `ivas-mode-switch` says otherwise. -/
@[req "REQ-26114-6.2.2.3-077" "REQ-26114-6.2.2.3-080"]
def startFormat (modeSwitch : Option String) (answered : List String) : Option String :=
  modeSwitch.orElse fun _ => answered.head?

end FiveGLean.TS26114
