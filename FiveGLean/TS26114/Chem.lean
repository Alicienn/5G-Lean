/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 26.114 annexes W and X: coverage and handover enhancements (CHEM)

The `PLR_adapt` and `MAXimum-e2e-PLR` SDP attributes, the split of the end-to-end packet loss
budget between the two links and the CMR code points asking for application layer redundancy.
Loss rates are in hundredths of a percent.
-/

namespace FiveGLean.TS26114

open FiveGLean.Spec

/-! ## The robustness of a codec configuration (clause W.1) -/

/-- The parts of a codec configuration that change the robustness to loss. -/
structure CodecConfiguration where
  codec : String
  mode : Nat
  redundancy : Nat
  concealment : String
  jitterBuffer : String
  deriving Repr

/-- The feature is optional; the network may use the exchanged loss rates to set handover
thresholds; the estimate is by default the one after the de-jitter buffer, where partial
redundancy does not count as a received packet. -/
@[req "REQ-26114-W.1-001" "REQ-26114-W.1-002" "REQ-26114-W.1-003" "REQ-26114-W.1-004"]
def estimatedAfterBuffer (configured : Option Bool) : Bool := configured.getD true

/-- The attribute `a=PLR_adapt`, with `ALR` when application layer redundancy is supported;
unknown parameters are ignored. -/
@[req "REQ-26114-W.1-005" "REQ-26114-W.1-006"]
def plrAdaptLine (alr : Bool) : String := "a=PLR_adapt" ++ (if alr then ":ALR" else "")

#guard plrAdaptLine true == "a=PLR_adapt:ALR"

/-! ## Adaptation procedures (clauses W.2 and W.3) -/

/-- What an MTSI client puts in its offer or answer: the attribute always (in an answer even if
not offered), `ALR` in an offer if supported and in an answer only if offered. -/
@[req "REQ-26114-W.2-001" "REQ-26114-W.2-002" "REQ-26114-W.2-003" "REQ-26114-W.3-001"]
def plrAdaptFor (supportsAlr isAnswer offeredAlr : Bool) : Bool :=
  supportsAlr && (!isAnswer || offeredAlr)

@[req "REQ-26114-W.3-002" "REQ-26114-W.3-003"]
theorem answer_alr_only_if_offered (s o : Bool) (h : plrAdaptFor s true o = true) : o = true := by
  simp [plrAdaptFor] at h; exact h.2

/-- Which change the receiver asks for, if the peer sent the attribute: a more robust
configuration when loss is too high and one exists; a better quality one when loss is low and
switching would not oscillate. -/
inductive ChemRequest where
  | moreRobust | betterQuality | none
  deriving DecidableEq, Repr

@[req "REQ-26114-W.2-004" "REQ-26114-W.2-005" "REQ-26114-W.3-004"]
def chemRequest (peerSupports : Bool) (plr tolerable safeLow : Nat)
    (moreRobustExists betterExists : Bool) : ChemRequest :=
  if !peerSupports then .none
  else if tolerable < plr ∧ moreRobustExists then .moreRobust
  else if plr < safeLow ∧ betterExists then .betterQuality
  else .none

/-- The speech codecs with redundancy code points. -/
inductive ChemCodec where
  | amr | amrWb | evs
  deriving DecidableEq, Repr

/-- Tables W.3.1 to W.3.3: the CMR code points asking for application layer redundancy, as the
rate description; EVS code points are the 7-bit value `111 xxxx`. They are used only if the
receiver got the `ALR` parameter. -/
@[req "REQ-26114-W.3-005"]
def redundancyCmr (c : ChemCodec) (code : Nat) : Option String :=
  match c, code with
  | .amr, 9 => some "RED 2x4.75"
  | .amr, 10 => some "RED 2x5.15"
  | .amr, 11 => some "RED 2x5.9"
  | .amrWb, 9 => some "RED 2x6.6"
  | .amrWb, 10 => some "RED 2x8.85"
  | .amrWb, 11 => some "RED 2x12.65"
  | .evs, n =>
    if 0x70 ≤ n then
      ["RED 2x7.2-NB", "RED 2x8-NB", "RED 2x9.6-NB", "RED 2x13.2-NB", "RED 2x7.2-WB",
        "RED 2x8-WB", "RED 2x9.6-WB", "RED 2x13.2-WB", "RED 2x13.2 CAM WB",
        "RED 2x13.2 CAM SWB", "RED 2x9.6-SWB", "RED 2x13.2-SWB", "RED 2x6.6-IO",
        "RED 2x8.85-IO", "RED 2x12.65-IO"][n - 0x70]?
    else Option.none
  | _, _ => Option.none

#guard redundancyCmr .evs 0x70 == some "RED 2x7.2-NB"
#guard redundancyCmr .evs 0x7e == some "RED 2x12.65-IO"
#guard redundancyCmr .evs 0x7f == Option.none

/-- A code point is interpreted as redundancy only when `ALR` was received. -/
def cmrAsRedundancy (receivedAlr : Bool) (c : ChemCodec) (code : Nat) : Option String :=
  if receivedAlr then redundancyCmr c code else Option.none

/-- `max-red` leaves room for redundancy, and the offset of 3 frames is recommended. -/
@[req "REQ-26114-W.3-006" "REQ-26114-W.3-007"]
def redundancyRoom (maxRed frameMs offset : Nat) : Bool := decide (offset * frameMs ≤ maxRed)

#guard redundancyRoom 220 20 3

/-! ## The loss budget (clauses W.4 and X) -/

/-- The loss rates of one `MAXimum-e2e-PLR` value of a payload type. -/
structure PlrBudget where
  maxE2e : Option Nat := none
  maxDl : Option Nat := none
  maxUl : Option Nat := none
  deriving DecidableEq, Repr

/-- The offered values with their defaults: the recommended value of the codec and mode when
`maxe2e-PLR` is absent, and half of it for the downlink. The default split is half and half,
the link values suggesting another one to the policy function. -/
@[req "REQ-26114-W.4.1-001" "REQ-26114-W.4.1-002" "REQ-26114-W.4.2-001"]
def offerDl (o : PlrBudget) (recommended : Nat) : Nat :=
  o.maxDl.getD (o.maxE2e.getD recommended / 2)

/-- The downlink of an offer does not exceed the offered end-to-end value. -/
@[req "REQ-26114-W.4.2-002"]
def offerValidPlr (o : PlrBudget) (recommended : Nat) : Bool :=
  decide (offerDl o recommended ≤ o.maxE2e.getD recommended)

/-- The downlink value of an answer: at most the end-to-end value of the answer minus the offered
uplink one, or half the answer value if the offered uplink one exceeds half of it. -/
@[req "REQ-26114-W.4.3-001" "REQ-26114-W.4.3-003" "REQ-26114-W.4.3-004"]
def answerDl (offeredUl : Option Nat) (answerE2e : Nat) : Nat :=
  match offeredUl with
  | none => answerE2e / 2
  | some u => if u ≤ answerE2e / 2 then answerE2e - u else answerE2e / 2

/-- A larger downlink value than the difference must still not exceed half the end-to-end one,
and it never exceeds the end-to-end one. -/
@[req "REQ-26114-W.4.3-002" "REQ-26114-W.4.3-005"]
def answerDlAllowed (offeredUl : Option Nat) (answerE2e dl : Nat) : Bool :=
  decide (dl ≤ answerE2e) &&
    (decide (dl ≤ answerE2e - offeredUl.getD (answerE2e / 2)) || decide (dl ≤ answerE2e / 2))

/-- The uplink value of an answer, against the offered end-to-end and downlink values. -/
@[req "REQ-26114-W.4.3-006" "REQ-26114-W.4.3-007" "REQ-26114-W.4.3-008"]
def answerUl (offeredDl : Option Nat) (offerE2e : Nat) : Nat :=
  match offeredDl with
  | none => offerE2e / 2
  | some d => if d ≤ offerE2e / 2 then offerE2e - d else offerE2e / 2

@[req "REQ-26114-W.4.3-009"]
def answerUlAllowed (offeredDl : Option Nat) (offerE2e ul : Nat) : Bool :=
  decide (ul ≤ offerE2e) &&
    (decide (ul ≤ offerE2e - offeredDl.getD (offerE2e / 2)) || decide (ul ≤ offerE2e / 2))

theorem answerDl_allowed (u : Option Nat) (e : Nat) : answerDlAllowed u e (answerDl u e) = true := by
  cases u with
  | none => simp [answerDlAllowed, answerDl, Nat.div_le_self]
  | some u =>
    by_cases h : u ≤ e / 2 <;> simp [answerDlAllowed, answerDl, h, Nat.div_le_self]

theorem answerUl_allowed (d : Option Nat) (e : Nat) : answerUlAllowed d e (answerUl d e) = true :=
  answerDl_allowed d e

/-! ## Operating points (annex X) -/

/-- Table X.1: example maximum end-to-end loss rates per codec robustness, in hundredths of a
percent: the operating points a terminal may indicate to the policy function. -/
@[req "REQ-26114-X.1-001"]
def exampleMaxPlr : String → Option Nat
  | "Normal" => some 150
  | "Medium" => some 300
  | "High" => some 600
  | "Extreme High" => some 900
  | _ => none

/-- With 100 % application layer redundancy at twice the bit rate, the example adds 2 to 5
points; the relation with path loss at twice the rate is not counted. -/
@[req "REQ-26114-X.1.2-001"]
def withRedundancy (base : Nat) : Nat × Nat := (base + 200, base + 500)

/-- Whether the policy function should use more robust thresholds, and whether they may rely on
redundancy, for each link, from the attributes of offer and answer. -/
inductive Thresholds where
  | default | robust | robustNoRedundancy
  deriving DecidableEq, Repr

@[req "REQ-26114-X.2.2-001" "REQ-26114-X.2.2-002" "REQ-26114-X.2.3-001"
  "REQ-26114-X.2.3-002"]
def thresholds (adaptationEnabled alrBoth : Bool) : Thresholds :=
  if !adaptationEnabled then .default
  else if alrBoth then .robust else .robustNoRedundancy

end FiveGLean.TS26114
