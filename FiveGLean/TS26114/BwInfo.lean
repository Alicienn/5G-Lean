/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 26.114 clause 19: additional bandwidth information (`a=bw-info`)

The bandwidth properties and their ordering, the attribute lines, the offer/answer rules and
the modifications network nodes may make. Bandwidths are in bit/s (the attribute uses kbit/s,
possibly with decimals) and packet rates in thousandths of a packet per second.
-/

namespace FiveGLean.TS26114

open FiveGLean.Spec

/-! ## Properties (clause 19.2) -/

/-- The four bandwidth values, each possibly undefined. -/
structure Bandwidths where
  maxSupported : Option Nat := none
  maxDesired : Option Nat := none
  minDesired : Option Nat := none
  minSupported : Option Nat := none
  deriving DecidableEq, Repr

/-- `a ≤ b` when both are defined. -/
def leOpt (a b : Option Nat) : Bool :=
  match a, b with
  | some x, some y => decide (x ≤ y)
  | _, _ => true

/-- The ordering Minimum Supported ≤ Minimum Desired ≤ Maximum Desired ≤ Maximum Supported,
which all values include IP, UDP and RTP overhead. -/
@[req "REQ-26114-19.2.1-001" "REQ-26114-19.4-010"]
def Bandwidths.ordered (b : Bandwidths) : Bool :=
  leOpt b.minSupported b.minDesired && leOpt b.minDesired b.maxDesired &&
    leOpt b.maxDesired b.maxSupported

/-- What the attribute helps with: end-to-end allocation, bearer set-up in other networks,
adaptation. -/
@[req "REQ-26114-19.1-001"]
inductive BwInfoUse where
  | resourceAllocation | bearerSetup | adaptation
  deriving DecidableEq, Repr

/-- The use of a bit rate with respect to the properties: most sessions should be at the high
end of the desired range; adaptation goes down towards the Minimum Desired Bandwidth, rarely
below it; redundancy uses the range above the Maximum Desired Bandwidth; below the Minimum
Supported Bandwidth media may be stopped. -/
inductive Zone where
  | redundancy | desired | degraded | stop
  deriving DecidableEq, Repr

@[req "REQ-26114-19.2.1-002" "REQ-26114-19.2.1-003" "REQ-26114-19.2.1-004"
  "REQ-26114-19.2.1-005"]
def zone (b : Bandwidths) (rate : Nat) : Zone :=
  if b.minSupported.any (rate < ·) then .stop
  else if b.minDesired.any (rate < ·) then .degraded
  else if b.maxDesired.any (· < rate) then .redundancy
  else .desired

/-- Above the Maximum Desired Bandwidth there is room for redundancy, rarely used and only if
lowering the rate down to the minimum failed; resilience improves and delay grows. -/
@[req "REQ-26114-19.2.1-006" "REQ-26114-19.2.1-007" "REQ-26114-19.2.2-002"
  "REQ-26114-19.2.2-003"]
def useRedundancy (b : Bandwidths) (rate : Nat) (loweringFailed : Bool) : Bool :=
  loweringFailed && b.minSupported.any (rate ≤ ·)

/-- The units and expectations of the individual properties. -/
@[req "REQ-26114-19.2.2-001" "REQ-26114-19.2.3-002" "REQ-26114-19.2.4-002"
  "REQ-26114-19.2.5-002"]
def bandwidthUnit : String := "kbps"

@[req "REQ-26114-19.2.7-001" "REQ-26114-19.2.8-001"]
def packetRateUnit : String := "packets per second"

/-- The delay is expected to grow with redundancy. -/
@[req "REQ-26114-19.2.2-004"]
def delayGrows (z : Zone) : Bool := z == .redundancy

/-- The highest bandwidth of most cases, used whenever possible; the high end of the desired
range gives the intended quality and delay, the low end less quality but no more delay; the
video minimum keeps the video relatively smooth. -/
@[req "REQ-26114-19.2.3-001" "REQ-26114-19.2.3-003" "REQ-26114-19.2.3-004"
  "REQ-26114-19.2.4-001"]
def targetRate (b : Bandwidths) (available : Nat) : Nat :=
  match b.maxDesired with
  | some m => min m available
  | none => available

@[req "REQ-26114-19.2.4-003" "REQ-26114-19.2.4-004" "REQ-26114-19.2.4-005"]
def lowEndRate (b : Bandwidths) (highLoad : Bool) (usual : Nat) : Nat :=
  if highLoad then b.minDesired.getD usual else usual

/-- The range below the Minimum Desired Bandwidth is for exceptional conditions. -/
@[req "REQ-26114-19.2.5-001" "REQ-26114-19.2.5-003"]
def exceptionalRate (b : Bandwidths) (severelyDegraded : Bool) (usual : Nat) : Nat :=
  if severelyDegraded then b.minSupported.getD usual else usual

/-- The IP version of the calculation, 4 or 6. -/
@[req "REQ-26114-19.2.6-001"]
def validIpVersion (v : Nat) : Bool := v == 4 || v == 6

/-! ## The attribute lines (clause 19.3) -/

/-- The directions; other tokens are extensions. -/
inductive InfoDirection where
  | send | recv | sendrecv | ext (name : String)
  deriving DecidableEq, Repr

/-- A line: payload types (`none` the wild card), one direction, IP version and the properties
it gives. -/
structure BwLine where
  payloadTypes : Option (List Nat)
  direction : InfoDirection
  ipVersion : Option Nat := none
  values : Bandwidths := {}
  maxPacketRate : Option Nat := none
  minPacketRate : Option Nat := none
  deriving DecidableEq, Repr

/-- A line with an unknown direction is ignored as a whole; one direction is always given. -/
@[req "REQ-26114-19.3.2-001" "REQ-26114-19.3.2-002"]
def knownDirection : InfoDirection → Bool
  | .ext _ => false
  | _ => true

/-- `IpVer` absent means IPv6 for all the properties of the same payload type and direction;
the values may be computed for IPv4, IPv6 or both, on different lines. -/
@[req "REQ-26114-19.2.6-003" "REQ-26114-19.2.6-004"]
def ipVersionOf (l : BwLine) : Nat := l.ipVersion.getD 6

/-- The defined property names. -/
def knownProperty (name : String) : Bool :=
  ["MaxSupBw", "MaxDesBw", "MinDesBw", "MinSupBw", "IpVer", "MaxPRate", "MinPRate"].contains name

/-- Unknown properties are ignored without ignoring the known ones, and are not answered. -/
@[req "REQ-26114-19.3.2-012" "REQ-26114-19.3.2-013" "REQ-26114-19.3.2-014"]
def keepKnown (defs : List (String × Nat)) : List (String × Nat) :=
  defs.filter fun d => knownProperty d.1

#guard keepKnown [("MaxSupBw", 1), ("Foo", 2), ("MinSupBw", 3)] ==
  [("MaxSupBw", 1), ("MinSupBw", 3)]

/-- The receive-direction Maximum Supported Bandwidth corresponds to `b=AS`; all four values are
possibly real numbers of kbit/s. -/
@[req "REQ-26114-19.3.2-006" "REQ-26114-19.3.2-007" "REQ-26114-19.3.2-008"
  "REQ-26114-19.3.2-009"]
def asCorresponds (maxSupRecv asValueKbps : Nat) : Bool := maxSupRecv == asValueKbps * 1000

/-- The packet rates may be real numbers, kept here in thousandths. -/
@[req "REQ-26114-19.3.2-010" "REQ-26114-19.3.2-011"]
def packetRateMilli (whole thousandths : Nat) : Nat := whole * 1000 + thousandths

/-- Two lines give the same property for the same payload type, direction and IP version. -/
def contradicts (a b : BwLine) : Bool :=
  let samePt := match a.payloadTypes, b.payloadTypes with
    | some x, some y => x.any y.contains
    | _, _ => true
  let shared (f : BwLine → Option Nat) := (f a).isSome && (f b).isSome
  samePt && a.direction == b.direction && ipVersionOf a == ipVersionOf b &&
    (shared (·.values.maxSupported) || shared (·.values.maxDesired) ||
      shared (·.values.minDesired) || shared (·.values.minSupported) ||
      shared (·.maxPacketRate) || shared (·.minPacketRate))

/-- No property occurs on two lines for the same payload type, direction and IP version, though
different properties may be on different lines. -/
@[req "REQ-26114-19.3.2-003" "REQ-26114-19.3.2-004" "REQ-26114-19.3.2-005"
  "REQ-26114-19.3.4-005"]
def consistent : List BwLine → Bool
  | [] => true
  | l :: rest => rest.all (fun r => !contradicts l r) && consistent rest

#guard !consistent [⟨some [96], .send, none, ⟨some 1, none, none, none⟩, none, none⟩,
  ⟨none, .send, some 6, ⟨some 2, none, none, none⟩, none, none⟩]

/-- A receiver may ignore lines whose payload numbers are all unknown. -/
@[req "REQ-26114-19.3.3-001"]
def relevantLines (known : List Nat) (lines : List BwLine) : List BwLine :=
  lines.filter fun l => l.payloadTypes.all (·.any known.contains)

/-- An offer may use the attribute for some or all payload types, the wild card for all, several
lines per payload type and direction, any direction whatever the stream direction, without
contradictions; omitted values are undefined, possibly still bounded by the ordering. -/
@[req "REQ-26114-19.3.4-001" "REQ-26114-19.3.4-002" "REQ-26114-19.3.4-003"
  "REQ-26114-19.3.4-004"]
def bwInfoOfferValid (lines : List BwLine) : Bool :=
  consistent lines && lines.all fun l => l.values.ordered

@[req "REQ-26114-19.3.4-009" "REQ-26114-19.3.4-010"]
def offerDirectionAllowed (d : InfoDirection) (_stream : String) : Bool := knownDirection d

/-- The directions of an answer are reversed for unicast. -/
def reverseDirection : InfoDirection → InfoDirection
  | .send => .recv
  | .recv => .send
  | d => d

/-- An answer keeps, for the payload types kept, the offered lines with reversed directions,
dropping removed payload types; it may remove or add lines and properties. -/
@[req "REQ-26114-19.3.4-006" "REQ-26114-19.3.4-007" "REQ-26114-19.3.4-008"
  "REQ-26114-19.3.4-011"]
def answerLines (keptTypes : List Nat) (offer added : List BwLine) : List BwLine :=
  (offer.filterMap fun l =>
    match l.payloadTypes with
    | none => some { l with direction := reverseDirection l.direction }
    | some p =>
      let p' := p.filter keptTypes.contains
      if p'.isEmpty then none
      else some { l with payloadTypes := some p', direction := reverseDirection l.direction }) ++
    added

/-- Payload types removed from the answer are removed from its lines. -/
@[req "REQ-26114-19.3.4-016" "REQ-26114-19.3.4-012"]
theorem answerLines_types (kept : List Nat) (offer : List BwLine) (l : BwLine)
    (h : l ∈ answerLines kept offer []) (p : List Nat) (hp : l.payloadTypes = some p) :
    ∀ t ∈ p, t ∈ kept := by
  simp only [answerLines, List.append_nil, List.mem_filterMap] at h
  obtain ⟨o, _, ho⟩ := h
  split at ho
  · cases ho; simp_all
  · split at ho
    · simp at ho
    · cases ho
      simp only [Option.some.injEq] at hp
      subst hp
      intro t ht
      simpa using (List.mem_filter.mp ht).2

/-- Splitting a line into one line per payload type keeps its meaning, as merging does. -/
@[req "REQ-26114-19.3.4-013" "REQ-26114-19.3.4-014" "REQ-26114-19.3.4-015"]
def splitByType (l : BwLine) : List BwLine :=
  match l.payloadTypes with
  | some p => p.map fun t => { l with payloadTypes := some [t] }
  | none => [l]

/-- The changes an answer may make to the offered values: maxima and the Minimum Desired
Bandwidth down, the Minimum Supported Bandwidth up, maximum packet rate down and minimum packet
rate up. -/
structure AnswerValues where
  values : Bandwidths
  maxPacketRate : Option Nat := none
  minPacketRate : Option Nat := none
  deriving DecidableEq, Repr

@[req "REQ-26114-19.3.4-017" "REQ-26114-19.3.4-018" "REQ-26114-19.3.4-019"
  "REQ-26114-19.3.4-020"]
def answerWithin (o a : AnswerValues) : Bool :=
  leOpt a.values.maxSupported o.values.maxSupported &&
    leOpt a.values.maxDesired o.values.maxDesired &&
    leOpt a.values.minDesired o.values.minDesired &&
    leOpt o.values.minSupported a.values.minSupported &&
    leOpt a.maxPacketRate o.maxPacketRate && leOpt o.minPacketRate a.minPacketRate

/-- Raising the Minimum Supported Bandwidth because the minimum packet rate must grow raises
that rate too. -/
@[req "REQ-26114-19.3.4-021" "REQ-26114-19.3.4-022" "REQ-26114-19.3.4-023"
  "REQ-26114-19.3.4-024"]
def raiseMinimum (bandwidth packetRate : Nat) (o : AnswerValues) : AnswerValues :=
  { values := { o.values with minSupported := some (max bandwidth (o.values.minSupported.getD 0)) }
    maxPacketRate := o.maxPacketRate
    minPacketRate := some (max packetRate (o.minPacketRate.getD 0)) }

/-! ## Network nodes (clause 19.4) -/

/-- Which node of the offer path modifies. -/
inductive NodeRole where
  | first | subsequent
  deriving DecidableEq, Repr

/-- The changes a node may make to an offer: the maxima and the Minimum Desired Bandwidth only
down and the Minimum Supported Bandwidth only up, unless correcting the terminal (first node) or
interworking IPv4 and IPv6. -/
@[req "REQ-26114-19.4-002" "REQ-26114-19.4-003" "REQ-26114-19.4-004" "REQ-26114-19.4-005"]
def nodeOfferAllowed (role : NodeRole) (correctsUe ipInterworking : Bool)
    (before after : Bandwidths) : Bool :=
  (role == .first && correctsUe) || ipInterworking ||
    (leOpt after.maxSupported before.maxSupported &&
      leOpt after.maxDesired before.maxDesired &&
      leOpt after.minDesired before.minDesired &&
      leOpt before.minSupported after.minSupported)

@[req "REQ-26114-19.4-006"]
theorem subsequent_cannot_raise (ue : Bool) (x y : Nat) (b a : Bandwidths)
    (hb : b.maxSupported = some x) (ha : a.maxSupported = some y)
    (h : nodeOfferAllowed .subsequent ue false b a = true) : y ≤ x := by
  simp [nodeOfferAllowed, hb, ha, leOpt] at h
  omega

/-- Nodes may remove unwanted codecs and add transcodable ones with their bandwidths. -/
@[req "REQ-26114-19.4-001" "REQ-26114-19.4-007" "REQ-26114-19.4-008"]
def nodeCodecs (offered removed added : List Nat) : List Nat :=
  offered.filter (fun c => !removed.contains c) ++ added

/-- A node wanting an MBR = GBR bearer lowers the Maximum Supported Bandwidth to the Maximum
Desired one. -/
@[req "REQ-26114-19.4-009"]
def forGbr (b : Bandwidths) : Bandwidths := { b with maxSupported := b.maxDesired }

theorem forGbr_ordered (b : Bandwidths) (h : b.ordered = true) : (forGbr b).ordered = true := by
  cases b with
  | mk ms md mnd mns =>
    simp only [Bandwidths.ordered, forGbr, Bool.and_eq_true] at h ⊢
    refine ⟨h.1, ?_⟩
    cases md <;> simp [leOpt]

/-- In the answer, nodes leave the values unchanged except for transcoding, IP version
interworking, or (first node) a terminal at fault. -/
@[req "REQ-26114-19.4-011" "REQ-26114-19.4-012"]
def nodeAnswerAllowed (role : NodeRole) (correctsUe transcoding ipInterworking : Bool)
    (before after : Bandwidths) : Bool :=
  before == after || transcoding || ipInterworking || (role == .first && correctsUe)

/-- A gateway that re-computes `b=AS` but leaves `a=bw-info` unchanged is the reason the IP
version is signalled. -/
@[req "REQ-26114-19.2.6-002"]
def needsIpVersion (gatewayRecomputesOnlyAs : Bool) : Bool := gatewayRecomputesOnlyAs

end FiveGLean.TS26114
