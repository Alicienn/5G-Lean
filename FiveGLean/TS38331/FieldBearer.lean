/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 6.3.2: radio bearer, RLC, MAC timer and power fields

`RadioBearerConfig`, `PDCP-Config`, `RLC-BearerConfig`, `RLC-Config`,
`LogicalChannelConfig`, DRX, power headroom, maximum power and the security
algorithm configuration.
-/

namespace FiveGLean.TS38331.FieldRb

open FiveGLean.Spec

/-! ## Radio bearer configuration -/

/-- The key and algorithm in use for a radio bearer. -/
structure Security where
  secondaryKey : Bool
  algorithm : Nat
  deriving Repr, DecidableEq

/-- A field that is absent after AS security activation keeps what is in
use. -/
@[req "REQ-38331-6.3.2-365" "REQ-38331-6.3.2-367" "REQ-38331-6.3.2-368"]
def reconfigured (current : Security) (keyToUse : Option Bool) (algorithm : Option Nat) :
    Security :=
  { secondaryKey := keyToUse.getD current.secondaryKey,
    algorithm := algorithm.getD current.algorithm }

theorem absent_fields_keep (s : Security) : reconfigured s none none = s := rfl

inductive SrbId where
  | srb1
  | srb2
  | srb3
  deriving Repr, DecidableEq

/-- In MR-DC SRB1 and SRB2 use the master key and SRB3 the secondary one. -/
@[req "REQ-38331-6.3.2-366"]
def srbKeyValid (srb : SrbId) (secondaryKey : Bool) : Bool := (srb == .srb3) == secondaryKey

@[req "REQ-38331-6.3.2-371"]
def srbIdentity (base : Nat) (extensions : List (Option Nat)) : Nat :=
  (extensions.filterMap id).getLastD base

inductive PdcpCommand where
  | reestablish
  | recover
  | discard
  deriving Repr, DecidableEq

@[req "REQ-38331-6.3.2-363" "REQ-38331-6.3.2-364" "REQ-38331-6.3.2-369" "REQ-38331-6.3.2-370"]
def pdcpCommands (reestablish recover discard : Bool) : List PdcpCommand :=
  (if reestablish then [.reestablish] else []) ++ (if recover then [.recover] else [])
    ++ (if discard then [.discard] else [])

/-! ## PDCP configuration -/

inductive Rohc where
  | bothDirections
  | uplinkOnly
  deriving Repr, DecidableEq

structure HeaderCompression where
  uplink : Bool
  downlink : Bool
  deriving Repr, DecidableEq

@[req "REQ-38331-6.3.2-255" "REQ-38331-6.3.2-256"]
def compression : Rohc → HeaderCompression
  | .bothDirections => ⟨true, true⟩
  | .uplinkOnly => ⟨true, false⟩

/-- The sum of the context identifiers of all bearers stays within the UE
capability. -/
@[req "REQ-38331-6.3.2-257" "REQ-38331-6.3.2-261"]
def withinCapability (perBearer : List Nat) (capability : Nat) : Bool :=
  decide (perBearer.sum ≤ capability)

/-- A field present either always or never once the bearer is set up, and only
with a 5GC connection. -/
@[req "REQ-38331-6.3.2-254" "REQ-38331-6.3.2-258"]
def sameAsAtSetup (fiveGc atSetup now : Bool) : Bool := (!now || fiveGc) && atSetup == now

@[req "REQ-38331-6.3.2-259"]
def pduSetDiscard (configured : Bool) : Bool := configured

inductive Dictionary where
  | sipSdp
  | operator
  deriving Repr, DecidableEq

/-- Uplink data compression: the buffer is prefilled with the chosen
dictionary. -/
@[req "REQ-38331-6.3.2-260" "REQ-38331-6.3.2-262"]
def prefill (dictionary : Option Dictionary) (sip operator : List Nat) : List Nat :=
  match dictionary with
  | some .sipSdp => sip
  | some .operator => operator
  | none => []

/-! ## RLC bearers -/

/-- The logical channel identity, replaced by the extended one. -/
@[req "REQ-38331-6.3.2-402"]
def logicalChannelId (base : Nat) (extended : Option Nat) : Nat := extended.getD base

@[req "REQ-38331-6.3.2-404" "REQ-38331-6.3.2-408"]
def extensionValid (amMode extensionPresent presentAtCreation : Bool) : Bool :=
  (!extensionPresent || amMode) && (!presentAtCreation || extensionPresent)

inductive Delivery where
  | multicastMrb
  | radioBearer
  deriving Repr, DecidableEq

/-- Downlink SDUs of the RLC bearer go to the PDCP entity of the served
bearer. -/
@[req "REQ-38331-6.3.2-405" "REQ-38331-6.3.2-406"]
def deliverTo (servedMbs : Bool) : Delivery := if servedMbs then .multicastMrb else .radioBearer

@[req "REQ-38331-6.3.2-407"]
def submitsUplink (moreThanOneRlc restricted : Bool) : Bool := !(moreThanOneRlc && restricted)

@[req "REQ-38331-6.3.2-403" "REQ-38331-6.3.2-515" "REQ-38331-6.3.2-009"]
def reestablishRlc (flag : Bool) : Bool := flag

/-- The sequence number length of a DRB changes only with reconfiguration with
sync. -/
@[req "REQ-38331-6.3.2-409"]
def snLengthValid (before after : Nat) (withSync : Bool) : Bool := before == after || withSync

theorem sn_change_needs_sync (a b : Nat) (s : Bool) (h : snLengthValid a b s = true)
    (hne : a ≠ b) : s = true := by simpa [snLengthValid, hne] using h

@[req "REQ-38331-6.3.2-410"]
def stopOnDiscard (configured : Bool) : Bool := configured

/-- The extended reassembly and status prohibit timers replace the others. -/
@[req "REQ-38331-6.3.2-411" "REQ-38331-6.3.2-413" "REQ-38331-6.3.2-414"]
def timer (base : Nat) (extended : Option Nat) : Nat := extended.getD base

@[req "REQ-38331-6.3.2-412"]
def pollValid (retransmit reassembly : Nat) : Bool := decide (reassembly ≤ retransmit)

/-! ## Logical channels and scheduling requests -/

@[req "REQ-38331-6.3.2-166"]
def secondaryPriorityValid (secondary priority : Nat) : Bool := decide (secondary < priority)

/-- Without an explicit list, no configured grant type 1 restriction. -/
@[req "REQ-38331-6.3.2-167"]
def mayUseGrant (allowed : Option (List Nat)) (grant : Nat) : Bool :=
  allowed.all (·.contains grant)

@[req "REQ-38331-6.3.2-168"]
def logicalChannelGroup (base : Nat) (iab : Option Nat) : Nat := iab.getD base

structure SchedulingRequest where
  periodicity : Nat
  offset : Nat
  resource : Nat
  deriving Repr, DecidableEq

/-- The request is sent on the configured PUCCH resource at the slots matching
periodicity and offset. -/
@[req "REQ-38331-6.3.2-415" "REQ-38331-6.3.2-416" "REQ-38331-6.3.2-417"]
def srOccasion (r : SchedulingRequest) (slot : Nat) : Option Nat :=
  if slot % r.periodicity == r.offset then some r.resource else none

/-- At most one SDAP configuration of a PDU session is the default one. -/
@[req "REQ-38331-6.3.2-422"]
def oneDefaultPerSession (configs : List (Nat × Bool)) : Bool :=
  configs.all fun c =>
    decide ((configs.filter fun d => d.1 == c.1 && d.2).length ≤ 1)

/-- All bearers of one key use the same algorithms. -/
@[req "REQ-38331-6.3.2-429" "REQ-38331-6.3.2-430"]
def sameAlgorithms (bearers : List Security) : Bool :=
  bearers.all fun a => bearers.all fun b => a.secondaryKey != b.secondaryKey || a == b

theorem same_key_same_algorithm (l : List Security) (h : sameAlgorithms l = true)
    (a b : Security) (ha : a ∈ l) (hb : b ∈ l) (hk : a.secondaryKey = b.secondaryKey) :
    a.algorithm = b.algorithm := by
  have := List.all_eq_true.mp (List.all_eq_true.mp h a ha) b hb
  simp [hk] at this
  rw [this]

/-! ## Discontinuous reception -/

/-- For 480 and 960 kHz the extended HARQ round trip timers replace the
others. -/
@[req "REQ-38331-6.3.2-133" "REQ-38331-6.3.2-134"]
def harqRtt (base : Nat) (highScs : Option Nat) (scsIs480Or960 : Bool) : Nat :=
  if scsIs480Or960 then highScs.getD base else base

/-- The long cycle is a multiple of the short one. -/
@[req "REQ-38331-6.3.2-135" "REQ-38331-6.3.2-136"]
def cyclesValid (long short : Nat) : Bool := long % short == 0

@[req "REQ-38331-6.3.2-137"]
def longCycleStart (base : Nat) (nonInteger : Option Nat) : Nat := nonInteger.getD base

/-- With a valid configuration every start of a long cycle is one of a short
cycle. -/
theorem long_start_is_short_start (long short t : Nat) (h : cyclesValid long short = true)
    (ht : t % long = 0) : t % short = 0 := by
  have hd : short ∣ long := Nat.dvd_of_mod_eq_zero (by simpa [cyclesValid] using h)
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hd (Nat.dvd_of_mod_eq_zero ht))

/-! ## Power headroom and maximum power -/

structure PhrReport where
  mpeReport : Bool
  multipleEntry : Bool
  type2OfOtherMac : Bool
  twoReports : Bool
  deriving Repr, DecidableEq

@[req "REQ-38331-6.3.2-279" "REQ-38331-6.3.2-280" "REQ-38331-6.3.2-281" "REQ-38331-6.3.2-282"]
def phrFormat (mpe multiple type2 two : Bool) : PhrReport := ⟨mpe, multiple, type2, two⟩

/-- The maximum transmit power is the smallest of the configured limits. -/
@[req "REQ-38331-6.3.2-284" "REQ-38331-6.3.2-285" "REQ-38331-6.3.2-286" "REQ-38331-6.3.2-287"]
def maximumPower (ueMax : Int) (limits : List (Option Int)) : Int :=
  (limits.filterMap id).foldl min ueMax

private theorem foldl_min_le (l : List Int) (a : Int) : l.foldl min a ≤ a := by
  induction l generalizing a with
  | nil => exact Int.le_refl _
  | cons x l ih => exact Int.le_trans (ih (min a x)) (Int.min_le_left ..)

theorem maximum_within_ue (u : Int) (l : List (Option Int)) : maximumPower u l ≤ u :=
  foldl_min_le _ _

@[req "REQ-38331-6.3.2-283"]
def harqCodebook (base : Nat) (r16 : Option Nat) : Nat := r16.getD base

/-! ## Bandwidth parts and beam failure recovery -/

/-- The SS blocks whose RSRP allows a candidate beam to be used or reported for
beam failure recovery. -/
@[req "REQ-38331-6.3.2-003" "REQ-38331-6.3.2-008"]
def candidateBeams (threshold : Int) (beams : List (Nat × Int)) : List Nat :=
  (beams.filter fun b => decide (b.2 > threshold)).map (·.1)

@[req "REQ-38331-6.3.2-004" "REQ-38331-6.3.2-005" "REQ-38331-6.3.2-006" "REQ-38331-6.3.2-007"]
def bfrOccasions (sbfdSecond sbfdAware : Bool) (first second : List Nat) : List Nat :=
  if sbfdSecond && sbfdAware then second else first

structure PucchPlacement where
  /-- Cells of the PUCCH group with `PUCCH-Config`, with whether they are TDD
  and on the normal uplink. -/
  cells : List (Bool × Bool)
  /-- PUCCH SCells besides the SpCell. -/
  pucchSCells : Nat
  deriving Repr

/-- At most one additional PUCCH SCell; with cell switching two TDD cells on
the normal uplink. -/
@[req "REQ-38331-6.3.2-027" "REQ-38331-6.3.2-028" "REQ-38331-6.3.2-029" "REQ-38331-6.3.2-030"]
def PucchPlacement.Valid (p : PucchPlacement) (switching : Bool) : Bool :=
  decide (p.pucchSCells ≤ 1)
    && (!switching || decide ((p.cells.filter fun c => c.1 && c.2).length = 2))

/-- Configured grants and PUCCH may be released or moved by the network. -/
@[req "REQ-38331-6.3.2-024" "REQ-38331-6.3.2-025" "REQ-38331-6.3.2-026"]
def configuredGrantCarriers (type1Ul type1Sul : Bool) : Bool := !(type1Ul && type1Sul)

@[req "REQ-38331-6.3.2-031" "REQ-38331-6.3.2-032"]
def pucchMayMove (withSync scellReleaseAdd setupBwp : Bool) : Bool :=
  withSync || scellReleaseAdd || setupBwp

@[req "REQ-38331-6.3.2-033"]
def mayMuteOutsideSbfd (configured sbfdConfigured : Bool) : Bool := configured && sbfdConfigured

/-! ## Examples -/

#guard srbKeyValid .srb3 true
#guard !srbKeyValid .srb1 true
#guard maximumPower 23 [some 20, none, some 26] = 20
#guard cyclesValid 160 20

end FiveGLean.TS38331.FieldRb
