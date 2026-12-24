/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38323.Tx
import FiveGLean.TS38323.HeaderComp
import FiveGLean.TS38323.Udc
import FiveGLean.TS38213.PucchRepetition
import FiveGLean.TS38321.PhrPhy

/-!
# TS 38.331 clause 6.3.2: radio bearer, RLC, MAC timer and power fields

`RadioBearerConfig`, `PDCP-Config`, `RLC-BearerConfig`, `RLC-Config`,
`LogicalChannelConfig`, DRX, power headroom, maximum power and the security
algorithm configuration.
-/

namespace FiveGLean.TS38331.FieldRb

open FiveGLean.Spec

/-! ## Radio bearer configuration -/

/-- A `SecurityAlgorithmConfig`: the ciphering algorithm and, if integrity
protection is configured, its algorithm. -/
structure Algorithms where
  ciphering : Nat
  integrity : Option Nat
  deriving Repr, DecidableEq

/-- The key and algorithms in use for a radio bearer. -/
structure Security where
  secondaryKey : Bool
  algorithm : Algorithms
  deriving Repr, DecidableEq

/-- An absent `keyToUse` or security algorithm keeps what is in use. -/
@[req "REQ-38331-6.3.2-367" "REQ-38331-6.3.2-368"]
def reconfigured (current : Security) (keyToUse : Option Bool) (algorithm : Option Algorithms) :
    Security :=
  { secondaryKey := keyToUse.getD current.secondaryKey,
    algorithm := algorithm.getD current.algorithm }

theorem absent_fields_keep (s : Security) : reconfigured s none none = s := rfl

/-- The security of the reconfigured radio bearers after a `RadioBearerConfig`
whose `securityConfig` is `field`, with its `keyToUse` and algorithms. Without
the field the current key and algorithms stay in use once AS security has been
activated; before that this rule says nothing (`none`). -/
@[req "REQ-38331-6.3.2-365"]
def securityAfter (activated : Bool) (current : Security)
    (field : Option (Option Bool × Option Algorithms)) : Option Security :=
  match field with
  | some (key, algorithm) => some (reconfigured current key algorithm)
  | none => if activated then some current else none

inductive SrbId where
  | srb1
  | srb2
  | srb3
  deriving Repr, DecidableEq

/-- In MR-DC SRB1 and SRB2 use the master key and SRB3 the secondary one.
Outside MR-DC this rule constrains nothing. -/
@[req "REQ-38331-6.3.2-366"]
def srbKeyValid (mrDc : Bool) (srb : SrbId) (secondaryKey : Bool) : Bool :=
  !mrDc || ((srb == .srb3) == secondaryKey)

@[req "REQ-38331-6.3.2-371"]
def srbIdentity (base : Nat) (extensions : List (Option Nat)) : Nat :=
  (extensions.filterMap id).getLastD base

/-- `reestablishPDCP`: both sides of the PDCP entity are re-established
(TS 38.323 clause 5.1.2). -/
@[req "REQ-38331-6.3.2-363" "REQ-38331-6.3.2-370"]
def reestablishPdcpEntity (indicated : Bool) (p : TS38323.TxParams)
    (sec : TS38323.SecurityConfig) (tx : TS38323.TxState) (rx : TS38323.RxState) :
    TS38323.TxState × TS38323.RxState :=
  if indicated then
    ((TS38323.txReestablish p tx sec).1, (TS38323.onReestablish p.cfg p.init p.hc rx sec).1)
  else (tx, rx)

/-- `recoverPDCP`: PDCP data recovery towards the RLC entities `rlcs`
(TS 38.323 clause 5.5). -/
@[req "REQ-38331-6.3.2-364"]
def recoverPdcpEntity (indicated : Bool) (p : TS38323.TxParams) (tx : TS38323.TxState)
    (rlcs : List TS38323.LowerPath) : TS38323.TxState × List TS38323.TxOutput :=
  if indicated then TS38323.onDataRecovery p tx rlcs else (tx, [])

/-- `discardOnPDCP`: the PDCP entity receives a discard request
(TS 38.323 clause 5.3). -/
@[req "REQ-38331-6.3.2-369"]
def discardOnPdcpEntity (indicated : Bool) (p : TS38323.TxParams) (tx : TS38323.TxState) :
    TS38323.TxState × List TS38323.TxOutput :=
  if indicated then TS38323.txStep p tx .discardRequest else (tx, [])

/-! ## PDCP configuration -/

inductive Rohc where
  | bothDirections
  | uplinkOnly
  deriving Repr, DecidableEq

/-- `headerCompression`: the ROHC channels of the PDCP entity, with the
configured profiles, for `rohc` or `uplinkOnlyROHC` (TS 38.323 clause 5.7.3). -/
@[req "REQ-38331-6.3.2-255" "REQ-38331-6.3.2-256"]
def compression (field : Rohc) (maxCid : Nat) (profiles : List Nat) :
    List TS38323.RohcChannel :=
  TS38323.rohcChannels { maxCid, profiles, uplinkOnly := field == .uplinkOnly }

/-- The `maxCID` values (MAX_CID) of all bearers add up to at most
`maxNumberROHC-ContextSessions` of the UE. -/
@[req "REQ-38331-6.3.2-257"]
def maxCidsWithinRohcContextSessions (maxCidOfBearers : List Nat)
    (maxNumberRohcContextSessions : Nat) : Bool :=
  decide (maxCidOfBearers.sum ≤ maxNumberRohcContextSessions)

/-- The `maxCID-EHC-UL` values (MAX_CID_EHC_UL) of all bearers add up to at most
`maxNumberEHC-Contexts` of the UE. -/
@[req "REQ-38331-6.3.2-261"]
def maxCidsEhcUlWithinEhcContexts (maxCidEhcUlOfBearers : List Nat)
    (maxNumberEhcContexts : Nat) : Bool :=
  decide (maxCidEhcUlOfBearers.sum ≤ maxNumberEhcContexts)

/-- Ciphering may only be disabled for a bearer of a UE connected to 5GC. -/
@[req "REQ-38331-6.3.2-254"]
def cipheringDisabledValid (connected5gc disabled : Bool) : Bool := !disabled || connected5gc

/-- Once the bearer is established, the field stays present or stays
absent. -/
@[req "REQ-38331-6.3.2-258"]
def outOfOrderDeliverySamePresence (outOfOrderDeliveryAtEstablishment outOfOrderDeliveryNow : Bool) :
    Bool :=
  outOfOrderDeliveryAtEstablishment == outOfOrderDeliveryNow

inductive Dictionary where
  | sipSdp
  | operator
  deriving Repr, DecidableEq

/-- Uplink data compression: the compression buffer at configuration, prefilled
with the standard SIP and SDP dictionary or the operator-defined one, as
`dictionary` says (TS 38.323 clause 5.14). -/
@[req "REQ-38331-6.3.2-262"]
def udcBuffer (bufferSize : Nat) (dictionary : Option Dictionary)
    (sip operator : FiveGLean.Core.Bytes) : FiveGLean.Core.Bytes :=
  TS38323.udcInitBuffer
    { bufferSize,
      dictionary := dictionary.map fun
        | .sipSdp => sip
        | .operator => operator }

/-- `uplinkDataCompression`: a new configuration, the continuation of the
running protocol, or a release. -/
inductive UdcField where
  | newSetup (bufferKbytes : Nat) (dictionary : Option Dictionary)
  | drbContinueUdc
  | release
  deriving Repr, DecidableEq

structure UdcConfig where
  bufferKbytes : Nat
  dictionary : Option Dictionary
  deriving Repr, DecidableEq

/-- The configuration the UE applies. -/
@[req "REQ-38331-6.3.2-260"]
def applyUdc (current : Option UdcConfig) : UdcField → Option UdcConfig
  | .newSetup size dictionary => some ⟨size, dictionary⟩
  | .drbContinueUdc => current
  | .release => none

/-! ## RLC bearers -/

/-- The logical channel identity, replaced by the extended one. -/
@[req "REQ-38331-6.3.2-402"]
def logicalChannelId (base : Nat) (extended : Option Nat) : Nat := extended.getD base

/-- `rlc-Config-v1610` comes only with `rlc-Config` set to `am`. -/
@[req "REQ-38331-6.3.2-404"]
def rlcConfigV1610Valid (rlcConfigIsAm rlcConfigV1610Present : Bool) : Bool :=
  !rlcConfigV1610Present || rlcConfigIsAm

/-- For a PTM reception channel of a multicast MRB, an extended logical channel
identity given at creation is given again in every modification. -/
@[req "REQ-38331-6.3.2-408"]
def extendedLcidValid (ptmReceptionOfMulticastMrb givenAtCreation givenNow : Bool) : Bool :=
  !(ptmReceptionOfMulticastMrb && givenAtCreation) || givenNow

/-- The bearer an RLC bearer serves: a radio bearer (`servedRadioBearer`) or a
multicast MRB (`servedMBS-RadioBearer`). -/
inductive Served where
  | radio (identity : Nat)
  | multicast (mrb : Nat)
  deriving Repr, DecidableEq

/-- A downlink SDU received by the RLC entity is delivered to the PDCP entity of
the served bearer, and to no other. `pdcp b` is what the PDCP entity of bearer
`b` has received. -/
@[req "REQ-38331-6.3.2-405" "REQ-38331-6.3.2-406"]
def deliverDl {α : Type} (served : Served) (sdu : α) (pdcp : Served → List α) :
    Served → List α :=
  fun b => if b = served then pdcp b ++ [sdu] else pdcp b

theorem delivered_to_served {α : Type} (served : Served) (sdu : α) (pdcp : Served → List α) :
    deliverDl served sdu pdcp served = pdcp served ++ [sdu] := by simp [deliverDl]

theorem others_untouched {α : Type} (served b : Served) (h : b ≠ served) (sdu : α)
    (pdcp : Served → List α) : deliverDl served sdu pdcp b = pdcp b := by simp [deliverDl, h]

/-- What the PDCP entity of the served bearer gives the RLC entity of this RLC
bearer: the PDCP data volume it advertises and the PDU it delivers. -/
structure UplinkToRlc where
  advertisedDataVolume : Nat
  deliveredPdu : FiveGLean.Core.Bytes
  deriving Repr, DecidableEq

/-- The uplink PDCP entity of bearer `source`, in state `tx`, advertises its data
volume and delivers `pdu` to the RLC entity `leg` of an RLC bearer serving
`served` if that is the served bearer, the PDCP routing (`moreThanOneRLC`,
TS 38.323 clause 5.2.1) picks that entity and `LogicalChannelConfig` does not
forbid it; otherwise the RLC entity gets nothing. -/
@[req "REQ-38331-6.3.2-407"]
def advertiseAndDeliverUplink (served source : Served) (p : TS38323.TxParams)
    (path : TS38323.PathState) (leg : TS38323.LowerPath) (secondary : Bool) (volume : Nat)
    (forbiddenByLogicalChannel : Bool) (tx : TS38323.TxState) (pdu : FiveGLean.Core.Bytes) :
    Option UplinkToRlc :=
  if (source == served) && (TS38323.route p.cfg.routing path true false secondary volume).contains leg
      && !forbiddenByLogicalChannel then
    some ⟨TS38323.dataVolume tx, pdu⟩
  else none

/-- The sequence number length of the RLC entity of a DRB or a multicast MRB
changes only with reconfiguration with sync. -/
@[req "REQ-38331-6.3.2-409"]
def snLengthValid (drbOrMulticastMrb : Bool) (before after : Nat) (withSync : Bool) : Bool :=
  !drbOrMulticastMrb || before == after || withSync

theorem sn_change_needs_sync (a b : Nat) (s : Bool) (h : snLengthValid true a b s = true)
    (hne : a ≠ b) : s = true := by simpa [snLengthValid, hne] using h

/-- `t-ReassemblyExt`, when configured, replaces `t-Reassembly`. -/
@[req "REQ-38331-6.3.2-411"]
def reassemblyTimer (tReassembly : Nat) (tReassemblyExt : Option Nat) : Nat :=
  tReassemblyExt.getD tReassembly

/-- `t-StatusProhibit-v1610`, when present, replaces `t-StatusProhibit`. -/
@[req "REQ-38331-6.3.2-413"]
def statusProhibitTimer (tStatusProhibit : Nat) (tStatusProhibitV1610 : Option Nat) : Nat :=
  tStatusProhibitV1610.getD tStatusProhibit

/-- `sr-ProhibitTimer-v1700`, when configured, replaces `sr-ProhibitTimer`. -/
@[req "REQ-38331-6.3.2-414"]
def srProhibitTimer (srProhibitTimerBase : Nat) (srProhibitTimerV1700 : Option Nat) : Nat :=
  srProhibitTimerV1700.getD srProhibitTimerBase

/-- `t-RxDiscard` is not lower than the reassembly timer in use. -/
@[req "REQ-38331-6.3.2-412"]
def rxDiscardValid (rxDiscard reassembly : Nat) (reassemblyExt : Option Nat) : Bool :=
  decide (reassemblyExt.getD reassembly ≤ rxDiscard)

/-! ## Logical channels and scheduling requests -/

/-- A configured `additionalPriority` is smaller than `priority` of the same
logical channel; without the field there is nothing to check. -/
@[req "REQ-38331-6.3.2-166"]
def secondaryPriorityValid (additional : Option Nat) (priority : Nat) : Bool :=
  additional.all fun a => decide (a < priority)

@[req "REQ-38331-6.3.2-168"]
def logicalChannelGroup (base : Nat) (iab : Option Nat) : Nat := iab.getD base

structure SchedulingRequest where
  periodicity : TS38213.SrPeriod
  offset : Nat
  resource : Nat
  deriving Repr, DecidableEq

/-- The request is sent on the configured PUCCH resource in the slots that hold
an SR occasion of that periodicity and offset (TS 38.213 clause 9.2.4). -/
@[req "REQ-38331-6.3.2-415" "REQ-38331-6.3.2-417"]
def srOccasion (r : SchedulingRequest) (startingSymbol slot : Nat) : Option Nat :=
  if r.periodicity.occasionInSlot r.offset startingSymbol slot then some r.resource else none

/-- A scheduling request periodicity, in symbols or in slots. The 7 symbol value
means 6 symbols with extended cyclic prefix at 60 kHz. -/
inductive SrPeriod where
  | symbols (n : Nat)
  | slots (n : Nat)
  deriving Repr, DecidableEq

/-- The periodicities that may be configured at each subcarrier spacing
(in kHz). The short periodicity of 7 symbols is one of 6 symbols with an extended
cyclic prefix at 60 kHz (`ecp`). -/
@[req "REQ-38331-6.3.2-416"]
def srPeriods (ecp : Bool) : Nat → List SrPeriod
  | 15 => [.symbols 2, .symbols 7] ++ [1, 2, 4, 5, 8, 10, 16, 20, 40, 80].map .slots
  | 30 => [.symbols 2, .symbols 7] ++ [1, 2, 4, 5, 8, 10, 16, 20, 40, 80, 160].map .slots
  | 60 =>
    [.symbols 2, .symbols (if ecp then 6 else 7)]
      ++ [1, 2, 4, 8, 16, 20, 40, 80, 160, 320].map .slots
  | 120 =>
    [.symbols 2, .symbols 7] ++ [1, 2, 4, 5, 8, 10, 16, 40, 80, 160, 320, 640].map .slots
  | 480 => [1, 2, 4, 8, 16, 40, 80, 160, 320, 640, 1280, 2560].map .slots
  | 960 => [1, 2, 4, 8, 16, 40, 80, 160, 320, 640, 1280, 2560, 5120].map .slots
  | _ => []

/-- At most one SDAP configuration of a PDU session is the default one. -/
@[req "REQ-38331-6.3.2-422"]
def oneDefaultPerSession (configs : List (Nat × Bool)) : Bool :=
  configs.all fun c =>
    decide ((configs.filter fun d => d.1 == c.1 && d.2).length ≤ 1)

/-- All bearers of one key use the same ciphering algorithm. -/
@[req "REQ-38331-6.3.2-429"]
def sameCiphering (bearers : List Security) : Bool :=
  bearers.all fun a => bearers.all fun b =>
    a.secondaryKey != b.secondaryKey || a.algorithm.ciphering == b.algorithm.ciphering

/-- All bearers of one key use the same integrity protection algorithm. -/
@[req "REQ-38331-6.3.2-430"]
def sameIntegrity (bearers : List Security) : Bool :=
  bearers.all fun a => bearers.all fun b =>
    a.secondaryKey != b.secondaryKey || a.algorithm.integrity == b.algorithm.integrity

theorem same_key_same_ciphering (l : List Security) (h : sameCiphering l = true)
    (a b : Security) (ha : a ∈ l) (hb : b ∈ l) (hk : a.secondaryKey = b.secondaryKey) :
    a.algorithm.ciphering = b.algorithm.ciphering := by
  have := List.all_eq_true.mp (List.all_eq_true.mp h a ha) b hb
  simpa [hk] using this

/-! ## Discontinuous reception -/

/-- The downlink HARQ round trip timer in use: for 480 and 960 kHz a configured
`drx-HARQ-RTT-TimerDL-r17` replaces `drx-HARQ-RTT-TimerDL`. -/
@[req "REQ-38331-6.3.2-133"]
def drxHarqRttTimerDlInUse (scsIs480Or960 : Bool) (drxHarqRttTimerDl : Nat)
    (drxHarqRttTimerDlR17 : Option Nat) : Nat :=
  if scsIs480Or960 then drxHarqRttTimerDlR17.getD drxHarqRttTimerDl else drxHarqRttTimerDl

#guard drxHarqRttTimerDlInUse true 4 (some 448) = 448
#guard drxHarqRttTimerDlInUse false 4 (some 448) = 4

/-- The uplink HARQ round trip timer in use: for 480 and 960 kHz a configured
`drx-HARQ-RTT-TimerUL-r17` replaces `drx-HARQ-RTT-TimerUL`. -/
@[req "REQ-38331-6.3.2-134"]
def drxHarqRttTimerUlInUse (scsIs480Or960 : Bool) (drxHarqRttTimerUl : Nat)
    (drxHarqRttTimerUlR17 : Option Nat) : Nat :=
  if scsIs480Or960 then drxHarqRttTimerUlR17.getD drxHarqRttTimerUl else drxHarqRttTimerUl

#guard drxHarqRttTimerUlInUse true 4 none = 4

/-- With a configured `drx-ShortCycle` the long cycle is a multiple of it;
without it any long cycle is valid. -/
@[req "REQ-38331-6.3.2-135"]
def cyclesValid (long : Nat) (short : Option Nat) : Bool := short.all fun s => long % s == 0

/-- A cycle length in milliseconds as a fraction, the form of the non-integer
cycles (1001/240 ms, 25/6 ms and so on). -/
structure Millis where
  num : Nat
  den : Nat
  deriving Repr, DecidableEq

/-- With a configured `drx-NonIntegerShortCycle` the non-integer long cycle is a
multiple of it; without it any long cycle is valid. -/
@[req "REQ-38331-6.3.2-136"]
def nonIntegerCyclesValid (long : Millis) (short : Option Millis) : Bool :=
  short.all fun s => long.num * s.den % (s.num * long.den) == 0

theorem nonInteger_multiple (long short : Millis)
    (h : nonIntegerCyclesValid long (some short) = true) :
    ∃ n, long.num * short.den = n * (short.num * long.den) := by
  have hd : short.num * long.den ∣ long.num * short.den :=
    Nat.dvd_of_mod_eq_zero (by simpa [nonIntegerCyclesValid] using h)
  exact ⟨_, (Nat.div_mul_cancel hd).symm⟩

@[req "REQ-38331-6.3.2-137"]
def longCycleStart (base : Nat) (nonInteger : Option Nat) : Nat := nonInteger.getD base

/-- With a valid configuration every start of a long cycle is one of a short
cycle. -/
theorem long_start_is_short_start (long short t : Nat) (h : cyclesValid long (some short) = true)
    (ht : t % long = 0) : t % short = 0 := by
  have hd : short ∣ long := Nat.dvd_of_mod_eq_zero (by simpa [cyclesValid] using h)
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hd (Nat.dvd_of_mod_eq_zero ht))

/-! ## Power headroom and maximum power -/

/-- With `mpe-Reporting-FR2` the generated PHR, Single or Multiple Entry, asks
the physical layer for the MPE P-MPR of a reported FR2 cell (TS 38.321 clause
5.4.6). -/
@[req "REQ-38331-6.3.2-279"]
def reportsMpe (c : TS38321.PhrConfig) (pcell : TS38321.PhrCellCtx)
    (cells : List TS38321.PhrServingCell) : Bool :=
  (TS38321.phrGenerationQueries c true true pcell cells).any (·.contains .mpe)

inductive PhrCe where
  | singleEntry
  | multipleEntry
  deriving Repr, DecidableEq

@[req "REQ-38331-6.3.2-280"]
def phrCe (c : TS38321.PhrConfig) : PhrCe :=
  if c.multiplePhr then .multipleEntry else .singleEntry

/-- With `phr-Type2OtherCell` the generated Multiple Entry PHR asks for the type
2 headroom of the SpCell of the other (E-UTRA) MAC entity. -/
@[req "REQ-38331-6.3.2-281"]
theorem type2OtherCell_reported (c : TS38321.PhrConfig) (pcell : TS38321.PhrCellCtx)
    (cells : List TS38321.PhrServingCell) (h : c.type2OtherCell = true)
    (hm : c.multiplePhr = true) (he : c.otherMacEutra = true) :
    ∃ l ∈ TS38321.phrGenerationQueries c true true pcell cells, .type2Other ∈ l := by
  refine ⟨TS38321.phrOtherCellQueries c, ?_, ?_⟩
  · simp [TS38321.phrGenerationQueries, hm]
  · simp [TS38321.phrOtherCellQueries, h, hm, he]

/-- Whether the generated PHR asks for two Type 1 headrooms, one for each SRS
resource set, for some reported cell (TS 38.321 clause 5.4.6). -/
@[req "REQ-38331-6.3.2-282"]
def reportsTwoPhrs (c : TS38321.PhrConfig) (pcell : TS38321.PhrCellCtx)
    (cells : List TS38321.PhrServingCell) : Bool :=
  (TS38321.phrGenerationQueries c true true pcell cells).any fun l =>
    l.contains .type1Two || l.contains .type1TwoOrType3

inductive FrequencyRange where
  | fr1
  | fr2
  deriving Repr, DecidableEq

/-- The configured power limits in dBm: `p-Max` of `FrequencyInfoUL`, `p-UE-FR1`
and `p-UE-FR2` for all serving cells of the range, `p-NR-FR1` and `p-NR-FR2` for
the cell group. -/
structure PowerLimits where
  pMax : Option Int := none
  pUeFr1 : Option Int := none
  pUeFr2 : Option Int := none
  pNrFr1 : Option Int := none
  pNrFr2 : Option Int := none
  deriving Repr, DecidableEq

/-- The maximum transmit power on a cell of the frequency range: the UE maximum,
additionally limited by `p-Max` and by the limits of that range. -/
@[req "REQ-38331-6.3.2-284" "REQ-38331-6.3.2-285" "REQ-38331-6.3.2-286" "REQ-38331-6.3.2-287"]
def maximumPower (range : FrequencyRange) (ueMax : Int) (c : PowerLimits) : Int :=
  let limits := match range with
    | .fr1 => [c.pMax, c.pUeFr1, c.pNrFr1]
    | .fr2 => [c.pMax, c.pUeFr2, c.pNrFr2]
  (limits.filterMap id).foldl min ueMax

private theorem foldl_min_le (l : List Int) (a : Int) : l.foldl min a ≤ a := by
  induction l generalizing a with
  | nil => exact Int.le_refl _
  | cons x l ih => exact Int.le_trans (ih (min a x)) (Int.min_le_left ..)

theorem maximum_within_ue (r : FrequencyRange) (u : Int) (c : PowerLimits) :
    maximumPower r u c ≤ u := by
  unfold maximumPower
  exact foldl_min_le _ _

@[req "REQ-38331-6.3.2-283"]
def harqCodebook (base : Nat) (r16 : Option Nat) : Nat := r16.getD base

/-! ## Bandwidth parts and beam failure recovery -/

/-- The dedicated CSI-RS resources of beam failure recovery: CSI-RS identity and
its `ra-OccasionList`. The occasions used for contention free random access are
those of the CSI-RS of the selected beam. -/
@[req "REQ-38331-6.3.2-006"]
def csiRsBfrOccasions (resources : List (Nat × List Nat)) (selected : Nat) :
    Option (List Nat) :=
  resources.lookup selected

/-- The dedicated SSB resources: SSB index and its preamble index. The preamble
used is that of the selected SSB. -/
@[req "REQ-38331-6.3.2-007"]
def ssbBfrPreamble (resources : List (Nat × Nat)) (selected : Nat) : Option Nat :=
  resources.lookup selected

/-- A serving cell of a PUCCH group that has `PUCCH-Config`. -/
structure PucchCell where
  isSpCell : Bool
  tdd : Bool
  onNormalUl : Bool
  deriving Repr, DecidableEq

/-- A cell group has at most one PUCCH SCell, and none if the UE does not
support it. -/
@[req "REQ-38331-6.3.2-027"]
def pucchSCellsValid (supported : Bool) (pucchSCells : List Nat) : Bool :=
  decide (pucchSCells.length ≤ if supported then 1 else 0)

/-- Only with a UE that supports PUCCH cell switching may the network configure
two TDD serving cells with `PUCCH-Config` within a PUCCH group. -/
@[req "REQ-38331-6.3.2-028"]
def twoTddPucchCellsAllowed (supported : Bool) (tddPucchCellsInGroup : Nat) : Bool :=
  decide (tddPucchCellsInGroup ≤ if supported then 2 else 1)

/-- With PUCCH cell switching the group has two TDD cells with `PUCCH-Config`
on their normal uplink: the SpCell and one SCell in the group of the SpCell, two
SCells in the other group. -/
@[req "REQ-38331-6.3.2-029" "REQ-38331-6.3.2-030"]
def switchingGroupValid (groupOfSpCell : Bool) (cells : List PucchCell) : Bool :=
  decide (cells.length = 2) && cells.all (fun c => c.tdd && c.onNormalUl)
    && decide ((cells.filter (·.isSpCell)).length = if groupOfSpCell then 1 else 0)

/-- A configured grant is for the normal or the supplementary uplink; type 1
not for both at a time. -/
@[req "REQ-38331-6.3.2-024"]
def configuredGrantCarriers (type1Ul type1Sul : Bool) : Bool := !(type1Ul && type1Sul)

inductive PucchChange where
  | add
  | remove
  | modify
  deriving Repr, DecidableEq

structure PucchReconfiguration where
  bwpSetup : Bool
  isSpCell : Bool
  isPucchSCell : Bool
  withSync : Bool
  scellReleaseAndAdd : Bool
  deriving Repr, DecidableEq

/-- `pucch-Config` is added when the BWP is set up, or added and removed with a
reconfiguration with sync (SpCell or PUCCH SCell) or with release and add of the
PUCCH SCell. Otherwise it is only modified. -/
@[req "REQ-38331-6.3.2-031" "REQ-38331-6.3.2-032"]
def pucchChangeAllowed (r : PucchReconfiguration) : PucchChange → Bool
  | .modify => true
  | .add | .remove =>
    r.bwpSetup || (r.withSync && (r.isSpCell || r.isPucchSCell))
      || (r.isPucchSCell && r.scellReleaseAndAdd)

/-- Whether a UE with UL resource muting may apply it in a symbol that is not an
SBFD symbol: with SBFD symbols configured, only when
`ul-Muting-NonSBFD-Symbol` enables it; without them the field does not apply,
and flexible and UL symbols can be muted. -/
@[req "REQ-38331-6.3.2-033"]
def mayMuteOutsideSbfd (enabled sbfdConfigured : Bool) : Bool := !sbfdConfigured || enabled

#guard mayMuteOutsideSbfd false false
#guard !mayMuteOutsideSbfd false true

/-! ## Examples -/

#guard srbKeyValid true .srb3 true
#guard !srbKeyValid true .srb1 true
#guard srbKeyValid false .srb1 true
#guard maximumPower .fr1 23 { pMax := some 26, pUeFr1 := some 20, pUeFr2 := some 10 } = 20
#guard cyclesValid 160 (some 20)
#guard !cyclesValid 160 (some 64)
#guard cyclesValid 160 none
#guard nonIntegerCyclesValid ⟨1001, 60⟩ (some ⟨1001, 240⟩)
#guard nonIntegerCyclesValid ⟨1001, 60⟩ none
#guard !secondaryPriorityValid (some 5) 3
#guard secondaryPriorityValid none 3
#guard !snLengthValid true 12 18 false
#guard snLengthValid false 12 18 false

end FiveGLean.TS38331.FieldRb
