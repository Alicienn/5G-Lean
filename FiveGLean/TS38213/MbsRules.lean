/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.Mbs

/-!
# TS 38.213 clause 18: MBS formats, resources and HARQ-ACK multiplexing
-/

namespace FiveGLean.TS38213.MbsRules

/-! ### Kinds of DCI formats -/

/-- The clause applies to MBS on a serving cell: multicast formats use G-RNTI for multicast,
G-CS-RNTI or Multicast MCCH-RNTI; broadcast ones MCCH-RNTI or G-RNTI for broadcast. -/
inductive Rnti | mcchMulticast | gMulticast | gCsRnti | mcchBroadcast | gBroadcast
  deriving Repr, DecidableEq

inductive Kind | multicast | broadcast
  deriving Repr, DecidableEq

@[req "REQ-38213-18-001" "REQ-38213-18-002" "REQ-38213-18-003" "REQ-38213-18-004"]
def kindOf : Rnti → Kind
  | .mcchMulticast | .gMulticast | .gCsRnti => .multicast
  | .mcchBroadcast | .gBroadcast => .broadcast

/-- For multicast in RRC_INACTIVE the resource is `cfr-ConfigMCCH-MTCH-r18`, else that of
CORESET 0 of the Type0 CSS set. -/
@[req "REQ-38213-18-011" "REQ-38213-18-012"]
def inactiveResource (configured : Option (Nat × Nat)) (coreset0 : Nat × Nat) : Nat × Nat :=
  configured.getD coreset0

/-- A clause that names a unicast parameter means the matching multicast one when applicable. -/
@[req "REQ-38213-18-013" "REQ-38213-18-017" "REQ-38213-18-018" "REQ-38213-18-019"]
def parameter {α : Type} (multicast unicast : Option α) : Option α := multicast.or unicast

/-! ### HARQ-ACK reporting modes -/

open Mbs

inductive AckValue | ack | nack
  deriving Repr, DecidableEq

/-- Mode 1 reports ACK for a correctly decoded transport block, else NACK. -/
@[req "REQ-38213-18-023" "REQ-38213-18-024" "REQ-38213-18-025"]
def ackValue (correct : Bool) : AckValue := if correct then .ack else .nack

/-- Without `moreThanOneNackOnlyMode` the mode 2 PUCCH is that of clause 9.2.1 or 9.2.3, else the
first one of Table 18-1. -/
@[req "REQ-38213-18-029"]
def modeTwoPucch (moreThanOne : Bool) (clause92 firstOfTable : Nat) : Nat :=
  if moreThanOne then firstOfTable else clause92

/-- With more than one bit a `nack-only` UE uses mode 1 without `moreThanOneNackOnlyMode`, and
mode 2 with it for a single G-RNTI; mode 2 bits follow the Type-2 codebook. -/
@[req "REQ-38213-18-032" "REQ-38213-18-033"]
def reportingWith (nBits : Nat) (moreThanOne : Bool) (nRnti : Nat) : Mode :=
  if 1 < nBits ∧ (¬ moreThanOne ∨ 1 < nRnti) then .ackNack else .nackOnly

/-- Mode 2 is not expected with a semi-static multicast codebook. -/
@[req "REQ-38213-18-036"]
def modeTwoAllowed (m : Mode) (semiStatic : Bool) : Bool := !(decide (m = .nackOnly) && semiStatic)

/-- The mode 2 resources start at the same symbol and have the same length. -/
@[req "REQ-38213-18-037"]
def modeTwoResourcesOk (resources : List (Nat × Nat)) : Bool :=
  match resources with
  | r :: rest => rest.all (· == r)
  | [] => true

/-- With a multicast PUCCH configuration list per priority, mode 1 and mode 2 use the first and
second list; a transport block of an SPS PDSCH can be retransmitted by CS-RNTI or the same
G-CS-RNTI. -/
@[req "REQ-38213-18-056"]
def multicastList (m : Mode) : Nat := match m with | .ackNack => 1 | .nackOnly => 2

@[req "REQ-38213-18-058" "REQ-38213-18-059" "REQ-38213-18-062"]
def retransmitAllowed (initialGcs : Nat) (byCs : Bool) (gcs : Nat) : Bool :=
  byCs || gcs == initialGcs

/-- Activation and release of a G-CS-RNTI SPS PDSCH come from multicast DCI formats, and the
release HARQ-ACK is as for unicast. -/
@[req "REQ-38213-18-060" "REQ-38213-18-061" "REQ-38213-18-063"]
def spsControlFormat (kind : Kind) : Bool := kind == .multicast

/-- With a semi-static multicast codebook `dci-enabler` is not expected. -/
@[req "REQ-38213-18-067"]
def enablerAllowed (semiStatic dciEnabler : Bool) : Bool := !(semiStatic && dciEnabler)

inductive Choice | srPucch | modeTwoPucch
  deriving Repr, DecidableEq

/-- A positive SR only PUCCH overlapping a mode 2 PUCCH of the same priority: the UE chooses. -/
@[req "REQ-38213-18-071"]
def allowedChoices : List Choice := [.srPucch, .modeTwoPucch]

/-- A codebook type applies to all G-RNTIs and G-CS-RNTIs: semi-static is Type-1, dynamic is
Type-2. -/
@[req "REQ-38213-18-072" "REQ-38213-18-073" "REQ-38213-18-074"]
def codebookType (dynamic : Bool) : Nat := if dynamic then 2 else 1

/-- Unicast dynamic and multicast semi-static, or the reverse, with one priority. -/
@[req "REQ-38213-18-076" "REQ-38213-18-077" "REQ-38213-18-078" "REQ-38213-18-079"]
def mixedTypes (unicastDynamic multicastDynamic : Bool) : Bool := unicastDynamic != multicastDynamic

/-! ### PUCCH resource for multiplexed HARQ-ACK -/

inductive ResourceFrom
  | lastMulticastDci
  | spsMulticastList
  | spsUnicastList
  | csiClause
  deriving Repr, DecidableEq

/-- Multicast SPS bits with multicast DCI bits, both mode 1: the last multicast DCI format. -/
@[req "REQ-38213-18-087" "REQ-38213-18-089" "REQ-38213-18-090"]
def spsAndDciResource (secondModeOne : Bool) (spsMulticastList : Bool) : ResourceFrom :=
  if secondModeOne then .lastMulticastDci
  else if spsMulticastList then .spsMulticastList else .spsUnicastList

/-- Unicast SPS with multicast bits: DCI bits decide, or the unicast SPS list. -/
@[req "REQ-38213-18-091" "REQ-38213-18-095" "REQ-38213-18-096"]
def unicastSpsResource (multicastDciBits : Bool) : ResourceFrom :=
  if multicastDciBits then .lastMulticastDci else .spsUnicastList

@[req "REQ-38213-18-098"]
def muxRequired (subslot : Bool) : Bool := !subslot

end FiveGLean.TS38213.MbsRules
