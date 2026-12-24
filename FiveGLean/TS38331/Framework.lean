/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.ASN1.Bits
import FiveGLean.Core.Spec

/-!
# TS 38.331 clauses 4, 6.1, 6.2.1, 6.6.1, 7, 8, 9 and 12: framework rules

The protocol states' DRX, the signalling radio bearers, need codes, message
classes, PDU mapping and padding, default values and processing delays.
-/

namespace FiveGLean.TS38331.Framework

open FiveGLean.Spec

/-! ## DRX and SRBs (4.2) -/

inductive Drx where
  | ueSpecific
  | ptmBroadcast
  | ptmMulticast
  | cellDtxDrx
  deriving Repr, DecidableEq

inductive State where
  | idle
  | inactive
  | connected
  deriving Repr, DecidableEq

/-- The DRX that may be configured at lower layers in each state. -/
@[req "REQ-38331-4.2.1-002" "REQ-38331-4.2.1-004" "REQ-38331-4.2.1-006"
  "REQ-38331-4.2.1-007"]
def drxAtLowerLayers : State → List Drx
  | .idle => [.ptmBroadcast]
  | .inactive => [.ptmBroadcast, .ptmMulticast]
  | .connected => [.ueSpecific, .ptmBroadcast, .ptmMulticast, .cellDtxDrx]

inductive Layer where
  | upper
  | rrc
  | lower
  deriving Repr, DecidableEq

/-- The layers that may configure the UE specific DRX. -/
@[req "REQ-38331-4.2.1-001" "REQ-38331-4.2.1-003" "REQ-38331-4.2.1-005"]
def ueSpecificDrxFrom : State → List Layer
  | .idle => [.upper]
  | .inactive => [.upper, .rrc]
  | .connected => [.lower]

/-- In connected state every kind of DRX may be configured at lower layers. -/
theorem every_drx_when_connected (d : Drx) : d ∈ drxAtLowerLayers .connected := by
  cases d <;> decide

theorem cell_dtx_only_connected (s : State) (h : Drx.cellDtxDrx ∈ drxAtLowerLayers s) :
    s = .connected := by
  cases s <;> simp_all [drxAtLowerLayers]

inductive RrcContent where
  | rrc
  | nas
  deriving Repr, DecidableEq

/-- The SRB of a message: SRB1 for RRC messages and, until SRB2 is established,
for NAS messages too. -/
def srbFor (content : RrcContent) (srb2Established : Bool) : Nat :=
  match content with
  | .rrc => 1
  | .nas => if srb2Established then 2 else 1

/-- The default logical channel priority of SRB1 and SRB2, a lower number being
a higher priority. -/
def srbPriority (srb : Nat) : Nat := if srb = 2 then 3 else 1

/-- SRB2 has a lower priority than SRB1 and is configured only once AS security
is activated. -/
def srb2ConfigurationValid (srb2Configured securityActivated : Bool) : Bool :=
  decide (srbPriority 1 < srbPriority 2) && (!srb2Configured || securityActivated)

/-! ## Need codes (6.1.2) -/

inductive Need where
  | s
  | m
  | n
  | r
  deriving Repr, DecidableEq

inductive Origin where
  | systemInformation
  | dedicated
  deriving Repr, DecidableEq

/-- In system information, `Need M` and `Need N` are read as `Need R`. -/
@[req "REQ-38331-6.1.2-002"]
def effective (o : Origin) (need : Need) : Need :=
  match o, need with
  | .systemInformation, .m => .r
  | .systemInformation, .n => .r
  | _, c => c

theorem si_never_keeps (need : Need) : effective .systemInformation need ≠ .m := by
  cases need <;> decide

/-- What the UE holds after the field is absent; `n` is a one-shot action. -/
def onAbsent {α : Type} (o : Origin) (need : Need) (held : Option α) (specified : Option α) :
    Option α :=
  match effective o need with
  | .m => held
  | .n => held
  | .r => none
  | .s => specified

/-- What an absence under one part of a condition does to the held value:
"Need R" releases it, "Need M" retains it. -/
@[req "REQ-38331-6.1.2-008" "REQ-38331-6.1.2-009" "REQ-38331-6.1.2-010"
  "REQ-38331-6.1.2-011"]
def conditionAbsent {α : Type} (part : Option Need) (held : Option α) : Option α :=
  match part with
  | some .r => none
  | _ => held

/-- The need code that applies is that of the part of the condition that
applies; parts are pairs of whether they apply and their need code. -/
@[req "REQ-38331-6.1.2-003"]
def absentUnderCondition {α : Type} (parts : List (Bool × Option Need)) (held : Option α) :
    Option α :=
  conditionAbsent ((parts.find? (·.1)).bind (·.2)) held

/-- Under "Otherwise, the field is absent" the field is not configured. -/
@[req "REQ-38331-6.1.2-005"]
def otherwiseAbsentValid (otherwiseApplies fieldPresent : Bool) : Bool :=
  !(otherwiseApplies && fieldPresent)

theorem need_m_cannot_release {α : Type} (x : Option α) : conditionAbsent (some .m) x = x := rfl

/-- What a child field holds when its parent field is absent: the need code of
the parent decides what that absence implies (`specified` is what the field
description asks for under Need S), and without a need code on the parent the
code of the child applies. -/
@[req "REQ-38331-6.1.2-013" "REQ-38331-6.1.2-014"]
def onAbsentParent {α : Type} (parent : Option Need) (child : Need) (held specified : Option α) :
    Option α :=
  onAbsent .dedicated (parent.getD child) held specified

/-- A list without add/mod and release lists replaces the whole current list:
the current entries are deleted, and each received entry is created anew, that
is applied to no held entry. -/
@[req "REQ-38331-6.1.3-001"]
def replaceList {α β : Type} (apply : Option β → α → β) (_current : List β)
    (received : List α) : List β :=
  received.map (apply none)

/-- What the need code of a field in an entry of such a list amounts to. -/
structure ReplacedEntryNeed where
  handledAs : Need
  asRecommended : Bool
  deriving Repr, DecidableEq

/-- `Need M` should not be used for a field in an entry of a list that is
replaced as a whole; a UE handles one that uses it as `Need R`. -/
@[req "REQ-38331-6.1.3-002"]
def needInReplacedListEntry (configured : Need) : ReplacedEntryNeed :=
  { handledAs := if configured = .m then .r else configured
    asRecommended := decide (configured ≠ .m) }

/-- In a newly created entry `Need M` has nothing to keep, so it acts as
`Need R`. -/
theorem need_m_in_new_entry_is_need_r {α : Type} (specified : Option α) :
    onAbsent .dedicated .m none specified = onAbsent .dedicated .r none specified := rfl

/-! ## Message classes (6.2.1, 6.6.1) -/

inductive Channel where
  | bcchBch
  | bcchDlSch
  | dlCcch
  | dlDcch
  | mcch
  | multicastMcch
  | pcch
  | ulCcch
  | ulCcch1
  | ulDcch
  | sbcchSlBch
  | scch
  deriving Repr, DecidableEq

inductive Sender where
  | network
  | ue
  deriving Repr, DecidableEq

inductive LogicalChannel where
  | bcch
  | ccch
  | ccch1
  | dcch
  | mcch
  | multicastMcch
  | pcch
  | sbcch
  | scch
  deriving Repr, DecidableEq

/-- The role of the UE in a sidelink relay, as far as it changes how SRBs are
carried. -/
inductive RelayRole where
  | none
  | l2U2nRemote
  /-- An L2 intermediate U2N relay UE in the multi hop case. -/
  | l2IntermediateRelay
  deriving Repr, DecidableEq

/-- The SRB of a message and its logical channel: SRB1 for RRC messages and,
until SRB2 is established, for NAS messages, on DCCH except for an L2 U2N remote
UE or an intermediate relay, which this function leaves to the sidelink relay
(`none`). -/
@[req "REQ-38331-4.2.2-001"]
def srbCarriage (content : RrcContent) (srb2Established : Bool) (role : RelayRole) :
    Nat × Option LogicalChannel :=
  (srbFor content srb2Established,
    match role with
    | .none => some .dcch
    | .l2U2nRemote | .l2IntermediateRelay => Option.none)

inductive Transport where
  | bch
  | dlSch
  | slBch
  deriving Repr, DecidableEq

/-- Who sends the messages of a message class, on which logical channel, and,
where the class fixes it, over which transport channel. -/
structure Route where
  sender : Sender
  logical : LogicalChannel
  transport : Option Transport := none
  deriving Repr, DecidableEq

@[req "REQ-38331-6.2.1-001" "REQ-38331-6.2.1-002" "REQ-38331-6.2.1-003"
  "REQ-38331-6.2.1-004"]
def routeOf : Channel → Route
  | .bcchBch => ⟨.network, .bcch, some .bch⟩
  | .bcchDlSch => ⟨.network, .bcch, some .dlSch⟩
  | .dlCcch => ⟨.network, .ccch, none⟩
  | .dlDcch => ⟨.network, .dcch, none⟩
  | .mcch => ⟨.network, .mcch, none⟩
  | .multicastMcch => ⟨.network, .multicastMcch, none⟩
  | .pcch => ⟨.network, .pcch, none⟩
  | .ulCcch => ⟨.ue, .ccch, none⟩
  | .ulCcch1 => ⟨.ue, .ccch1, none⟩
  | .ulDcch => ⟨.ue, .dcch, none⟩
  | .sbcchSlBch => ⟨.ue, .sbcch, some .slBch⟩
  | .scch => ⟨.ue, .scch, none⟩

@[req "REQ-38331-6.2.1-005" "REQ-38331-6.2.1-006" "REQ-38331-6.2.1-007"]
theorem point_to_multipoint_from_network :
    routeOf .mcch = ⟨.network, .mcch, none⟩ ∧
      routeOf .multicastMcch = ⟨.network, .multicastMcch, none⟩ ∧
      routeOf .pcch = ⟨.network, .pcch, none⟩ :=
  ⟨rfl, rfl, rfl⟩

@[req "REQ-38331-6.2.1-010"]
theorem ul_dcch_from_ue : routeOf .ulDcch = ⟨.ue, .dcch, none⟩ := rfl

/-- The kind of NR sidelink communication. -/
inductive Cast where
  | unicast
  | groupcast
  | broadcast
  deriving Repr, DecidableEq

inductive Pc5MessageClass where
  | sbcchSlBch
  | scch
  deriving Repr, DecidableEq

/-- Who sends the messages of a PC5 message class and to whom, for which kind of
sidelink communication where the class fixes it, and on which channels. -/
structure Pc5Route where
  sender : Sender
  receiver : Sender
  cast : Option Cast := none
  logical : LogicalChannel
  transport : Option Transport := none
  deriving Repr, DecidableEq

@[req "REQ-38331-6.6.1-001" "REQ-38331-6.6.1-002"]
def pc5RouteOf : Pc5MessageClass → Pc5Route
  | .sbcchSlBch =>
    { sender := .ue, receiver := .ue, logical := .sbcch, transport := some .slBch }
  | .scch => { sender := .ue, receiver := .ue, cast := some .unicast, logical := .scch }

/-- The size in bits of the uplink CCCH messages, sent from the UE. -/
def ccchBits : Channel → Option Nat
  | .ulCcch => some 48
  | .ulCcch1 => some 64
  | _ => none

/-- The two uplink CCCH classes: 48 and 64 bits, from the UE to the network. -/
@[req "REQ-38331-6.2.1-008" "REQ-38331-6.2.1-009"]
theorem uplink_ccch_classes :
    (routeOf .ulCcch = ⟨.ue, .ccch, none⟩ ∧ ccchBits .ulCcch = some 48) ∧
      (routeOf .ulCcch1 = ⟨.ue, .ccch1, none⟩ ∧ ccchBits .ulCcch1 = some 64) :=
  ⟨⟨rfl, rfl⟩, rfl, rfl⟩

/-! ## PDU mapping and padding (8) -/

inductive LowerLayer where
  | pdcp
  | rlc
  deriving Repr, DecidableEq

/-- RRC PDUs are mapped to PDCP SDUs on DCCH and to RLC SDUs on PCCH, BCCH and
CCCH. -/
@[req "REQ-38331-8.2-001"]
def lowerLayerOf : LogicalChannel → Option LowerLayer
  | .dcch => some .pdcp
  | .pcch | .bcch | .ccch | .ccch1 => some .rlc
  | .mcch | .multicastMcch | .sbcch | .scch => none

/-- A PDCP or RLC SDU is a string of octets, each read most significant bit
first. The first bit of the PDU is the first bit of the SDU, and onwards. -/
@[req "REQ-38331-8.2-002" "REQ-38331-8.2-003"]
def toSdu (pdu : ASN1.Bits) : List UInt8 := ASN1.bitsToOctets pdu

/-- The first bit of a received SDU is the first bit of the PDU, and onwards. -/
@[req "REQ-38331-8.2-004" "REQ-38331-8.2-005"]
def fromSdu (sdu : List UInt8) : ASN1.Bits := ASN1.octetsToBits sdu

private theorem octetBits_of_eight (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) :
    ASN1.octetBits (UInt8.ofNat (ASN1.ofBits [b0, b1, b2, b3, b4, b5, b6, b7]))
      = [b0, b1, b2, b3, b4, b5, b6, b7] := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
    cases b4 <;> cases b5 <;> cases b6 <;> cases b7 <;> rfl

/-- An encoded PDU, a whole number of octets, comes back unchanged and in the
same bit order. -/
theorem round_trip (p : ASN1.Bits) (h : p.length % 8 = 0) : fromSdu (toSdu p) = p := by
  unfold fromSdu toSdu
  fun_induction ASN1.bitsToOctets p with
  | case1 b0 b1 b2 b3 b4 b5 b6 b7 rest ih =>
    have hrest : rest.length % 8 = 0 := by simp only [List.length_cons] at h; omega
    have ih' := ih hrest
    unfold ASN1.octetsToBits at ih' ⊢
    rw [List.flatMap_cons, octetBits_of_eight, ih']
    rfl
  | case2 => rfl
  | case3 bs h8 hnil =>
    have hlen : bs.length < 8 := by
      match bs, h8 with
      | [], _ => simp
      | [_], _ => simp
      | [_, _], _ => simp
      | [_, _, _], _ => simp
      | [_, _, _, _], _ => simp
      | [_, _, _, _, _], _ => simp
      | [_, _, _, _, _, _], _ => simp
      | [_, _, _, _, _, _, _], _ => simp
      | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest, h8 =>
        exact (h8 b0 b1 b2 b3 b4 b5 b6 b7 rest rfl).elim
    have hpos : bs.length ≠ 0 := fun h0 => hnil (List.eq_nil_of_length_eq_zero h0)
    omega

/-- The reception of a message with a contained type: the outer decoding
(`none` if it fails) gives the fields and the octets of the container, and the
contained type is decoded on its own, `none` if that fails. -/
@[req "REQ-38331-8.1-002"]
def receiveWithContainer {α β : Type} (outer : Option (α × List Bool))
    (contained : List Bool → Option β) : Option (α × Option β) :=
  outer.map fun (fields, octets) => (fields, contained octets)

theorem contained_error_keeps_message {α β : Type} (fields : α) (octets : List Bool) :
    receiveWithContainer (some (fields, octets)) (fun _ => (none : Option β))
      = some (fields, none) := rfl

structure Pdu where
  body : List Nat
  extension : List Nat := []
  spare : List Bool := []
  deriving Repr, DecidableEq

/-- A transmitter of this version sends no extension, unless the PDU type says
otherwise, and zero spare bits; later versions may add extensions and use the
spare bits. -/
@[req "REQ-38331-8.4-001" "REQ-38331-8.4-002" "REQ-38331-8.4-003"]
def Compliant (sameVersion extensionIndicatedForType : Bool) (p : Pdu) : Prop :=
  (sameVersion = true → extensionIndicatedForType = false → p.extension = []) ∧
    (sameVersion = true → ∀ b ∈ p.spare, b = false)

/-- Padding with zeros up to a whole number of octets. -/
@[req "REQ-38331-8.5-002"]
def pad (bits : List Bool) (blockBits : Nat) : List Bool :=
  bits ++ List.replicate ((blockBits - bits.length) / 8 * 8) false

/-- The RRC layer pads a PCCH or BCCH message that does not fill its transport
block. It adds no padding on the other logical channels. -/
@[req "REQ-38331-8.5-001"]
def padRrcMessage (channel : LogicalChannel) (bits : List Bool) (blockBits : Nat) : List Bool :=
  match channel with
  | .pcch | .bcch => pad bits blockBits
  | .ccch | .ccch1 | .dcch | .mcch | .multicastMcch | .sbcch | .scch => bits

#guard padRrcMessage .pcch [true] 9 = true :: List.replicate 8 false
#guard padRrcMessage .dcch [true] 9 = [true]

theorem padding_multiple_of_8 (b : List Bool) (n : Nat) :
    ((pad b n).length - b.length) % 8 = 0 := by
  simp [pad]

theorem padding_fits (b : List Bool) (n : Nat) (h : b.length ≤ n) : (pad b n).length ≤ n := by
  simp [pad]
  omega

/-! ## Temporary capability, timers, defaults and delays (7, 9, 12) -/

/-- At the expiry of T348 the UE may apply the temporary capability restriction
indicated in the last `UEAssistanceInformation` sent with
`musim-CapRestriction`; `none` marks a message without it. -/
@[req "REQ-38331-7.1.1-001"]
def mayApplyRestriction {α : Type} [DecidableEq α] (t348Expired : Bool)
    (sent : List (Option α)) (restriction : α) : Bool :=
  t348Expired && decide ((sent.filterMap id).getLast? = some restriction)

/-- At the expiry of T348 the UE may apply that no SCG is supported when the
index of the PSCell was among the cells to release. -/
@[req "REQ-38331-7.1.1-002"]
def mayApplyNoScg (t348Expired : Bool) (cellsToRelease : List Nat) (pscellIndex : Nat) : Bool :=
  t348Expired && cellsToRelease.contains pscellIndex

/-- A started timer: running until a time, or already expired. -/
inductive Started where
  | running (expiry : Nat)
  | expired
  deriving Repr, DecidableEq

/-- Starting a timer: with value zero it expires immediately, unless a rule
states otherwise for that timer. -/
@[req "REQ-38331-7.1.2-001"]
def startTimer (now value : Nat) (statedOtherwise : Option Started := none) : Started :=
  statedOtherwise.getD (if value = 0 then .expired else .running (now + value))

theorem zero_timer_expires_at_start (t : Nat) : startTimer t 0 = .expired := rfl

/-- What a parameter is set to by default: the listed value, or else released
or false, so that its feature is not configured. -/
inductive DefaultSetting (α : Type) where
  | listed (value : α)
  | releaseOrFalse
  deriving Repr, DecidableEq

@[req "REQ-38331-9-001"]
def defaultSetting {α : Type} : Option α → DefaultSetting α
  | some v => .listed v
  | none => .releaseOrFalse

/-- The performance requirements of a `DLInformationTransferMRDC` are those of
the RRC message that it includes. -/
@[req "REQ-38331-12-002"]
def dlInformationTransferMrdcRequirements {Message Requirements : Type}
    (requirementsOf : Message → Requirements) (includedRrcMessage : Message) : Requirements :=
  requirementsOf includedRrcMessage

end FiveGLean.TS38331.Framework
