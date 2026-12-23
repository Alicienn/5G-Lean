/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331: counter check and information transfer

Small stateless procedures of a connected UE: counter check (5.3.6), downlink
and uplink information transfer (5.6.1, 5.6.2), including the MR-DC container
that carries NR RRC messages of an EN-DC UE over LTE (5.6.2a), and the CDMA2000
parameter request (5.6.4).
-/

namespace FiveGLean.TS36331.Transfer

/-! ## Counter check -/

/-- An established DRB with its COUNT values; `none` for the unused direction
of a uni-directional bearer. -/
structure DrbCount where
  drb : Nat
  ul : Option Nat
  dl : Option Nat
  /-- With NR PDCP `ul` and `dl` are `TX_NEXT` and `RX_NEXT`. -/
  nrPdcp : Bool
  deriving Repr, DecidableEq

/-- One entry of `drb-CountMSB-InfoList`. -/
structure MsbInfo where
  drb : Nat
  ulMsb : Nat
  dlMsb : Nat
  deriving Repr, DecidableEq

/-- One entry of `drb-CountInfoList` in the response. -/
structure CountInfo where
  drb : Nat
  ul : Nat
  dl : Nat
  deriving Repr, DecidableEq

/-- COUNT is 32 bits, of which the network sends the 25 most significant. -/
def msbOf (count : Nat) : Nat := count / 128

/-- The report of an established DRB: nothing when the network's most
significant bits match both directions. -/
def checkDrb (msb : List MsbInfo) (c : DrbCount) : Option CountInfo :=
  let count := fun v : Option Nat => (v.map fun n => if c.nrPdcp then n - 1 else n).getD 0
  let r : CountInfo := ⟨c.drb, count c.ul, count c.dl⟩
  match msb.find? fun m => m.drb == c.drb with
  | none => some r
  | some m => if msbOf r.ul == m.ulMsb && msbOf r.dl == m.dlMsb then none else some r

/-- `CounterCheckResponse` (clause 5.3.6.3): the established DRBs that the
network did not list or got wrong, then the listed DRBs that are not
established, echoed with zero least significant bits. -/
@[req "REQ-36331-5.3.6.3-002" "REQ-36331-5.3.6.3-003" "REQ-36331-5.3.6.3-004"
  "REQ-36331-5.3.6.3-005"]
def counterCheck (drbs : List DrbCount) (msb : List MsbInfo) : List CountInfo :=
  drbs.filterMap (checkDrb msb) ++
  (msb.filter fun m => !(drbs.any fun c => c.drb == m.drb)).map
    fun m => ⟨m.drb, m.ulMsb * 128, m.dlMsb * 128⟩

/-- A network with the right values for exactly the established DRBs gets an
empty list back. -/
theorem counterCheck_match (drbs : List DrbCount) (msb : List MsbInfo)
    (h : ∀ c ∈ drbs, checkDrb msb c = none)
    (hl : ∀ m ∈ msb, drbs.any (fun c => c.drb == m.drb) = true) :
    counterCheck drbs msb = [] := by
  unfold counterCheck
  have h1 : drbs.filterMap (checkDrb msb) = [] := List.filterMap_eq_nil_iff.mpr h
  have h2 : msb.filter (fun m => !(drbs.any fun c => c.drb == m.drb)) = [] :=
    List.filter_eq_nil_iff.mpr fun m hm => by simp [hl m hm]
  simp [h1, h2]

/-! ## Information transfer -/

/-- `dedicatedInfoType`. -/
inductive DedicatedInfoType where
  | nas
  | cdma2000OneXRtt
  | cdma2000Hrpd
  deriving Repr, DecidableEq

/-- Where the content of `DLInformationTransfer` goes. -/
inductive Forward where
  | toNas (info : List UInt8)
  | toCdma2000 (info : List UInt8)
  deriving Repr, DecidableEq

/-- Reception of `DLInformationTransfer` (clause 5.6.1.3). -/
@[req "REQ-36331-5.6.1.3-002" "REQ-36331-5.6.1.3-003"]
def onDlTransfer (type : Option DedicatedInfoType) (info : List UInt8) : Option Forward :=
  type.map fun
    | .nas => .toNas info
    | .cdma2000OneXRtt | .cdma2000Hrpd => .toCdma2000 info

/-- The uplink messages that carry information for upper layers or for NR
RRC. -/
inductive UlTransfer where
  | information (type : DedicatedInfoType) (info : List UInt8)
  /-- `ULInformationTransferMRDC`, with an encoded NR `UL-DCCH-Message`. -/
  | mrdc (nrMessage : List UInt8)
  deriving Repr, DecidableEq

/-- Content of `ULInformationTransfer` (clause 5.6.2.3). -/
@[req "REQ-36331-5.6.2.3-003" "REQ-36331-5.6.2.3-004" "REQ-36331-5.6.2.3-005"]
def ulTransfer (type : DedicatedInfoType) (info : List UInt8) : UlTransfer :=
  .information type info

/-- What upper layers hear when mobility happens before delivery of a
`ULInformationTransfer` is confirmed (clause 5.6.2.4): a possible delivery
failure, once per unconfirmed message. -/
@[req "REQ-36331-5.6.2.4-002"]
def onMobilityBeforeDelivery (unconfirmed : List UlTransfer) : List UlTransfer :=
  unconfirmed.filter fun
    | .information .. => true
    | .mrdc _ => false

/-- An NR RRC message goes to the LTE master node in the MR-DC container
(clause 5.6.2.4, the `ULInformationTransferMRDC` part). -/
@[req "REQ-36331-5.6.2.4-004" "REQ-36331-5.6.2.4-005"]
def mrdcTransfer (nrMessage : List UInt8) : UlTransfer := .mrdc nrMessage

/-- A response with CDMA2000 parameters is forwarded to the CDMA2000 upper
layers (clause 5.6.4.4). -/
@[req "REQ-36331-5.6.4.4-002"]
def onCsfbParametersResponse (rand : List UInt8) (mobilityParameters : List UInt8) :
    List UInt8 × List UInt8 := (rand, mobilityParameters)

-- DRB 1 matches, DRB 2 does not, DRB 3 is unknown to the UE.
example : counterCheck [⟨1, some 130, some 5, false⟩, ⟨2, some 11, none, true⟩]
    [⟨1, 1, 0⟩, ⟨2, 4, 0⟩, ⟨3, 2, 1⟩] = [⟨2, 10, 0⟩, ⟨3, 256, 128⟩] := by decide

example : onDlTransfer (some .nas) [1] = some (.toNas [1]) := by decide

end FiveGLean.TS36331.Transfer
