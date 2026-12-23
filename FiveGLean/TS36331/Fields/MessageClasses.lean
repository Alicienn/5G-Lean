/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36331.Fields.Basic

/-!
# TS 36.331 clauses 6.2.1, 6.5.1, 6.6, 6.7.1 and 6.7.5: message classes and direct indication

Each message class is carried in one direction on one logical channel. Direct
indication information is a bitmap whose bits stand for paging message fields.
-/

namespace FiveGLean.TS36331.Fields.MessageClasses

/-! ## Message classes -/

inductive Direction where
  | downlink
  | uplink
  | sidelink
  deriving Repr, DecidableEq

inductive Duplex where
  | fdd
  | tdd
  deriving Repr, DecidableEq

inductive LogicalChannel where
  | bcch | brBcch | pcch | ccch | dcch | mcch | scMcch | sbcch
  deriving Repr, DecidableEq

structure MessageClass where
  direction : Direction
  channel : LogicalChannel
  /-- The transport channel, when the class description names it. -/
  transport : Option String := none
  /-- Also used between E-UTRAN and a relay node. -/
  relayNode : Bool := false
  /-- Only in an MBMS dedicated cell. -/
  mbmsDedicated : Bool := false
  /-- NB-IoT class. -/
  nbIot : Bool := false
  /-- The duplex mode, when the class is specific to one. -/
  duplex : Option Duplex := none
  /-- Only for V2X sidelink communication. -/
  v2x : Bool := false
  deriving Repr, DecidableEq

@[req "REQ-36331-6.2.1-001"]
def bcchBch : MessageClass := { direction := .downlink, channel := .bcch, transport := some "BCH" }

@[req "REQ-36331-6.2.1-002"]
def bcchBchMbms : MessageClass :=
  { direction := .downlink, channel := .bcch, transport := some "BCH", mbmsDedicated := true }

@[req "REQ-36331-6.2.1-003"]
def bcchDlSch : MessageClass :=
  { direction := .downlink, channel := .bcch, transport := some "DL-SCH" }

@[req "REQ-36331-6.2.1-004"]
def bcchDlSchBr : MessageClass :=
  { direction := .downlink, channel := .brBcch, transport := some "DL-SCH" }

@[req "REQ-36331-6.2.1-005"]
def bcchDlSchMbms : MessageClass :=
  { direction := .downlink, channel := .bcch, transport := some "DL-SCH", mbmsDedicated := true }

@[req "REQ-36331-6.2.1-006"]
def mcchMessage : MessageClass := { direction := .downlink, channel := .mcch }

@[req "REQ-36331-6.2.1-007"]
def pcchMessage : MessageClass := { direction := .downlink, channel := .pcch }

@[req "REQ-36331-6.2.1-008"]
def dlCcch : MessageClass := { direction := .downlink, channel := .ccch }

@[req "REQ-36331-6.2.1-009"]
def dlDcch : MessageClass := { direction := .downlink, channel := .dcch, relayNode := true }

@[req "REQ-36331-6.2.1-010"]
def ulCcch : MessageClass := { direction := .uplink, channel := .ccch }

@[req "REQ-36331-6.2.1-011"]
def ulDcch : MessageClass := { direction := .uplink, channel := .dcch, relayNode := true }

@[req "REQ-36331-6.2.1-012"]
def scMcchMessage : MessageClass := { direction := .downlink, channel := .scMcch }

@[req "REQ-36331-6.5.1-001"]
def sbcchSlBch : MessageClass :=
  { direction := .sidelink, channel := .sbcch, transport := some "SL-BCH" }

/-- The V2X sidelink master information block uses the same channels. -/
@[req "REQ-36331-6.5.1-002"]
def sbcchSlBchV2x : MessageClass := { sbcchSlBch with v2x := true }

@[req "REQ-36331-6.7.1-001"]
def bcchBchNb : MessageClass := { bcchBch with nbIot := true, duplex := some .fdd }

/-- The TDD variant of the NB-IoT BCH class. -/
@[req "REQ-36331-6.7.1-002"]
def bcchBchTddNb : MessageClass := { bcchBchNb with duplex := some .tdd }

@[req "REQ-36331-6.7.1-003"]
def bcchDlSchNb : MessageClass := { bcchDlSch with nbIot := true }

@[req "REQ-36331-6.7.1-004"]
def pcchNb : MessageClass := { pcchMessage with nbIot := true }

@[req "REQ-36331-6.7.1-005"]
def dlCcchNb : MessageClass := { dlCcch with nbIot := true }

@[req "REQ-36331-6.7.1-006"]
def dlDcchNb : MessageClass := { dlDcch with nbIot := true, relayNode := false }

@[req "REQ-36331-6.7.1-007"]
def ulCcchNb : MessageClass := { ulCcch with nbIot := true }

@[req "REQ-36331-6.7.1-008"]
def scMcchNb : MessageClass := { scMcchMessage with nbIot := true }

@[req "REQ-36331-6.7.1-009"]
def ulDcchNb : MessageClass := { ulDcch with nbIot := true, relayNode := false }

/-- The LTE message classes. -/
def lteClasses : List MessageClass :=
  [bcchBch, bcchBchMbms, bcchDlSch, bcchDlSchBr, bcchDlSchMbms, mcchMessage, pcchMessage,
    dlCcch, dlDcch, ulCcch, ulDcch, scMcchMessage]

/-- Broadcast and paging channels only go from the network to the UE. -/
theorem broadcast_is_downlink : ∀ c ∈ lteClasses,
    (c.channel = .bcch ∨ c.channel = .pcch) → c.direction = .downlink := by
  decide

/-- Every uplink class is on the common or the dedicated control channel. -/
theorem uplink_is_ccch_or_dcch : ∀ c ∈ lteClasses,
    c.direction = .uplink → c.channel = .ccch ∨ c.channel = .dcch := by
  decide

/-! ## Direct indication information -/

/-- The paging message fields that a direct indication stands for. -/
inductive Indication where
  | systemInfoModification
  | etwsIndication
  | cmasIndication
  | eabParamModification
  | systemInfoModificationEDrx
  | uacParamModification
  deriving Repr, DecidableEq

/-- Bit `n` of the information; bit 1 is the least significant one. -/
def bit (n info : Nat) : Bool := info.testBit (n - 1)

/-- The fields of a bit table whose bit is set: the UE behaves as if they were
set in the paging message. -/
def decode (table : List (Nat × Indication)) (info : Nat) : List Indication :=
  (table.filter fun e => bit e.1 info).map Prod.snd

/-- On MPDCCH with P-RNTI: bits 1 to 6. -/
def pRntiTable : List (Nat × Indication) :=
  [(1, .systemInfoModification), (2, .etwsIndication), (3, .cmasIndication),
    (4, .eabParamModification), (5, .systemInfoModificationEDrx), (6, .uacParamModification)]

/-- On MPDCCH with SI-RNTI in RRC_CONNECTED: only bits 1 and 2. -/
def siRntiTable : List (Nat × Indication) := [(1, .etwsIndication), (2, .cmasIndication)]

/-- The FeMBMS direct indication: bit 2 stands for ETWS and CMAS together. -/
def femBmsTable : List (Nat × Indication) :=
  [(1, .systemInfoModification), (2, .etwsIndication), (2, .cmasIndication)]

/-- NB-IoT, on NPDCCH. -/
def nbTable : List (Nat × Indication) :=
  [(1, .systemInfoModification), (2, .systemInfoModificationEDrx), (3, .etwsIndication),
    (4, .cmasIndication)]

/-- The paging fields that the UE takes as set on receiving a direct indication
on MPDCCH with P-RNTI: bits 7 and 8 are ignored. -/
@[req "REQ-36331-6.6-001" "REQ-36331-6.6-002"]
def pRntiIndications (info : Nat) : List Indication := decode pRntiTable info

/-- The same with SI-RNTI: bits 3 to 8 are ignored. -/
@[req "REQ-36331-6.6-003"]
def siRntiIndications (info : Nat) : List Indication := decode siRntiTable info

/-- The same for the FeMBMS direct indication. -/
@[req "REQ-36331-6.6-004"]
def femBmsIndications (info : Nat) : List Indication := decode femBmsTable info

/-- The same for NB-IoT: bits 5 to 8 are ignored. -/
@[req "REQ-36331-6.7.5-001" "REQ-36331-6.7.5-002"]
def nbIndications (info : Nat) : List Indication := decode nbTable info

/-- Bits that are not used have no effect: only the bits of the table count. -/
theorem decode_ignores_other_bits (table : List (Nat × Indication)) (a b : Nat)
    (h : ∀ e ∈ table, bit e.1 a = bit e.1 b) : decode table a = decode table b := by
  unfold decode
  congr 1
  exact List.filter_congr h

/-- With SI-RNTI, bits 3 to 8 are ignored. -/
theorem siRnti_ignores_high_bits (info : Nat) :
    decode siRntiTable info = decode siRntiTable (info % 4) := by
  apply decode_ignores_other_bits
  intro e he
  have h4 : (4 : Nat) = 2 ^ 2 := rfl
  simp only [siRntiTable, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;> rw [bit, bit, h4, Nat.testBit_mod_two_pow] <;> simp

example : decode pRntiTable 0b110 = [.etwsIndication, .cmasIndication] := by decide
example : decode nbTable 0b1111_0000 = [] := by decide

end FiveGLean.TS36331.Fields.MessageClasses
