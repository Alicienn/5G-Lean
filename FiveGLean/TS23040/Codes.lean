/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.040: protocol identifiers, status values, command types and failure causes
(clauses 9.2.3.9, 9.2.3.15, 9.2.3.19 and 9.2.3.22)

The meaning of each one-octet code, with the rules for reserved values.
-/

namespace FiveGLean.TS23040

open FiveGLean.Spec

/-! ## TP-Protocol-Identifier -/

/-- What a TP-PID octet means. -/
inductive PidMeaning where
  /-- SME to SME protocol, no interworking. -/
  | smeToSme (protocol : Nat)
  /-- Telematic interworking with a device type. -/
  | telematic (device : Nat)
  | type0
  /-- Replace Short Message Type 1 to 7. -/
  | replace (kind : Nat)
  | deviceTrigger
  | enhancedMessageObsolete
  | returnCall
  | ansi136RData
  | meDataDownload
  | meDepersonalisation
  | simDataDownload
  | scSpecific
  | reserved
  deriving DecidableEq, Repr

def pidMeaning (pid : UInt8) : PidMeaning :=
  let v := pid.toNat
  if v < 32 then .smeToSme v
  else if v < 64 then
    let d := v % 32
    if d = 14 ∨ d = 15 ∨ (19 ≤ d ∧ d ≤ 23) then .reserved else .telematic d
  else if v = 0x40 then .type0
  else if v ≤ 0x47 then .replace (v - 0x40)
  else if v = 0x48 then .deviceTrigger
  else if v = 0x5E then .enhancedMessageObsolete
  else if v = 0x5F then .returnCall
  else if v = 0x7C then .ansi136RData
  else if v = 0x7D then .meDataDownload
  else if v = 0x7E then .meDepersonalisation
  else if v = 0x7F then .simDataDownload
  else if v < 192 then .reserved
  else .scSpecific

/-- The value an MS acts on: reserved, obsolete and unsupported values count as
`00000000`, while the received octet is what is stored. -/
@[req "REQ-23040-9.2.3.9-001"]
def pidInterpreted (supported : UInt8 → Bool) (pid : UInt8) : UInt8 :=
  if pidMeaning pid = .reserved ∨ pidMeaning pid = .enhancedMessageObsolete
      ∨ supported pid = false then 0 else pid

theorem pidInterpreted_reserved (supported : UInt8 → Bool) {pid : UInt8}
    (h : pidMeaning pid = .reserved) : pidInterpreted supported pid = 0 := by
  simp [pidInterpreted, h]

/-- The SC may reject a reserved or unsupported protocol identifier. -/
@[req "REQ-23040-9.2.3.9-002"]
def scMayRejectPid (supported : UInt8 → Bool) (pid : UInt8) : Bool :=
  pidMeaning pid == .reserved || !supported pid

/-! ## TP-Status -/

/-- The four classes of TP-Status values. -/
inductive StatusClass where
  | completed
  | temporaryStillTrying
  | permanent
  | temporaryGivenUp
  deriving DecidableEq, Repr

/-- Reserved values of the table, every value with bit 7 set included. -/
def statusReserved (s : UInt8) : Bool :=
  let v := s.toNat
  (3 ≤ v && v ≤ 0x0F) || (0x26 ≤ v && v ≤ 0x2F) || (0x4A ≤ v && v ≤ 0x4F)
    || (0x66 ≤ v && v ≤ 0x6F) || 128 ≤ v

/-- "Service rejected". -/
def serviceRejected : UInt8 := 0x63

/-- "SM does not exist": the SC has no knowledge of it, whether it existed before or
never. -/
@[req "REQ-23040-9.2.3.15-002" "REQ-23040-9.2.3.15-003"]
def smDoesNotExist : UInt8 := 0x49

/-- A reserved value is acted on as "Service Rejected"; the octet is stored as
received. -/
@[req "REQ-23040-9.2.3.15-001"]
def statusInterpreted (s : UInt8) : UInt8 := if statusReserved s then serviceRejected else s

def statusClass (s : UInt8) : StatusClass :=
  let v := (statusInterpreted s).toNat
  if v < 0x20 then .completed
  else if v < 0x40 then .temporaryStillTrying
  else if v < 0x60 then .permanent
  else .temporaryGivenUp

theorem statusClass_reserved {s : UInt8} (h : statusReserved s = true) :
    statusClass s = .temporaryGivenUp := by
  simp [statusClass, statusInterpreted, h, serviceRejected]

/-! ## TP-Command-Type -/

inductive CommandType where
  | enquiry
  | cancelStatusReport
  | deleteMessage
  | enableStatusReport
  | reserved
  | scSpecific
  deriving DecidableEq, Repr

def commandType (c : UInt8) : CommandType :=
  match c.toNat with
  | 0 => .enquiry
  | 1 => .cancelStatusReport
  | 2 => .deleteMessage
  | 3 => .enableStatusReport
  | n => if 224 ≤ n then .scSpecific else .reserved

/-- The TP-SRR value of each command: an enquiry asks for a report. -/
def commandReportRequest : CommandType → Option Bool
  | .enquiry => some true
  | .cancelStatusReport => some false
  | .deleteMessage => some false
  | .enableStatusReport => some false
  | .reserved => none
  | .scSpecific => none

/-- Only the defined commands concern a specific short message. -/
def concernsMessage : CommandType → Bool
  | .enquiry => true
  | .cancelStatusReport => true
  | .deleteMessage => true
  | .enableStatusReport => true
  | _ => false

/-- The message number is ignored for commands that are not about a specific message. -/
@[req "REQ-23040-9.2.2.4-001"]
def messageNumberUsed (command messageNumber : UInt8) : Option UInt8 :=
  if concernsMessage (commandType command) then some messageNumber else none

/-! ## TP-Failure-Cause -/

/-- Reserved causes. -/
def causeReserved (c : UInt8) : Bool :=
  let v := c.toNat
  v < 0x80 || (0x83 ≤ v && v ≤ 0x8E) || (0x92 ≤ v && v ≤ 0x9E) || (0xA2 ≤ v && v ≤ 0xAE)
    || (0xB1 ≤ v && v ≤ 0xBF) || (0xC8 ≤ v && v ≤ 0xCF) || (0xD6 ≤ v && v ≤ 0xDF)

/-- A reserved cause is treated as unspecified. -/
def causeInterpreted (c : UInt8) : UInt8 := if causeReserved c then 0xFF else c

namespace Cause

def telematicNotSupported : UInt8 := 0x80
def type0NotSupported : UInt8 := 0x81
def cannotReplace : UInt8 := 0x82
def commandCannotBeActioned : UInt8 := 0xA0
def commandUnsupported : UInt8 := 0xA1
def tpduNotSupported : UInt8 := 0xB0
def duplicateRejected : UInt8 := 0xC5
def vpfNotSupported : UInt8 := 0xC6
def vpNotSupported : UInt8 := 0xC7
def memoryCapacityExceeded : UInt8 := 0xD3

end Cause

/-- An unsupported TP-VPF value may be refused with "TP-VPF not supported". -/
@[req "REQ-23040-9.2.3.3-001"]
def validityFormatCause (supported : Fin 4 → Bool) (vpf : Fin 4) : Option UInt8 :=
  if supported vpf then none else some Cause.vpfNotSupported

/-! ## Loop prevention (TP-LP, clauses 9.2.2.1 and 9.2.2.3) -/

/-- An application must not forward or answer automatically a message that was itself
forwarded or generated automatically: that could loop for ever. -/
@[req "REQ-23040-9.2.2.1-001" "REQ-23040-9.2.2.3-001"]
def mayGenerateAutomatically (loopPrevention : Bool) : Bool := !loopPrevention

end FiveGLean.TS23040
