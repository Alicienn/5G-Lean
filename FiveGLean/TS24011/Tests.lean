/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24011.General
import FiveGLean.TS24011.Sms

/-!
# TS 24.011: executable checks
-/

namespace FiveGLean.TS24011

open FiveGLean.TS24007 FiveGLean.TS23040

-- CP-DATA of transaction 0: protocol discriminator 9, message type 1, length, RPDU.
#guard CpMessage.encode ⟨⟨false, 0⟩, .data [2, 7]⟩ = [0x09, 0x01, 2, 2, 7]

-- The CP-ACK of the other side sets the TI flag.
#guard CpMessage.encode ⟨⟨true, 0⟩, .ack⟩ = [0x89, 0x04]

-- CP-ERROR with cause 22, congestion.
#guard CpMessage.encode ⟨⟨true, 1⟩, .error .congestion⟩ = [0x99, 0x10, 22]

-- A TI value of 111 is ignored.
#guard CpMessage.receive [0x79, 0x01, 0] = .ignored

-- RP-ACK from the mobile with no user data.
#guard RpMessage.encode .msToNetwork ⟨5, .ack none⟩ = [2, 5]

-- RP-ERROR from the network, cause 22.
#guard RpMessage.encode .networkToMs ⟨5, .error 22 none none⟩ = [5, 5, 1, 22]

-- A service centre number with an odd number of digits ends with the filler.
#guard addressElement (some ⟨1, 1, [1, 2, 3]⟩) = [3, 0x91, 0x21, 0xF3]

-- A reserved message type indicator is reported with its reference.
#guard RpMessage.receive .msToNetwork [1, 9] = .reserved 9

private def submit : Tpdu :=
  .submit { rejectDuplicates := false, statusReportRequest := true, udhi := false,
            replyPath := false, mr := 7,
            destination := ⟨1, 1, .digits [3, 3, 6, 1, 2]⟩, pid := 0, dcs := 0,
            validity := .relative 167, ud := ⟨5, [0xE8, 0x32, 0x9B, 0xFD, 0x06]⟩ }

private def params : Sms.RelayParams :=
  { ti := ⟨false, 0⟩, reference := 1, serviceCentre := ⟨1, 1, [4, 4, 7, 7]⟩, cause := 0 }

-- A submit goes through RP and CP and comes back.
#guard Sms.receive .toSc (Sms.send params submit) = some submit

end FiveGLean.TS24011
