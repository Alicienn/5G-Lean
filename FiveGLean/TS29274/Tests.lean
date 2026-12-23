/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Codec
import FiveGLean.TS29274.ErrorHandling
import FiveGLean.TS29274.Msg.GenSession

/-!
# Executable checks for the GTPv2-C model
-/

namespace FiveGLean.TS29274.Tests

open FiveGLean.TS29274

/-- Echo Request with sequence number 1 and a Recovery IE of restart counter 5. -/
def echo : Message := { header := { msgType := 1, seq := 1 }, ies := [{ type := 3, content := [5] }] }

#guard echo.encode = [0x40, 1, 0, 9, 0, 0, 1, 0, 3, 0, 1, 0, 5]
#guard Datagram.decode echo.encode = .ok { first := echo }

/-- Create Session Request header towards a peer whose TEID is not known yet. -/
def csr : Message := { header := { msgType := 32, teid := some 0, seq := 7 } }

#guard csr.encode = [0x48, 32, 0, 8, 0, 0, 0, 0, 0, 0, 7, 0]

#guard (Msg.createSessionRequest.table.check {} []).error.isSome

def ctx : ScreenContext := { expectedInitial := fun t => t == 32, outstanding := fun _ => false }

#guard screen ctx csr.encode == .accept csr
#guard screen ctx ({ csr with ies := echo.ies }.encode.dropLast) == .reject 32 7 CauseValue.invalidLength
#guard screen ctx [0x60, 1, 0, 4, 0, 0, 1, 0] == .sendVersionNotSupported
#guard screen ctx [0x40, 1] == .discard false

/-! An IE announcing more octets than remain is named in the rejection. -/

/-- A Create Session Request whose Recovery IE announces 2 octets and has 1. -/
def truncatedIe : List UInt8 := [0x48, 32, 0, 13, 0, 0, 0, 0, 0, 0, 7, 0, 3, 0, 2, 0, 5]

#guard screen ctx truncatedIe == .reject 32 7 CauseValue.invalidLength (some (3, 0))

/-! An Echo Request with the same defect is still answered. -/

#guard screen ctx [0x40, 1, 0, 9, 0, 0, 1, 0, 3, 0, 2, 0, 5] == .accept { header := echo.header }

/-! A Create Session Response announcing a piggybacked Create Bearer Request
that is one octet short: the request is answered with "Invalid overall
length". -/

/-- A receiver waiting for the Create Session Response. -/
def waiting : ScreenContext := { expectedInitial := fun _ => true, outstanding := fun _ => true }

/-- The Create Session Response, with P = 1. -/
def response : List UInt8 := [0x58, 33, 0, 8, 0, 0, 0, 1, 0, 0, 7, 0]

/-- The piggybacked Create Bearer Request, announcing one octet too many. -/
def piggybackedShort : List UInt8 := [0x48, 95, 0, 9, 0, 0, 0, 1, 0, 0, 9, 0]

#guard screen waiting (response ++ piggybackedShort) ==
  .reject 95 9 CauseValue.invalidOverallLength
#guard screen waiting (response ++ [0x48, 95, 0, 8, 0, 0, 0, 1, 0, 0, 9, 0]) matches .accept _
#guard screen waiting response == .discard true

/-! A retransmitted request is delivered once; after the reply it gets the same
reply. -/

/-- The receiver of the Create Session Request. -/
def afterFirst : TxState := ((({} : TxState).receive 32 7 csr.encode).1)

#guard (afterFirst.receive 32 7 csr.encode).2 == []
#guard (((afterFirst.respond csr.encode 7 33 true ⟨3, 2⟩ response).1).receive 32 7 csr.encode).2
  == [.send response]

end FiveGLean.TS29274.Tests
