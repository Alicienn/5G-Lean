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

end FiveGLean.TS29274.Tests
