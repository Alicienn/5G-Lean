/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29571.Trace
import FiveGLean.TS29571.Mbs
import FiveGLean.TS29571.Misc

/-!
# TS 29.571: values of the hexadecimal identifiers

Each of these identifiers is a string of hexadecimal characters whose first
character holds the four most significant bits and whose last character holds
the four least significant bits.
-/

namespace FiveGLean.TS29571

/-- The value of the Slice Differentiator of an S-NSSAI (clause 5.4.4.2). -/
@[req "REQ-29571-5.4.4.2-002"]
def Snssai.sdValue (s : Snssai) : Option Nat := s.sd.map hexStringValue

/-- The value of an MBS Frequency Selection Area ID (clause 5.9.2). -/
@[req "REQ-29571-5.9.2-003"]
def mbsFsaIdValue (s : MbsFsaId) : Nat := hexStringValue s

/-- The value of the MBS Service ID of a TMGI (clause 5.9.4.2). -/
@[req "REQ-29571-5.9.4.2-002"]
def Tmgi.serviceIdValue (t : Tmgi) : Nat := hexStringValue t.mbsServiceId

/-- The value of an AIoT area code (clause 5.12.2). -/
@[req "REQ-29571-5.12.2-002"]
def aiotAreaCodeValue (s : AiotAreaCode) : Nat := hexStringValue s

#guard mbsFsaIdValue "00012A" == 298
#guard aiotAreaCodeValue "A00000" == 10485760

end FiveGLean.TS29571
