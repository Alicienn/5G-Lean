/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.EsmBitRates
import FiveGLean.TS24301.EsmInformationElements

/-!
Executable tests for the coding rules of clause 9.9.4.
-/

namespace FiveGLean.TS24301

open BitRate EsmIe

#guard baseRate (encodeBase 8640) = some 8640
#guard baseRate (encodeBase 64) = some 64
#guard encodeRate 8641 = { base := 254, ext := 1 }
#guard extRate (encodeRate 16000).ext = 16000
#guard extRate (encodeRate 256000).ext = 256000
#guard ext2Rate (encodeRate 10000000).ext2 = 10000000
#guard (encodeRate 20000000).extendedIe
#guard (encodeAmbr 1000000).ext2 = 3
#guard extRate (encodeAmbr 1000000).ext + 3 * 256000 = 1000000
#guard ambrUnit 3 * 2 = 8000
#guard qosUnit 21 = 256000000000000
#guard extendedQos 4 1000 = some 16000000
#guard extendedQos 3 1 = none
#guard causeAtUe 200 = 34
#guard causeAtNetwork 200 = 111
#guard supportedProfiles 0 = [0]
#guard supportedProfiles 5 = [0, 2, 4]
#guard validIdentifiers .other [1, 2] [2]
#guard !validIdentifiers .createNewTft [] [1]

end FiveGLean.TS24301
