/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.SidelinkSync
import FiveGLean.TS38213.SidelinkPower

/-!
# Tests for the sidelink procedures of clauses 16 to 16.2
-/

namespace FiveGLean.TS38213.Sidelink

open FiveGLean.TS38213

#guard interlacedSubchannels 10 2 = 5
#guard slSymbolAllowed 2 5 6
#guard slSymbolAllowed 2 5 7 = false
#guard ssbFreqKHz 1000 2 4 1 = 1000 + 2 * 15 * 12 * 15 * 2
#guard periodSlots16 3 4 9 = [4, 14, 24]
#guard extraSlot 4 9 1 1 0 = 16
#guard uSl 2 7 1 14 0 = 4 + 1
#guard uSl 2 7 1 14 14 = 4 + 1 + 1
#guard uSlTwo 3 5 2 4 = 2 * 3 + 1
#guard lsb7 5 = [false, false, false, false, true, false, true]
#guard psbchBits true false [] 0 = List.replicate 12 true
#guard keepNr 1 3

#guard ssbPower 23000 none none 1 none 0 = 23000
#guard ssbPower 23000 (some 3000) (some (-80000)) 1 (some 0) 100000 = -80000 + bwTerm 1 11
#guard relParam (some 1) (some 2) false = some 2
#guard relParam (some 1) (some 2) true = some 1
#guard slPower 23000 (some 10000) 15000 20000 = 10000
#guard pSl 23000 15000 (some 0) false (some 100000) 1 20 none = 15000
#guard slPathLoss 18000 (-90000) = 108000
#guard nOneK [2, 0, 3] 1 = 2
#guard nOneK [] 0 = 1
#guard bestK 10000 23000 [4, 4] = 2
#guard bestK 20000 23000 [4, 4] = 0
#guard psfchPower 20000 23000 false 4 = 23000 - tenLog10 4

end FiveGLean.TS38213.Sidelink
