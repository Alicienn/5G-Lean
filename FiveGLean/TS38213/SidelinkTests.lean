/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.SidelinkSync
import FiveGLean.TS38213.SidelinkPower
import FiveGLean.TS38213.SidelinkPriority
import FiveGLean.TS38213.SidelinkPsfch
import FiveGLean.TS38213.SidelinkReport
import FiveGLean.TS38213.SidelinkCodebook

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

namespace FiveGLean.TS38213.Sidelink

#guard slHigher (.other false) 3 5 none
#guard slHigher (.other true) 3 5 none = false
#guard slHigher (.other true) 3 5 (some 4)
#guard slHigher (.slHarqPucch 2) 3 9 none = false
#guard slPerformed (fun (s u : Nat) => decide (s < u)) [1, 5] [2, 3]
#guard ulPerformed (fun (s u : Nat) => decide (s < u)) [5] [2, 9]
#guard reducePair 100 80 60 true = (40, 60)
#guard reducePair 100 80 60 false = (80, 20)
#guard reduceCarriers 100 [60, 60, 60] = [60, 40, 0]
#guard transmitPsfch [⟨true, 2⟩] [⟨true, 3⟩]
#guard transmitPsfch [⟨false, 1⟩] [⟨true, 3⟩] = false
#guard psfchOrder [⟨false, 1⟩, ⟨true, 3⟩, ⟨true, 2⟩] = [⟨true, 2⟩, ⟨true, 3⟩, ⟨false, 1⟩]
#guard psfchPriority [4, 2, 7] = some 2

#guard psfchSlot 4 2 3 = some 8
#guard psfchSlot 0 2 3 = none
#guard firstPrb 1 2 4 5 = 45
#guard resourceIndex 250 7 60 = 17
#guard prbAndPair 17 10 = (7, 1)
#guard m0 3 2 = some 4
#guard m0 2 2 = none
#guard mCsNackOnly true = none
#guard conflictTargets 3 1 = [2]
#guard conflictByDelta (-70) (-80) 3

end FiveGLean.TS38213.Sidelink

namespace FiveGLean.TS38213.Sidelink

#guard unicastReport [some false, some true] = true
#guard unicastReport [some true, none] = true
#guard unicastReport [some false, none] = false
#guard groupReport [[some true], [none, some true]] = true
#guard groupReport [[some true], [some false]] = false
#guard nackOnlyReport [none] = true
#guard nackOnlyReport [some false] = false
#guard reportPriority true 3 [2, 6, 4] = 6
#guard prepN 1 3 = some 18
#guard tPrep 0 0 = some (15 * 2192 * 64)
#guard pscchStart (some 3) (some 7) 0 true false = 8
#guard pscchStart (some 3) (some 7) 0 true true = 4
#guard indicatedSlots [4, 10, 36, 40] 3 = [4, 10]

end FiveGLean.TS38213.Sidelink

namespace FiveGLean.TS38213.Sidelink

#guard mA 8 0 0 2 (fun _ => true) [1, 2] = 4
#guard mA 8 1 0 1 (fun _ => true) [1, 2] = 1
#guard mA 8 0 1 1 (fun _ => true) [2] = 2
#guard semiStaticBits 3 (fun j => if j = 1 then some true else none) = [false, true, false]
#guard puschCodebook (vSaiSemiStatic false) false = false
#guard saiValue 5 = 1
#guard (slRun [(0, true), (1, true), (0, false)]).positions = [(0, true), (1, true), (4, false)]
#guard slSize (slRun [(0, true), (1, true), (0, false)]) true = 6
#guard puschAdjust 0 3 2 = (1, 2)
#guard puschSkips 4 false false
#guard slNHarq 3 2 [1, 1] 1 = 4
#guard earliestLteStart 1000 10 5 1 = 5995

end FiveGLean.TS38213.Sidelink
