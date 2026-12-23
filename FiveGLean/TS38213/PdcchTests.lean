/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.PdcchValidation
import FiveGLean.TS38213.PdcchMonitoring
import FiveGLean.TS38213.CoresetQcl
import FiveGLean.TS38213.PdcchLimits

/-! Worked examples of the clause 10 activation and monitoring rules of TS 38.213. -/

namespace FiveGLean.TS38213

open Validation Monitoring

/-! ### Activation PDCCH validation -/

private def act : ActivationDci :=
  { csRnti := true, ndi := false, harqProcess := [false, false, false, false],
    rv := [false, false] }

private def rel : ActivationDci := { act with mcs := [true, true, true], fdra := [true, true] }

#guard validSingle false .activation .type1 act == true
#guard validSingle false .release .type1 rel == true
#guard validSingle false .release .type0 rel == false
#guard validSingle true .release .type0 rel == true
#guard validSingle true .release .type2Mu1 rel == false
#guard validSingle false .activation .type1 { act with ndi := true } == false
#guard validSingle false .activation .type1 { act with harqProcess := [false, true] } == false
#guard validMultiple false .activation .type1 { act with harqProcess := [false, true] } == true
#guard released (some [[0, 2], [1]]) 0 == [0, 2]
#guard wakeUpReport none true == some true
#guard wakeUpReport none false == none
#guard applyPerCell [false, true] [.firstWithin, .dormant] == [.dormant, .firstWithin]

/-! ### Monitoring -/

#guard reception ⟨3, 4⟩ ⟨0, 7⟩ == ⟨0, 7⟩
#guard validSpans 4 3 [⟨0, 3⟩, ⟨4, 2⟩] == true
#guard validSpans 4 3 [⟨0, 3⟩, ⟨3, 2⟩] == false
#guard budgetUnit none 5 == .slotGroup
#guard capCells 2 3 2 none == 8
#guard indicationOk (.single .r15) (some 8) 0 4 4 == true
#guard indicationOk (.single .r16) none 2 1 1 == true

end FiveGLean.TS38213

namespace FiveGLean.TS38213

open CoresetQcl PdcchLimits

private def qs : Sources Nat :=
  { indicated := some 1, followUnified := false, first := some 2, second := some 3,
    macCe := some 4, ltmCandidate := none, lastRachSsb := some 5 }

#guard coreset0 false (some .both) qs == [2, 3]
#guard coreset0 true (some .both) qs == [4]
#guard coreset0 false none qs == [4]
#guard coreset0 false none { qs with followUnified := true } == [1]
#guard otherCoreset [7, 8] [] 9 == [9]
#guard otherCoreset [7] [] 9 == [7]
#guard activationSlot 10 1 0 == 17
#guard coresetsOk [⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩] == true
#guard coresetsOk [⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩] == false
#guard coresetsOk [⟨0, 0⟩, ⟨1, 1⟩, ⟨2, 0⟩, ⟨13, 1⟩] == true
#guard searchSpacesOk [⟨1, 0, 10, 2, 3⟩] == true
#guard searchSpacesOk [⟨40, 0, 10, 2, 3⟩] == false
#guard occasionsOk 2 [0, 2, 7] == true
#guard occasionsOk 2 [0, 1] == false
#guard sizeBudgetOk [(40, true), (41, true), (42, true), (43, false), (40, false)] == true
#guard sizeBudgetOk [(40, true), (41, true), (42, true), (43, true)] == false
#guard overCellsOk 4 64 64 == true
#guard bdFactor true (some 1) 2 false == 1

end FiveGLean.TS38213
