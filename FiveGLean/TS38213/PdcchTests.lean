/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.PdcchValidation
import FiveGLean.TS38213.PdcchMonitoring

/-! Worked examples of the clause 10 activation and monitoring rules of TS 38.213. -/

namespace FiveGLean.TS38213

open Validation Monitoring

/-! ### Activation PDCCH validation -/

private def act : ActivationDci :=
  { csRnti := true, ndi := false, harqProcess := [false, false, false, false],
    rv := [false, false] }

private def rel : ActivationDci := { act with mcs := [true, true, true], fdra := [true, true] }

#guard validSingle .activation .type1 act == true
#guard validSingle .release .type1 rel == true
#guard validSingle .release .type0 rel == false
#guard validSingle .activation .type1 { act with ndi := true } == false
#guard validSingle .activation .type1 { act with harqProcess := [false, true] } == false
#guard validMultiple .activation .type1 { act with harqProcess := [false, true] } == true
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
