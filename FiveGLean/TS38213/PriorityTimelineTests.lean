/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.GroupRules
import FiveGLean.TS38213.PriorityTimeline

/-! # Tests of the clause 9 group and priority rules -/

namespace FiveGLean.TS38213.PriorityTimeline

#guard n2x2 true 1 = some 11
#guard n2x2 false 5 = some 288
#guard timelineMu [2, 1, 3] = 1
#guard startAllowed 10 40 30 = true
#guard cancels .srPucch .pusch = true
#guard cancels .cgPusch .pusch = false
#guard cancelsSameCell .spCsiPusch .cgPusch = true
#guard earliestRep [1, 1, 3] = some 2
#guard movedToPusch true ["harq", "csi", "sr"] = ["harq"]
#guard FiveGLean.TS38213.GroupRules.linkedOccasion ⟨4, 6⟩ ⟨2, 5⟩ = ⟨2, 6⟩
#guard FiveGLean.TS38213.GroupRules.codebookOf (some [3, 4]) 1 0 = 4

end FiveGLean.TS38213.PriorityTimeline
