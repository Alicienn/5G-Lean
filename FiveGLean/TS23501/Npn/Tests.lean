/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.Npn.VnGroup

/-!
# TS 23.501 NPN: test vectors
-/

namespace FiveGLean.TS23501.Npn

private def cagCell : Cell := ⟨true, [7, 9], []⟩
private def openCell : Cell := ⟨false, [], []⟩
private def info : CagInfo := ⟨some [⟨9, some [(10, 20)]⟩], true⟩

example : accessAllowed info cagCell 15 = true := by decide
example : accessAllowed info cagCell 25 = false := by decide
example : accessAllowed info openCell 15 = false := by decide
example : ranAllows none openCell 0 = true := by decide
example : rejectUnsubscribed .selfAssigned = .temporary := by decide
example : (select { userPreferred := [5] }
    [⟨4, true, false, true, []⟩, ⟨5, true, false, false, []⟩]).map (·.snpn) = some 4 := by decide
example : (select { userPreferred := [5] }
    [⟨4, false, true, true, []⟩, ⟨5, true, false, false, []⟩]).map (·.snpn) = some 5 := by decide

end FiveGLean.TS23501.Npn
