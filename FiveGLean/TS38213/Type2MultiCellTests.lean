/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.Type2MultiCell

/-!
# Tests for the DCI format 1_3 sub-codebook
-/

namespace FiveGLean.TS38213.Type2Mc

private def c1 : McCell := ⟨false, false, [true]⟩
private def c2 : McCell := ⟨false, true, [true, false]⟩
private def cBwp : McCell := ⟨true, true, [true, true]⟩

#guard cellBits false c1 = [true]
#guard cellBits false c2 = [true, false]
#guard cellBits true c2 = [false]
#guard cellBits false cBwp = [false, false]
#guard block 4 false [c1, c2] = [true, true, false, false]
#guard block 3 true [c1, c2] = [true, false, false]
#guard width true [[1, 2], [2, 2, 1]] = 3
#guard width false [[1, 2], [2, 2, 1]] = 5
-- Two DCI formats in a row with counter DAI 1 and 2 (fields 0 and 1).
#guard (run 2 4 [detection 0 none 2 true [c1], detection 1 none 2 true [c1, c2]]).positions
  = [(0, true), (1, false), (2, true), (3, false)]
#guard inSecond 1 false = false
#guard inSecond 2 false = true
#guard inSecond 1 true = true

end FiveGLean.TS38213.Type2Mc
