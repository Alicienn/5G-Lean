/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.Type1Occasions

/-!
# Tests for the occasion assignment of the Type-1 codebook
-/

namespace FiveGLean.TS38213.Type1Occ

#guard assign 3 0 [⟨0, ⟨2, 4⟩⟩, ⟨1, ⟨3, 2⟩⟩, ⟨2, ⟨8, 4⟩⟩] = [(0, 0), (1, 0), (2, 1)]
#guard slotAssign false 5 [⟨0, ⟨2, 4⟩⟩, ⟨2, ⟨8, 4⟩⟩] = [(0, 5), (2, 5)]
#guard allOccasions true 0 [[⟨0, ⟨0, 4⟩⟩, ⟨1, ⟨6, 2⟩⟩], [⟨0, ⟨0, 4⟩⟩]]
  = [[(0, 0), (1, 1)], [(0, 2)]]
#guard visitOrder [2, 1] = [(0, 0), (0, 1), (1, 0)]
#guard pruneUl false (fun r => r.index == 0) (fun _ => false) [⟨0, ⟨0, 4⟩⟩, ⟨1, ⟨6, 2⟩⟩]
  = [⟨1, ⟨6, 2⟩⟩]
#guard pruneUl true (fun r => r.index == 0) (fun _ => true) [⟨0, ⟨0, 4⟩⟩, ⟨1, ⟨6, 2⟩⟩]
  = [⟨1, ⟨6, 2⟩⟩]
#guard skippedForBwpChange 8 8 3 4

end FiveGLean.TS38213.Type1Occ
