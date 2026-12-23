/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Witness
import FiveGLean.TS33220.Bootstrap

/-!
# Witness of the GBA bootstrapping theorem

A Digest that returns the password, and the vector it accepts.
-/

namespace FiveGLean.Witnesses.Gba

open FiveGLean.TS33220

/-- An authentication vector. -/
def av : Av := { rand := [1], autn := [2], xres := [3, 4], ck := [5], ik := [6] }

witness no_session_without_aka :=
  ⟨fun p _ => p, { name := "bsf.example" }, av, [], av.xres, fun _ => rfl, 0, 10, {}, .gbaMe,
    false, _, rfl⟩

end FiveGLean.Witnesses.Gba
