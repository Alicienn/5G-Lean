/-!
Demo executable. It deliberately imports nothing from the library: linking a
module that imports Mathlib into an executable would compile Mathlib natively.
-/

def main : IO Unit :=
  IO.println "FiveGLean: formalization of the 3GPP 5G system (Release 19)"
