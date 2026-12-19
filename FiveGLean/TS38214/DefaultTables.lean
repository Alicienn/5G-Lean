/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.214 default time domain resource allocation tables

Tables 5.1.2.1.1-2 to 5.1.2.1.1-5 (PDSCH) and 6.1.2.1.1-2, 6.1.2.1.1-3 (PUSCH).
Reserved rows are omitted. A DL row that applies to both values of
`dmrs-TypeA-Position` lists `[2, 3]`.
-/

namespace FiveGLean.TS38214

/-- PDSCH or PUSCH mapping type. -/
inductive MappingType where
  | typeA
  | typeB
  deriving DecidableEq, Repr

/-- A row of a default PDSCH time domain allocation table. -/
structure TdRow where
  /-- Row index (1 based). -/
  row : Nat
  /-- Values of `dmrs-TypeA-Position` for which the row applies. -/
  dmrsPos : List Nat
  mapping : MappingType
  /-- Slot offset `K₀`. -/
  k0 : Nat
  /-- Start symbol `S` and length `L`. -/
  s : Nat
  l : Nat
  deriving DecidableEq, Repr

/-- A row of a default PUSCH time domain allocation table. -/
structure UlTdRow where
  row : Nat
  mapping : MappingType
  /-- Offset added to `j` to obtain `K₂`. -/
  k2Off : Nat
  s : Nat
  l : Nat
  deriving DecidableEq, Repr

/-- Table 5.1.2.1.1-2: default PDSCH time domain allocation A, normal CP. -/
def pdschDefaultA : List TdRow :=
  [⟨1, [2], .typeA, 0, 2, 12⟩,
   ⟨1, [3], .typeA, 0, 3, 11⟩,
   ⟨2, [2], .typeA, 0, 2, 10⟩,
   ⟨2, [3], .typeA, 0, 3, 9⟩,
   ⟨3, [2], .typeA, 0, 2, 9⟩,
   ⟨3, [3], .typeA, 0, 3, 8⟩,
   ⟨4, [2], .typeA, 0, 2, 7⟩,
   ⟨4, [3], .typeA, 0, 3, 6⟩,
   ⟨5, [2], .typeA, 0, 2, 5⟩,
   ⟨5, [3], .typeA, 0, 3, 4⟩,
   ⟨6, [2], .typeB, 0, 9, 4⟩,
   ⟨6, [3], .typeB, 0, 10, 4⟩,
   ⟨7, [2], .typeB, 0, 4, 4⟩,
   ⟨7, [3], .typeB, 0, 6, 4⟩,
   ⟨8, [2, 3], .typeB, 0, 5, 7⟩,
   ⟨9, [2, 3], .typeB, 0, 5, 2⟩,
   ⟨10, [2, 3], .typeB, 0, 9, 2⟩,
   ⟨11, [2, 3], .typeB, 0, 12, 2⟩,
   ⟨12, [2, 3], .typeA, 0, 1, 13⟩,
   ⟨13, [2, 3], .typeA, 0, 1, 6⟩,
   ⟨14, [2, 3], .typeA, 0, 2, 4⟩,
   ⟨15, [2, 3], .typeB, 0, 4, 7⟩,
   ⟨16, [2, 3], .typeB, 0, 8, 4⟩]

/-- Table 5.1.2.1.1-3: default PDSCH time domain allocation A, extended CP. -/
def pdschDefaultAExt : List TdRow :=
  [⟨1, [2], .typeA, 0, 2, 6⟩,
   ⟨1, [3], .typeA, 0, 3, 5⟩,
   ⟨2, [2], .typeA, 0, 2, 10⟩,
   ⟨2, [3], .typeA, 0, 3, 9⟩,
   ⟨3, [2], .typeA, 0, 2, 9⟩,
   ⟨3, [3], .typeA, 0, 3, 8⟩,
   ⟨4, [2], .typeA, 0, 2, 7⟩,
   ⟨4, [3], .typeA, 0, 3, 6⟩,
   ⟨5, [2], .typeA, 0, 2, 5⟩,
   ⟨5, [3], .typeA, 0, 3, 4⟩,
   ⟨6, [2], .typeB, 0, 6, 4⟩,
   ⟨6, [3], .typeB, 0, 8, 2⟩,
   ⟨7, [2], .typeB, 0, 4, 4⟩,
   ⟨7, [3], .typeB, 0, 6, 4⟩,
   ⟨8, [2, 3], .typeB, 0, 5, 6⟩,
   ⟨9, [2, 3], .typeB, 0, 5, 2⟩,
   ⟨10, [2, 3], .typeB, 0, 9, 2⟩,
   ⟨11, [2, 3], .typeB, 0, 10, 2⟩,
   ⟨12, [2, 3], .typeA, 0, 1, 11⟩,
   ⟨13, [2, 3], .typeA, 0, 1, 6⟩,
   ⟨14, [2, 3], .typeA, 0, 2, 4⟩,
   ⟨15, [2, 3], .typeB, 0, 4, 6⟩,
   ⟨16, [2, 3], .typeB, 0, 8, 4⟩]

/-- Table 5.1.2.1.1-4: default PDSCH time domain allocation B (row 16 is reserved and omitted). -/
def pdschDefaultB : List TdRow :=
  [⟨1, [2, 3], .typeB, 0, 2, 2⟩,
   ⟨2, [2, 3], .typeB, 0, 4, 2⟩,
   ⟨3, [2, 3], .typeB, 0, 6, 2⟩,
   ⟨4, [2, 3], .typeB, 0, 8, 2⟩,
   ⟨5, [2, 3], .typeB, 0, 10, 2⟩,
   ⟨6, [2, 3], .typeB, 1, 2, 2⟩,
   ⟨7, [2, 3], .typeB, 1, 4, 2⟩,
   ⟨8, [2, 3], .typeB, 0, 2, 4⟩,
   ⟨9, [2, 3], .typeB, 0, 4, 4⟩,
   ⟨10, [2, 3], .typeB, 0, 6, 4⟩,
   ⟨11, [2, 3], .typeB, 0, 8, 4⟩,
   ⟨12, [2, 3], .typeB, 0, 10, 4⟩,
   ⟨13, [2, 3], .typeB, 0, 2, 7⟩,
   ⟨14, [2], .typeA, 0, 2, 12⟩,
   ⟨14, [3], .typeA, 0, 3, 11⟩,
   ⟨15, [2, 3], .typeB, 1, 2, 4⟩]

/-- Table 5.1.2.1.1-5: default PDSCH time domain allocation C. -/
def pdschDefaultC : List TdRow :=
  [⟨1, [2, 3], .typeB, 0, 2, 2⟩,
   ⟨2, [2, 3], .typeB, 0, 4, 2⟩,
   ⟨3, [2, 3], .typeB, 0, 6, 2⟩,
   ⟨4, [2, 3], .typeB, 0, 8, 2⟩,
   ⟨5, [2, 3], .typeB, 0, 10, 2⟩,
   ⟨6, [2, 3], .typeB, 0, 11, 2⟩,
   ⟨8, [2, 3], .typeB, 0, 2, 4⟩,
   ⟨9, [2, 3], .typeB, 0, 4, 4⟩,
   ⟨10, [2, 3], .typeB, 0, 6, 4⟩,
   ⟨11, [2, 3], .typeB, 0, 8, 4⟩,
   ⟨12, [2, 3], .typeB, 0, 10, 4⟩,
   ⟨13, [2, 3], .typeB, 0, 2, 7⟩,
   ⟨14, [2], .typeA, 0, 2, 12⟩,
   ⟨14, [3], .typeA, 0, 3, 11⟩,
   ⟨15, [2, 3], .typeA, 0, 0, 6⟩,
   ⟨16, [2, 3], .typeA, 0, 2, 6⟩]

/-- Table 6.1.2.1.1-2: default PUSCH time domain allocation A, normal CP. `k2Off` is the offset added to `j`. -/
def puschDefaultA : List UlTdRow :=
  [⟨1, .typeA, 0, 0, 14⟩,
   ⟨2, .typeA, 0, 0, 12⟩,
   ⟨3, .typeA, 0, 0, 10⟩,
   ⟨4, .typeB, 0, 2, 10⟩,
   ⟨5, .typeB, 0, 4, 10⟩,
   ⟨6, .typeB, 0, 4, 8⟩,
   ⟨7, .typeB, 0, 4, 6⟩,
   ⟨8, .typeA, 1, 0, 14⟩,
   ⟨9, .typeA, 1, 0, 12⟩,
   ⟨10, .typeA, 1, 0, 10⟩,
   ⟨11, .typeA, 2, 0, 14⟩,
   ⟨12, .typeA, 2, 0, 12⟩,
   ⟨13, .typeA, 2, 0, 10⟩,
   ⟨14, .typeB, 0, 8, 6⟩,
   ⟨15, .typeA, 3, 0, 14⟩,
   ⟨16, .typeA, 3, 0, 10⟩]

/-- Table 6.1.2.1.1-3: default PUSCH time domain allocation A, extended CP. `k2Off` is the offset added to `j`. -/
def puschDefaultAExt : List UlTdRow :=
  [⟨1, .typeA, 0, 0, 8⟩,
   ⟨2, .typeA, 0, 0, 12⟩,
   ⟨3, .typeA, 0, 0, 10⟩,
   ⟨4, .typeB, 0, 2, 10⟩,
   ⟨5, .typeB, 0, 4, 4⟩,
   ⟨6, .typeB, 0, 4, 8⟩,
   ⟨7, .typeB, 0, 4, 6⟩,
   ⟨8, .typeA, 1, 0, 8⟩,
   ⟨9, .typeA, 1, 0, 12⟩,
   ⟨10, .typeA, 1, 0, 10⟩,
   ⟨11, .typeA, 2, 0, 6⟩,
   ⟨12, .typeA, 2, 0, 12⟩,
   ⟨13, .typeA, 2, 0, 10⟩,
   ⟨14, .typeB, 0, 8, 4⟩,
   ⟨15, .typeA, 3, 0, 8⟩,
   ⟨16, .typeA, 3, 0, 10⟩]

end FiveGLean.TS38214
