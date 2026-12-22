/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38413.General.Layout
import FiveGLean.TS38413.General.Layouts
import FiveGLean.TS38413.General.Semantics
import FiveGLean.TS38413.General.Values
import FiveGLean.TS38413.General.Rules
import FiveGLean.TS38413.General.Syntax
import FiveGLean.TS38413.General.Clause8
import FiveGLean.TS38413.General.Theorems
import FiveGLean.TS38413.General.Descriptive
import FiveGLean.TS38413.General.Tests

/-!
# TS 38.413 clauses 4, 6 and 9: general rules, IE semantics, transfer syntax

Umbrella of the `General` group: how the procedure text is read (4.1), the services of the
signalling transport (6), the tabular format (9.0 to 9.1), the presence, range and semantic
constraints of the IEs of 9.2 and 9.3, the construction rules and the transfer syntax (9.4, 9.5),
the minimum content of an error report (10.1) and six remaining sentences of clause 8. See
`FiveGLean/TS38413/General/Waivers.md` for the sentences that are not formalized.
-/
