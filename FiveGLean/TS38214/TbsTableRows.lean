/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38214.McsTables

/-!
# TS 38.214 Table 5.1.3.2-1 checked row by row

Each theorem repeats some rows of the table as printed, `(index, TBS)` pairs, and checks that
`tbsTable` agrees with them.
-/

namespace FiveGLean.TS38214.TbsTableRows

/-- The listed `(index, TBS)` cells agree with `tbsTable`, indices counting from 1. -/
def agrees (cells : List (Nat × Nat)) : Bool :=
  cells.all fun c => tbsTable[c.1 - 1]? == some c.2

@[req "REQ-38214-5.1.3.2-033" "REQ-38214-5.1.3.2-034"
  "REQ-38214-5.1.3.2-035" "REQ-38214-5.1.3.2-036"]
theorem rows_1_4 : agrees
    [(1, 24), (31, 336), (61, 1288), (91, 3624),
     (2, 32), (32, 352), (62, 1320), (92, 3752),
     (3, 40), (33, 368), (63, 1352), (93, 3824),
     (4, 48), (34, 384), (64, 1416)] := by decide

@[req "REQ-38214-5.1.3.2-037" "REQ-38214-5.1.3.2-038"
  "REQ-38214-5.1.3.2-039" "REQ-38214-5.1.3.2-040"]
theorem rows_5_8 : agrees
    [(5, 56), (35, 408), (65, 1480),
     (6, 64), (36, 432), (66, 1544),
     (7, 72), (37, 456), (67, 1608),
     (8, 80), (38, 480), (68, 1672)] := by decide

@[req "REQ-38214-5.1.3.2-041" "REQ-38214-5.1.3.2-042"
  "REQ-38214-5.1.3.2-043" "REQ-38214-5.1.3.2-044"]
theorem rows_9_12 : agrees
    [(9, 88), (39, 504), (69, 1736),
     (10, 96), (40, 528), (70, 1800),
     (11, 104), (41, 552), (71, 1864),
     (12, 112), (42, 576), (72, 1928)] := by decide

@[req "REQ-38214-5.1.3.2-045" "REQ-38214-5.1.3.2-046"
  "REQ-38214-5.1.3.2-047" "REQ-38214-5.1.3.2-048"]
theorem rows_13_16 : agrees
    [(13, 120), (43, 608), (73, 2024),
     (14, 128), (44, 640), (74, 2088),
     (15, 136), (45, 672), (75, 2152),
     (16, 144), (46, 704), (76, 2216)] := by decide

@[req "REQ-38214-5.1.3.2-049" "REQ-38214-5.1.3.2-050"
  "REQ-38214-5.1.3.2-051" "REQ-38214-5.1.3.2-052"]
theorem rows_17_20 : agrees
    [(17, 152), (47, 736), (77, 2280),
     (18, 160), (48, 768), (78, 2408),
     (19, 168), (49, 808), (79, 2472),
     (20, 176), (50, 848), (80, 2536)] := by decide

@[req "REQ-38214-5.1.3.2-053" "REQ-38214-5.1.3.2-054"
  "REQ-38214-5.1.3.2-055" "REQ-38214-5.1.3.2-056"]
theorem rows_21_24 : agrees
    [(21, 184), (51, 888), (81, 2600),
     (22, 192), (52, 928), (82, 2664),
     (23, 208), (53, 984), (83, 2728),
     (24, 224), (54, 1032), (84, 2792)] := by decide

@[req "REQ-38214-5.1.3.2-057" "REQ-38214-5.1.3.2-058"
  "REQ-38214-5.1.3.2-059" "REQ-38214-5.1.3.2-060"]
theorem rows_25_28 : agrees
    [(25, 240), (55, 1064), (85, 2856),
     (26, 256), (56, 1128), (86, 2976),
     (27, 272), (57, 1160), (87, 3104),
     (28, 288), (58, 1192), (88, 3240)] := by decide

@[req "REQ-38214-5.1.3.2-061" "REQ-38214-5.1.3.2-062"]
theorem rows_29_30 : agrees
    [(29, 304), (59, 1224), (89, 3368),
     (30, 320), (60, 1256), (90, 3496)] := by decide

/-- The table has 93 entries, so the rows above cover it completely. -/
theorem tbsTable_length : tbsTable.length = 93 := by decide

end FiveGLean.TS38214.TbsTableRows
