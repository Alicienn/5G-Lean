/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.214 tables 5.1.3.1-1..4, 6.1.4.1-1..2 and 5.1.3.2-1

MCS index tables (modulation order and target code rate) and the transport
block size table for small `N_info`. Rates are stored scaled by 2048 because
some entries of the 1024QAM table and the low spectral efficiency table are
multiples of 0.5 in units of 1/1024.
-/

namespace FiveGLean.TS38214

/-- Table 5.1.3.1-1: MCS index table 1 for PDSCH (64QAM). Entries `(Q_m, R x 2048)`; `R x 2048 = 0` marks a reserved row (retransmission only). -/
def pdschMcs1 : List (Nat × Nat) :=
  [(2, 240), (2, 314), (2, 386), (2, 502), (2, 616), (2, 758), (2, 898), (2, 1052), (2, 1204), (2, 1358), (4, 680), (4, 756), (4, 868), (4, 980), (4, 1106), (4, 1232), (4, 1316), (6, 876), (6, 932), (6, 1034), (6, 1134), (6, 1232), (6, 1332), (6, 1438), (6, 1544), (6, 1644), (6, 1746), (6, 1820), (6, 1896), (2, 0), (4, 0), (6, 0)]

/-- Table 5.1.3.1-2: MCS index table 2 for PDSCH (256QAM). Entries `(Q_m, R x 2048)`; `R x 2048 = 0` marks a reserved row (retransmission only). -/
def pdschMcs2 : List (Nat × Nat) :=
  [(2, 240), (2, 386), (2, 616), (2, 898), (2, 1204), (4, 756), (4, 868), (4, 980), (4, 1106), (4, 1232), (4, 1316), (6, 932), (6, 1034), (6, 1134), (6, 1232), (6, 1332), (6, 1438), (6, 1544), (6, 1644), (6, 1746), (8, 1365), (8, 1422), (8, 1508), (8, 1594), (8, 1682), (8, 1770), (8, 1833), (8, 1896), (2, 0), (4, 0), (6, 0), (8, 0)]

/-- Table 5.1.3.1-3: MCS index table 3 for PDSCH (64QAM low spectral efficiency). Entries `(Q_m, R x 2048)`; `R x 2048 = 0` marks a reserved row (retransmission only). -/
def pdschMcs3 : List (Nat × Nat) :=
  [(2, 60), (2, 80), (2, 100), (2, 128), (2, 156), (2, 198), (2, 240), (2, 314), (2, 386), (2, 502), (2, 616), (2, 758), (2, 898), (2, 1052), (2, 1204), (4, 680), (4, 756), (4, 868), (4, 980), (4, 1106), (4, 1232), (6, 876), (6, 932), (6, 1034), (6, 1134), (6, 1232), (6, 1332), (6, 1438), (6, 1544), (2, 0), (4, 0), (6, 0)]

/-- Table 5.1.3.1-4: MCS index table 4 for PDSCH (1024QAM). Entries `(Q_m, R x 2048)`; `R x 2048 = 0` marks a reserved row (retransmission only). -/
def pdschMcs4 : List (Nat × Nat) :=
  [(2, 240), (2, 386), (2, 898), (4, 756), (4, 980), (4, 1232), (6, 932), (6, 1034), (6, 1134), (6, 1232), (6, 1332), (6, 1438), (6, 1544), (6, 1644), (6, 1746), (8, 1365), (8, 1422), (8, 1508), (8, 1594), (8, 1682), (8, 1770), (8, 1833), (8, 1896), (10, 1611), (10, 1706), (10, 1801), (10, 1896), (2, 0), (4, 0), (6, 0), (8, 0), (10, 0)]

/-- Table 6.1.4.1-1: MCS index table for PUSCH with transform precoding and 64QAM. Entries `(Q_m, R x 2048)`; `R x 2048 = 0` marks a reserved row (retransmission only), `Q_m = 0` stands for the value `q` (transform precoding tables) and the rate in such a row is the numerator of `N / q` (also scaled by 2048). -/
def puschTpMcs1 : List (Nat × Nat) :=
  [(0, 480), (0, 628), (2, 386), (2, 502), (2, 616), (2, 758), (2, 898), (2, 1052), (2, 1204), (2, 1358), (4, 680), (4, 756), (4, 868), (4, 980), (4, 1106), (4, 1232), (4, 1316), (6, 932), (6, 1034), (6, 1134), (6, 1232), (6, 1332), (6, 1438), (6, 1544), (6, 1644), (6, 1746), (6, 1820), (6, 1896), (0, 0), (2, 0), (4, 0), (6, 0)]

/-- Table 6.1.4.1-2: MCS index table 2 for PUSCH with transform precoding and 64QAM. Entries `(Q_m, R x 2048)`; `R x 2048 = 0` marks a reserved row (retransmission only), `Q_m = 0` stands for the value `q` (transform precoding tables) and the rate in such a row is the numerator of `N / q` (also scaled by 2048). -/
def puschTpMcs2 : List (Nat × Nat) :=
  [(0, 120), (0, 160), (0, 200), (0, 256), (0, 312), (0, 396), (2, 240), (2, 314), (2, 386), (2, 502), (2, 616), (2, 758), (2, 898), (2, 1052), (2, 1204), (2, 1358), (4, 756), (4, 868), (4, 980), (4, 1106), (4, 1232), (4, 1316), (4, 1398), (4, 1544), (6, 1134), (6, 1232), (6, 1332), (6, 1544), (0, 0), (2, 0), (4, 0), (6, 0)]

/-- Table 5.1.3.2-1: TBS for `N_info ≤ 3824` (indices 1 to 93). -/
def tbsTable : List Nat :=
  [24, 32, 40, 48, 56, 64, 72, 80, 88, 96, 104, 112, 120, 128, 136, 144, 152, 160, 168, 176, 184, 192, 208, 224, 240, 256, 272, 288, 304, 320, 336, 352, 368, 384, 408, 432, 456, 480, 504, 528, 552, 576, 608, 640, 672, 704, 736, 768, 808, 848, 888, 928, 984, 1032, 1064, 1128, 1160, 1192, 1224, 1256, 1288, 1320, 1352, 1416, 1480, 1544, 1608, 1672, 1736, 1800, 1864, 1928, 2024, 2088, 2152, 2216, 2280, 2408, 2472, 2536, 2600, 2664, 2728, 2792, 2856, 2976, 3104, 3240, 3368, 3496, 3624, 3752, 3824]

end FiveGLean.TS38214
