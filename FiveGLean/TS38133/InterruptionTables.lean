/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.133 clause 8.2: interruption length tables

Lengths are in slots of the victim cell, indexed by its numerology `µ` (0, 1, 2, 3, 5, 6).
`none` means that the table has no entry. The requirement sentences that cite these tables are
linked in `FiveGLean.TS38133.Interruptions`.
-/

namespace FiveGLean.TS38133.InterruptionTables

/-- Looks up the entry of numerology `mu` in a list of `(µ, length)` rows. -/
def row (t : List (Nat × Nat)) (mu : Nat) : Option Nat := t.lookup mu

/-! ## DRX transitions -/

/-- Tables 8.2.1.2.1-1 and 8.2.3.2.1-1; table 8.2.4.2.6-1 adds `µ = 5, 6`. -/
def drxTransition (async : Bool) (mu : Nat) : Option Nat :=
  row (if async then [(0, 2), (1, 2), (2, 3), (3, 5), (5, 17), (6, 33)]
    else [(0, 1), (1, 1), (2, 3), (3, 5), (5, 17), (6, 33)]) mu

/-- Tables 8.2.1.2.7-1, 8.2.1.2.11-1, 8.2.2.2.5-1 and 8.2.2.2.8-1 (the last two up to
`µ = 6`). -/
def bwpOrParameterChange (mu : Nat) : Option Nat :=
  row [(0, 1), (1, 1), (2, 3), (3, 5), (5, 17), (6, 33)] mu

/-! ## Addition, release and activation of serving cells -/

/-- Tables 8.2.1.2.3-1 and 8.2.3.2.3-1, `X1`: E-UTRA aggressor, NR victim. -/
def eutraAddReleaseX1 (async : Bool) (mu : Nat) : Option Nat :=
  row (if async then [(0, 2), (1, 3), (2, 5), (3, 9)] else [(0, 1), (1, 2), (2, 5), (3, 9)]) mu

/-- Tables 8.2.1.2.3-1 and 8.2.3.2.3-1, `Y1`: no entry for 120 kHz. -/
def eutraAddReleaseY1 (async : Bool) (mu : Nat) : Option Nat :=
  row (if async then [(0, 2), (1, 3), (2, 5)] else [(0, 1), (1, 2), (2, 4)]) mu

/-- Table 8.2.1.2.3-2, `X1`, and its extension to `µ = 5, 6` in table 8.2.2.2.1-1.
`fr2Both` selects the row "both cells in FR2" at 60 kHz; `fr2Aggressor` the row "aggressor
cell in FR2" at 120 kHz. -/
def nrAddReleaseX1 (fr2Both fr2Aggressor : Bool) (mu : Nat) : Option Nat :=
  row [(0, 1), (1, 2), (2, if fr2Both then 4 else 5), (3, if fr2Aggressor then 8 else 9),
    (5, 33), (6, 65)] mu

/-- Table 8.2.1.2.3-2, `Y1`. -/
def nrAddReleaseY1 (mu : Nat) : Option Nat := row [(0, 1), (1, 2), (2, 4), (3, 8)] mu

/-- Table 8.2.2.2.2-1 (`X2`); tables 8.2.1.2.4-2 and 8.2.1.2.21-1 are its rows up to
`µ = 3`. -/
def scellActivationX2 (fr2Both fr2Aggressor : Bool) (mu : Nat) : Option Nat :=
  row [(0, 1), (1, 1), (2, if fr2Both then 2 else 3), (3, if fr2Aggressor then 4 else 5),
    (5, 17), (6, 33)] mu

/-- `Y2` of tables 8.2.1.2.4-2 and 8.2.1.2.21-1. -/
def scellActivationY2 (mu : Nat) : Option Nat := row [(0, 1), (1, 1), (2, 2), (3, 4)] mu

/-- Table 8.2.2.2.22-2: OD-SSB activation or deactivation, intra-band CA (`Y2`). -/
def odSsbIntraBandY2 (mu : Nat) : Option Nat :=
  row [(0, 1), (1, 1), (2, 2), (3, 4), (5, 16), (6, 32)] mu

/-- Tables 8.2.1.2.4-1, 8.2.1.2.5.2-1, 8.2.3.2.4-1 and 8.2.3.2.5-1: `X2`/`X3` for an E-UTRA
aggressor. -/
def eutraActivationX (async : Bool) (mu : Nat) : Option Nat :=
  row (if async then [(0, 2), (1, 2), (2, 3), (3, 5)] else [(0, 1), (1, 1), (2, 3), (3, 5)]) mu

/-- The `Y2`/`Y3` columns of the same tables: no entry for 120 kHz. -/
def eutraActivationY (async : Bool) (mu : Nat) : Option Nat :=
  row (if async then [(0, 2), (1, 2), (2, 3)] else [(0, 1), (1, 1), (2, 2)]) mu

/-! ## NR-DC -/

/-- Table 8.2.4.2.1-1: PSCell or SCell addition and release, inter-band. -/
def nrdcAddRelease (async fr2Both fr2Aggressor : Bool) (mu : Nat) : Option Nat :=
  if async then row [(0, 2), (1, 3), (2, 5), (3, 9), (5, 33), (6, 65)] mu
  else nrAddReleaseX1 fr2Both fr2Aggressor mu

/-- Tables 8.2.4.2.2-1 and 8.2.4.2.22-1: SCell activation and OD-SSB activation,
inter-band. -/
def nrdcActivation (async fr2Both fr2Aggressor : Bool) (mu : Nat) : Option Nat :=
  if async then row [(0, 2), (1, 2), (2, 3), (3, 5), (5, 17), (6, 33)] mu
  else scellActivationX2 fr2Both fr2Aggressor mu

/-! ## Uplink carrier reconfiguration and switching -/

/-- Table 8.2.2.2.4-1. -/
def ulCarrierReconfig (mu : Nat) : Option Nat :=
  row [(0, 1), (1, 2), (2, 4), (3, 8), (5, 32), (6, 64)] mu

/-- Table 8.2.3.2.6-1 (`X4`), NE-DC. -/
def nedcUlCarrierReconfig (async : Bool) (mu : Nat) : Option Nat :=
  row (if async then [(0, 2), (1, 3), (2, 5), (3, 9)] else [(0, 1), (1, 2), (2, 5), (3, 9)]) mu

/-- Table 8.2.1.2.13-1 (`X3`) and table 8.2.3.2.12-1: SRS carrier switching of an E-UTRA
cell. -/
def eutraSrsSwitch (mu : Nat) : Option Nat := row [(0, 2), (1, 3), (2, 5), (3, 9)] mu

/-- Switching time class of the SRS carrier switching tables. -/
inductive SrsTime | upTo200 | us300or500 | us900
  deriving DecidableEq, Repr

/-- Table 8.2.2.2.9-1: `X1` for an aggressor cell of 15 or 30 kHz. The entry for 1 ms slots
and 900 µs is 2 here, while tables 8.2.1.2.12-1 and 8.2.4.2.9-1 print 3. -/
def srsSwitchX1 (t : SrsTime) (aggr30 : Bool) (mu : Nat) : Option Nat :=
  match t with
  | .upTo200 => row (if aggr30 then [(0, 2), (1, 2), (2, 3), (3, 5), (5, 15), (6, 28)]
      else [(0, 2), (1, 3), (2, 4), (3, 7), (5, 22), (6, 42)]) mu
  | .us300or500 => row (if aggr30 then [(0, 2), (1, 3), (2, 4), (3, 7), (5, 24), (6, 47)]
      else [(0, 2), (1, 3), (2, 5), (3, 9), (5, 31), (6, 61)]) mu
  | .us900 => row (if aggr30 then [(0, 2), (1, 4), (2, 6), (3, 10), (5, 37), (6, 73)]
      else [(0, 2), (1, 4), (2, 7), (3, 12), (5, 44), (6, 87)]) mu

/-- Tables 8.2.1.2.12-1 and 8.2.4.2.9-1: as `srsSwitchX1` except 3 slots for 1 ms slots and
900 µs. -/
def srsSwitchX1Dc (t : SrsTime) (aggr30 : Bool) (mu : Nat) : Option Nat :=
  if t = .us900 ∧ mu = 0 then some 3 else srsSwitchX1 t aggr30 mu

/-- Tables 8.2.2.2.9-2, 8.2.1.2.12-2 and 8.2.3.2.11-2: `X2` for an aggressor cell of 60 kHz
and above, switching time at most 200 µs. `wide` selects 480 or 960 kHz, `aggr120`
120 kHz. -/
def srsSwitchX2 (aggr120 wide : Bool) (mu : Nat) : Option Nat :=
  row (if wide then [(0, 2), (1, 2), (2, 2), (3, 3), (5, 8), (6, 15)]
    else if aggr120 then [(0, 2), (1, 2), (2, 3), (3, 4), (5, 10), (6, 18)]
    else [(0, 2), (1, 2), (2, 3), (3, 4), (5, 11), (6, 21)]) mu

/-- Tables 8.2.1.2.14-1 and 8.2.2.2.10-1: downlink interruption in OFDM symbols at uplink Tx
switching, per switching period in µs. -/
def txSwitchSymbols (periodUs mu : Nat) : Option Nat :=
  if periodUs = 35 then row [(0, 2), (1, 3), (2, 4)] mu
  else if periodUs = 140 then row [(0, 3), (1, 6), (2, 10)] mu
  else if periodUs = 210 then row [(0, 4), (1, 7), (2, 14)] mu
  else none

/-! ## SRS antenna port switching -/

/-- Index of the aggressor subcarrier spacing 15, 30 or 60 kHz. -/
def pick (aggrKhz : Nat) (v : Nat × Nat × Nat) : Option Nat :=
  if aggrKhz = 15 then some v.1 else if aggrKhz = 30 then some v.2.1
  else if aggrKhz = 60 then some v.2.2 else none

/-- Table 8.2.1.2.18-1: symbols, one SRS symbol, synchronised cells. -/
def antennaSwitchSync (victimKhz aggrKhz : Nat) : Option Nat :=
  ([(15, (3, 2, 2)), (30, (4, 3, 3)), (60, (8, 6, 5)), (120, (14, 10, 8))].lookup
    victimKhz).bind (pick aggrKhz)

/-- Table 8.2.1.2.18-2: slots, one SRS symbol, asynchronous cells. -/
def antennaSwitchAsync (victimKhz aggrKhz : Nat) : Option Nat :=
  ([(15, (2, 2, 2)), (30, (2, 2, 2)), (60, (2, 2, 2)), (120, (2, 2, 2))].lookup
    victimKhz).bind (pick aggrKhz)

/-- Table 8.2.1.2.18-3: slots, all other SRS configurations. -/
def antennaSwitchOther (victimKhz aggrKhz : Nat) : Option Nat :=
  ([(15, (2, 2, 2)), (30, (2, 2, 2)), (60, (3, 2, 2)), (120, (5, 3, 3))].lookup
    victimKhz).bind (pick aggrKhz)

/-! ## CGI identification with autonomous gaps -/

/-- Table 8.2.1.2.16-1 (`µ` up to 3) and table 8.2.4.2.11-1: `(X1, Y1, Y2)`. -/
def cgiLengths (mu : Nat) : Option (Nat × Nat × Nat) :=
  [(0, (6, 7, 6)), (1, (12, 13, 10)), (2, (24, 25, 19)), (3, (48, 49, 37)),
    (5, (192, 193, 145)), (6, (384, 385, 289))].lookup mu

/-- Tables 8.2.1.2.17-1, 8.2.2.2.15-1, 8.2.3.2.15-1 and 8.2.4.2.12-1: minimum number of
ACK/NACKs sent during E-UTRA CGI identification. `tddFr2` selects TDD note 2. -/
def minAckNacks (tdd tddFr2 : Bool) (scsKhz : Nat) : Option Nat :=
  if !tdd then [(15, 84), (30, 193), (60, 402)].lookup scsKhz
  else if tddFr2 then [(60, 233), (120, 491)].lookup scsKhz
  else [(15, 28), (30, 81), (60, 159)].lookup scsKhz

/-! ## SFTD measurement -/

/-- Table 8.2.2.2.6-1: interrupted slots in permille, for a neighbour SMTC period in ms. -/
def sftdPermille (withRsrp : Bool) (smtcMs : Nat) : Option Nat :=
  (if withRsrp then [(5, 84), (10, 63), (20, 84), (40, 63), (80, 53), (160, 47)]
    else [(5, 114), (10, 86), (20, 79), (40, 68), (80, 63), (160, 60)]).lookup smtcMs

/-- Table 8.2.2.2.6-2: length of one SFTD interruption. -/
def sftdLength (mu : Nat) : Option Nat := row [(0, 1), (1, 2), (2, 4), (3, 8)] mu

/-! ## Measurements on deactivated carriers and LTM RACH -/

/-- Table 8.2.2.2.3-1: `X` and the part added to the SMTC duration in slots. -/
def intraBandSccMeasurement (mu : Nat) : Option (Nat × Nat) :=
  [(0, (1, 2)), (1, (1, 2)), (2, (2, 4)), (3, (4, 8)), (5, (16, 32)), (6, (32, 64))].lookup mu

/-- Table 8.2.2.2.20-1: PDCCH-ordered RACH on an LTM cell outside the active UL BWP. -/
def ltmRach (mu : Nat) : Option Nat := row [(0, 2), (1, 2), (2, 4), (3, 6)] mu

example : nrAddReleaseX1 false false 3 = some 9 := by decide
example : scellActivationX2 true true 2 = some 2 := by decide
example : drxTransition true 0 = some 2 := by decide
example : antennaSwitchSync 120 15 = some 14 := by decide

end FiveGLean.TS38133.InterruptionTables
