/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.101-2: common types

TS 38.101-2 specifies the radio of a UE in frequency range 2 (millimetre waves).
Every requirement is "over the air": it is stated on radiated quantities (EIRP,
total radiated power, equivalent isotropic sensitivity), not on a connector.

Levels in dBm and ratios in dB are exact integers in tenths (`Db`), so `22.4 dBm`
is `224`. No floating point is used anywhere.
-/

namespace FiveGLean.TS38101FR2

/-- `Db` is a level (dBm) or a ratio (dB) in tenths. -/
scoped notation "Db" => Int

/-- NR operating bands of FR2 (Table 5.2-1). -/
inductive Band
  | n257 | n258 | n259 | n260 | n261 | n262 | n263
  deriving DecidableEq, Repr, Inhabited

/-- All FR2 bands. -/
def Band.all : List Band := [.n257, .n258, .n259, .n260, .n261, .n262, .n263]

theorem Band.mem_all (b : Band) : b ∈ Band.all := by cases b <;> decide

/-- UE power classes of FR2 (Table 6.2.1.0-1): fixed wireless access (1 and 5),
vehicular (2), handheld (3), high power non-handheld (4), high speed train
roof-mounted (6) and RedCap (7). -/
inductive PowerClass
  | pc1 | pc2 | pc3 | pc4 | pc5 | pc6 | pc7
  deriving DecidableEq, Repr, Inhabited

/-- All FR2 power classes. -/
def PowerClass.all : List PowerClass := [.pc1, .pc2, .pc3, .pc4, .pc5, .pc6, .pc7]

theorem PowerClass.mem_all (p : PowerClass) : p ∈ PowerClass.all := by cases p <;> decide

/-- Power class 3 is the default. -/
def defaultPowerClass : PowerClass := .pc3

/-- Subcarrier spacings of FR2 data carriers. -/
inductive Scs
  | k60 | k120 | k480 | k960
  deriving DecidableEq, Repr, Inhabited

/-- Subcarrier spacing in kHz. -/
def Scs.khz : Scs → Nat
  | .k60 => 60
  | .k120 => 120
  | .k480 => 480
  | .k960 => 960

/-- Channel bandwidths of FR2. -/
inductive Bandwidth
  | b50 | b100 | b200 | b400 | b800 | b1600 | b2000
  deriving DecidableEq, Repr, Inhabited

/-- Channel bandwidth in MHz. -/
def Bandwidth.mhz : Bandwidth → Nat
  | .b50 => 50
  | .b100 => 100
  | .b200 => 200
  | .b400 => 400
  | .b800 => 800
  | .b1600 => 1600
  | .b2000 => 2000

/-- All channel bandwidths. -/
def Bandwidth.all : List Bandwidth := [.b50, .b100, .b200, .b400, .b800, .b1600, .b2000]

theorem Bandwidth.mem_all (w : Bandwidth) : w ∈ Bandwidth.all := by cases w <;> decide

/-- Waveform and modulation of an uplink transmission. -/
inductive Waveform
  | dftS | cpOfdm
  deriving DecidableEq, Repr, Inhabited

/-- Uplink modulation orders. -/
inductive Modulation
  | pi2Bpsk | qpsk | qam16 | qam64 | qam256
  deriving DecidableEq, Repr, Inhabited

end FiveGLean.TS38101FR2
