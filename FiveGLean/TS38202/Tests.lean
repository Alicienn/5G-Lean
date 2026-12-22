/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38202.Combinations

/-!
# Examples for the combination tables of TS 38.202 clause 6
-/

namespace FiveGLean.TS38202.Tests

open TS38202

/-- Two carriers in inter-band carrier aggregation, two PUCCH groups. -/
def ca2 : Carriers := ⟨2, 2, 2, 1, 2⟩

def interBand : UlCapability := { interBandCa := true }

#guard ulSupported .single {} { c := 1 }
#guard !ulSupported .single {} { b := 1, c := 1 }
#guard !ulSupported .single {} { c := 2 }
#guard ulSupported .single { twoPuschPerBwp := true } { c := 2 }
#guard ulSupported ca2 {} { b := 1, c := 2 }
#guard !ulSupported ca2 {} { a := 1, c := 1 }
#guard ulSupported ca2 interBand { a := 1, c := 2 }
#guard !ulSupported ca2 interBand { a := 1, b := 1, c := 1 }
#guard !ulSupported ca2 { sul := true } { c := 2 }

#guard rxSupported {} .idle .pcell [.a, .b, .c1, .d0, .f0]
#guard !rxSupported {} .idle .pcell [.c1, .q]
#guard !rxSupported {} .idle .pcell [.d1]
#guard rxSupported {} .inactive .pcell [.a, .b, .c0, .d7, .f2]
#guard !rxSupported {} .inactive .pcell [.d0, .d7]
#guard rxSupported { m1 := 2 } .connected .pcell [.d1, .d1]
#guard !rxSupported {} .connected .pcell [.d1, .d1]
#guard !rxSupported { mbsBroadcast := true } .connected .pcell [.d5, .d1, .d6]
#guard rxSupported { n := 2 } .connected .scell [.f1, .f1, .l0]
#guard !rxSupported {} .connected .scell [.n]
#guard !rxSupported {} .connected .pscell [.l0]
#guard !rxSupported {} .idle .scell [.a]
#guard ({ m1 := 1, m3 := 1 } : RxCapability).valid
#guard !({ m1 := 2, m5 := 1 } : RxCapability).valid

#guard slTxSupported 4 { b := 1, c := 1 }
#guard slTxSupported 4 { d := 4 }
#guard !slTxSupported 4 { d := 5 }
#guard !slTxSupported 4 { b := 1, d := 1 }
#guard slRxSupported 3 1 { e := 3 }
#guard !slRxSupported 3 1 { a := 1, b := 1 }

#guard ({ cyclicPrefix := 3168, preamble := 24576, guard := 2976 } : PrachFormat).total = 30720

end FiveGLean.TS38202.Tests
