/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38101.Data.Psd

/-!
# Transmit power density requirements

Maximum mean power density of shared spectrum access, SL-U and the CA values
`CA_NS_53` and `CA_NS_54`, plus the two requirements of NR V2X in n47.
-/

namespace FiveGLean.TS38101

/-- The limit of a table for a band, network signalling value, channel
bandwidth and frequency (MHz); `none` when the table has no row for them. -/
def psdLimit (t : List PsdRow) (band : Nat) (ns : String) (bwMHz fMHz : Nat) : Option Db :=
  (t.find? fun r => r.band == band && r.ns == ns && r.bandwidthsMHz.contains bwMHz &&
    r.rangesMHz.any fun (lo, hi) => decide (lo ≤ fMHz) && decide (fMHz ≤ hi)).map (·.limit)

/-- A measured density within the limit of the table (no row, no limit). -/
def psdWithin (t : List PsdRow) (band : Nat) (ns : String) (bwMHz fMHz : Nat) (density : Db) :
    Bool :=
  (psdLimit t band ns bwMHz fMHz).all fun l => decide (density ≤ l)

/-- Shared spectrum access: Table 6.2F.1-2. -/
@[req "REQ-38101-1-6.2F.1-002"]
def sharedPsdWithin := psdWithin sharedPsdTable

/-- SL-U: Table 6.2E.1F-2. -/
@[req "REQ-38101-1-6.2E.1F.1-002"]
def slUPsdWithin := psdWithin slUPsdTable

/-- Shared spectrum inter-band CA with `CA_NS_53`: Table 6.2F.1A.2.1-1. -/
@[req "REQ-38101-1-6.2F.1A.2.1-001"]
def caNs53PsdWithin := psdWithin caNs53PsdTable

/-- Shared spectrum inter-band CA with `CA_NS_54`: Table 6.2F.1A.2.2-1. -/
@[req "REQ-38101-1-6.2F.1A.2.2-001"]
def caNs54PsdWithin := psdWithin caNs54PsdTable

/-- The 5 GHz rows of `NS_31` around 5240 MHz allow 3 dB less than their
neighbours in a 20 MHz channel. -/
example : psdLimit sharedPsdTable 46 "NS_31" 20 5240 = some 40 ∧
    psdLimit sharedPsdTable 46 "NS_31" 20 5200 = some 100 := by
  decide

/-- NR V2X on n47 meets the additional requirements between 5855 and 5925 MHz
(frequencies in kHz). -/
@[req "REQ-38101-1-6.2E.1.1-001"]
def v2xAdditionalApplies (band fKHz : Nat) : Bool :=
  band == 47 && decide (5855000 ≤ fKHz) && decide (fKHz ≤ 5925000)

/-- With `NS_33`, the maximum mean density is 23 dBm/MHz EIRP. -/
@[req "REQ-38101-1-6.2E.1.1-002"]
def v2xPsdWithin (ns33 : Bool) (eirpPerMHz : Db) : Bool := !ns33 || decide (eirpPerMHz ≤ 230)

end FiveGLean.TS38101
