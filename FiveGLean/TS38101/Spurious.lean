/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38101.Data.NsSpurious
import FiveGLean.TS38101.SignalQuality

/-!
# TS 38.101-1 clause 6.5.3: spurious emissions

Frequencies are in kHz and levels in tenths of dBm. The general limits of clause
6.5.3.1 start beyond the out-of-band domain; the additional limits of clauses
6.5.3.3.x are signalled by the network and also apply inside that domain.
-/

namespace FiveGLean.TS38101

/-! ## General spurious emissions (clause 6.5.3.1) -/

/-- Table 6.5.3.1-1: the offset from the channel edge (kHz) where the spurious
domain starts, for a channel bandwidth in MHz. -/
def oobBoundaryKHz (bw : Nat) : Nat := if bw = 3 then 6000 else (bw + 5) * 1000

/-- A row of Table 6.5.3.1-2: `[lo, hi)` in kHz, the level and the measurement
bandwidth in Hz. -/
structure GeneralSpurious where
  lo : Nat
  hi : Nat
  limit : Db
  mbwHz : Nat
  deriving DecidableEq, Repr

/-- Table 6.5.3.1-2 up to 12.75 GHz; above that the upper limit depends on the
band (fifth harmonic of the uplink, or 26 GHz) and stays at -30 dBm. -/
def generalSpuriousTable : List GeneralSpurious :=
  [⟨9, 150, -360, 1000⟩, ⟨150, 30000, -360, 10000⟩, ⟨30000, 1000000, -360, 100000⟩,
   ⟨1000000, 12750000, -300, 1000000⟩]

/-- The rows follow each other without gap. -/
theorem generalSpurious_contiguous :
    (generalSpuriousTable.zip generalSpuriousTable.tail).all (fun p => p.1.hi == p.2.lo) = true := by
  decide

/-- The general limit at a frequency (kHz). -/
def generalSpuriousLimit (fKHz : Nat) : Option Db :=
  (generalSpuriousTable.find? fun r => decide (r.lo ≤ fKHz) && decide (fKHz < r.hi)).map (·.limit)

/-- With `mprReductionExtensionRatio` the boundaries of the out-of-band domain
move outwards by the extension on each side (ratios in thousandths of the
channel bandwidth, offsets in kHz). -/
@[req "REQ-38101-1-6.5.3.1-001"]
def extendedBoundaries (bw rLow rHigh : Nat) : Nat × Nat :=
  (oobBoundaryKHz bw + rLow * bw, oobBoundaryKHz bw + rHigh * bw)

theorem extendedBoundaries_mono (bw a b : Nat) :
    oobBoundaryKHz bw ≤ (extendedBoundaries bw a b).1 ∧
    oobBoundaryKHz bw ≤ (extendedBoundaries bw a b).2 := by
  simp only [extendedBoundaries]
  omega

/-! ## Additional spurious emissions (clause 6.5.3.3) -/

/-- The row applies to the channel bandwidth and frequency. A row without upper
edge is closed by the fifth harmonic `harmonicKHz` of the uplink band. -/
def SpuriousRow.appliesTo (r : SpuriousRow) (bw fKHz harmonicKHz : Nat) : Bool :=
  (r.bandwidths.isEmpty || r.bandwidths.contains bw) &&
  (if r.loStrict then decide (r.lo < fKHz) else decide (r.lo ≤ fKHz)) &&
  (let hi := r.hi.getD harmonicKHz
   if r.hiStrict then decide (fKHz < hi) else decide (fKHz ≤ hi))

/-- The power at `fKHz` respects the limit of the row, which rises linearly with
the slope; no division: `(P - limit)·den·1000 ≤ 10·num·(f - lo)`. -/
def SpuriousRow.allows (r : SpuriousRow) (fKHz : Nat) (power : Db) : Bool :=
  decide ((power - r.limit) * r.slopeDen * 1000 ≤ 10 * r.slopeNum * ((fKHz : Int) - r.lo))

/-- A level meets a table when it respects every row that applies. -/
def NsSpurious.met (t : NsSpurious) (bw fKHz harmonicKHz : Nat) (power : Db) : Bool :=
  t.rows.all fun r => !r.appliesTo bw fKHz harmonicKHz || r.allows fKHz power

/-- The tables that the network signalling value asks for. -/
@[req "REQ-38101-1-6.5.3.3-001"]
def signalledSpurious (ns : String) : List NsSpurious :=
  nsSpuriousTables.filter (·.ns.contains ns)

/-- Every signalling value selects at most one table. -/
theorem nsSpurious_values_distinct : (nsSpuriousTables.flatMap (·.ns)).Nodup := by
  decide

/-- The additional limits apply in the spurious domain and also closer to the
channel than the out-of-band boundary. -/
def additionalSpuriousMet (ns : String) (bw fKHz harmonicKHz : Nat) (power : Db) : Bool :=
  (signalledSpurious ns).all fun t => t.met bw fKHz harmonicKHz power

/-- Frequency ranges of every table are ordered and interpolation slopes have a
positive denominator. -/
theorem nsSpurious_rows_wellFormed :
    nsSpuriousTables.all (fun t => t.rows.all fun r =>
      (match r.hi with | some h => decide (r.lo ≤ h) | none => true) &&
      decide (0 < r.slopeDen)) = true := by
  decide

/-- The limit of a row at its upper edge, when the slope divides exactly. -/
def SpuriousRow.limitAtHi (r : SpuriousRow) : Option Db :=
  r.hi.map fun h => r.limit + 10 * r.slopeNum * ((h : Int) - r.lo) / (r.slopeDen * 1000)

/-- The sloped limits of `NS_56` join continuously: each sloped row ends where
the next one of the same measurement bandwidth starts. -/
theorem ns56_continuous :
    (spuriousNS56.rows.zip spuriousNS56.rows.tail).all (fun p =>
      !(decide (p.1.mbwHz = p.2.mbwHz) && decide (p.1.hi = some p.2.lo) && decide (0 < p.2.slopeNum)) ||
      decide (p.1.limitAtHi = some p.2.limit)) = true := by
  decide

end FiveGLean.TS38101
