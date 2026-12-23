/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.PowerControl

/-!
# TS 38.213 clause 16.2: sidelink power control

Powers in milli-dB. `bwTerm mu m` is `10 log₁₀(2^μ M_RB)`, `tenLog10` the fixed point
logarithm of clause 7. Path loss terms use `α` in percent.
-/

namespace FiveGLean.TS38213.Sidelink

open FiveGLean.TS38213

/-- The value of a parameter with a Rel-17 and a Rel-16 version. -/
@[req "REQ-38213-16.2.0-005" "REQ-38213-16.2.1-011" "REQ-38213-16.2.1-022" "REQ-38213-16.2.3-009"]
def relParam (r17 r16 : Option Int) (supports17 : Bool) : Option Int :=
  if supports17 then r17.or r16 else r16

/-- `α` is 1 when not provided. -/
@[req "REQ-38213-16.2.0-006" "REQ-38213-16.2.1-012" "REQ-38213-16.2.1-023" "REQ-38213-16.2.3-010"]
def alphaPct (a : Option Int) : Int := a.getD 100

/-- `P_PL = P_O + 10 log₁₀(2^μ M) + α PL`, the path loss based term of all the channels. -/
def plTerm (p0 : Int) (mu m : Nat) (alpha pl : Int) : Int := p0 + bwTerm mu m + alphaPl alpha pl

/-- The path loss reference signal of the DL: that of DCI format 0_0 scheduled PUSCH when
monitored, else the SS/PBCH block used to obtain MIB. -/
@[req "REQ-38213-16.2.0-007" "REQ-38213-16.2.0-008" "REQ-38213-16.2.0-009"]
def plRs {α : Type} (monitorsDci00 : Bool) (puschRs mibSsb : α) : α :=
  if monitorsDci00 then puschRs else mibSsb

/-! ### S-SS/PSBCH (clause 16.2.0) -/

/-- `P_S-SSB = min(P_CMAX − P_offset, P_O + 10 log₁₀(2^μ · 11) + α PL)`, or
`P_CMAX − P_offset` without `P_O`. -/
@[req "REQ-38213-16.2.0-002" "REQ-38213-16.2.0-010" "REQ-38213-16.2.0-011"]
def ssbPower (pcmax : Int) (offset : Option Int) (p0 : Option Int) (mu : Nat) (alpha : Option Int)
    (pl : Int) : Int :=
  let cap := pcmax - offset.getD 0
  match p0 with
  | none => cap
  | some p => min cap (plTerm p mu 11 (alphaPct alpha) pl)

theorem ssbPower_le (pcmax : Int) (offset p0 : Option Int) (mu : Nat) (a : Option Int) (pl : Int) :
    ssbPower pcmax offset p0 mu a pl ≤ pcmax - offset.getD 0 := by
  unfold ssbPower
  cases p0 with
  | none => simp
  | some p => exact Int.min_le_left _ _

/-- A non-anchor RB set gets the remaining power `p'`, capped by the path loss term when
`dl-P0-PSBCH` is provided. -/
@[req "REQ-38213-16.2.0-012" "REQ-38213-16.2.0-013" "REQ-38213-16.2.0-014"]
def nonAnchorPower (p' : Int) (p0 : Option Int) (mu : Nat) (alpha : Option Int) (pl : Int) : Int :=
  match p0 with
  | none => p'
  | some p => min p' (plTerm p mu 11 (alphaPct alpha) pl)

theorem nonAnchorPower_le (p' : Int) (p0 : Option Int) (mu : Nat) (a : Option Int) (pl : Int) :
    nonAnchorPower p' p0 mu a pl ≤ p' := by
  unfold nonAnchorPower
  cases p0 with
  | none => simp
  | some p => exact Int.min_le_left _ _

/-! ### PSSCH and PSCCH (clauses 16.2.1 and 16.2.2), SL PRS (clause 16.2.3A) -/

/-- `P_D`: the DL path loss term, or the cap when `dl-P0` is not provided. -/
@[req "REQ-38213-16.2.1-007" "REQ-38213-16.2.1-009" "REQ-38213-16.2.3A-012" "REQ-38213-16.2.3A-014"]
def pD (cap : Int) (p0 : Option Int) (mu m : Nat) (alpha : Option Int) (pl : Int) : Int :=
  match p0 with
  | none => cap
  | some p => plTerm p mu m (alphaPct alpha) pl

/-- The sidelink path loss `referenceSignalPower − RSRP`. -/
@[req "REQ-38213-16.2.1-024" "REQ-38213-16.2.3A-029"]
def slPathLoss (referenceSignalPower rsrp : Int) : Int := referenceSignalPower - rsrp

/-- `P_SL`: the sidelink path loss term, only for unicast (or SCI 2-C) with a reported RSRP;
else `min(P_CMAX, P_D)`. -/
@[req "REQ-38213-16.2.1-018" "REQ-38213-16.2.1-020" "REQ-38213-16.2.3A-023" "REQ-38213-16.2.3A-025"]
def pSl (pcmax d : Int) (p0 : Option Int) (unicast : Bool) (pl : Option Int) (mu m : Nat)
    (alpha : Option Int) : Int :=
  match p0, unicast, pl with
  | some p, true, some l => plTerm p mu m (alphaPct alpha) l
  | _, _, _ => min pcmax d

/-- `min(P_CMAX, P_MAX,CBR, min(P_D, P_SL))`, `P_MAX,CBR` being `P_CMAX` without
`sl-MaxTxPower`. -/
@[req "REQ-38213-16.2.1-002" "REQ-38213-16.2.1-005" "REQ-38213-16.2.3A-007" "REQ-38213-16.2.3A-009"]
def slPower (pcmax : Int) (maxCbr : Option Int) (d sl : Int) : Int :=
  min pcmax (min (maxCbr.getD pcmax) (min d sl))

theorem slPower_le_pcmax (pc : Int) (c : Option Int) (d s : Int) : slPower pc c d s ≤ pc :=
  Int.min_le_left _ _

theorem slPower_le_cbr (pc x d s : Int) : slPower pc (some x) d s ≤ x := by
  unfold slPower
  exact Int.le_trans (Int.min_le_right _ _) (Int.min_le_left _ _)

/-- `10 log₁₀(M_part / M_total)`. -/
def rbRatio (part total : Nat) : Int := tenLog10 part - tenLog10 total

/-- The PSCCH share and the PSSCH power in the symbols with PSCCH. -/
@[req "REQ-38213-16.2.2-002" "REQ-38213-16.2.2-005" "REQ-38213-16.2.2-006" "REQ-38213-16.2.1-030"]
def pscchSplit (pPssch : Int) (mPscch mPssch : Nat) : Int × Int :=
  (rbRatio mPscch mPssch + pPssch, rbRatio (mPssch - mPscch) mPssch + pPssch)

/-- The power is split equally across the antenna ports with non-zero power. -/
@[req "REQ-38213-16.2.1-028" "REQ-38213-16.2.1-032"]
def perPort (p : Int) (ports : Nat) : Int := p - tenLog10 ports

/-! ### PSFCH (clause 16.2.3), without shared spectrum -/

/-- `P_PSFCH,one = P_O + 10 log₁₀ 2^μ + α PL`. -/
@[req "REQ-38213-16.2.3-003"]
def psfchOne (p0 : Int) (mu : Nat) (alpha : Option Int) (pl : Int) : Int :=
  plTerm p0 mu 1 (alphaPct alpha) pl

/-- `N^K`: the PSFCHs of priorities `1..K`, at least 1. `counts` lists `M_1, M_2, ...`
(HARQ-ACK priorities first, then conflict information). -/
@[req "REQ-38213-16.2.3-026" "REQ-38213-16.2.3-047"]
def nOneK (counts : List Nat) (k : Nat) : Nat := max 1 (counts.take k).sum

/-- The largest `K` whose PSFCHs fit under `P_CMAX`, 0 when none. -/
@[req "REQ-38213-16.2.3-024" "REQ-38213-16.2.3-025" "REQ-38213-16.2.3-045" "REQ-38213-16.2.3-046"]
def bestK (pOne pcmax : Int) (counts : List Nat) : Nat :=
  ((List.range (counts.length + 1)).filter fun k =>
    decide (pOne + tenLog10 (nOneK counts k) ≤ pcmax)).foldl max 0

theorem bestK_le_length (pOne pcmax : Int) (counts : List Nat) :
    bestK pOne pcmax counts ≤ counts.length := by
  have h : ∀ (l : List Nat) (a n : Nat), a ≤ n → (∀ x ∈ l, x ≤ n) → l.foldl max a ≤ n := by
    intro l
    induction l with
    | nil => intro a n ha _; exact ha
    | cons b t ih =>
      intro a n ha h
      exact ih (max a b) n (Nat.max_le.2 ⟨ha, h b List.mem_cons_self⟩)
        (fun x hx => h x (List.mem_cons_of_mem _ hx))
  unfold bestK
  refine h _ _ _ (Nat.zero_le _) fun x hx => ?_
  have := List.mem_range.1 (List.mem_filter.1 hx).1
  omega

/-- Power of each PSFCH: `P_one` when all fit, else `min(P_CMAX − 10 log₁₀ N_Tx, P_one)`. -/
@[req "REQ-38213-16.2.3-018" "REQ-38213-16.2.3-031" "REQ-38213-16.2.3-039" "REQ-38213-16.2.3-052"]
def psfchPower (pOne pcmax : Int) (allFit : Bool) (nTx : Nat) : Int :=
  if allFit then pOne else min (pcmax - tenLog10 nTx) pOne

theorem psfchPower_le_one (p c : Int) (b : Bool) (n : Nat) : psfchPower p c b n ≤ p := by
  unfold psfchPower
  cases b
  · exact Int.min_le_right _ _
  · exact Int.le_refl _

/-- Without `dl-P0-PSFCH` the power is shared equally: `P_CMAX − 10 log₁₀ N_Tx`. -/
@[req "REQ-38213-16.2.3-057"]
def psfchPowerNoP0 (pcmax : Int) (nTx : Nat) : Int := pcmax - tenLog10 nTx

/-- When the scheduled PSFCHs exceed the maximum, the UE selects the maximum number. -/
@[req "REQ-38213-16.2.3-015" "REQ-38213-16.2.3-036"]
def psfchCandidates (scheduled maximum : Nat) : Nat := min scheduled maximum

/-! ### SL PRS parameters by resource pool (clause 16.2.3A) -/

/-- A shared SL PRS resource pool also carries PSSCH; a dedicated one does not. -/
inductive PrsPool | shared | dedicated
  deriving Repr, DecidableEq

/-- `P_O,D` and `P_O,SL` come from the PSSCH parameters in a shared pool and from the SL PRS
parameters in a dedicated pool. -/
@[req "REQ-38213-16.2.3A-016" "REQ-38213-16.2.3A-027"]
def prsParam {α : Type} (pool : PrsPool) (psschValue slPrsValue : α) : α :=
  match pool with
  | .shared => psschValue
  | .dedicated => slPrsValue

/-- The exponent `alpha_D` or `alpha_SL` of the pool, 1 when not provided. -/
@[req "REQ-38213-16.2.3A-017" "REQ-38213-16.2.3A-028"]
def prsAlphaPct (pool : PrsPool) (pssch slPrs : Option Int) : Int :=
  alphaPct (prsParam pool pssch slPrs)

@[req "REQ-38213-16.2.3A-017" "REQ-38213-16.2.3A-028"]
theorem prsAlphaPct_default (pool : PrsPool) : prsAlphaPct pool none none = 100 := by
  cases pool <;> rfl

/-- The priority level that selects the congestion control limit. -/
@[req "REQ-38213-16.2.3A-008" "REQ-38213-16.2.3A-010"]
def prsPriority (pool : PrsPool) (pssch slPrs : Nat) : Nat := prsParam pool pssch slPrs

/-- The path loss reference of `PL_D`: that of a PUSCH scheduled by DCI format 0_0 when the UE
monitors the format, else the SS/PBCH block of the MIB. -/
@[req "REQ-38213-16.2.3A-018" "REQ-38213-16.2.3A-019" "REQ-38213-16.2.3A-020"]
theorem prs_plRs {α : Type} (puschRs mibSsb : α) :
    plRs true puschRs mibSsb = puschRs ∧ plRs false puschRs mibSsb = mibSsb := ⟨rfl, rfl⟩

/-- What is transmitted or measured for the sidelink path loss. -/
inductive PrsSignal | pssch | psschDmrs | slPrs
  deriving Repr, DecidableEq

/-- `referenceSignalPower` is the filtered transmit power per RE of PSSCH or of SL PRS. -/
@[req "REQ-38213-16.2.3A-030" "REQ-38213-16.2.3A-031" "REQ-38213-16.2.3A-032"]
def prsPowerSignal (pool : PrsPool) : PrsSignal := prsParam pool .pssch .slPrs

/-- The reported RSRP is measured on the PSSCH DM-RS or on the SL PRS. -/
@[req "REQ-38213-16.2.3A-033" "REQ-38213-16.2.3A-034" "REQ-38213-16.2.3A-035"]
def prsRsrpSignal (pool : PrsPool) : PrsSignal := prsParam pool .psschDmrs .slPrs

end FiveGLean.TS38213.Sidelink
