/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38211.Sequences

/-!
# TS 36.211 clause 7.2 and the scrambling sequences of LTE

The length-31 Gold sequence of clause 7.2 is the one of TS 38.211 clause 5.2.1, so it is reused.
This module gathers the value of `c_init` of every uplink and downlink channel (clauses 5, 6, 9
and 10), the scrambling operations (including the PUSCH placeholder bits of clause 5.3.1), and
injectivity results: within their ranges, different identities give different `c_init` values.
The formulas were read from the rendered equations of the document.

Throughout, `sf = ⌊n_s / 2⌋` is the subframe number in the frame.
-/

namespace FiveGLean.TS36211.Scrambling

/-- The pseudo-random sequence `c(n)`, `n < len`, for a given `c_init` (clause 7.2, `N_C = 1600`,
first m-sequence initialised with `x₁(0) = 1`, zero elsewhere). -/
@[req "REQ-36211-7.2-001"]
def gold (cInit len : Nat) : List Nat := TS38211.Sequences.gold cInit len

theorem gold_length (cInit len : Nat) : (gold cInit len).length = len :=
  TS38211.Sequences.gold_length cInit len

theorem gold_binary (cInit len : Nat) : ∀ b ∈ gold cInit len, b < 2 :=
  TS38211.Sequences.gold_binary cInit len

/-! ## Scrambling -/

/-- Bit-wise scrambling `b̃(i) = (b(i) + c(i)) mod 2` (clauses 6.3.1, 5.4.2, ...). -/
def scramble (c b : List Nat) : List Nat := List.zipWith (fun x y => (x + y) % 2) b c

theorem scramble_length (c b : List Nat) (h : b.length ≤ c.length) :
    (scramble c b).length = b.length := by
  simp [scramble]; omega

/-- Scrambling twice with the same sequence recovers binary data. -/
theorem scramble_involutive (c b : List Nat) (h : b.length ≤ c.length) (hb : ∀ x ∈ b, x < 2) :
    scramble c (scramble c b) = b := by
  induction b generalizing c with
  | nil => simp [scramble]
  | cons a xs ih =>
    match c, h with
    | d :: ys, h =>
      have ha : a < 2 := hb a (List.mem_cons_self ..)
      have := ih ys (by simpa using h) (fun z hz => hb z (List.mem_cons_of_mem _ hz))
      simp only [scramble, List.zipWith_cons_cons, List.cons.injEq] at this ⊢
      exact ⟨by omega, this⟩

/-- Input of the PUSCH scrambler: a bit or one of the placeholders `x` and `y` of TS 36.212. -/
inductive PuschBit
  | bit (b : Nat)
  | x
  | y
  deriving DecidableEq, Repr

/-- The pseudo code of clause 5.3.1. `prev` is the previous output bit; the index of `c`
advances on every position, placeholders included. -/
def scramblePuschFrom (prev : Nat) : List Nat → List PuschBit → List Nat
  | _, [] => []
  | c, b :: bs =>
    let out := match b with
      | .x => 1
      | .y => prev
      | .bit v => (v + c.headD 0) % 2
    out :: scramblePuschFrom out c.tail bs

/-- PUSCH scrambling of one codeword. -/
@[req "REQ-36211-5.3.1-001"]
def scramblePusch (c : List Nat) (b : List PuschBit) : List Nat := scramblePuschFrom 0 c b

theorem scramblePusch_length (c : List Nat) (b : List PuschBit) :
    (scramblePusch c b).length = b.length := by
  unfold scramblePusch
  generalize 0 = p
  induction b generalizing c p with
  | nil => rfl
  | cons _ _ ih => simp [scramblePuschFrom, ih]

/-- On data without placeholders the PUSCH scrambler is the plain scrambler. -/
theorem scramblePuschFrom_bits (p : Nat) (c b : List Nat) (h : b.length ≤ c.length) :
    scramblePuschFrom p c (b.map .bit) = scramble c b := by
  induction b generalizing c p with
  | nil => simp [scramblePuschFrom, scramble]
  | cons a xs ih =>
    match c, h with
    | y :: ys, h =>
      simp [scramblePuschFrom, scramble, ih _ ys (by simpa using h)]

/-- A repetition placeholder `y` repeats the previous scrambled bit, so that the two
repetitions carry the same value after scrambling. -/
theorem scramblePusch_y_repeats (c : List Nat) (v : Nat) :
    scramblePusch c [.bit v, .y] = [(v + c.headD 0) % 2, (v + c.headD 0) % 2] := rfl

/-! ## `c_init` of the uplink shared channel (clause 5.3) -/

/-- `n_RNTI·2^14 + q·2^13 + sf·2^9 + N_ID`: PUSCH, and also PDSCH (clause 6.3.1). -/
def codewordCinit (rnti q sf cell : Nat) : Nat := rnti * 2 ^ 14 + q * 2 ^ 13 + sf * 2 ^ 9 + cell

/-- PUSCH scrambling initialisation at the start of each subframe. -/
@[req "REQ-36211-5.3.1-002"]
def puschCinit (rnti q sf cell : Nat) : Nat := codewordCinit rnti q sf cell

/-- Different (RNTI, codeword, subframe, cell) give different initialisations. -/
theorem codewordCinit_inj {r q s n r' q' s' n' : Nat} (hq : q < 2) (hq' : q' < 2) (hs : s < 16)
    (hs' : s' < 16) (hn : n < 512) (hn' : n' < 512)
    (e : codewordCinit r q s n = codewordCinit r' q' s' n') :
    r = r' ∧ q = q' ∧ s = s' ∧ n = n' := by
  unfold codewordCinit at e; omega

/-- With a 16-bit RNTI the value fits the 31 bits of the second m-sequence. -/
theorem codewordCinit_lt {r q s n : Nat} (hr : r < 2 ^ 16) (hq : q < 2) (hs : s < 16)
    (hn : n < 512) : codewordCinit r q s n < 2 ^ 31 := by
  unfold codewordCinit; omega

/-- Sub-PRB PUSCH: at the first valid subframe of every `period = M_RU·M_slots/2` subframes. -/
@[req "REQ-36211-5.3.1-003"]
def puschSubPrbCinit (rnti q i period cell : Nat) : Nat :=
  codewordCinit rnti q (i / period % 10) cell

/-- The initialisation is constant over one group of `period` subframes. -/
theorem puschSubPrbCinit_const (rnti q i j period cell : Nat) (h : i / period = j / period) :
    puschSubPrbCinit rnti q i period cell = puschSubPrbCinit rnti q j period cell := by
  simp [puschSubPrbCinit, h]

/-- Coverage enhancement: the `j`-th block of `N_acc` subframes, starting at block `j0`. -/
@[req "REQ-36211-5.3.1-004"]
def puschBlockCinit (rnti q j0 j nAcc cell : Nat) : Nat :=
  codewordCinit rnti q ((j0 + j) * nAcc % 10) cell

/-- Cell-specific PUSCH hopping sequence: `N_ID` (type 1) or `2^9 (n_f mod 4) + N_ID` (type 2). -/
@[req "REQ-36211-5.3.4-029"]
def puschHoppingCinit (frameType2 : Bool) (nf cell : Nat) : Nat :=
  if frameType2 then 2 ^ 9 * (nf % 4) + cell else cell

/-! ## `c_init` of the uplink control channel (clause 5.4) -/

/-- PUCCH cyclic shift hopping uses `n_ID^RS`. -/
@[req "REQ-36211-5.4-001"]
def pucchCellShiftCinit (nIdRs : Nat) : Nat := nIdRs

/-- `(sf + 1)(2 N_ID + 1) 2^16 + n_RNTI`: scrambling of PUCCH formats 2 to 5. -/
def pucchCinit (sf cell rnti : Nat) : Nat := (sf + 1) * (2 * cell + 1) * 2 ^ 16 + rnti

/-- PUCCH formats 2, 3, 4 and 5 share the initialisation. -/
@[req "REQ-36211-5.4.2-002" "REQ-36211-5.4.2A-002" "REQ-36211-5.4.2B-002"
  "REQ-36211-5.4.2C-002"]
def pucchScrambleCinit (sf cell rnti : Nat) : Nat := pucchCinit sf cell rnti

/-- Within one subframe and cell, UEs with different RNTIs use different sequences. -/
theorem pucchCinit_rnti_inj (sf cell : Nat) {r r' : Nat} (e : pucchCinit sf cell r = pucchCinit sf cell r') :
    r = r' := by
  unfold pucchCinit at e; omega

theorem pucchCinit_lt {sf cell r : Nat} (hs : sf < 10) (hc : cell < 504) (hr : r < 2 ^ 16) :
    pucchCinit sf cell r < 2 ^ 31 := by
  have h : (sf + 1) * (2 * cell + 1) ≤ 10 * 1007 := Nat.mul_le_mul (by omega) (by omega)
  unfold pucchCinit; omega

/-! ## Scrambled blocks -/

/-- A codeword of the shared channel is scrambled before modulation:
`b̃(i) = (b(i) + c(i)) mod 2`. -/
@[req "REQ-36211-6.3.1-001"]
def codewordScrambled (rnti q sf cell : Nat) (b : List Nat) : List Nat :=
  scramble (gold (codewordCinit rnti q sf cell) b.length) b

/-- The bits of PUCCH formats 2, 3, 4 and 5 are scrambled with the UE-specific sequence. -/
@[req "REQ-36211-5.4.2-001" "REQ-36211-5.4.2A-001" "REQ-36211-5.4.2B-001"
  "REQ-36211-5.4.2C-001"]
def pucchScrambled (sf cell rnti : Nat) (b : List Nat) : List Nat :=
  scramble (gold (pucchScrambleCinit sf cell rnti) b.length) b

/-- SPUCCH formats 3 and 4 scramble as PUCCH formats 3 and 4 (clauses 5.4.2A and 5.4.2B). -/
@[req "REQ-36211-5.4A.3.1-001" "REQ-36211-5.4A.4.1-001"]
def spucchScrambled (sf cell rnti : Nat) (b : List Nat) : List Nat := pucchScrambled sf cell rnti b

/-! ## `c_init` of the downlink (clauses 6.3 and 6.5 to 6.9) -/

/-- Shared channel: initialised per subframe with a value depending on the transport channel. -/
@[req "REQ-36211-6.3.1-002"]
def dlSharedCinit (pmch : Bool) (rnti q sf cell mbsfn : Nat) : Nat :=
  if pmch then sf * 2 ^ 9 + mbsfn else codewordCinit rnti q sf cell

/-- Coverage enhancement: the `j`-th block of `N_acc` subframes. -/
@[req "REQ-36211-6.3.1-003"]
def pdschBlockCinit (rnti q j0 j nAcc cell : Nat) : Nat :=
  codewordCinit rnti q ((j0 + j) * nAcc % 10) cell

/-- PBCH: `N_ID`, initialised in frames with `n_f mod 4 = 0`. -/
@[req "REQ-36211-6.6.1-002"]
def pbchCinit (nf cell : Nat) : Option Nat := if nf % 4 = 0 then some cell else none

/-- PBCH of an MBMS-dedicated cell: `2^9 + N_ID` in frames with `n_f mod 16 = 0`. -/
@[req "REQ-36211-6.6.1-003"]
def mbmsPbchCinit (nf cell : Nat) : Option Nat :=
  if nf % 16 = 0 then some (2 ^ 9 + cell) else none

/-- `(sf + 1)(2 N_ID + 1) 2^9 + N_ID`: PCFICH and PHICH. -/
def controlFormatCinit (sf cell : Nat) : Nat := (sf + 1) * (2 * cell + 1) * 2 ^ 9 + cell

/-- PCFICH and PHICH initialisation per subframe. -/
@[req "REQ-36211-6.7.1-002" "REQ-36211-6.9.1-003"]
def pcfichPhichCinit (sf cell : Nat) : Nat := controlFormatCinit sf cell

/-- PDCCH: `sf·2^9 + N_ID`, per subframe. -/
@[req "REQ-36211-6.8.2-003"]
def pdcchCinit (sf cell : Nat) : Nat := sf * 2 ^ 9 + cell

/-- EPDCCH and SPDCCH: `sf·2^9 + n_ID,m` for the configured resource set `m`. -/
@[req "REQ-36211-6.8A.2-002" "REQ-36211-6.8C.2-002"]
def epdcchCinit (sf nIdM : Nat) : Nat := sf * 2 ^ 9 + nIdM

/-- MPDCCH: the sequence is the same for every subframe of a block of `N_acc` subframes; the
`j`-th block uses the subframe number `(j0 + j) N_acc mod 10`. -/
@[req "REQ-36211-6.8B.2-001" "REQ-36211-6.8B.2-002"]
def mpdcchCinit (j0 j nAcc nIdM : Nat) : Nat := epdcchCinit ((j0 + j) * nAcc % 10) nIdM

/-- The PMCH scrambler restarts each slot for the 1.25 kHz and 0.37 kHz spacings, and each
subframe otherwise. -/
@[req "REQ-36211-6.5-007"]
def pmchRestartPerSlot (spacingHz : Nat) : Bool := spacingHz == 1250 || spacingHz == 370

/-- Resynchronisation signal sequence: `N_ID + 2^9 u`. -/
@[req "REQ-36211-6.11.3.1-001"]
def rssCinit (cell u : Nat) : Nat := cell + 2 ^ 9 * u

/-- MTC wake-up signal, common sequence (`g = 126`) in a resource not shared with group WUS. -/
@[req "REQ-36211-6.11B.1-001" "REQ-36211-10.2.6B.1-001"]
def commonWusGroup : Nat := 126

/-- Wake-up signal scrambling: MWUS and NWUS use the same form. -/
@[req "REQ-36211-6.11B.1-002" "REQ-36211-10.2.6B.1-002"]
def wusCinit (cell nfStart nsStart : Nat) : Nat :=
  (cell + 1) * ((10 * nfStart + nsStart / 2) % 2048 + 1) * 2 ^ 9 + cell

/-! ## `c_init` of the sidelink (clause 9) -/

/-- PSSCH: `n_ID^X·2^14 + n_ssf·2^9 + 510`, at the start of every PSSCH subframe. -/
@[req "REQ-36211-9.3.1-002"]
def psschCinit (nIdX nSsf : Nat) : Nat := nIdX * 2 ^ 14 + nSsf * 2 ^ 9 + 510

/-- PSCCH and PSDCH: the constant `510`. -/
@[req "REQ-36211-9.4.1-002" "REQ-36211-9.5.1-002"]
def psccchPsdchCinit : Nat := 510

/-- PSBCH: the sidelink identity `N_ID^SL`. -/
@[req "REQ-36211-9.6.1-002"]
def psbchCinit (nIdSl : Nat) : Nat := nIdSl

/-- The sidelink channels scramble as the uplink shared channel (clause 5.3.1), without
placeholder bits. -/
@[req "REQ-36211-9.3.1-001" "REQ-36211-9.4.1-001" "REQ-36211-9.5.1-001" "REQ-36211-9.6.1-001"]
def sidelinkScramble (cInit : Nat) (b : List Nat) : List Nat := scramble (gold cInit b.length) b

theorem sidelinkScramble_involutive (cInit : Nat) (b : List Nat) (hb : ∀ x ∈ b, x < 2) :
    sidelinkScramble cInit (sidelinkScramble cInit b) = b := by
  have hl : (sidelinkScramble cInit b).length = b.length := by
    unfold sidelinkScramble
    exact scramble_length _ _ (by rw [gold_length])
  show scramble (gold cInit (sidelinkScramble cInit b).length) (sidelinkScramble cInit b) = b
  rw [hl]
  exact scramble_involutive _ _ (by rw [gold_length]) hb

/-! ## `c_init` of NB-IoT (clause 10) -/

/-- NPUSCH: `n_RNTI·2^14 + (n_f mod 2)·2^13 + sf·2^9 + N_ID`. The first form is used with the
OCC reinitialisation of NTN UEs, the second otherwise; both have the same expression. -/
@[req "REQ-36211-10.1.3.1-002" "REQ-36211-10.1.3.1-003"]
def npuschCinit (rnti nf sf cell : Nat) : Nat := codewordCinit rnti (nf % 2) sf cell

/-- NPUSCH reinitialisation period: after every `M_identical` transmissions of the codeword,
with `n_s` and `n_f` of the first slot of that transmission. -/
@[req "REQ-36211-10.1.3.1-004"]
def npuschReinit (mIdentical transmission : Nat) : Bool := transmission % mIdentical == 0

/-- NPUSCH format 2 (UCI) uses the constant 35 at the start of the transmission. -/
@[req "REQ-36211-10.1.4.1.1-001"]
def npuschDmrsSingleToneCinit : Nat := 35

/-- NPUSCH DMRS group hopping: `⌊N_ID / N_seq^RU⌋`. -/
@[req "REQ-36211-10.1.4.1.3-001"]
def npuschGroupHoppingCinit (cell nSeqRu : Nat) : Nat := cell / nSeqRu

/-- NPRACH preamble hopping: `c_init = N_ID` in every variant of clause 10.1.6.1. -/
@[req "REQ-36211-10.1.6.1-005" "REQ-36211-10.1.6.1-006" "REQ-36211-10.1.6.1-007"
  "REQ-36211-10.1.6.1-008"]
def nprachCinit (cell : Nat) : Nat := cell

/-- NPDSCH: the BCCH form or the per-subframe form. -/
@[req "REQ-36211-10.2.3.1-002" "REQ-36211-10.2.3.1-003"]
def npdschCinit (bcch : Bool) (rnti nf sf cell : Nat) : Nat :=
  if bcch then rnti * 2 ^ 15 + (cell + 1) * (nf % 61 + 1)
  else codewordCinit rnti (nf % 2) sf cell

/-- NPDSCH reinitialisation: each repetition for the BCCH, else every `min(M_rep, 4)`
transmissions. -/
@[req "REQ-36211-10.2.3.1-004" "REQ-36211-10.2.3.1-005"]
def npdschReinitPeriod (bcch : Bool) (mRep : Nat) : Nat := if bcch then 1 else min mRep 4

theorem npdschReinitPeriod_le_four (bcch : Bool) (mRep : Nat) :
    npdschReinitPeriod bcch mRep ≤ 4 := by
  unfold npdschReinitPeriod; split <;> omega

/-- NPDSCH symbol-level scrambling of a subframe (BCCH not carried). -/
@[req "REQ-36211-10.2.3.4-013"]
def npdschSymbolCinit (rnti nf sf cell : Nat) : Nat :=
  (rnti + 1) * ((10 * nf + sf) % 61 + 1) * 2 ^ 9 + cell

/-- NPBCH: `N_ID` in radio frames with `n_f mod 64 = 0`. -/
@[req "REQ-36211-10.2.4.1-002"]
def npbchCinit (nf cell : Nat) : Option Nat := if nf % 64 = 0 then some cell else none

/-- NPBCH symbol-level scrambling per radio frame. -/
@[req "REQ-36211-10.2.4.4-001"]
def npbchFrameCinit (nf cell : Nat) : Nat := (cell + 1) * (nf % 8 + 1) ^ 3 * 2 ^ 9 + cell

/-- NPDCCH: `sf·2^9 + N_ID`, at subframe `k0` and after every 4th NPDCCH subframe. -/
@[req "REQ-36211-10.2.5.2-002"]
def npdcchCinit (sf cell : Nat) : Nat := sf * 2 ^ 9 + cell

/-- NPDCCH symbol-level scrambling of a subframe. -/
@[req "REQ-36211-10.2.5.5-012"]
def npdcchSymbolCinit (nf sf cell : Nat) : Nat :=
  (cell + 1) * ((10 * nf + sf) % 8192 + 1) * 2 ^ 9 + cell

/-! ## Reference signals: cell-, MBSFN- and UE-specific, positioning and CSI -/

/-- Cell-specific and CSI reference signals share the form
`2^10 (7(n_s' + 1) + l + 1)(2 N_ID + 1) + 2 N_ID + N_CP`. -/
def rsCinit (ns l id nCp : Nat) : Nat :=
  2 ^ 10 * (7 * (ns + 1) + l + 1) * (2 * id + 1) + 2 * id + nCp

/-- Cell-specific reference signals, at the start of each OFDM symbol. -/
@[req "REQ-36211-6.10.1.1-001"]
def crsCinit (ns l cell nCp : Nat) : Nat := rsCinit ns l cell nCp

/-- CSI reference signals, with the CSI identity. -/
@[req "REQ-36211-6.10.5.1-001"]
def csiRsCinit (ns l idCsi nCp : Nat) : Nat := rsCinit ns l idCsi nCp

/-- Narrowband reference signals reuse the CRS initialisation with the NB-IoT cell identity. -/
@[req "REQ-36211-10.2.6.1-001"]
def nrsCinit (ns l nCell nCp : Nat) : Nat := rsCinit ns l nCell nCp

theorem rsCinit_lt {ns l id cp : Nat} (hs : ns < 20) (hl : l < 7) (hi : id < 504) (hc : cp ≤ 1) :
    rsCinit ns l id cp < 2 ^ 31 := by
  have h : (7 * (ns + 1) + l + 1) * (2 * id + 1) ≤ 147 * 1007 :=
    Nat.mul_le_mul (by omega) (by omega)
  have e : rsCinit ns l id cp = 2 ^ 10 * ((7 * (ns + 1) + l + 1) * (2 * id + 1)) + 2 * id + cp := by
    rw [rsCinit, Nat.mul_assoc]
  omega

/-- PRS: the CRS form on `N_ID mod 512` plus `2^28 ⌊N_ID / 512⌋`. -/
@[req "REQ-36211-6.10.4.1-001" "REQ-36211-10.2.6A.1-001"]
def prsCinit (ns l id nCp : Nat) : Nat := 2 ^ 28 * (id / 512) + rsCinit ns l (id % 512) nCp

theorem prsCinit_lt {ns l id cp : Nat} (hs : ns < 20) (hl : l < 7) (hi : id < 4096)
    (hc : cp ≤ 1) : prsCinit ns l id cp < 2 ^ 31 := by
  have h : (7 * (ns + 1) + l + 1) * (2 * (id % 512) + 1) ≤ 147 * 1023 :=
    Nat.mul_le_mul (by omega) (by omega)
  have e : rsCinit ns l (id % 512) cp
      = 2 ^ 10 * ((7 * (ns + 1) + l + 1) * (2 * (id % 512) + 1)) + 2 * (id % 512) + cp := by
    rw [rsCinit, Nat.mul_assoc]
  unfold prsCinit; omega

/-- MBSFN reference signals: `2^9 (7(n + 1) + l + 1)(2 N_MBSFN + 1) + N_MBSFN`, where `n` is the
slot number (15, 7.5 and 0.37 kHz) or the subframe number (1.25 and 2.5 kHz). -/
@[req "REQ-36211-6.10.2.1.1-001" "REQ-36211-6.10.2.1.2-001" "REQ-36211-6.10.2.1.3-001"
  "REQ-36211-6.10.2.1.4-001"]
def mbsfnRsCinit (n l idMbsfn : Nat) : Nat :=
  2 ^ 9 * (7 * (n + 1) + l + 1) * (2 * idMbsfn + 1) + idMbsfn

/-- UE-specific reference signals on port 5: `(sf + 1)(2 N_ID + 1) 2^16 + n_RNTI`. -/
@[req "REQ-36211-6.10.3.1-001"]
def ueRsPort5Cinit (sf cell rnti : Nat) : Nat := pucchCinit sf cell rnti

/-- UE-specific reference signals on ports 7 to 14, per subframe, with `n_ID^(n_SCID)`. -/
@[req "REQ-36211-6.10.3.1-002"]
def ueRsCinit (sf nId nScid : Nat) : Nat := (sf + 1) * (2 * nId + 1) * 2 ^ 16 + nScid

/-- Coverage enhancement: the `j`-th block of `N_acc` subframes. -/
@[req "REQ-36211-6.10.3.1-003"]
def ueRsBlockCinit (j0 j nAcc nId nScid : Nat) : Nat := ueRsCinit ((j0 + j) * nAcc % 10) nId nScid

/-- Demodulation reference signals of EPDCCH and SPDCCH: the UE-specific form with
`n_ID^EPDCCH` or `n_ID^SPDCCH` and their `n_SCID`. -/
@[req "REQ-36211-6.10.3A.1-001" "REQ-36211-6.10.3A.1-002" "REQ-36211-6.10.3A.1-003"
  "REQ-36211-6.10.3A.1-004"]
def controlDmrsCinit (sf nIdCtrl nScid : Nat) : Nat := ueRsCinit sf nIdCtrl nScid

end FiveGLean.TS36211.Scrambling
