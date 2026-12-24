# TS 38.211: review of the models against the specification

This is the behaviour review asked by `docs/VALIDATION.md`: the text of the clauses, including the
sentences that have no requirement identifier, was compared with the models in
`FiveGLean/TS38211/`. It is separate from the link validation registry, which judges `@[req]` links
one by one.

Last done on 2026-12-24, after the PBCH mapping was added. The clauses of the broadcast channel
(7.3.3, 7.4.1.4, 7.4.2, 7.4.3) were read again in full against `Channels`, `Sync` and `Pbch`. The
other modules of `FiveGLean/TS38211/` did not change since the review of 2026-12-23, whose results
are kept below. In addition, the formulas written from memory were compared with the official
document (next section).

A second reader then checked this review against the converted text the same day: clauses 4, 5.1
to 5.3, 6.1 to 6.3.1, 7.1 to 7.3, 6.4.1.4.2 to 6.4.1.4.4 and 7.4.1.5 were read with the models,
and clauses 6.3.2, 6.3.3, 6.4.1.1, 6.4.1.2, 7.4.1.1, 7.4.1.2, 7.4.1.7 and 7.4.4, 7.4.5 were
skimmed (long lines cut, formulas partly skipped). The PBCH clauses and the formulas written from
memory were not read again by the second reader, except the PSS mapping. The "not modelled" items
it found missing were added to the table below, and two defects are listed after the table.

A third reader then read the skimmed clauses in full (text and the equations of the converted
specification; the cells of the large tables are covered by the section "Tables"). It added the
missing "not modelled" items to the table below and found one defect in an unlinked function.

## Formulas written from memory

Every row of TS 38.211 in [FROM_MEMORY.md](FROM_MEMORY.md) whose formula is missing from the
converted text was compared with the official `.docx`, rendered to PDF with LibreOffice 26.2 (or
with the converted text where it now shows the formula): `T_c` and `κ` (4.1), the interlace map
(4.4.4.6), the timing advance and transition times (4.3), the constellations (5.1), the Gold and
type 1 sequences (5.2), the OFDM timing (5.3.1), the scrambling initialisations of PDSCH, PUSCH,
PDCCH and PBCH, the layer mapping table (7.3.1.3), the CCE-to-REG interleaver (7.3.2.2), PSS, SSS
and the PBCH reference signals (7.4.1.4, 7.4.2), the PDSCH and PUSCH DM-RS initialisation and
subcarriers, the PUCCH hopping (6.3.2.2) and the PRACH formats, `d_u` and restricted sets
(6.3.3.1). No difference was found.

## Defect found on 2026-12-24

The PSS factor of the SS/PBCH block was an integer, so the 3 dB ratio of PSS to SSS EPRE that
TS 38.213 clause 4.1 allows, a factor `√2`, could not be expressed. The link of clause 7.4.3.1.1
now points to `Pbch.pssSample`, which takes the factor in any ring. The integer block `ssbGrid`
and the scenario `E2E-PBCH` still use integer factors, so they cover the 0 dB case only.

## Defects found by the second reader

* The CSI-RS density `ρ` was a natural number in `CsiRsSeq.alpha` and `CsiRsSeq.mPrime`, so the
  density 0.5 of clause 7.4.1.5 could not be expressed. Both now take `ρ` in halves (`alpha2`,
  `mPrime`). Neither function carries a `@[req]` link.
* Spec observation: clause 6.3.1.3 still says that PUSCH symbols are mapped onto up to four
  layers, while clauses 6.3.1.1 (two codewords) and 6.3.1.5 (matrices up to eight layers) allow
  eight. See [findings/F38211-01](findings/F38211-01-pusch-four-layers.md).

## Defect found by the third reader

* `PucchSeq.mInt` gave `5 n_IRB` for any PUCCH format with interlaced mapping. Clause 6.3.2.2.2
  gives that value for formats 0 and 1 only, and `0` otherwise. It now takes the format. The
  function carries no `@[req]` link.

## How complete is the specification

Validated links say that what is linked is right, not that everything is linked or modelled. At the
time of this review 3011 of the 6323 requirements of TS 38.211 are linked (48 %). Most of them are
cells of three tables: precoding matrices (clause 6.3.1.5), PRACH configurations (clause 6.3.3.2) and
layer mapping (clause 7.3.1.3). Outside these three clauses, 186 of 2932 requirements are linked.
Many sentences of the other clauses are modelled without a link, and many are not modelled at all.

## Read and compared

| Clause | Procedure | Module | Result |
|---|---|---|---|
| 4 | Time units, numerologies, frames, resource grid, resource blocks, bandwidth parts, MBS resource, timing | `Frame` | No contradiction found. Not modelled: the derivation of point A, the 7.5 kHz offset of the uplink DC subcarrier, the conditions on the timing advance, DAPS and group half-duplex conditions, the carrier aggregation slot offsets. `halfDuplexGapOk` omits conditions of the text (it has no link). |
| 5.1 | Modulation mapper | `Modulation` | No contradiction found. |
| 5.2.1, 5.2.2 | Gold and type 1 low-PAPR sequences | `Sequences` | No contradiction found. `type1Base` does not reject `v = 1` for short lengths: the caller must respect it. |
| 5.2.3 | Type 2 low-PAPR sequences | `Sequences` | Fixed the description: `type2` gives the sequence before the DFT, it claimed to be the sequence of the clause. The DFT is not modelled. |
| 5.3.1 | OFDM symbol and cyclic prefix lengths | `Ofdm` | No contradiction found. Not modelled: the baseband sum, the frequency offset `k0` and the cyclic prefix extension (Tables 5.3.1-1 to 5.3.1-3). |
| 6.1 to 6.3.1 | Uplink ports, PUSCH scrambling, modulation, layer mapping, transform precoding, precoding | `Channels`, `LayerMap`, `Codebook*` | No contradiction found (one spec observation, above). Not modelled: the channel inference conditions of 6.2, selection of `n_ID` and of the RNTI outside msgA, UCI placeholder bits, muting resources, the DFT of the transform precoding, the precoding operation itself (only the codebook tables), the mapping to resource elements of 6.3.1.6, VRB-to-PRB mapping of 6.3.1.7, inter-slot orthogonal cover codes. |
| 6.3.2 | PUCCH | `PucchSeq`, `PucchData`, `PucchFormats` | No contradiction found. Not modelled: the spreading weights of formats 2 to 4 (Tables 6.3.2.5A-1, -2 and 6.3.2.6.3-1, -2), transform precoding, the mapping to resource elements, the selection of the scrambling identities. Also not modelled: the sequence and block-wise spreading equations of formats 0 and 1, the rule that assumes intra-slot frequency hopping for format 1, the first hop length, the repetition of `d(0)` over slots, the choice of `N_SF` and of the orthogonal sequence index for formats 2 to 4, the scrambling `c_init` of formats 2 to 4. |
| 6.3.3.1, 6.3.3.2 | PRACH sequences and configurations | `Prach*` | No contradiction found. Not modelled: the frequency domain representation, the mapping to physical resources, the frequency resources, the IAB-MT and shared spectrum rules, the handover timing assumptions. Nor the choice of the parameter that gives the root sequence index and the restricted set type, or the subcarrier spacing assumed for slot numbering. |
| 6.4.1.1 | PUSCH DM-RS | `Dmrs`, `DmrsTables` | No contradiction found. Not modelled: the DM-RS symbol positions, the low-PAPR sequence with transform precoding and its hopping, the enhanced DM-RS mapping, the precoding to antenna ports, the choice of the scrambling identities. Nor the selection of `n̄_SCID` and `λ̄`, the `maxLength` and msgA restrictions, or the combined hopping case the UE does not handle. |
| 6.4.1.2 | PUSCH PT-RS | `PtrsPusch`, `Ptrs` | No contradiction found. Not modelled: the sequence itself and the mapping without transform precoding (only the time index procedure is shared). Nor the transform-precoded samples `r_m(m')` with their factor `β'`, the mapping conditions, or the factor `√2` on muted symbols. |
| 6.4.1.4 | SRS | `SrsSeq`, `SrsFreq`, `SrsBandwidth` | No contradiction found. Not modelled: the time position of the first symbol, cyclic shift and comb hopping, the SRS sequence group with hopping. |
| 7.2 | Downlink antenna ports | `Channels` | No contradiction found. Only the port numbers: the quasi co-location and channel inference rules are not modelled. |
| 7.3.1, 7.3.2 | PDSCH and PDCCH | `Channels`, `LayerMap` | No contradiction found. The VRB-to-PRB mapping of 7.3.1.6 is modelled with TS 38.214 (`TS38214/VrbPrb`), without the offset of DCI format 1_0 in a common search space nor the bundle rules of that case. The interleaver does not enforce the allowed values of `L` and `R`. Not modelled: the antenna port mapping of 7.3.1.4, the mapping to virtual resource blocks of 7.3.1.5, the PDCCH mapping of 7.3.2.5, the CORESET 0 rules and puncturing, the selection of the PDCCH scrambling identities. |
| 7.3.3 | PBCH scrambling and modulation | `Channels`, `Pbch` | No contradiction found. Fixed on 2026-12-23: `pbchV` had no value for `L̄max` = 10 and 20 (shared spectrum); the text uses three bits for every `L̄max` above 4. |
| 7.4.1.1, 7.4.1.2 | PDSCH DM-RS and PT-RS | `Dmrs*`, `Ptrs` | No contradiction found. Not modelled: PT-RS resource element offset table 7.4.1.2.2-1, the adjustments of the DM-RS positions, the enhanced DM-RS mapping of the PDSCH. Nor the selection of `n̄_SCID` and `λ̄`, the reference points of `k` and `l`, `l_0` and `l_1`, the shift of the DM-RS around a CORESET, the PT-RS sequence or the resource elements that PT-RS avoids. |
| 7.4.1.4, 7.4.2, 7.4.3 | PBCH DM-RS, synchronisation signals, SS/PBCH block | `Sync`, `Pbch` | The mapping order agrees with py3gpp and srsRAN (scenario `E2E-PBCH`). One defect in the PSS factor, above. Not modelled: block puncturing on 3 MHz carriers, `k_SSB`, the antenna port 4000, the cyclic prefix and subcarrier spacing of the block types, the zeros of the common resource blocks around the block, quasi co-location. |
| 7.4.1.5 | CSI-RS | `CsiRsSeq`, `CsiRsWeights`, `CsiRsTable` | One defect (density 0.5), fixed. Not modelled: the values placed on the resource elements, the frequency domain bitmap, the time domain locations `l0` and `l1`, the slot periodicity, the power rules, quasi co-location. |
| 7.4.1.7 | Positioning reference signals | `Prs` | No contradiction found. Not modelled: the slot and muting conditions of 7.4.1.7.4. Nor the reference point of `k`, the symbol range from the start symbol, or the exclusion of SS/PBCH block symbols. |
| 7.4.4, 7.4.5 | Wake-up and low-power synchronisation signals | `LpssOok` | No contradiction found. Only the on-off keying sequences are modelled. |

## Not modelled

PDCCH DM-RS (7.4.1.3), PUCCH DM-RS (6.4.1.3), RIM reference signals (5.3.3, 7.4.1.6), the PRACH
baseband signal (5.3.2), upconversion (5.4) and the whole of clause 8 (sidelink). There is nothing
to compare for these.

## Tables

The tables were not read again in this review. The precoding matrices (6.3.1.5-9 and later), PRACH,
sequence, SRS bandwidth, DM-RS port, CSI-RS aggregation and on-off keying tables are compared with
the official document by `tools/check_ts38211_tables.py` (2609 links, no difference on
2026-12-23). The other tables were not compared cell by cell here; their linked rows are judged in
the registry, and the unlinked ones (for example the DM-RS symbol positions and the CSI-RS
locations) were not checked by this review.
