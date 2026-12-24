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

## How complete is the specification

Validated links say that what is linked is right, not that everything is linked or modelled. At the
time of this review 3011 of the 6323 requirements of TS 38.211 are linked (48 %). Most of them are
cells of three tables: precoding matrices (clause 6.3.1.5), PRACH configurations (clause 6.3.3.2) and
layer mapping (clause 7.3.1.3). Outside these three clauses, 186 of 2932 requirements are linked.
Many sentences of the other clauses are modelled without a link, and many are not modelled at all.

## Read and compared

| Clause | Procedure | Module | Result |
|---|---|---|---|
| 4 | Time units, numerologies, frames, resource grid, resource blocks, bandwidth parts, MBS resource, timing | `Frame` | No contradiction found. Not modelled: the conditions on the timing advance, DAPS and group half-duplex conditions, the carrier aggregation slot offsets. `halfDuplexGapOk` omits conditions of the text (it has no link). |
| 5.1 | Modulation mapper | `Modulation` | No contradiction found. |
| 5.2.1, 5.2.2 | Gold and type 1 low-PAPR sequences | `Sequences` | No contradiction found. `type1Base` does not reject `v = 1` for short lengths: the caller must respect it. |
| 5.2.3 | Type 2 low-PAPR sequences | `Sequences` | Fixed the description: `type2` gives the sequence before the DFT, it claimed to be the sequence of the clause. The DFT is not modelled. |
| 5.3.1 | OFDM symbol and cyclic prefix lengths | `Ofdm` | No contradiction found. The baseband sum itself is not modelled. |
| 6.1 to 6.3.1 | Uplink ports, PUSCH scrambling, modulation, layer mapping, transform precoding, precoding | `Channels`, `LayerMap`, `Codebook*` | No contradiction found. Not modelled: selection of `n_ID` and `n_RNTI`, UCI placeholder bits, muting resources, VRB-to-PRB mapping of 6.3.1.7, inter-slot orthogonal cover codes. |
| 6.3.2 | PUCCH | `PucchSeq`, `PucchData`, `PucchFormats` | No contradiction found. |
| 6.3.3.1, 6.3.3.2 | PRACH sequences and configurations | `Prach*` | No contradiction found. |
| 6.4.1.1 | PUSCH DM-RS | `Dmrs`, `DmrsTables` | No contradiction found. Not modelled: the DM-RS symbol positions, the low-PAPR sequence with transform precoding and its hopping, the enhanced DM-RS mapping, the choice of the scrambling identities. |
| 6.4.1.2 | PUSCH PT-RS | `PtrsPusch`, `Ptrs` | No contradiction found. Not modelled: the sequence itself and the mapping without transform precoding (only the time index procedure is shared). |
| 6.4.1.4 | SRS | `SrsSeq`, `SrsFreq`, `SrsBandwidth` | No contradiction found. Not modelled: the time position of the first symbol, cyclic shift and comb hopping, the SRS sequence group with hopping. |
| 7.2 | Downlink antenna ports | `Channels` | No contradiction found. |
| 7.3.1, 7.3.2 | PDSCH and PDCCH | `Channels`, `LayerMap` | No contradiction found. The VRB-to-PRB mapping of 7.3.1.6 is modelled with TS 38.214 (`TS38214/VrbPrb`), without the offset of DCI format 1_0 in a common search space nor the bundle rules of that case. The interleaver does not enforce the allowed values of `L` and `R`. |
| 7.3.3 | PBCH scrambling and modulation | `Channels`, `Pbch` | No contradiction found. Fixed on 2026-12-23: `pbchV` had no value for `L̄max` = 10 and 20 (shared spectrum); the text uses three bits for every `L̄max` above 4. |
| 7.4.1.1, 7.4.1.2 | PDSCH DM-RS and PT-RS | `Dmrs*`, `Ptrs` | No contradiction found. Not modelled: PT-RS resource element offset table 7.4.1.2.2-1, the adjustments of the DM-RS positions. |
| 7.4.1.4, 7.4.2, 7.4.3 | PBCH DM-RS, synchronisation signals, SS/PBCH block | `Sync`, `Pbch` | The mapping order agrees with py3gpp and srsRAN (scenario `E2E-PBCH`). One defect in the PSS factor, above. Not modelled: block puncturing on 3 MHz carriers, `k_SSB`, the antenna port 4000, the cyclic prefix and subcarrier spacing of the block types, the zeros of the common resource blocks around the block, quasi co-location. |
| 7.4.1.5 | CSI-RS | `CsiRsSeq`, `CsiRsWeights`, `CsiRsTable` | No contradiction found. |
| 7.4.1.7 | Positioning reference signals | `Prs` | No contradiction found. Not modelled: the slot and muting conditions of 7.4.1.7.4. |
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
