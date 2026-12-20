# Items written from knowledge, not from the converted specification

Single repository-wide registry. Every formula, table, layout or value that was **not**
extracted from the converted specification text (equations and table cells lost in the
conversion, content defined in another document) has one row here, so that it can be
double-checked later if an inconsistency shows up. Every contributor (threads, local
agents) adds a row in the same pull request that introduces such an item.

Columns: TS, clause, Lean declaration, AMB id (see `ambiguities.md`), reason, check status.
Check status: `unchecked` (from knowledge only), `diff` (differential test against an
independent implementation), `raw` (compared with the locally converted text that contains
equations, e.g. with libreoffice-math installed).

| TS | Clause | Lean declaration | AMB | Reason | Check |
|----|--------|------------------|-----|--------|-------|
| 38.211 | 4.1 | `FiveGLean.TS38211.kappa`, `Tc` | 3850 | T_c = 1/(Δf_max·N_f), κ = 64 equations lost | raw |
| 38.211 | 4.4.4.x | `crbOfInterlace` (Frame.lean) | 3850 | interlace map formula lost | raw |
| 38.211 | 4.3.x | timing advance and transition time values (Frame.lean) | 3850 | equations and table cells lost | unchecked |
| 38.211 | 5.1 | constellations in `Modulation.lean` (π/2-BPSK to 1024QAM) | 3850 | recursive amplitude formulas lost | diff |
| 38.211 | 5.2.1 | `lfsr`, `x1`, `x2`, `gold` (Sequences.lean) | 3850 | Gold sequence equations lost | diff |
| 38.211 | 5.2.2 | `zcRoot`, `zcBase`, `type1Base`, `type1` (Sequences.lean) | 3850 | base sequence equations lost | raw, diff |
| 38.211 | 5.2.2.2 | `zcBase` case M_ZC = 30 (`e^{-jπ(u+1)(n+1)(n+2)/31}`) | 3851 | closed form lost | raw |
| 38.211 | 5.2.3.1 | `type2` (c_init is a parameter) | 3851 | c_init of type 2 not in text | unchecked |
| 38.211 | 5.3.1 | `nU`, `nCp`, `nStart` (Ofdm.lean) | 3850 | N_u and N_CP equations lost | raw |
| 38.211 | 7.3.1.1, 6.3.1.1, 7.3.2.3, 7.4.1.4 | `pdschCinit`, `puschCinit`, `pdcchCinit`, `pbchCinit` (Channels.lean) | 3850 | scrambling c_init equations lost | raw |
| 38.211 | 7.3.1.3 | `layerMap` (Channels.lean) | 3850 | layer mapping table cells lost | raw |
| 38.211 | 7.3.2.2 | `reggInterleave` (Channels.lean) | 3850 | CCE-to-REG interleaver equations lost | raw |
| 38.211 | 7.4.2 | PSS/SSS m-sequences, `reKind`, `pbchDmrsCinit` (Sync.lean) | 3850 | equations lost | raw, diff |
| 38.211 | 6.3.3.1 | PRACH formats N_u, N_CP, `dU`, `restrictedA`, `restrictedB`, `cyclicShiftRestricted` (Prach.lean) | 3852 | equations lost | raw, diff |
| 38.211 | 7.4.1.1.2, 6.4.1.1.3 | DM-RS tables (`DmrsTables.lean`, in progress) | 3850 | merged or blank cells in the converted tables | unchecked |
| 38.211 | 7.4.1.1.1, 6.4.1.1.3 | `Dmrs.cinit`, `Dmrs.subcarrier` (Dmrs.lean) | 3850 | equations lost | raw |
| 38.211 | 6.3.2.2.1, 6.3.2.2.2 | `PucchSeq.uv` (f_gh, v equations), `PucchSeq.ncs` | 3853 | equations lost; c_init and Tables 6.3.2.4.1-1/2 read from text | unchecked |
| 38.211 | 6.4.1.4.2, 6.4.1.4.3 | `SrsSeq.*` | none | nothing from memory: all equations are in the converted text; `msc` and `kTcPort` rows transcribed from it | raw |
| 38.211 | 7.4.1.2.2 | `Ptrs.kRefRb`, `Ptrs.subcarrier`; table 7.4.1.2.2-1 not encoded | 3854 | equation and table cells lost (the time-index procedure `Ptrs.times` is from the text) | unchecked |
| 38.211 | 7.4.1.5.2, 7.4.1.5.3 | `CsiRsSeq.*` | none | nothing from memory: equations are in the converted text; Tables 7.4.1.5.3-1 to -5 are not encoded | raw |
| 38.211 | 7.4.1.7.2, 7.4.1.7.3 | `Prs.*` | none | nothing from memory: equations and Table 7.4.1.7.3-1 are in the converted text | raw |
| 38.211 | 6.3.3.2 | `PrachConfig.fr1Paired`, `fr1Unpaired`, `fr2Unpaired` | none | nothing from memory: generated from the converted HTML tables | raw |
| 38.211 | 6.4.1.4.3 | `SrsBandwidth.table` | none | nothing from memory: generated from the converted table | raw |
| 38.214 | 5.1.2.1 to 6.1.4.2 | SLIV, RIV, N_RE, N_info, TBS quantisation, N_RBG (TS38214 modules) | 3801 | equations lost | diff |
| 38.213 | 5, 6, 7.1.1, 7.7, 9.2.5, 9.2.6, 10.1, 10.4 | UL power control, PDCCH monitoring, UCI, RACH (TS38213 modules) | 3801 | equations lost | diff |
| 38.214 | 5.2.2.2 | CSI codebooks and amplitude tables (CsiTypeI, CsiTypeII) | 3811 | codebook table bodies lost | unchecked |
| 38.213 | 13 | Type0-PDCCH tables 13-7 to 13-15A (Type0Pdcch.lean) | 3821 | column heads, conditions, X lost | unchecked |
| 38.213 | 11.2 to 11.4 | group common DCI group sizes and bit order (GroupCommonDci.lean) | 3823 | symbol counts lost | unchecked |
| 38.214 | 5.1.2.2.2 | VRB-to-PRB interleaver (VrbPrb.lean) | 3832 | defined in TS 38.211, not in the set | unchecked |
| 38.214 | 5.1.2.3 | PRG sizes (VrbPrb.lean) | 3833 | equations lost | unchecked |
| 38.214 | 5.2.2.3.1 | CSI-RS row table (Table 7.4.1.5.3-1 of 38.211) | 3834 | table in TS 38.211 | unchecked |
| 38.214 | 5.2.2.3.1, 5.2.2.4 | CSI-RS bandwidth, CSI-IM patterns | 3835 | equations lost | unchecked |
| 38.214 | 6.2.1 | SRS slot equations (Srs.lean) | 3836 | equations lost | unchecked |
| 38.214 | 5.3 | `T_proc,1` and Tables 5.3-1, 5.3-2 (SpsCg.lean) | 3837 | equation and cells lost | unchecked |
| 38.214 | 6.3.1, 6.3.2 | frequency hopping starting RB equations | 3838 | equations lost | unchecked |
