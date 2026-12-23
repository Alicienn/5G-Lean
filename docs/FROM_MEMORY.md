# Items written from knowledge, not from the converted specification

Single repository-wide registry. Every formula, table, layout or value that was **not**
extracted from the converted specification text (equations and table cells lost in the
conversion, content defined in another document) has one row here, so that it can be
double-checked later if an inconsistency shows up. Every contributor (threads, local
agents) adds a row in the same pull request that introduces such an item.

Columns: TS, clause, Lean declaration, AMB id (see `ambiguities.md`), reason, check status.
Check status: `unchecked` (from knowledge only), `diff` (differential test against an
independent implementation), `raw` (compared with the locally converted text that contains
equations, e.g. with libreoffice-math installed), `spec` (compared with the equation objects
or the rendered tables of the locked document, which also covers the objects that the
conversion leaves blank).

| TS | Clause | Lean declaration | AMB | Reason | Check |
|----|--------|------------------|-----|--------|-------|
| 38.401 | 9.1 | `FiveGLean.TS38401.sfn` | 3840101 | SFN formula lost: SFN = time mod period(SFN), time in 10 ms units, period 1024 | spec (rendered clause 9.1) |
| 24.554 | 11.2.12 | `FiveGLean.TS24554.IE.bcdDigits` | - | the clause asks for BCD but gives no digit order; low nibble first taken from the usual 24.501 convention | spec (figure 11.2.12.1) |
| 38.300 | 4.7.4.5 | `FiveGLean.TS38300.iabDuDlTiming` | none | the combination TA/2 + T_delta is not in TS 38.300 (it is in TS 38.213 clause 14, whose equations are lost in conversion) | spec (TS 38.213 clause 14, `T_delta` standing for the whole correction term) |
| 38.300 | 16.14.2.2 | `FiveGLean.TS38300.preCompensatedTa` | none | the RTT up to the reference point is taken as service link RTT plus common TA; the exact TA formula is in TS 38.211 clause 4.3, equations lost in conversion | spec (TS 38.211 clause 4.3.1) |
| 38.300 | 16.16 | `FiveGLean.TS38300.markEcn` | none | ECN codepoint values (01 is ECT(1), 11 is CE, only L4S traffic marked) come from IETF RFC 3168 and RFC 9331 | spec (RFC 3168, RFC 9331) |
| 29.565 | 5.2.2.8 | `FiveGLean.TS29565.PtpPortState` | none | the PTP port states other than Leader, Follower and Passive are those of IEEE 1588; TS 29.565 names only the three active ones | unchecked |
| 38.211 | 4.1 | `FiveGLean.TS38211.kappa`, `Tc` | 3850 | T_c = 1/(Δf_max·N_f), κ = 64 equations lost | raw |
| 38.211 | 4.4.4.x | `crbOfInterlace` (Frame.lean) | 3850 | interlace map formula lost | raw |
| 38.211 | 4.3.x | timing advance and transition time values (Frame.lean) | 3850 | equations and table cells lost; verified: Table 4.3.2-3 and the T_TA sum | spec |
| 38.211 | 5.1 | constellations in `Modulation.lean` (π/2-BPSK to 1024QAM) | 3850 | recursive amplitude formulas lost; verified against clauses 5.1.1 to 5.1.7 | spec, diff |
| 38.211 | 5.2.1 | `lfsr`, `x1`, `x2`, `gold` (Sequences.lean) | 3850 | Gold sequence equations lost; verified against clause 5.2.1 | spec, diff |
| 38.211 | 5.2.2 | `zcRoot`, `zcBase`, `type1Base`, `type1` (Sequences.lean) | 3850 | base sequence equations lost | raw, diff |
| 38.211 | 5.2.2.2 | `zcBase` case M_ZC = 30 (`e^{-jπ(u+1)(n+1)(n+2)/31}`) | 3851 | closed form lost | raw |
| 38.211 | 5.2.3.1 | `type2` (c_init is a parameter) | 3851 | c_init of type 2 not in text; verified: clause 5.2.3 leaves c_init to the application | spec |
| 37.355 | 6.4.3, 6.5.2.2 | `FiveGLean.TS37355.NrCommon.scaledBound`, `integrityBound` | 3735503 | `K` taken as the absolute value of `normInv(IRallocation / 2)`; `normInv` is not defined in the specification | unchecked |
| 37.355 | 6.5.1.2 | `FiveGLean.TS37355.Otdoa.neighbourSlot` | none | the text does not give the formula; (reference slot + offset) mod 20 assumes 20 slots per LTE radio frame | unchecked |
| 37.355 | (ASN.1 chain) | `tools/asn1_to_lean.py` (`UTCTime`) | none | UTCTime is encoded by PER as a VisibleString (X.680, X.691, not 3GPP documents) | diff |
| 37.213 | 4.1.1, 4.2.1.1 | `drawCounter`, `selectChannel` | none | the uniform random draw is modelled as an external number reduced modulo the range size | unchecked |
| 37.213 | 4.1.5, 4.2.3, 4.5.5 | `tMax` | none | `3.16228e-8` read as `10^-7.5` and `10 log10(20)` taken as 13.010 dB (arithmetic, not spec text); the logarithm of the bandwidth is an input | diff |
| 38.211 | 5.3.1 | `nU`, `nCp`, `nStart` (Ofdm.lean) | 3850 | N_u and N_CP equations lost | raw |
| 38.211 | 7.3.1.1, 6.3.1.1, 7.3.2.3, 7.4.1.4 | `pdschCinit`, `puschCinit`, `pdcchCinit`, `pbchCinit` (Channels.lean) | 3850 | scrambling c_init equations lost | raw |
| 38.211 | 7.3.1.3 | `layerMap` (Channels.lean) | 3850 | layer mapping table cells lost | raw |
| 38.211 | 7.3.2.2 | `reggInterleave` (Channels.lean) | 3850 | CCE-to-REG interleaver equations lost | raw |
| 38.211 | 7.4.2 | PSS/SSS m-sequences, `reKind`, `pbchDmrsCinit` (Sync.lean) | 3850 | equations lost | raw, diff |
| 38.211 | 6.3.3.1 | PRACH formats N_u, N_CP, `dU`, `restrictedA`, `restrictedB`, `cyclicShiftRestricted` (Prach.lean) | 3852 | equations lost | raw, diff |
| 38.211 | 7.4.1.1.2, 6.4.1.1.3 | DM-RS tables (`DmrsTables.lean`, in progress) | 3850 | merged or blank cells in the converted tables; verified: Tables 7.4.1.1.2-1/2 and 6.4.1.1.3-1/2 | spec |
| 38.211 | 7.4.1.1.1, 6.4.1.1.3 | `Dmrs.cinit`, `Dmrs.subcarrier` (Dmrs.lean) | 3850 | equations lost | raw |
| 38.211 | 6.3.2.2.1, 6.3.2.2.2 | `PucchSeq.uv` (f_gh, v equations), `PucchSeq.ncs` | 3853 | equations lost; c_init and Tables 6.3.2.4.1-1/2 read from text; corrected: f_gh with hopping enabled reads c(8(2n_sf+n_hop)+m), not c(8n_sf+m) | spec, diff |
| 38.211 | 6.4.1.4.2, 6.4.1.4.3 | `SrsSeq.*` | none | nothing from memory: all equations are in the converted text; `msc` and `kTcPort` rows transcribed from it | raw |
| 38.211 | 7.4.1.2.2 | `Ptrs.kRefRb`, `Ptrs.subcarrier`; table 7.4.1.2.2-1 not encoded | 3854 | equation and table cells lost (the time-index procedure `Ptrs.times` is from the text); verified | spec |
| 38.211 | 6.4.1.2.1.2, 6.4.1.2.2.2 | `PtrsPusch.*` | none | nothing from memory: transcribed from the converted text; the reading of Table 6.4.1.2.2.2-1 cases (s, k, n) follows the text | raw |
| 38.211 | 7.4.1.5.2, 7.4.1.5.3 | `CsiRsSeq.*` | none | nothing from memory: equations are in the converted text; Tables 7.4.1.5.3-1 to -5 are not encoded | raw |
| 38.211 | 7.4.1.7.2, 7.4.1.7.3 | `Prs.*` | none | nothing from memory: equations and Table 7.4.1.7.3-1 are in the converted text | raw |
| 38.211 | 6.3.3.2 | `PrachConfig.fr1Paired`, `fr1Unpaired`, `fr2Unpaired` | none | nothing from memory: generated from the converted HTML tables | raw |
| 38.211 | 6.4.1.4.3 | `SrsBandwidth.table` | none | nothing from memory: generated from the converted table | raw |
| 38.211 | 6.4.1.4.3 | `SrsFreq.*` | none | nothing from memory: all equations are in the converted text | raw |
| 38.211 | 7.4.1.5.3 | `CsiRsTable.table` (Table 7.4.1.5.3-1; tables -2 to -5 not yet encoded) | none | nothing from memory: generated by tools/gen_csirs_locations.py | raw |
| 38.211 | 7.4.1.5.3 | `CsiRsWeights.*` (Tables -2 to -6) | none | nothing from memory: generated by tools/gen_csirs_weights.py | raw |
| 38.211 | 6.3.2.5, 6.3.2.6 | `PucchData.*` | none | nothing from memory: pseudo-code and equations are in the converted text; the format 3 data index equation was transcribed | raw |
| 38.211 | 7.4.1.1.2 | `DmrsPositions.typeA` | 3855 | type A single-symbol columns read from the damaged converted table, `l_1` kept symbolic; verified: Table 7.4.1.1.2-3 | spec |
| 38.214 | 5.1.2.1 to 6.1.4.2 | SLIV, RIV, N_RE, N_info, TBS quantisation, N_RBG (TS38214 modules) | 3801 | equations lost | spec (corrected: `sliv` uses 14 symbols for the extended cyclic prefix too); N_RBG and RBG sizes, N_RE, N_info and TBS quantisation, RIV verified |
| 38.213 | 7.1.1, 7.2.1, 7.3.1, 7.7, 9.2.1, 9.2.3, 10.1 | power formulas, TPC tables, power headroom, Msg3 ramp-up, common and dedicated PUCCH resource index, CCE hashing | 3801 | equations lost | spec (corrected: `phType1Reference` omitted the closed loop state f(i, 0)) |
| 38.213 | 5, 6, 7.4, 8.1 to 8.3, 9.2.4 to 9.2.6, 10.1, 10.4 | radio link monitoring, link recovery, PRACH, RAR, Msg3, SR, PUCCH overlap and repetition, PDCCH budget and search space set groups (LinkRecovery, RandomAccess, PucchOverlap, PucchRepetition, PdcchBudget) | 3801 | equations lost | spec (corrected: recovery window start `n + 4 + 2^μ k_mac`; SR occasion in symbols has no offset; two PUCCH repetitions use both spatial settings; `N_cells^cap`; Msg3 slot `2^μ K_offset`) |
| 38.213 | 9.1 and other clauses of TS38213 modules | HARQ-ACK codebooks (HarqAck, HarqAckExtra), bandwidth parts, slot formats | 3801 | pseudo-code variables lost | spec (rendered pages and source tables; corrected: one bit counter DAI `T_D = 2` was not modelled; `N_TB,max` with spatial bundling and NDI feedback; bundled Type-3 bit repeated `N_TB,max` times; slot configuration periods for `μ_ref` 5 and 6; added the interlace and Type 2 uplink adaptation conditions) |
| 38.214 | 5.2.2.2 | CsiTypeI and CsiTypeII: Type I Tables 5.2.2.2.1-2 to -4, Type II and enhanced Type II amplitude tables, parameter combinations, DFT index selection | 3811 | codebook table bodies lost | spec (corrected: `minitOf` maps `i_{1,5}` to `M_initial` as `i_{1,5} - 2M`, or 0) |
| 38.214 | 5.2.1.4, 5.2.2.2, 5.2.2.5, 5.2.5 | rest of CsiTypeI (single and multi panel ranges, restriction bitmaps), Type II PMI payload, CSI reference resource, report slot, report priority | 3811 | equations and table bodies lost | spec (corrected: `MpRange.size` added the sizes of `i_1` and `i_2` instead of multiplying them) |
| 38.214 | 5.2.1.4.3, 5.2.1.4.4 | L1-RSRP and L1-SINR bins (CsiBeam.lean) | 38214-CSI-1 | bins defined in TS 38.133 tables 10.1.6.1 and 10.1.16.1 | spec (corrected: the L1-RSRP index runs from 16 to 113, not 0 to 97) |
| 38.213 | 13 | Type0-PDCCH tables 13-7 to 13-15A (Type0Pdcch.lean) | 3821 | column heads, conditions, X lost | spec (tables 13-6 to 13-17 compared; corrected: pattern 1 slot pair n0+4 and n0+8 and X = 1.25 or 0.625 ms for 480 and 960 kHz) |
| 38.213 | 11.2 to 11.4 | group common DCI group sizes and bit order (GroupCommonDci.lean) | 3823 | symbol counts lost | spec (corrected: DCI format 2_4 puts the floor-sized symbol and PRB groups first) |
| 38.214 | 5.1.2.2.2 | VRB-to-PRB interleaver (VrbPrb.lean) | 3832 | defined in TS 38.211, not in the set | spec (compared with TS 38.211 clause 7.3.1.6) |
| 38.214 | 5.1.2.3 | PRG sizes (VrbPrb.lean) | 3833 | equations lost | spec (corrected: wideband PRG needs more than half of the bandwidth part) |
| 38.214 | 5.2.2.3.1 | CSI-RS row table (Table 7.4.1.5.3-1 of 38.211) | 3834 | table in TS 38.211 | spec (compared with TS 38.211 Table 7.4.1.5.3-1) |
| 38.214 | 5.2.2.3.1, 5.2.2.4 | CSI-RS bandwidth, CSI-IM patterns | 3835 | equations lost | spec |
| 38.214 | 6.2.1 | SRS slot equations (Srs.lean) | 3836 | equations lost | spec |
| 38.214 | 5.3 | `T_proc,1` and Tables 5.3-1, 5.3-2 (SpsCg.lean) | 3837 | equation and cells lost | spec (corrected: `T_proc,1` omitted d3; Tables 5.3-1 and 5.3-2 verified) |
| 38.214 | 6.3.1, 6.3.2 | frequency hopping starting RB equations | 3838 | equations lost | spec |
| 38.211 | 7.4.1.1.2 | `DmrsPositionsB` single type B `l_d = 6, 7`, double type B `l_d = 6` (cells emptied by merged cells) | 3855 | pattern of neighbouring rows; verified: Tables 7.4.1.1.2-3/4, filled cells included | spec |
| 38.211 | 6.3.1.5 | `Codebook.tbl1` TPMI 2 to 5 (Table 6.3.1.5-1) | 3856 | four cells emptied in the conversion; verified: Table 6.3.1.5-1 | spec |
| 38.211 | 6.3.1.5 | `Codebook8F.extra29/39/40` explicit codewords (nested `matrix` cells decoded by hand), `Codebook8Sub.tbl38` | 3857 | nested LaTeX matrices in the conversion; verified: Tables 6.3.1.5-29/38/39/40 | spec |
| 33.501 | 6.1.3.2 | `FiveGLean.TS33501.usimRun` (freshness rule `SQN_MS < SQN <= SQN_MS + delta`) | none | the USIM behaviour belongs to TS 33.102 (Annex C.1.1 sequence number management, simple window rule), not to TS 33.501; `delta` is a parameter | unchecked |
| 33.501 | 6.1.3.2 | `FiveGLean.TS33501.autsOf`, `udmResync` | none | AUTS = `(SQN_MS xor AK*) \|\| MAC-S` with `MAC-S = f1*(K, SQN_MS, RAND, AMF = 0000)` is TS 33.102 clauses 6.3.3 and 6.3.5; AUTS checked against the Milenage `f1*` and `f5*` of TS 35.206 only by the round trip test | unchecked |
| 38.413 | 9.3.1.198, 9.3.1.199 | `Descriptive.capacityClassValue`, `Descriptive.capacityValue` linear formulas ("linear relation", "linear scale") | none | the spec gives no formula, one reading chosen | unchecked |
| 38.413 | 9.3.3.21 | `Descriptive.isPrintableChar` PrintableString alphabet | none | alphabet defined in X.680, not in the TS | unchecked |
| 26.114 | 6.2.5.2 | `FiveGLean.TS26114.amrBits`, `amrWbBits` | none | speech bits per AMR and AMR-WB mode come from TS 26.101 and TS 26.201, not converted here; checked against the b=AS example of the clause | spec (TS 26.101 and TS 26.201) |
| 26.114 | 6.2.5.2 | `FiveGLean.TS26114.evsPrimaryAs` | none | EVS header-full layout (one ToC octet and one CMR octet) comes from TS 26.445; checked against the b=AS example of the clause (42 kbit/s) | spec (TS 26.445 annex A: the CMR byte is optional and counted as the worst case) |
| 29.503 | 5.4.2.1 | `FiveGLean.TS29503.Ueau.selectMethod` | 2950301 | "EAP based" for N5GC devices behind a cable RG: EAP-TLS chosen when the provisioned method is 5G AKA or none (TS 33.501 Annex O) | unchecked |
| 29.503 | 5.4.2.2.2 | `FiveGLean.TS29503.Ueau.resolve` | - | anonymous SUPI written as `anonymous@<realm>` (NAI form of TS 23.003) | unchecked |
| 29.501 | 4.6.1.1.1.2 | `resolveLocation` reference resolution (RFC 3986 clause 5, simplified) | none | defined in RFC 3986, not in the TS | spec (RFC 3986; corrected: network path, query only and empty references) |
| 29.501 | 4.6.1.1.1.2, 4.4.1 | `isIpHost`, `hostIsFqdn` lexical tests | none | the TS does not define FQDN or IP syntax | unchecked |
| 29.501 | 5.1.2, 5.1.3.2, 5.1.4 | `looksPlural` (suffix `s`), noun and verb dictionaries as parameters, `toLowerWithHyphen` | none | the TS gives examples only, no algorithm | unchecked |
| 29.504 | 5.2.2 to 5.2.2.5 | `FiveGLean.TS29504.get`, `createPut`, `createPost`, `delete`, `execute` | none | cause names MANDATORY_IE_INCORRECT and MANDATORY_IE_MISSING (TS 29.500), 304 for If-None-Match (RFC 9110); the choice of CREATION_NOT_ALLOWED for a wrong archetype and of 404 for unmatched filters is ours | spec (RFC 9110 and TS 29.500; the choice of `CREATION_NOT_ALLOWED` and 404 stays ours) |
| 29.504 | 5.2.2.6 | `FiveGLean.TS29504.update`, `subscribe` | none | status codes 405 and 400 and the https scheme of the stateless UDM callback are not given by the TS | unchecked |
| 29.504 | 6.1.2.2 | `FiveGLean.TS29504.ContentType.mediaType` (`application/json`), `strongValidator` (`W/` prefix) | none | RFC 8259 and RFC 9110 syntax | spec (RFC 8259, RFC 9110) |
| 29.507 | 5.1 | `FiveGLean.TS29507.Api.apiUri` | none | the placeholders of the URI template `{apiRoot}/<apiName>/<apiVersion>/<apiSpecificResourceUriPart>` are lost in the conversion; structure from TS 29.501 clause 4.4.1 | spec (rendered clause 5.1) |
| 29.507 | 4.2.4.3 | `FiveGLean.TS29507.Notify.withAuthority` | none | the authority component of a URI (`scheme://authority/path`) is defined by RFC 3986, not by the TS | spec (RFC 3986) |
| 33.501 | 6.1.3.2 | `FiveGLean.TS33501.separationBit` | none | position of the AMF separation bit in AUTN (TS 33.102, not in the converted text of TS 33.501) | spec (TS 33.102) |
| 29.510 | 6.1.6.2.47 | `FiveGLean.TS29510.Data.Info.tbcd` | none | TBCD nibble order and `0xF` filler are defined outside the TS | spec (TS 29.002) |
| 29.510 | 6.1.3.6.2 | `FiveGLean.TS29510.Data.isUuidV4` | none | UUID version and variant characters are defined in RFC 9562 | spec (RFC 9562) |
| 29.510 | 6.1.6.2.46 | `FiveGLean.TS29510.Data.Info.lmfAnNodeTypes` values `GNB`, `NG_ENB` | none | the TS names "gNB or NG-eNB", the enumeration strings are from TS 29.572 | spec (TS 29.510 OpenAPI `AnNodeType`) |
| 29.519 | 5.4.1 | `FiveGLean.TS29519.isBitRateText` (Common.lean) | | the sentence says "formatted as follows", the list items are those of the TS 29.571 BitRate pattern | spec (TS 29.571 `BitRate` pattern) |
| 29.519 | 6.4.2.15 etc. | `FiveGLean.TS29519.isHeaderValue` (Conditions.lean) | | header value rule of IETF RFC 9110 clause 6.3 (another document) | spec (RFC 9110) |
| 33.501 | 6.16.2.3 | `FiveGLean.TS33501.shortResumeMacI` | none | the 16-bit token is taken as the 16 least significant bits of the MAC, by analogy with clause 6.11 (clause 6.16.2.3 only gives the length) | spec (TS 36.331) |
| 33.501 | 13.1.0 | `FiveGLean.TS33501.forbiddenVersions`, `endpointConforms`, `negotiateVersion` | none | the TLS profile is in TS 33.210 clause 6.2 (read from the specification text there, not from the converted TS 33.501): TLS 1.2 and 1.3 shall be supported, SSL 2.0, SSL 3.0, TLS 1.0 and 1.1 shall not, `psk_ke` and `ffdhe2048` shall not be supported for TLS 1.3; "highest common version" selection is the TLS rule of RFC 8446 | unchecked |
| 33.501 | 13.2.3.4, 13.2.4.7 | `FiveGLean.TS33501.segCovers`, `pathCovers` | none | clause 13.2.3.4 says "Wildcards may be used to specify paths" without giving a syntax; the model uses `/` separated segments where `*` matches exactly one segment | unchecked |
| 29.512 | 4.2.5.2 | `FiveGLean.TS29512.DeleteResponse.status` 404 for an unknown resource | none | generic HTTP semantics, not stated in the Delete clauses | unchecked |
| 29.512 | 5.6.1 | `FiveGLean.TS29512.formatBitRate`, `BitRateUnit.text` | none | the "number unit" text form of a bit rate and its unit names come from TS 29.571; the sentence in 29.512 refers to a format that is not in the extracted text | spec (TS 29.571) |
| 29.571 | 5.3.2 | `FiveGLean.TS29571.isUuidV4` | none | position of the version digit of a UUID is defined in IETF RFC 9562, not in the TS | spec (RFC 9562) |
| 29.573 | 5.3.3.2.1 | `FiveGLean.TS29573.arrivalFqdns` narrows by `Via` only when the certificate names several FQDNs | none | the NOTE speaks of a certificate "for different SEPPs"; counting more than one FQDN as different SEPPs is the model's reading | unchecked |
| 29.573 | 5.3.2.3 | `FiveGLean.TS29573.base64url` | none | the base64url alphabet is from IETF RFC 4648 clause 5, not reproduced in the TS | unchecked |
| 29.573 | 6.2.5.2.8 | `FiveGLean.TS29573.escapeToken`, `unescapeToken` | none | the escaping `~0` and `~1` of JSON pointers is from IETF RFC 6901 | unchecked |
| 29.573 | 5.3.2.4 | header names `authorization`, `content-encoding`, `3gpp-sbi-message-priority` | none | lower case spelling of HTTP/2 field names (IETF RFC 9113) | unchecked |
| 29.573 | 4.3.2.2 | `FiveGLean.TS29573.responseHeaders` value `gzip` | none | content coding token of IETF RFC 9110 | unchecked |
| 29.573 | 5.3.3.4 | `FiveGLean.TS29573.pingDue` | none | sending the PING one time unit before the peer timer ends is a choice of the model; the TS only asks to keep the connection alive | unchecked |
| 33.501 | A.3 | `FiveGLean.TS33501.ckIkPrime` | none | FC value 0x20, the parameter order and the split of the output into CK' and IK' come from TS 33.402 clause A.2, not converted here | spec (TS 33.402 clause A.2) |
| 33.501 | 6.7.3.6, 10 | `AlgorithmLists.withoutNullUnless`, `amfSmcCommand_no_nia0` | none | the clause only says that the rules for selecting NIA0 are in clause 10; removing NIA0 from the operator list unless that clause allows it is the model's reading | unchecked |
| 33.501 | 6.7.2 | `ueVerifiesCommand` | none | "the UE security capabilities sent by the AMF match the ones stored in the UE" is read as equality of the 5G capability lists; the replay of EPS capabilities (TS 24.501) is not modelled | unchecked |
| 33.501 | 6.7.3.6 | `emergencyCapsToRan` | none | EIA0, EEA0, NIA0 and NEA0 are modelled as the single identity 0 of the one list per protection kind; the EPS algorithm bits are not separate | unchecked |
| 33.501 | 6.9.2.3.2, 6.9.2.3.4, 6.9.4.4 | `FiveGLean.TS33501.UeAs`, `NetAs`, `UeAs.handover`, `NetAs.pathSwitch` (AsKeyChaining.lean) | none | modelling choices the clauses leave open (finding F33501-K1): the UE synchronises NH on the K_AMF its AS keys are based on (`asKamf`) until the NSCI arrives; keySetChangeIndicator applies to exactly one further handover and the target gNB does not carry it; after a key set change the UE's NH position restarts at the temporary K_gNB with NCC 0; the initial K_gNB uses the uplink COUNT of the NAS SMC Complete | unchecked |
| 33.501 | A.3 to A.16 | `FiveGLean.TS33501.CollisionFree` (KeySeparation.lean) | none | collision resistance of HMAC-SHA-256 is a hypothesis of the freshness and separation theorems, not a statement of the TS | unchecked |
| 29.509 | 6.1.6.3.2 | `FiveGLean.TS29509.counterOctets` | none | big-endian two octets for CounterSoR and CounterUPU as KDF input | spec (TS 33.501 clause 6.14.2.3 (16 bit counter)) |
| 29.509 | B.2 | `FiveGLean.TS29509.tlsKausf` | none | K_AUSF is the first 256 bits of the EAP-TLS EMSK (TS 33.501 annex B, not checked against the converted text) | spec (TS 33.501) |
| 29.509 | 5.3.2.2.1 | `FiveGLean.TS29509.sorExtra` | none | choice of the P2 input of TS 33.501 annex A.17 (transparent information, else the list or secured packet) | spec (TS 33.501 annex A.17) |
| 23.401 | 5.4.5 | `TS23401.freshPti` (PTI values 1 to 254) | none | the PTI value range is defined in TS 24.007 / 24.301, not in the clause text | spec (TS 24.007 table 11.6) |
| 23.401 | 5.3.1.2.6 | `TS23401.prefixExclude` (option code 67 for OPTION_PD_EXCLUDE) | none | the value is defined in IETF RFC 6603, not in the clause text | spec (RFC 6603) |
| 24.229 | 5.1.1.2.1 | `rfc5626Defaults`, `retryUpperBound`, `retryDelay` (UeRegisterResponse.lean) | | RFC 5626 clause 4.5 flow recovery timers, defined outside the TS | spec (RFC 5626 clause 4.5) |
| 24.229 | 5.1.1.2.1, 7.2.17 | `instanceId`, `withResponseSource` URN strings (UeRegister.lean, UeRegisterResponse.lean) | | URN formats of RFC 7254 and RFC 7255 and of clause 7.2.17 not yet extracted | spec (clause 7.2.17, RFC 7254, RFC 8464; corrected: MEID URN is `urn:3gpp2:meid:`, `Response-Source` value follows the ABNF) |
| 24.229 | 5.1.1.6.1 | `deregContact` case `.all` (UeDeregister.lean) | | the value "*" of the Contact header field is lost in the converted text (RFC 3261 wildcard) | spec (RFC 3261) |
| 29.531 | 5.2.2.2.2, 5.2.2.2.4 | `FiveGLean.TS29531.compatible`, `configuredSnssais` | none | NSSRG rule (simultaneous S-NSSAIs share a group; without UE support, only those compatible with the default ones) is TS 23.501 clause 5.15.12, not in this TS | spec (TS 23.501 clause 5.15.12; corrected: a UE without NSSRG support gets only S-NSSAIs sharing all NSSRG values of the defaults) |
| 29.531 | 6.1.6.2.6 | `FiveGLean.TS29531.maxAllowed` | none | the limit of 8 allowed S-NSSAIs is in TS 24.501, only referenced by this TS | spec (TS 24.501) |
| 29.531 | 6.1.6.2.2 | `FiveGLean.TS29531.targetCandidates` | none | selection of Target NSSAI S-NSSAIs follows TS 23.501 clause 5.3.4.3.3, only referenced by this TS | spec (TS 23.501 clause 5.3.4.3.3) |
| 29.531 | 5.2.1 | `FiveGLean.TS29531.homeNssfAddress` | none | self-constructed NSSF FQDN format of TS 23.003 | spec (TS 23.003 clause 28.3.2.4.2) |
| 29.531 | 6.2.3.2.3 | `FiveGLean.TS29531.avPut` | none | choice: the whole PUT is rejected when any provided S-NSSAI is unsupported in the PLMN | unchecked |
| 36.133 | 9.1.4, 9.1.7, 9.1.17.1, 7.2.2 | `FiveGLean.TS36133.rsrpReport`, `rsrqReport`, `rsSinrReport`, `timerToleranceMs` | 3613301 | comparison signs of the tables lost in the conversion, restored by analogy | spec (rendered tables) |
| 36.133 | 8.1.2.4.21.1.1, 8.17.4.1 | `FiveGLean.TS36133.periodMs`, `highSpeedStepMs` | | multiplication signs of the period tables lost ("Ceil(81.5)" read as ceil(8 x 1.5), "8 Max" as 8 x Max) | spec (rendered tables) |
| 36.133 | 9.1.4, 9.1.7, 9.1.17.1, 7.2.2 | `FiveGLean.TS36133.rsrpReport`, `rsrqReport`, `rsSinrReport`, `timerToleranceMs` | 3613301 | comparison signs of the tables lost in the conversion, restored by analogy | spec |
| 36.133 | 8.1.2.4.21.1.1, 8.17.4.1 | `FiveGLean.TS36133.periodMs`, `highSpeedStepMs` | | multiplication signs of the period tables lost ("Ceil(81.5)" read as ceil(8 x 1.5), "8 Max" as 8 x Max) | spec |
| 33.501 | C.3.4.1 | `FiveGLean.Crypto.Ecies.x25519Mul`, `p25519`, `clamp25519` | none | Curve25519 prime, scalar clamping, ladder and a24 = 121665 are in RFC 7748 (reference [46]), not in the TS text | diff (RFC 7748 section 6.1 and Annex C.4.3.1 data) |
| 33.501 | C.3.4.2 | `FiveGLean.Crypto.Ecies.pP`, `pB`, `pN`, `pG`, `padd`, `decompress` | none | secp256r1 domain parameters and SEC 1 point compression are in the referenced standards ([30], [29]), not in the TS text; checked by `onCurve pG`, `n * G = infinity` and the Annex C.4.4.1 data | diff (Annex C.4.4.1 data) |
| 33.501 | C.3.2 | `FiveGLean.Crypto.Ecies.x963Kdf` | none | ANSI X9.63 KDF (counter from 1, `Z \|\| counter \|\| SharedInfo`) is in the referenced standard [29]; layout of the keying data (enc key, ICB, MAC key) is in C.3.2 | diff (Annex C.4 data) |
| 33.501 | C.3.4 | `FiveGLean.Crypto.Ecies.macTag`, `ksFix` | none | padding of the tag and of the keystream is a modelling device for length lemmas, a no-op on real digests; not in the spec | unchecked |
| 29.274 | 8.106 | `FiveGLean.TS29274.Ie.internationalNumber` | none | the position and value of the "nature of address indicator" (bits 7 to 5, 001) come from TS 29.002 AddressString, not converted here | spec (TS 29.002) |
| 38.133 | 7.2 | `FiveGLean.TS38133.TimerTa.timerToleranceMs` | 3813301 | the "≥" of the second table row is lost; read from Table 7.2D.2-1 | spec (rendered table) |
| 38.133 | 7.6.2.1, 7.6.5.1 | `FiveGLean.TS38133.TimingDiff.mrtdSync` | 3813302 | merged cells: 33 µs applied to every subcarrier spacing row | spec (rendered tables) |
| 29.122 | 5.2.1.1 | `FiveGLean.TS29122.dayNumbers` (Tuesday to Saturday) | none | the clause names only Monday (1) and Sunday (7); the other day names are the usual ones | unchecked |
| 29.212 | 5.3 | `FiveGLean.TS29212.Avp.encode`, `Avp.decode` | none | the Diameter AVP header layout (code, flags V/M/P, 3-octet length, Vendor-Id, padding to 4 octets) is defined in IETF RFC 6733 clause 4.1, not converted here | spec (RFC 6733 clause 4.1) |
| 29.212 | 5.4.0 | `FiveGLean.TS29212.Ipv6Prefix.encode`, `Ipv6Prefix.decode` | none | the Framed-IPv6-Prefix value layout (reserved octet, prefix length up to 128, prefix up to 16 octets) is from IETF RFC 3162 clause 2.3, not converted here | spec (RFC 3162 clause 2.3) |
| 33.501 | A.3 | `FiveGLean.Crypto.Kdf.fcCkIkPrime` | none | FC 0x20 is allocated by TS 33.402 clause A.2 (same source as `ckIkPrime`, see above) | spec (TS 33.402 clause A.2) |
| 23.502 | 4.2.2.2.2, 4.3.2.2.1, 4.9.1.3 (figures) | `FiveGLean.E2E.ueRecv`, `ranRecv`, `amfRecv`, `smfRecv`, `upfRecv` | none | the step order comes from the signalling figures, which the conversion drops; only the step text is extracted | spec (rendered figures, single AMF and UPF) |
| 38.300 | 9.2.3.2 (figure) | `FiveGLean.E2E.ranRecv` (Xn handover: request, acknowledge, RRC reconfiguration, SN status transfer, path switch, context release) | none | XnAP message sequence written from knowledge of the figure | spec (rendered figure 9.2.3.2.1-1) |
| 33.401 | 6.1.1, 6.1.2 | `FiveGLean.TS33401.separationBit`, `withSeparationBit` | none | the position of the separation bit (bit 0 of the AMF field of AUTN) is read as the most significant bit of the first AMF octet, from TS 33.102 Annex F (AMF = 0x8000 for EPS), not from TS 33.401 text | unchecked |
| 33.401 | 6.1.1 | `FiveGLean.TS33401.causeMacFailure`, `causeSynchFailure`, `causeNonEpsAuth` | none | EMM cause values 20, 21 and 26 of the authentication failure message come from TS 24.301 clause 9.9.3.9, not from TS 33.401 | unchecked |
| 33.401 | A.2 | `FiveGLean.Crypto.KdfEps.snId` | none | the digit coding (MNC digit 3 equal to 0xF for a two-digit MNC) is from TS 24.301, which clause A.2 points to; the nibble layout is read from Figure A.2-1 | unchecked |
| 33.401 | A.5, A.10, A.11 | test vectors in `FiveGLean.Crypto.KdfEpsTests` | none | the vectors are computed by an independent Python implementation of the input strings of Annex A; TS 33.401 publishes none | diff |
| 33.401 | E.2.2 | `FiveGLean.TS33401.drbIdSpace` (32) | none | the size of the DRB identity space of the SeNB (identities 1 to 32) is from TS 36.331, not from TS 33.401 | unchecked |
| 33.401 | 7.2.11.3, 7.4.3 | `FiveGLean.TS33401.shortResumeMac`, `reestToken` (BEARER 0x1F, COUNT 0xFFFFFFFF, message order C-RNTI, PCI, cell identity) | none | the clause says "all BEARER bits and COUNT bits set to 1"; the 5-bit BEARER width and the order of the message fields are read from TS 36.331 for the re-establishment and resume messages | unchecked |
| 33.401 | 9.2.2.1, 14.3.1 | `FiveGLean.TS33401.mscDerivePs`, `meLegacyKc` (functions `f`, `c3`) | none | the functions of TS 33.102 B.6, B.7 and c3 are parameters of the model, not implemented: they are not in this specification | n/a |
| 33.401 | 8.1.1 | `FiveGLean.TS33401.nasCount_lt` (NAS COUNT below 2^24) | none | follows from "COUNT := 0x00 || NAS OVERFLOW || NAS SQN" in clause 8.1.1, which is in the extracted text; the use for the 2^32 − 1 argument is a derived claim | spec |
| 36.133 | 7.6.1 | `FiveGLean.TS36133.pdcchHypothesis` | 3613308 | bandwidth comparison signs of the tables lost in the conversion | spec (rendered tables; see finding F36133-1) |
| 23.122 | 3.3 | `FiveGLean.TS23122.reselects` | none | the clause only asks for "a mechanism"; the hysteresis on the cell ranking is the one of TS 38.304, written from knowledge | unchecked |
| 36.133 | 7.6.1 | `FiveGLean.TS36133.pdcchHypothesis` | 3613308 | bandwidth comparison signs of the tables lost in the conversion | spec |
| 36.133 | 8.1.2.2.1.1, 8.1.2.3.1.1 | `FiveGLean.TS36133.intraIdentifyMs`, `intraCells`, `interIdentifyMs` | | identification time and gap cell count expressions blank in the conversion, verified on the rendered document | spec |
| 38.423 | 8.2.2.2 | `FiveGLean.TS38423.Status.Count.val` | none | COUNT = HFN * 2^SN length + SN is the TS 38.323 composition, not restated in TS 38.423 | unchecked |
| 38.423 | 9.2.3.2 | `FiveGLean.TS38423.Values.countExhausted` | none | the maximum COUNT 2^32 - 1 is from TS 38.323, not restated in TS 38.423 | unchecked |
| 29.272 | 7.4 | `FiveGLean.TS29272.ResultCode.value` (2001, 5106, 5515, 5422, 5423, 4182) | - | not in the converted text: 2001 is from RFC 6733; 5422, 5423 and 4182 are in clause titles lost by the conversion; 5106 and 5515 are in TS 29.230 table 8.1.4 (all but 2001 compared with the published text) | 2001 unchecked, others spec |
| 29.272 | 7.3.45 | `FiveGLean.TS29272.Mip6AgentInfo.addressAvps` | - | AVP code 334 of MIP-Home-Agent-Address is defined in IETF RFC 4004 (compared with the RFC) | spec |
| 29.272 | 7.3.39, 7.3.102 | `FiveGLean.TS29272.tbcd` | - | TBCD digit order and 1111 filler are defined in TS 29.002 | unchecked |
| 29.272 | annexes E, F | `FiveGLean.TS29272.effectivePriority`, `selectNextHop` | - | DRMP values (0 highest, default 10) and the Load-Value direction come from RFC 7944 and RFC 8583 (compared with the RFCs) | spec |
| 24.229 | 5.1.2A.1.1 | `fromHeader` URI of the anonymous user identity (UeRequests.lean) | | the anonymous identity is defined in TS 23.003, not converted here | unchecked |
| 36.423 | 8.7.4.2, 8.7.6.2 | `FiveGLean.TS36423.EnDc.allocates` | none | the text refers to the E-RAB Setup procedure of TS 36.413; "free resources or ARP pre-emption" is a summary of it | unchecked |
| 36.423 | 8.6.1.2, 8.7.4.2 | `FiveGLean.TS36423.SeNB.cipherChoice` | none | EEA0 is assumed supported by every UE (TS 33.401), so it is added to the UE's algorithms | unchecked |
| 36.423 | 9.2.46, 9.2.165, 9.2.47, 9.2.166 | `FiveGLean.TS36423.Ies.capacityClass`, `capacityValue` | none | the text only asks for a linear scale and the range; the formulas (clamped percentage, share left after used or reserved resources) are one choice | unchecked |
| 36.413 | 8.12.4.2 | `FiveGLean.TS36413.pwsFailure` | - | the MME behaviour is delegated to TS 23.041; only "record the failed cells" is modelled | unchecked |
| 36.413 | 8.2.3, 8.3 | `FiveGLean.TS36413.mmeHandleReport` | - | delegated to TS 23.401: usage reports appended to charging data, location and paging information replaced | unchecked |
| 36.413 | 8.10.2.2, 8.10.4.2 | `FiveGLean.TS36413.TraceControl.mmeOnFailure`, `anonymise` | - | delegated to TS 32.422: a failed trace reference is dropped, the privacy indicator removes the subscriber identity | unchecked |
| 36.413 | 8.16.2.1 | `FiveGLean.TS36413.Son.sonReports` | - | delegated to TS 36.300 and TS 38.300: reports are handed to the SON function | unchecked |
| 36.413 | 9.2.1.110 | `FiveGLean.TS36413.pagingAttemptCount` | - | the value is delegated to TS 36.300: previous attempts plus one, capped at the IE range | unchecked |
| 24.229 | 5.7.1.x, 5.10, 5.11 | "Type1"/"Type2"/"Type3" prefixes of "orig-ioi" and "term-ioi" values (AsGeneral.lean, AsRoles.lean, Mgcf.lean, Ecscf.lean) | | the value encoding of TS 32.260 / RFC 7315 is written from memory | unchecked |
| 24.229 | 5.7.1.19.2 | "application/load-control+xml" body type (AsServices.lean) | | MIME type of RFC 7200, not in the converted specifications | unchecked |
| 24.229 | 5.11.4.2 | "application/dialog-info+xml" body type (Ecscf.lean) | | MIME type of RFC 4235 | unchecked |
| 29.273 | 5.1.2.1.1, 7.1.2.1.1 | `authorizeAuthenticate`, `authorizeOnly`, `ReauthType.value` (AUTHORIZE_AUTHENTICATE 3, AUTHORIZE_ONLY 2, Re-Auth-Request-Type 0/1) | none | enumerations of IETF RFC 6733 | spec (RFC 6733 text) |
| 29.273 | 9.1.2.1.1 | `Result.successRelocateHa` code 2009, `noStateMaintained`, `stateMaintained` | none | IETF RFC 5778 and RFC 6733 values | spec (RFC 5778 and RFC 6733 text) |
| 29.273 | 5.1.2.2.1 | `terminationAdministrative` (Termination-Cause 4) | none | DIAMETER_ADMINISTRATIVE value of RFC 6733, not quoted by the specification | unchecked |
| 29.273 | 5.1.2.1.1 | `Sta.ratWlan` (RAT-Type WLAN 0), `Swm.ratVirtual` (1) | none | RAT-Type values of TS 29.212, not converted here | unchecked |
| 29.273 | 5.1.2.1.1 | PDN type numbers 0, 1, 2 in `Sta.hasIpv4`, `Sta.hasIpv6` | none | PDN-Type values of TS 29.272 | unchecked |
| 29.273 | 9.2.3.2.6 | `S6b.originationStamp` (offset 2208988800 s from 1900 to 1970) | none | arithmetic, not specification text | unchecked |
| 29.273 | 11.2 | `Cmd.ecr` command code 324 | none | command code of TS 29.272 clause 7 | unchecked |
| 36.211 | 4.2, 9 | `FiveGLean.TS36211.Frame` | - | Tables 4.2-1 and 4.2-2 and the sidelink timing lost or unreadable in the conversion | spec |
| 36.211 | 5.3.2A, 5.3.3A, 6.3.3, 6.3.4 | `FiveGLean.TS36211.Mapping`, `FiveGLean.TS36211.Precoding` | - | layer mapping tables and codebooks | spec |
| 36.211 | 5.3, 5.4, 5.4A, 9.3 to 9.6 | `FiveGLean.TS36211.Pucch`, `FiveGLean.TS36211.Pusch` | - | resource index equations and tables | spec |
| 36.211 | 5.5, 9.8 | `FiveGLean.TS36211.Dmrs` | 3621102 | hopping equations and cyclic shift and cover tables | spec |
| 36.211 | 5.5.3 | `FiveGLean.TS36211.Srs` | - | bandwidth tables and equations; the comparison sign of m_SRS,0^max is garbled in the rendering and was read from the equation preview | spec |
| 36.211 | 5.6, 6.12, 10.1.5 | `FiveGLean.TS36211.Ofdm` | - | cyclic prefix tables | spec |
| 36.211 | 5.7 | `FiveGLean.TS36211.Prach` | - | preamble format and configuration tables, resource equations | spec |
| 36.211 | 6.2.4A, 6.8, 6.8A to 6.8C | `FiveGLean.TS36211.Epdcch`, `FiveGLean.TS36211.Mpdcch`, `FiveGLean.TS36211.Spdcch`, `FiveGLean.TS36211.Pdcch` | - | resource element group and control channel element equations and tables | spec |
| 36.211 | 6.5 | `FiveGLean.TS36211.Pmch` | 3621103 | bit shift and interleaver equations | spec |
| 36.211 | 6.6, 6.7, 6.9 | `FiveGLean.TS36211.Pbch`, `FiveGLean.TS36211.Regs`, `FiveGLean.TS36211.Phich` | - | resource element equations and tables | spec |
| 36.211 | 6.10 | `FiveGLean.TS36211.Crs`, `FiveGLean.TS36211.UeRs`, `FiveGLean.TS36211.Prs`, `FiveGLean.TS36211.CsiRs`, `FiveGLean.TS36211.ControlRs` | 3621101 | position equations and configuration tables | spec |
| 36.211 | 6.11 to 6.11B | `FiveGLean.TS36211.Sync`, `FiveGLean.TS36211.Discovery` | 3621104 | sequence equations and tables | spec |
| 36.211 | 5 to 10, 7.2 | `FiveGLean.TS36211.Scrambling` | - | c_init equations | spec |
| 36.211 | 9.7 | `FiveGLean.TS36211.Sidelink` | - | synchronization sequence equations | spec |
| 36.211 | 10.1 | `FiveGLean.TS36211.NbUplink` | - | hopping equations and the preamble and DM-RS tables | spec |
| 36.211 | 10.2.3 to 10.2.6B | `FiveGLean.TS36211.NbDownlink`, `FiveGLean.TS36211.NbSignals` | - | mapping and position equations | spec |
| 36.211 | 10.2.7.2.1 | `FiveGLean.TS36211.NbSignals.b` | - | Table 10.2.7.2.1-1, written as Hadamard rows and compared entry by entry with the document table by a script | raw |
