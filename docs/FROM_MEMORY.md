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
| 24.554 | 11.2.12 | `FiveGLean.TS24554.IE.bcdDigits` | - | the clause asks for BCD but gives no digit order; low nibble first taken from the usual 24.501 convention | unchecked |
| 38.300 | 4.7.4.5 | `FiveGLean.TS38300.iabDuDlTiming` | none | the combination TA/2 + T_delta is not in TS 38.300 (it is in TS 38.213 clause 14, whose equations are lost in conversion) | unchecked |
| 38.300 | 16.14.2.2 | `FiveGLean.TS38300.preCompensatedTa` | none | the RTT up to the reference point is taken as service link RTT plus common TA; the exact TA formula is in TS 38.211 clause 4.3, equations lost in conversion | unchecked |
| 38.300 | 16.16 | `FiveGLean.TS38300.markEcn` | none | ECN codepoint values (01 is ECT(1), 11 is CE, only L4S traffic marked) come from IETF RFC 3168 and RFC 9331 | unchecked |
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
| 38.211 | 6.4.1.2.1.2, 6.4.1.2.2.2 | `PtrsPusch.*` | none | nothing from memory: transcribed from the converted text; the reading of Table 6.4.1.2.2.2-1 cases (s, k, n) follows the text | raw |
| 38.211 | 7.4.1.5.2, 7.4.1.5.3 | `CsiRsSeq.*` | none | nothing from memory: equations are in the converted text; Tables 7.4.1.5.3-1 to -5 are not encoded | raw |
| 38.211 | 7.4.1.7.2, 7.4.1.7.3 | `Prs.*` | none | nothing from memory: equations and Table 7.4.1.7.3-1 are in the converted text | raw |
| 38.211 | 6.3.3.2 | `PrachConfig.fr1Paired`, `fr1Unpaired`, `fr2Unpaired` | none | nothing from memory: generated from the converted HTML tables | raw |
| 38.211 | 6.4.1.4.3 | `SrsBandwidth.table` | none | nothing from memory: generated from the converted table | raw |
| 38.211 | 6.4.1.4.3 | `SrsFreq.*` | none | nothing from memory: all equations are in the converted text | raw |
| 38.211 | 7.4.1.5.3 | `CsiRsTable.table` (Table 7.4.1.5.3-1; tables -2 to -5 not yet encoded) | none | nothing from memory: generated by tools/gen_csirs_locations.py | raw |
| 38.211 | 7.4.1.5.3 | `CsiRsWeights.*` (Tables -2 to -6) | none | nothing from memory: generated by tools/gen_csirs_weights.py | raw |
| 38.211 | 6.3.2.5, 6.3.2.6 | `PucchData.*` | none | nothing from memory: pseudo-code and equations are in the converted text; the format 3 data index equation was transcribed | raw |
| 38.211 | 7.4.1.1.2 | `DmrsPositions.typeA` | 3855 | type A single-symbol columns read from the damaged converted table, `l_1` kept symbolic | unchecked |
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
| 38.211 | 7.4.1.1.2 | `DmrsPositionsB` single type B `l_d = 6, 7`, double type B `l_d = 6` (cells emptied by merged cells) | 3855 | pattern of neighbouring rows | unchecked |
| 38.211 | 6.3.1.5 | `Codebook.tbl1` TPMI 2 to 5 (Table 6.3.1.5-1) | 3856 | four cells emptied in the conversion | unchecked |
| 38.211 | 6.3.1.5 | `Codebook8F.extra29/39/40` explicit codewords (nested `matrix` cells decoded by hand), `Codebook8Sub.tbl38` | 3857 | nested LaTeX matrices in the conversion | unchecked |
| 38.413 | 9.3.1.198, 9.3.1.199 | `Descriptive.capacityClassValue`, `Descriptive.capacityValue` linear formulas ("linear relation", "linear scale") | none | the spec gives no formula, one reading chosen | unchecked |
| 38.413 | 9.3.3.21 | `Descriptive.isPrintableChar` PrintableString alphabet | none | alphabet defined in X.680, not in the TS | unchecked |
| 29.501 | 4.6.1.1.1.2 | `resolveLocation` reference resolution (RFC 3986 clause 5, simplified) | none | defined in RFC 3986, not in the TS | unchecked |
| 29.501 | 4.6.1.1.1.2, 4.4.1 | `isIpHost`, `hostIsFqdn` lexical tests | none | the TS does not define FQDN or IP syntax | unchecked |
| 29.501 | 5.1.2, 5.1.3.2, 5.1.4 | `looksPlural` (suffix `s`), noun and verb dictionaries as parameters, `toLowerWithHyphen` | none | the TS gives examples only, no algorithm | unchecked |
| 33.501 | 6.1.3.2 | `FiveGLean.TS33501.separationBit` | none | position of the AMF separation bit in AUTN (TS 33.102, not in the converted text of TS 33.501) | unchecked |
| 29.510 | 6.1.6.2.47 | `FiveGLean.TS29510.Data.Info.tbcd` | none | TBCD nibble order and `0xF` filler are defined outside the TS | unchecked |
| 29.510 | 6.1.3.6.2 | `FiveGLean.TS29510.Data.isUuidV4` | none | UUID version and variant characters are defined in RFC 9562 | unchecked |
| 29.510 | 6.1.6.2.46 | `FiveGLean.TS29510.Data.Info.lmfAnNodeTypes` values `GNB`, `NG_ENB` | none | the TS names "gNB or NG-eNB", the enumeration strings are from TS 29.572 | unchecked |
| 33.501 | 6.16.2.3 | `FiveGLean.TS33501.shortResumeMacI` | none | the 16-bit token is taken as the 16 least significant bits of the MAC, by analogy with clause 6.11 (clause 6.16.2.3 only gives the length) | unchecked |
| 33.501 | 13.2.3.4, 13.2.4.7 | `FiveGLean.TS33501.segCovers`, `pathCovers` | none | clause 13.2.3.4 says "Wildcards may be used to specify paths" without giving a syntax; the model uses `/` separated segments where `*` matches exactly one segment | unchecked |
| 29.512 | 4.2.5.2 | `FiveGLean.TS29512.DeleteResponse.status` 404 for an unknown resource | none | generic HTTP semantics, not stated in the Delete clauses | unchecked |
| 29.571 | 5.3.2 | `FiveGLean.TS29571.isUuidV4` | none | position of the version digit of a UUID is defined in IETF RFC 9562, not in the TS | unchecked |
| 33.501 | A.3 | `FiveGLean.TS33501.ckIkPrime` | none | FC value 0x20, the parameter order and the split of the output into CK' and IK' come from TS 33.402 clause A.2, not converted here | unchecked |
| 24.229 | 5.1.1.2.1 | `rfc5626Defaults`, `retryUpperBound`, `retryDelay` (UeRegisterResponse.lean) | | RFC 5626 clause 4.5 flow recovery timers, defined outside the TS | unchecked |
| 24.229 | 5.1.1.2.1, 7.2.17 | `instanceId`, `withResponseSource` URN strings (UeRegister.lean, UeRegisterResponse.lean) | | URN formats of RFC 7254 and RFC 7255 and of clause 7.2.17 not yet extracted | unchecked |
| 24.229 | 5.1.1.6.1 | `deregContact` case `.all` (UeDeregister.lean) | | the value "*" of the Contact header field is lost in the converted text (RFC 3261 wildcard) | unchecked |
| 29.509 | 6.1.6.3.2 | `FiveGLean.TS29509.counterOctets` | none | big-endian two octets for CounterSoR and CounterUPU as KDF input | unchecked |
| 29.509 | B.2 | `FiveGLean.TS29509.tlsKausf` | none | K_AUSF is the first 256 bits of the EAP-TLS EMSK (TS 33.501 annex B, not checked against the converted text) | unchecked |
| 29.509 | 5.3.2.2.1 | `FiveGLean.TS29509.sorExtra` | none | choice of the P2 input of TS 33.501 annex A.17 (transparent information, else the list or secured packet) | unchecked |
| 33.501 | 6.9.2.3.2, 6.9.2.3.4, 6.9.4.4 | `FiveGLean.TS33501.UeAs`, `NetAs`, `UeAs.handover`, `NetAs.pathSwitch` (AsKeyChaining.lean) | none | modelling choices the clauses leave open (finding F33501-K1): the UE synchronises NH on the K_AMF its AS keys are based on (`asKamf`) until the NSCI arrives; keySetChangeIndicator applies to exactly one further handover and the target gNB does not carry it; after a key set change the UE's NH position restarts at the temporary K_gNB with NCC 0; the initial K_gNB uses the uplink COUNT of the NAS SMC Complete | unchecked |
| 33.501 | A.3 to A.16 | `FiveGLean.TS33501.CollisionFree` (KeySeparation.lean) | none | collision resistance of HMAC-SHA-256 is a hypothesis of the freshness and separation theorems, not a statement of the TS | unchecked |
| 33.501 | C.3.4.1 | `FiveGLean.Crypto.Ecies.x25519Mul`, `p25519`, `clamp25519` | none | Curve25519 prime, scalar clamping, ladder and a24 = 121665 are in RFC 7748 (reference [46]), not in the TS text | diff (RFC 7748 section 6.1 and Annex C.4.3.1 data) |
| 33.501 | C.3.4.2 | `FiveGLean.Crypto.Ecies.pP`, `pB`, `pN`, `pG`, `padd`, `decompress` | none | secp256r1 domain parameters and SEC 1 point compression are in the referenced standards ([30], [29]), not in the TS text; checked by `onCurve pG`, `n * G = infinity` and the Annex C.4.4.1 data | diff (Annex C.4.4.1 data) |
| 33.501 | C.3.2 | `FiveGLean.Crypto.Ecies.x963Kdf` | none | ANSI X9.63 KDF (counter from 1, `Z \|\| counter \|\| SharedInfo`) is in the referenced standard [29]; layout of the keying data (enc key, ICB, MAC key) is in C.3.2 | diff (Annex C.4 data) |
| 33.501 | C.3.4 | `FiveGLean.Crypto.Ecies.macTag`, `ksFix` | none | padding of the tag and of the keystream is a modelling device for length lemmas, a no-op on real digests; not in the spec | unchecked |
| 38.133 | 7.2 | `FiveGLean.TS38133.TimerTa.timerToleranceMs` | 3813301 | the "≥" of the second table row is lost; read from Table 7.2D.2-1 | unchecked |
| 38.133 | 7.6.2.1, 7.6.5.1 | `FiveGLean.TS38133.TimingDiff.mrtdSync` | 3813302 | merged cells: 33 µs applied to every subcarrier spacing row | unchecked |
| 29.212 | 5.3 | `FiveGLean.TS29212.Avp.encode`, `Avp.decode` | none | the Diameter AVP header layout (code, flags V/M/P, 3-octet length, Vendor-Id, padding to 4 octets) is defined in IETF RFC 6733 clause 4.1, not converted here | unchecked |
| 29.212 | 5.4.0 | `FiveGLean.TS29212.Ipv6Prefix.encode`, `Ipv6Prefix.decode` | none | the Framed-IPv6-Prefix value layout (reserved octet, prefix length up to 128, prefix up to 16 octets) is from IETF RFC 3162 clause 2.3, not converted here | unchecked |
