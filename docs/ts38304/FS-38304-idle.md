---
id: FS-38304-idle
ts: "38.304"
clauses: ["5.2.3.1", "5.2.3.2", "5.2.4.2", "5.2.4.3.0", "5.2.4.3.1", "5.2.4.5", "5.2.4.6", "7.1", "7.3.2", "7.4"]
version: "19.3.0"
raw: raw/38/38304/{5.2.3.1,5.2.3.2,5.2.4.2,5.2.4.3.0,5.2.4.3.1,5.2.4.5,5.2.4.6,7.1,7.3.2,7.4}.md
depends_on: [Core.Spec]
lean: FiveGLean/TS38304/{Paging,CellSelection,Reselection}.lean
level_target: N4
status: formalized
critical: false
---

## Plain English

TS 38.304 describes what an NR UE does in RRC_IDLE and RRC_INACTIVE without a connection: how it picks a cell, when it measures neighbours, when it moves to another cell, and when it wakes up to listen for paging. This sheet covers the computable decisions: the cell selection criterion S, the measurement rules, the priority-based and ranking-based reselection criteria with speed-dependent scaling, and the paging frame / paging occasion arithmetic with extended DRX. All three modules are executable Lean functions with worked numeric examples checked at compile time. Compared with LTE (TS 36.304) the structure is the same, with beam consolidation (`rangeToBestCell`), NTN location-based measurement initiation and eDRX paging time windows added.

## Requirements

Strength and IDs come from the CI requirement list; summaries are the author's own wording.

| ID | Strength | Summary | Lean |
|---|---|---|---|
| REQ-38304-5.2.3.1-001 | shall | Initial cell selection: scan all NR RF channels to find a suitable cell. | waived: search procedure over RF channels, not a computable decision |
| REQ-38304-5.2.3.1-002 | may | Per frequency only the strongest cell needs to be searched (shared spectrum: also the next ones). | waived: search strategy |
| REQ-38304-5.2.3.1-003 | shall | A suitable cell, once found, is selected. | waived: needs the suitability predicate of TS 23.122 / 5.3.1 |
| REQ-38304-5.2.3.1-004 | shall | Cell selection with stored information: select the suitable cell found. | waived: as above |
| REQ-38304-5.2.3.1-005 | shall | If stored-information selection finds nothing, fall back to initial cell selection. | waived: procedure control flow |
| REQ-38304-5.2.3.2-001 | may | Definition of PEMAX1/PEMAX2 and the Pcompensation / offset terms used by criterion S; offsets apply only during a periodic higher-priority PLMN search. | `pcompensation`, `effectiveOffsets`, `srxlev`, `squal`, `criterionS` |
| REQ-38304-5.2.3.2-002 | may | During the periodic higher-priority PLMN search S may be evaluated with parameters stored from another cell of that PLMN. | waived: permission; the S functions take the parameters as arguments |
| REQ-38304-5.2.4.2-001 | may | Serving cell above intra thresholds, Earth-fixed NTN cell, closer than distanceThresh: intra-frequency measurements may be skipped. | `intraFreqMeasurement` |
| REQ-38304-5.2.4.2-002 | shall | Same, but not closer than distanceThresh: intra-frequency measurements are required. | `intraFreqMeasurement` |
| REQ-38304-5.2.4.2-003 | may | Earth-moving NTN cell, closer than distanceThresh: intra-frequency measurements may be skipped. | `intraFreqMeasurement` |
| REQ-38304-5.2.4.2-004 | shall | Earth-moving cell, not closer: intra-frequency measurements are required. | `intraFreqMeasurement` |
| REQ-38304-5.2.4.2-005 | may | Above the intra thresholds with no usable location information: intra-frequency measurements may be skipped. | `intraFreqMeasurement` |
| REQ-38304-5.2.4.2-006 | shall | Serving cell not above the intra thresholds: intra-frequency measurements are required. | `intraFreqMeasurement`, `intraFreq_serving_not_ok` |
| REQ-38304-5.2.4.2-007 | shall | The measurement rules apply to NR inter-frequencies and inter-RAT frequencies listed in system information that have a priority. | `measurementApplies` |
| REQ-38304-5.2.4.2-008 | shall | Higher priority NR inter-frequency or inter-RAT frequencies are always measured. | `nonIntraMeasurement`, `nonIntra_higher_always` |
| REQ-38304-5.2.4.2-009 | may | Equal/lower priority measurements, Earth-fixed NTN cell, closer than distanceThresh: may be skipped. | `lowerPrioMeasurement` |
| REQ-38304-5.2.4.2-010 | shall | Same, not closer: measurements are required. | `lowerPrioMeasurement` |
| REQ-38304-5.2.4.2-011 | may | Equal/lower priority, Earth-moving cell, closer: may be skipped. | `lowerPrioMeasurement` |
| REQ-38304-5.2.4.2-012 | shall | Equal/lower priority, Earth-moving cell, not closer: required. | `lowerPrioMeasurement` |
| REQ-38304-5.2.4.2-013 | may | Above the non-intra thresholds with no location information: the UE may skip equal/lower priority measurements. | `lowerPrioMeasurement` |
| REQ-38304-5.2.4.2-014 | shall | Serving cell not above the non-intra thresholds: equal/lower priority measurements are required. | `lowerPrioMeasurement` |
| REQ-38304-5.2.4.2-015 | may | A UE supporting relaxed measurement may relax further when relaxedMeasurement is in SIB2. | waived: permission, relaxation criteria are in 5.2.4.9 (out of scope) |
| REQ-38304-5.2.4.2-016 | may | LP-WUS capable UE may relax serving and neighbour measurements on the main radio. | waived: permission, see 5.2.4.12.1 |
| REQ-38304-5.2.4.2-017 | may | LP-WUS capable UE may offload serving cell measurements to the low-power receiver. | waived: permission, see 5.2.4.12.3 |
| REQ-38304-5.2.4.2-018 | may | NTN UE with location and TN coverage information may skip measuring a TN frequency it is not covered by. | waived: needs coverage geometry, left as a UE decision |
| REQ-38304-5.2.4.2-019 | may | Aerial UE may prioritize SSB measurements by altitude range. | waived: SSB selection by altitude, not modelled |
| REQ-38304-5.2.4.2-020 | shall | Before t-Service (time-based initiation) the UE measures intra, inter and inter-RAT regardless of distance and thresholds. | `timeBasedOverride` |
| REQ-38304-5.2.4.2-021 | shall | Higher priority measurements are made whatever the remaining service time. | `nonIntraMeasurement` |
| REQ-38304-5.2.4.3.0-001 | shall not | Consecutive reselections where a cell is reselected right after another are not counted for mobility state detection. | waived: counting rule over a reselection history is ambiguous (see Open points) |
| REQ-38304-5.2.4.3.0-002 | shall | State transition rule: high criteria checked first, then medium, then hysteresis to normal. | `nextMobilityState`, `detectedState` |
| REQ-38304-5.2.4.3.0-003 | shall | High-mobility criteria detected: enter High-mobility state. | `nextMobilityState`, `nextMobilityState_high` |
| REQ-38304-5.2.4.3.0-004 | shall | Medium-mobility criteria detected: enter Medium-mobility state. | `nextMobilityState` |
| REQ-38304-5.2.4.3.0-005 | shall | Neither criterion detected during TCRmaxHyst: enter Normal-mobility state. | `nextMobilityState` |
| REQ-38304-5.2.4.3.0-006 | shall | In High or Medium state the speed dependent scaling rules apply. | `scaleQhyst`, `scaleTreselection` (applied by the caller per state) |
| REQ-38304-5.2.4.3.1-001 | shall | The scaling rules listed below are applied. | `scaleQhyst`, `scaleTreselection` |
| REQ-38304-5.2.4.3.1-002 | shall | Normal mobility: no scaling. | `scaleQhyst`, `scaleTreselection`, `scale_normal` |
| REQ-38304-5.2.4.3.1-003 | shall | High mobility: add sf-High to Qhyst and multiply Treselection by sf-High, when broadcast. | `scaleQhyst`, `scaleTreselection` |
| REQ-38304-5.2.4.3.1-004 | shall | Medium mobility: add sf-Medium to Qhyst and multiply Treselection by sf-Medium, when broadcast. | `scaleQhyst`, `scaleTreselection` |
| REQ-38304-5.2.4.3.1-005 | shall | After scaling, Treselection is rounded up to the nearest second. | `scaleTreselection`, `ceilSecond` |
| REQ-38304-5.2.4.5-001 | shall | With threshServingLowQ broadcast and more than 1 s camped, reselection to a higher priority frequency follows the Q-based rule. | `higherPrioCriterion` |
| REQ-38304-5.2.4.5-002 | shall | Higher priority cell with Squal above ThreshX,HighQ for TreselectionRAT. | `higherPrioCriterion` |
| REQ-38304-5.2.4.5-003 | shall | Otherwise reselection to a higher priority frequency follows the P-based rule. | `higherPrioCriterion` |
| REQ-38304-5.2.4.5-004 | shall | Higher priority cell with Srxlev above ThreshX,HighP for TreselectionRAT. | `higherPrioCriterion` |
| REQ-38304-5.2.4.5-005 | shall | More than 1 s since camping on the serving cell. | `higherPrioCriterion` |
| REQ-38304-5.2.4.5-006 | shall | Equal priority NR frequencies use the ranking of 5.2.4.6. | `selectRanked` |
| REQ-38304-5.2.4.5-007 | shall | With threshServingLowQ broadcast and more than 1 s camped, reselection to a lower priority frequency follows the Q-based rule. | `lowerPrioCriterion` |
| REQ-38304-5.2.4.5-008 | shall | Serving Squal below ThreshServing,LowQ and lower priority cell Squal above ThreshX,LowQ for TreselectionRAT. | `lowerPrioCriterion` |
| REQ-38304-5.2.4.5-009 | shall | Otherwise reselection to a lower priority frequency follows the P-based rule. | `lowerPrioCriterion` |
| REQ-38304-5.2.4.5-010 | shall | Serving Srxlev below ThreshServing,LowP and lower priority cell Srxlev above ThreshX,LowP for TreselectionRAT. | `lowerPrioCriterion` |
| REQ-38304-5.2.4.5-011 | shall | More than 1 s since camping on the serving cell. | `lowerPrioCriterion` |
| REQ-38304-5.2.4.5-012 | shall | Higher priority frequencies take precedence over lower priority ones. | `selectByPriority`, `selectByPriority_prio_max` |
| REQ-38304-5.2.4.5-013 | shall | Among several qualifying cells, pick the highest ranked cell (NR) or strongest cell (other RAT) on the highest priority frequency. | `selectByPriority`, `selectByPriority_rank_max` |
| REQ-38304-5.2.4.6-001 | shall | All cells fulfilling criterion S are ranked. | `highestRanked`, `highestRanked_max` |
| REQ-38304-5.2.4.6-002 | shall | Cells are ranked by R values computed from averaged RSRP. | `rankServing`, `rankNeighbour` (caller supplies averaged RSRP) |
| REQ-38304-5.2.4.6-003 | shall | Without rangeToBestCell, reselect to the highest ranked cell. | `selectRanked`, `selectRanked_none` |
| REQ-38304-5.2.4.6-004 | shall | If that cell is not suitable, behave per 5.2.4.4. | waived: suitability handling and exclusion timers of 5.2.4.4 not modelled |
| REQ-38304-5.2.4.6-005 | shall | With rangeToBestCell, reselect to the cell with most beams above the threshold among cells within the range of the best R. | `selectRanked`, `selectRanked_some_beams` |
| REQ-38304-5.2.4.6-006 | shall | Ties on beam count are broken by highest rank. | `selectRanked` |
| REQ-38304-5.2.4.6-007 | shall | If that cell is not suitable, behave per 5.2.4.4. | waived: as 5.2.4.6-004 |
| REQ-38304-5.2.4.6-008 | shall | The listed conditions must all hold before reselecting. | `shallReselect` |
| REQ-38304-5.2.4.6-009 | shall | The new cell has been better than the serving cell for TreselectionRAT. | `shallReselect` |
| REQ-38304-5.2.4.6-010 | shall | More than 1 s since camping on the serving cell. | `shallReselect` |
| REQ-38304-7.1-001 | may | The UE may use DRX in idle and inactive states to save power. | waived: permission |
| REQ-38304-7.1-002 | may | A paging frame is one radio frame; PF, i_s, PO start occasion, T, N, Ns and PF_offset are given by the formulae and parameters of this clause. | `isPagingFrame`, `pagingOccasionIndex`, `poStartMO`, `drxNoEdrx`, `drxIdleEdrx`, `drxInactiveEdrx`, `PagingParams`, `exists_unique_pf_in_window` |
| REQ-38304-7.1-003 | shall | A UE without 5G-S-TMSI uses UE_ID 0. | `ueId`, `ueId_none` |
| REQ-38304-7.1-004 | shall | 5G-S-TMSI is a binary number, left-most bit most significant. | `tmsiOfBits`, `Tmsi` (BitVec) |
| REQ-38304-7.1-005 | shall | In inactive state, a UE supporting inactiveStatePO-Determination with ranPagingInIdlePO true uses the idle-state i_s. | `inactiveIsRanPaging` |
| REQ-38304-7.1-006 | shall | Inactive state with upper-layer eDRX not longer than 1024 frames: idle-state i_s. | `inactiveIsEdrx` |
| REQ-38304-7.1-007 | shall | Inactive state with longer upper-layer eDRX, during CN PTW: idle-state i_s. | `inactiveIsEdrx` |
| REQ-38304-7.1-008 | shall | Outside the CN PTW the inactive-state i_s is used. | `inactiveIsEdrx` |
| REQ-38304-7.4-001 | may | eDRX configuration, CN/RAN operation rules, paging hyperframe, PTW start/end and UE_ID_H definitions. | `operatesCnEdrx`, `ranEdrxCycle`, `isPagingHyperframe`, `ptwStart`, `ptwEnd`, `ueIdH` |
| REQ-38304-7.4-002 | shall | The 32-bit FCS is the complement of the XOR of two CRC remainders with the given generator polynomial. | `fcs32`, `crcRem` |

Clause 7.3.2 (UE_ID based subgrouping) has no requirement ID; it is modelled by `subgroupId` and `ueIdSubgroup` for completeness.

## States and transitions

Mobility state (clause 5.2.4.3), driven by the number `n` of reselections during `TCRmax`.

| From | Event | Guard | Action | To |
|---|---|---|---|---|
| any | evaluation | `n > NCR_H` | none | High |
| any | evaluation | `NCR_M <= n <= NCR_H` | none | Medium |
| Medium or High | evaluation | `n < NCR_M` for at least `TCRmaxHyst` | none | Normal |
| Medium or High | evaluation | `n < NCR_M` for less than `TCRmaxHyst` | none | unchanged |

Modelled by `nextMobilityState`. The remaining clauses are decision functions without UE state.

## Messages and IEs

None. Inputs are broadcast parameters (SIB1, SIB2, SIB4, SIB19, as named in the clauses) and measurements, passed as function arguments.

## Open points

- Ambiguities for the project ambiguities file: see the list in the delivery note of this module (ties in ranking, `Treselection` "during" semantics, `rangeToBestCell` boundary, `NCR` consecutive reselection counting, eDRX/DRX gaps, PTW longer than one hyperframe, `N`/`PF_offset` derivation outside this TS).
- The suitability handling of clause 5.2.4.4 and the PEI/paging adaptation parts of 7.2 are outside this sheet.
- Clause 5.2.4.7 is a list of parameter definitions without requirement IDs; its scaling factors are used by `SpeedScaling`.
