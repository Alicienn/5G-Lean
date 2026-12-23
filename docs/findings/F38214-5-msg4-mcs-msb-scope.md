# F38214-5: the Msg4 repetition MCS rule has no RNTI or DCI format condition

* **Spec:** TS 38.214 V19.5.0 (Rel-19), clause 5.1.3.1.
* **Kind:** spec error (missing condition).
* **Severity:** medium.

## What the clauses say

* Clause 5.1.3.1, in the `if / elseif` chain that selects the MCS table: "elseif the UE has
  indicated support for PDSCH repetition of Msg4 via Msg3 [10, TS 38.321], and the MSB of MCS
  field of the DCI format is '1', and the value of the MCS Index IMCS is less than 29", the UE
  assumes the MSB to be '0' and uses Table 5.1.3.1-1.
* Clause 5.1.2.1 states the matching repetition rule with the scope "When receiving PDSCH
  scheduled by DCI format 1_0 in PDCCH with CRC scrambled by TC-RNTI".

## Consequence

Read literally, the branch of clause 5.1.3.1 also applies to any later PDSCH that reaches it, for
example one scheduled for C-RNTI without `mcs-Table`, once the UE has indicated Msg4 repetition
support. An `I_MCS` from 16 to 28 would then be read as `I_MCS - 16`, while the gNB means the
index it sent, so the UE would decode with a wrong modulation order and code rate.

## Modelling

`pdschRule20` (`FiveGLean/TS38214/McsSelect.lean`) follows the text of clause 5.1.3.1.

## Suggested resolution

Add to the branch of clause 5.1.3.1 the condition of clause 5.1.2.1: PDSCH scheduled by DCI
format 1_0 in PDCCH with CRC scrambled by TC-RNTI.
