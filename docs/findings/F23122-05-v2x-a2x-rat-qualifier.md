# F23122-05: the V2X and A2X selection conditions do not name their radio access technology

* **Spec:** TS 23.122 V19.7.0 (Rel-19), clauses 3.1C iii) and 3.1D iii).
* **Kind:** missing condition.
* **Severity:** medium.

## What the clause says

The MS chooses, "among the PLMNs advertised by the E-UTRA or NG-RAN cell", one allowable
PLMN which meets condition 1) or condition 2). Condition 1) excludes the PLMNs in the
lists "E-UTRAN not allowed" and "satellite E-UTRAN not allowed". Condition 2) excludes the
PLMNs in the N1 mode lists and "satellite NG-RAN not allowed". Neither condition says that
it is about an E-UTRA cell and E-UTRA PC5, or about an NR cell and NR PC5.

Clause 3.1B (ProSe) does say it: condition 1) starts with "is advertised by the E-UTRA
cell" and condition 2) with "is advertised by the NR cell".

## Consequence

A PLMN heard on an E-UTRA cell and listed in "PLMNs with E-UTRAN not allowed" satisfies
condition 2), so it can be chosen and the MS attempts to register on it.

## Model choice

`eutraCondition` and `nrCondition` follow the text; the theorem `v2x_bypasses_eutran` is
the witness. `prose_respects_eutran` shows that the ProSe wording does not have the gap.

## Suggested resolution

Add the cell and PC5 technology to the two conditions of 3.1C and 3.1D, as in 3.1B.
