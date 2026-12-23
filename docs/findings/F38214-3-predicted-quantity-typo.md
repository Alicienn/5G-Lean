# F38214-3: the report with time instances pairs `p-CRI-r19` with `p-SSB-Index-RSRP-r19`

* **Spec:** TS 38.214 V19.5.0 (Rel-19), clause 5.2.1.4.2.
* **Kind:** spec error (wrong value in a list).
* **Severity:** low.

## What the clause says

* For predicted reports with `nrofTimeInstance` configured, one bullet covers reports of
  P-CRIs or P-SSBRIs without L1-RSRP "if ... reportQuantity-r19 set to 'p-CRI-r19' or
  'p-SSB-Index-RSRP-r19'".
* The next bullet covers reports with predicted L1-RSRP and names 'p-CRI-RSRP-r19' or
  'p-SSB-Index-RSRP-r19'.

## Consequence

'p-SSB-Index-RSRP-r19' falls under both bullets, and 'p-SSB-Index-r19' with
`nrofTimeInstance` falls under none.

## Modelling

`predictedReportValid` (`FiveGLean/TS38214/CsiReporting.lean`) takes whether the quantity
is an `-RSRP-r19` one.

## Suggested resolution

In the first bullet, replace 'p-SSB-Index-RSRP-r19' with 'p-SSB-Index-r19'.
