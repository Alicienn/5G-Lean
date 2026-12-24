# TS 24.501: notes on the link verdicts

## Verdicts to treat as suspect (2026-12-24)

It is not proven how the listings of these two batches of reader `aud-6b6ac118` were displayed
(full output, or cut by a shell filter):

| Batch | `ok` verdicts |
| --- | --- |
| `24501-6b6ac118-086e1e.f.c` | 124 |
| `24501-6b6ac118-bbb799.f.c` | 113 |

They are not validated until another reader counter-checks them. A counter-check draw must treat
them as suspect and read the whole listing, unfiltered.

The `ok` verdicts of batches `5cad15.k.f.c`, `3b83ee.k.f.c` and `665a0d.k.f.c` of the same reader
were withdrawn for the same reason and are read again.

## Reading choice: emergency PDU sessions and the back-off timers of the release command

Clause 6.3.3.3 states "shall not stop the timer associated with no DNN (or no S-NSSAI)" for an
emergency PDU session where the command has no Back-off timer value IE, and "request type different
from emergency" in the items for a value which is neither zero nor deactivated (T3396 also in its
other items). The T3584 items for a deactivated or zero value do not repeat it. `NetRel.exempt`
applies the exemption to every case: a timer "associated with no DNN" is never started for an
emergency PDU session.
