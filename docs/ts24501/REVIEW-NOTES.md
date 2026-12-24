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
