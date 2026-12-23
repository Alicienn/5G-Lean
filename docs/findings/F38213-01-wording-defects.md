# F38213-01: four wording defects found while reviewing the TS 38.213 links

* **Spec:** TS 38.213 (Rel-19, version of `specs/specs.lock`).
* **Kind:** drafting errors; each one has an evident intended reading.
* **Severity:** low.

| Clause | Defect | Entry in `ambiguities.md` |
|---|---|---|
| 16.3.0 | a list that requires `p2 < p1` has a bullet for `p2 = p1` | AMB-3821301 |
| 16.5.1.2 | "or" where only "and" gives a usable rule (16.5.2.2 has "and") | AMB-3821302 |
| 8.1 | "and" where the negation of the validity rule needs "or" | AMB-3821303 |
| 7.2.1 | reference to Table 7.1.2-1, which does not exist (7.2.1-1 is meant) | AMB-3821304 |

The open order of clause 7.5 (PRACH on a non-PCell cell against SRS) is recorded
as AMB-3860.
