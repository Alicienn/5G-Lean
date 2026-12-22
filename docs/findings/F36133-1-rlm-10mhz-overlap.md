# F36133-1: two PDCCH symbol counts apply at a 10 MHz bandwidth

* Clause: TS 36.133 V19.6.0, 7.6.1, tables 7.6.1-1 and 7.6.1-2.
* Kind: overlapping conditions. Severity: low.

Both tables give the number of control OFDM symbols of the hypothetical PDCCH as
"2; Bandwidth >= 10 MHz", "3; 3 MHz <= Bandwidth <= 10 MHz" and
"4; Bandwidth = 1.4 MHz". A 10 MHz carrier satisfies the first two rows. One of
the two bounds should be strict.

Found while restoring the comparison signs lost by the plain conversion. The
Lean model takes the bandwidth class as an input and does not decide the case.
