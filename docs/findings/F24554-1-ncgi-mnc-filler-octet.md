# F24554-1: wrong octet for the two digit MNC filler in the relay NCGI parameter

* Clause: TS 24.554 V19.6.0, 11.2.12, figure 11.2.12.1 and table 11.2.12.1.
* Kind: editorial contradiction. Severity: low.

Figure 11.2.12.1 places MCC digit 1 and 2 in octet 2, and MCC digit 3 with MNC
digit 3 in octet 3 (MNC digit 3 in bits 5 to 8). Table 11.2.12.1 says that "If
MNC consists of 2 digits, Bits 5 to 8 of octet 2 is coded as 1111". Bits 5 to 8
of octet 2 hold MCC digit 2, so following the table destroys the country code.
The intended field is bits 5 to 8 of octet 3.

Found while comparing the BCD digit order of the Lean model with the figure.
