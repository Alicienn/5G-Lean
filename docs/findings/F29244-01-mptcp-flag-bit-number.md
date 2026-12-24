# F29244-01: two flags of the MPTCP Address Information IE are both bit 1

**Kind:** editorial. **Severity:** low.
**Spec:** TS 29.244 V19.6.0.

## What the clause says

Clause 8.2.157 lists the flags coded within octet 5 as "Bit 1 - V4", then
"Bit 1 - V6", then "Bit 3 to 8 Spare".

## The conflict

One bit cannot carry both flags, and bit 2 is neither assigned nor spare. The
V6 flag is evidently bit 2.

## In the model

`Ie.mptcpAddressInformation` reads V4 from bit 1 and V6 from bit 2
(`Ie.mptcpAddressInformation_ipv6`).
