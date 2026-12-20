# Waivers and abstractions: TS 23.501 clauses 5.6.5 and 5.6.6

All 58 requirement IDs for clauses 5.6.5 and 5.6.6 are linked in
`LadnSecAuth.lean`; no requirement is waived.

The model uses strings as DNN, S-NSSAI, Tracking Area, route, and L2TP identifiers,
and natural numbers for the abstract Session AMBR and authorization profile index.
The wire formats and the external procedures referenced by these clauses are
formalized by their respective TS modules and are outside this packet's model.
