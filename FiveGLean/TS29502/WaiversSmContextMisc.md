# Waivers and abstractions: TS 29.502 SM Context Misc

No requirements are waived. All 95 requirement IDs for clauses 5.2.2.3.6 through
5.2.2.3.15 are linked to request constructors, response rules, or context
transitions in `SmContextMisc.lean`.

Opaque N2 SM information and tunnel endpoint values are represented as strings;
their wire formats are defined by the referenced NGAP and service-model clauses.
The model captures the decisions and state changes made by these procedures.
