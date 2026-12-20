# Waivers and abstractions: TS 29.502 SM Context More

No requirements are waived. All requirements in clauses 5.2.2.3.16-5.2.2.3.29 are linked from the request constructors, state transitions, response functions, or their property theorems in `SmContextMore.lean`.

N2 SM and NAS payloads are opaque strings because their wire formats are defined by other procedures. N9 tunnel identifiers and F-TEIDs are also represented as opaque strings; this module formalizes the procedure-level selection, retention, and forwarding behavior.
