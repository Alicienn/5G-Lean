# Waivers and abstractions: TS 38.411

Every normative sentence of TS 38.411 (REQ-38411-5-001, REQ-38411-6-001 to 6-004) is linked with `@[req]`.

* REQ-38411-5-001 ("shall not prevent any suitable layer 1 technique"): the technique is a free parameter (`L1Tech`); `checkLayer1_tech_irrel` proves that the verdict does not depend on it. What makes a technique "suitable" is not stated.
* REQ-38411-6-001 to 6-004 are `should`: `checkOam` reports the missing functions as advisory violations. The description of the management-plane interface is declared out of scope by the text, so the functions are only names.
