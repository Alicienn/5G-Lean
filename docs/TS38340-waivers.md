# TS 38.340 waived requirements

A requirement is waived when it is an informative remark about a figure and has no behaviour that a model can state or a test can check. Each is listed with the reason.

| ID | Strength | Sentence | Reason |
| --- | --- | --- | --- |
| REQ-38340-4.2.1-001 | should not | "Figure 4.2.1-1 represents one possible structure for the BAP sublayer; it should not restrict implementation." | Informative remark on a figure. The model fixes the behaviour at the interfaces of the BAP entity (`FiveGLean/TS38340/Entity.lean`), not its internal decomposition; a theorem that machines with the same outputs have the same outputs would be true of every machine and constrain nothing in the clause. |
| REQ-38340-4.2.2-002 | should not | "Figure 4.2.2-1 shows one example of the functional view of the BAP sublayer. This functional view should not restrict implementation." | Same. |
