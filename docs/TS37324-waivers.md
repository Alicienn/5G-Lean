# TS 37.324 waived requirements

A requirement is waived when it is an informative remark about a figure and has no behaviour that a model can state or a test can check. Each is listed with the reason.

| ID | Strength | Sentence | Reason |
| --- | --- | --- | --- |
| REQ-37324-4.2.1-001 | should not | "Figure 4.2.1-1 illustrates one possible structure for the SDAP sublayer; it should not restrict implementation." | Informative remark on a figure. The model fixes the behaviour at the interfaces of the entity (`FiveGLean/TS37324/Entity.lean`), not its internal decomposition; a theorem that machines with the same outputs have the same outputs would be true of every machine and constrain nothing in the clause. |
| REQ-37324-4.2.2-002 | should not | "Figure 4.2.2-1 illustrates the functional view of the SDAP entity for the SDAP sublayer; it should not restrict implementation." | Same. |
