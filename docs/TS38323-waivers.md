# TS 38.323 waived requirements

A requirement is waived when it is an informative remark about a figure and has no behaviour that a model can state or a test can check. Each is listed with the reason.

| ID | Strength | Sentence | Reason |
| --- | --- | --- | --- |
| REQ-38323-4.2.1-001 | should not | "These structures [the figures 4.2.1-1 to 4.2.1-3] should not restrict implementation." | Informative remark on figures of "one possible structure". The model fixes the behaviour at the interfaces of an entity (the machines of `Rx.lean`, `Tx.lean`) and nothing about its internal decomposition, so there is no declaration to link: a theorem that any machine with the same outputs has the same outputs would hold for every machine and say nothing about the clause. |
| REQ-38323-4.2.2-002 | should not | "Figure 4.2.2-1 represents the functional view of the PDCP entity for the PDCP sublayer; it should not restrict implementation." | Same. |
| REQ-38323-4.2.2-003 | should not | "Figure 4.2.2-2 represents the functional view of the PDCP entity associated with the DAPS bearer for the PDCP sublayer; it should not restrict implementation." | Same. What the DAPS figure does show (two sets of security functions and header compression protocols held by one entity, with common state variables) is modelled by `DapsRxState` and `dapsRxHandle`. |
