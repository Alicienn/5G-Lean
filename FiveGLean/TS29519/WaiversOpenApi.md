# Waivers: TS 29.519 annex A

Annexes A.2 to A.4 are the OpenAPI files of the specification. The requirement extractor picks up
the sentences of their `description` fields, which repeat the normative text of clauses 5 to 7,
often cut into fragments by line wrapping. Those requirements are not linked a second time with
`@[req]`: the table gives, for each of them, the requirement of clauses 5 to 7 that covers it. The
mapping was drafted by word overlap and reviewed by the author, not blind reviewed.

The annex sentences without a counterpart in clauses 5 to 7 (precedence, file names, traffic
filters, `n6DelayInd`) are linked in `Common.lean` and `Conditions.lean`.

| Annex A requirement | Covered by |
|---|---|
| REQ-29519-A.2-002 | REQ-29519-5.2.14.3.1-004 |
| REQ-29519-A.2-003 | REQ-29519-5.2.3.3.1-003 |
| REQ-29519-A.2-004 | REQ-29519-5.2.13.3.1-003 |
| REQ-29519-A.2-005 | REQ-29519-5.2.4.3.1-003 |
| REQ-29519-A.2-006 | REQ-29519-5.2.13.3.1-003 |
| REQ-29519-A.2-007 | REQ-29519-5.2.5.3.1-006 |
| REQ-29519-A.2-008 | REQ-29519-5.2.7.3.1-003 |
| REQ-29519-A.2-009 | REQ-29519-5.2.8.3.1-004 |
| REQ-29519-A.2-010 | REQ-29519-5.2.8.3.1-004 |
| REQ-29519-A.2-011 | REQ-29519-5.2.10.3.1-003 |
| REQ-29519-A.2-012 | REQ-29519-5.2.10.3.1-003 |
| REQ-29519-A.2-013 | REQ-29519-5.2.10.3.2-005 |
| REQ-29519-A.2-014 | REQ-29519-5.2.11.3.2-004 |
| REQ-29519-A.2-015 | REQ-29519-5.2.12.3.3-003 |
| REQ-29519-A.2-016 | REQ-29519-5.2.13.3.1-003 |
| REQ-29519-A.2-017 | REQ-29519-5.2.15.3.1-003 |
| REQ-29519-A.2-018 | REQ-29519-5.2.15.3.1-003 |
| REQ-29519-A.2-019 | REQ-29519-5.2.17.3.1-004 |
| REQ-29519-A.2-020 | REQ-29519-5.2.17.3.1-004 |
| REQ-29519-A.2-021 | REQ-29519-5.2.19.3.1-004 |
| REQ-29519-A.2-022 | REQ-29519-5.4.2.15-001 (`refUsageLimitsResolve`) |
| REQ-29519-A.2-023 | the immediate report: REQ-29519-5.4.2.10-003 (`policyImmediateReport`), -6.4.2.10-005, -7.3.2.4-007 |
| REQ-29519-A.3-002 | the identifier formats: REQ-29519-6.2.6.2-002, -6.2.10.2-002, -6.2.12.2-002, -6.2.16.2-002, -6.2.18.2-002 (`isDataResourceId`, `isInfluenceResourceId`); the sentence is cut by a YAML line wrap |
| REQ-29519-A.3-003 | the identifier formats: REQ-29519-6.2.6.2-002, -6.2.10.2-002, -6.2.12.2-002, -6.2.16.2-002, -6.2.18.2-002 (`isDataResourceId`, `isInfluenceResourceId`); the sentence is cut by a YAML line wrap |
| REQ-29519-A.3-004 | the identifier formats: REQ-29519-6.2.6.2-002, -6.2.10.2-002, -6.2.12.2-002, -6.2.16.2-002, -6.2.18.2-002 (`isDataResourceId`, `isInfluenceResourceId`); the sentence is cut by a YAML line wrap |
| REQ-29519-A.3-005 | the identifier formats: REQ-29519-6.2.6.2-002, -6.2.10.2-002, -6.2.12.2-002, -6.2.16.2-002, -6.2.18.2-002 (`isDataResourceId`, `isInfluenceResourceId`); the sentence is cut by a YAML line wrap |
| REQ-29519-A.3-006 | REQ-29519-6.2.6.3.2-003 |
| REQ-29519-A.3-007 | the identifier formats: REQ-29519-6.2.6.2-002, -6.2.10.2-002, -6.2.12.2-002, -6.2.16.2-002, -6.2.18.2-002 (`isDataResourceId`, `isInfluenceResourceId`); the sentence is cut by a YAML line wrap |
| REQ-29519-A.3-008 | REQ-29519-6.2.6.3.2-003 |
| REQ-29519-A.3-009 | the identifier formats: REQ-29519-6.2.6.2-002, -6.2.10.2-002, -6.2.12.2-002, -6.2.16.2-002, -6.2.18.2-002 (`isDataResourceId`, `isInfluenceResourceId`); the sentence is cut by a YAML line wrap |
| REQ-29519-A.3-010 | the identifier formats: REQ-29519-6.2.6.2-002, -6.2.10.2-002, -6.2.12.2-002, -6.2.16.2-002, -6.2.18.2-002 (`isDataResourceId`, `isInfluenceResourceId`); the sentence is cut by a YAML line wrap |
| REQ-29519-A.3-011 | the identifier formats: REQ-29519-6.2.6.2-002, -6.2.10.2-002, -6.2.12.2-002, -6.2.16.2-002, -6.2.18.2-002 (`isDataResourceId`, `isInfluenceResourceId`); the sentence is cut by a YAML line wrap |
| REQ-29519-A.3-012 | REQ-29519-6.2.10.3.2-003 |
| REQ-29519-A.3-013 | the identifier formats: REQ-29519-6.2.6.2-002, -6.2.10.2-002, -6.2.12.2-002, -6.2.16.2-002, -6.2.18.2-002 (`isDataResourceId`, `isInfluenceResourceId`); the sentence is cut by a YAML line wrap |
| REQ-29519-A.3-014 | the identifier formats: REQ-29519-6.2.6.2-002, -6.2.10.2-002, -6.2.12.2-002, -6.2.16.2-002, -6.2.18.2-002 (`isDataResourceId`, `isInfluenceResourceId`); the sentence is cut by a YAML line wrap |
| REQ-29519-A.3-015 | the identifier formats: REQ-29519-6.2.6.2-002, -6.2.10.2-002, -6.2.12.2-002, -6.2.16.2-002, -6.2.18.2-002 (`isDataResourceId`, `isInfluenceResourceId`); the sentence is cut by a YAML line wrap |
| REQ-29519-A.3-016 | the identifier formats: REQ-29519-6.2.6.2-002, -6.2.10.2-002, -6.2.12.2-002, -6.2.16.2-002, -6.2.18.2-002 (`isDataResourceId`, `isInfluenceResourceId`); the sentence is cut by a YAML line wrap |
| REQ-29519-A.3-017 | the identifier formats: REQ-29519-6.2.6.2-002, -6.2.10.2-002, -6.2.12.2-002, -6.2.16.2-002, -6.2.18.2-002 (`isDataResourceId`, `isInfluenceResourceId`); the sentence is cut by a YAML line wrap |
| REQ-29519-A.3-018 | REQ-29519-6.2.16.3.2-003 |
| REQ-29519-A.3-019 | the identifier formats: REQ-29519-6.2.6.2-002, -6.2.10.2-002, -6.2.12.2-002, -6.2.16.2-002, -6.2.18.2-002 (`isDataResourceId`, `isInfluenceResourceId`); the sentence is cut by a YAML line wrap |
| REQ-29519-A.3-020 | REQ-29519-6.2.16.3.2-003 |
| REQ-29519-A.3-021 | the identifier formats: REQ-29519-6.2.6.2-002, -6.2.10.2-002, -6.2.12.2-002, -6.2.16.2-002, -6.2.18.2-002 (`isDataResourceId`, `isInfluenceResourceId`); the sentence is cut by a YAML line wrap |
| REQ-29519-A.3-022 | the identifier formats: REQ-29519-6.2.6.2-002, -6.2.10.2-002, -6.2.12.2-002, -6.2.16.2-002, -6.2.18.2-002 (`isDataResourceId`, `isInfluenceResourceId`); the sentence is cut by a YAML line wrap |
| REQ-29519-A.3-023 | REQ-29519-6.2.18.3.2-003 |
| REQ-29519-A.3-024 | the identifier formats: REQ-29519-6.2.6.2-002, -6.2.10.2-002, -6.2.12.2-002, -6.2.16.2-002, -6.2.18.2-002 (`isDataResourceId`, `isInfluenceResourceId`); the sentence is cut by a YAML line wrap |
| REQ-29519-A.3-025 | REQ-29519-6.2.18.3.2-003 |
| REQ-29519-A.3-026 | the identifier formats: REQ-29519-6.2.6.2-002, -6.2.10.2-002, -6.2.12.2-002, -6.2.16.2-002, -6.2.18.2-002 (`isDataResourceId`, `isInfluenceResourceId`); the sentence is cut by a YAML line wrap |
| REQ-29519-A.3-027 | REQ-29519-6.2.13.3.1-003 |
| REQ-29519-A.3-028 | REQ-29519-6.2.21.3.1-009 |
| REQ-29519-A.3-029 | REQ-29519-6.2.22.3.1-003 |
| REQ-29519-A.3-030 | REQ-29519-6.2.22.3.1-005 |
| REQ-29519-A.3-031 | REQ-29519-6.2.22.3.2-003 |
| REQ-29519-A.3-032 | REQ-29519-6.2.14.3.2-004 |
| REQ-29519-A.3-033 | the identifier formats: REQ-29519-6.2.6.2-002, -6.2.10.2-002, -6.2.12.2-002, -6.2.16.2-002, -6.2.18.2-002 (`isDataResourceId`, `isInfluenceResourceId`); the sentence is cut by a YAML line wrap |
| REQ-29519-A.3-034 | REQ-29519-6.2.19.3.1-002 |
| REQ-29519-A.3-035 | the identifier formats: REQ-29519-6.2.6.2-002, -6.2.10.2-002, -6.2.12.2-002, -6.2.16.2-002, -6.2.18.2-002 (`isDataResourceId`, `isInfluenceResourceId`); the sentence is cut by a YAML line wrap |
| REQ-29519-A.3-037 | REQ-29519-6.4.2.2-002 (`trafficDataSetsKeyed`) |
| REQ-29519-A.3-039 | REQ-29519-6.4.2.2-011 (`InfluenceIndications.keepBothPsa`) |
| REQ-29519-A.3-042 | REQ-29519-6.4.2.2-002 (`trafficDataSetsKeyed`) |
| REQ-29519-A.3-044 | REQ-29519-6.4.2.2-011 (`InfluenceIndications.keepBothPsa`) |
| REQ-29519-A.3-046 | the immediate report: REQ-29519-5.4.2.10-003 (`policyImmediateReport`), -6.4.2.10-005, -7.3.2.4-007 |
| REQ-29519-A.3-047 | REQ-29519-6.4.1-001 (`correlationTypes`) |
| REQ-29519-A.4-002 | REQ-29519-7.2.3.3.1-003 |
| REQ-29519-A.4-003 | REQ-29519-7.2.3.3.1-003 |
| REQ-29519-A.4-004 | REQ-29519-7.2.3.3.3-003 |
| REQ-29519-A.4-005 | REQ-29519-7.2.4.3.1-003 |
| REQ-29519-A.4-006 | REQ-29519-7.2.4.3.1-003 |
| REQ-29519-A.4-007 | REQ-29519-7.2.4.3.3-003 |
| REQ-29519-A.4-008 | the immediate report: REQ-29519-5.4.2.10-003 (`policyImmediateReport`), -6.4.2.10-005, -7.3.2.4-007 |
