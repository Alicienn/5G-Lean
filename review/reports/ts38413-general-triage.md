# TS 38.413 General (clauses 4.1, 6, 9.0-9.3, 10.1): V3 review triage

Four medium findings, all real after checking `raw/38/38413`; all fixed in `FiveGLean/TS38413/General/`.

| Id | Requirement | Verdict | Fix |
|---|---|---|---|
| F1 | REQ-38413-4.1-006 | Real. The text fixes only the unsupported case (proceed, possibly informing). | `decideFunctionality`: supported but not performable now follows the "shall" branch (class 1 unsuccessful, class 2 skipped locally). |
| F4 | REQ-38413-9.2.6.13-001 | Real. 5G-S-TMSI is Optional; the text only requires inclusion under the condition. | New `RuleKind.requiredIfElsePermitted` (violated when condition holds and IE absent; never erroneous). |
| F5 | REQ-38413-9.3.1.224-001 | Real. Container is Optional. | Same rule kind for `qmcContainerRule`. |
| F6 | REQ-38413-9.3.1.12-003 | Real. The second sentence belongs to Additional QoS Flow Information. | New `additionalQosFlowInfoRule` (`-003`), registered in the rule list; `reflectiveQosRule` keeps `-002`. |

Tests added for F1, F4 (and existing ones kept). `lake build FiveGLean.TS38413.General` succeeds, no `sorry`.
