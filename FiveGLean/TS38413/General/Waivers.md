# Waivers of TS 38.413 clauses 4, 6 and 9

Sentences of the 115 listed as not yet linked that are not formalized, with the reason. All
other sentences are linked by `@[req]` in `FiveGLean/TS38413/General/`.

| Requirement | Reason |
|---|---|
| REQ-38413-9.3.1.48-001 | "Emergency Area ID may consist of several cells": a permission that states how the operator defines the area (which cells it covers); the IE itself is an `OCTET STRING (SIZE(3))` and no constraint on any message follows. |
| REQ-38413-9.3.1.96-001 | "This IE may contain cell specific information": descriptive; the cell specific content is a choice of opaque octet strings defined in other specifications. |
| REQ-38413-9.3.1.235-001 | "The Last Visited PSCell Information may contain cell specific information": descriptive, same reason. |
| REQ-38413-9.3.3.21-001 | "[AMF Name] may also be used as a human readable name of the AMF": a statement about operator use of a `PrintableString`; no behaviour. |
| REQ-38413-9.3.3.76-001 | Same for the AIOTF name. |
| REQ-38413-9.3.1.198-001 | "There should be a linear relation between cell capacity and Cell Capacity Class Value": a recommendation on how the sender derives the value from the physical capacity of a cell, which is not part of the model. |
| REQ-38413-9.3.1.199-001 | "The capacity value should be measured and reported so that the minimum E-UTRAN resource usage of existing services is reserved according to implementation": a recommendation on the measurement procedure of the sender (implementation dependent). |
| REQ-38413-9.3.1.199-002 | "Capacity Value should be measured on a linear scale": same, measurement procedure. |
| REQ-38413-9.3.1.224-002 | "This IE [Communication Service Type] indicates the type of communication service for which the QoE measurement collection should be performed": the value selects the service for which the external QoE collection function works; the effect is outside the NG interface. |

The conditions that depend on facts outside the encoded value (is the QoS flow GBR, is the
message a HANDOVER REQUEST, is the UE an NB-IoT UE using Control Plane CIoT 5GS Optimisation)
are not waived: they are read from the `Facts` parameter of `SemRule`.

## Review triage

Blind V3 review of the General formalization (4 medium findings, all confirmed against the raw clause text and fixed; see `review/reports/ts38413-general-triage.md`).

| Finding | Requirement | Outcome |
|---|---|---|
| F1 | REQ-38413-4.1-006 | Fixed: only the unsupported case is fixed by the text; a supported function that cannot be performed now follows the "shall" branch (class 1: unsuccessful outcome, class 2: skipped locally). |
| F4 | REQ-38413-9.2.6.13-001 | Fixed: the 5G-S-TMSI IE is Optional; new rule kind `requiredIfElsePermitted` does not flag its presence. |
| F5 | REQ-38413-9.3.1.224-001 | Fixed: same rule kind for the Optional container IE. |
| F6 | REQ-38413-9.3.1.12-003 | Fixed: new `additionalQosFlowInfoRule`; `-002` is linked to Reflective QoS Attribute only. |
