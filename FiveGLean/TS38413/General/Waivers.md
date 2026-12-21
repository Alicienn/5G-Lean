# Waivers of TS 38.413 clauses 4, 6 and 9

No sentence of clauses 4, 6 and 9 is waived any more. The nine descriptive or recommendation
sentences that used to be listed here (Emergency Area ID, Last Visited Cell and PSCell Information,
AMF and AIOTF names, Cell Capacity Class Value, Capacity Value, Communication Service Type) are encoded
as definitions with proved properties in `FiveGLean/TS38413/General/Descriptive.lean`. All other sentences are linked by `@[req]` in
`FiveGLean/TS38413/General/`.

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
