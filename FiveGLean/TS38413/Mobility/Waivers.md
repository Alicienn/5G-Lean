# Waivers: TS 38.413 clause 8.4 (Mobility)

No requirement of clause 8.4 is waived: all 300 requirement IDs are linked with `@[req]`.

Several IE-handling sentences are formalized as data-driven rules (`Rules.lean`) whose effect is a
`Directive` for the environment (the NG-RAN node or AMF internals). The model fixes the observable
behaviour (message, state, directive); the internal action itself is outside the model.

## Review triage

Findings of the blind review (see `review/reports/ts38413-mobility-triage.md`) kept as modelling choices:

- F1, F2, F4, F19: the contents of the opaque transfer IEs and of the per-IE storage sentences
  (UE AMBR, security context, failed QoS flows, NPN Access Information, accepted QoS flows of the
  Path Switch Request Transfer) are produced by the environment (the node internals); the model
  checks the parts that drive the procedure outcome (tunnel information, QoS flow setup list).
- F3: the Direct Forwarding Path Availability IE is inside the opaque Target to Source Transparent
  Container, which is supplied by the environment.
- F7 (per-DRB count, failure behaviour): the model checks that the DAPS Response Information List is
  present when a DAPS request was received, and answers HANDOVER FAILURE (no resources) otherwise;
  the raw clause gives no failure behaviour, this is the conservative reaction.
- F9, F10, F13: absence-of-IE defaults, MDT sub-conditions and RRC INACTIVE TRANSITION REPORT
  sending belong to the node internals; only the passing of the IE to that function is modelled.
- F16: TNGRELOCoverall expiry has no action in the clause; the cancellation with the cause
  "TNGRELOCoverall expiry" is a modelling choice.
