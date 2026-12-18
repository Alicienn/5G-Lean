# Waivers: TS 38.413 clause 8.4 (Mobility)

No requirement of clause 8.4 is waived: all 300 requirement IDs are linked with `@[req]`.

Several IE-handling sentences are formalized as data-driven rules (`Rules.lean`) whose effect is a
`Directive` for the environment (the NG-RAN node or AMF internals). The model fixes the observable
behaviour (message, state, directive); the internal action itself is outside the model.
