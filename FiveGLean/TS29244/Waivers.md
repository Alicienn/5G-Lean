# Waivers and abstractions: TS 29.244 clause 7.2

Sixty-one of the seventy-three normative sentences of TS 29.244 clause 7.2 are linked with `@[req]` in `Header.lean`. The remaining twelve requirements depend on session-table semantics, concrete message/IE definitions, clause 7.6 error handling, or specification-authoring rules outside this framing packet and are waived below:

* **REQ-29244-7.2.2.4.1-020**: Unambiguous identification of a session endpoint by SEID is a property of the receiving node's session table, outside the message-header codec.
* **REQ-29244-7.2.3.2-010**: Capability of an earlier protocol version peer to omit a Conditional-Optional IE concerns multi-version interoperability rather than single-version framing.
* **REQ-29244-7.2.3.2-013**: Treating absent or erroneous Conditional-Optional IEs as Optional IEs references the error-handling procedures of clause 7.6, outside this packet.
* **REQ-29244-7.2.3.2-016**: Handling of absent or erroneous Optional IEs references clause 7.6, outside this packet.
* **REQ-29244-7.2.3.2-017**: Requirement on how specification authors define conditions for Conditional IEs is a meta-requirement on clause 7 message definitions rather than a codec invariant.
* **REQ-29244-7.2.3.2-019**: Applying clause 7.6 error handling to protocol errors of embedded IEs depends on clause 7.6, outside this packet.
* **REQ-29244-7.2.3.2-020**: Including only the Cause IE at message level when rejecting a request depends on concrete response message schemas and Cause IE encoding (clauses 7.3–7.5 and 8.2), outside this framing packet.
* **REQ-29244-7.2.3.2-021**: The Node ID and Offending IE exceptions for non-accepted responses depend on concrete response message schemas, outside this framing packet.
* **REQ-29244-7.2.3.2-022**: Optional inclusion of Load Control Information, Overload Control Information, and Failed Rule ID IEs depends on concrete session-related message schemas, outside this framing packet.
* **REQ-29244-7.2.3.2-023**: Omitting sibling IEs inside a Grouped IE whose Cause IE signals an error depends on concrete Grouped IE schemas and Cause IE values, outside this framing packet.
* **REQ-29244-7.2.3.3-003**: Requiring each IE clause to state explicitly whether it is a Grouped IE is a specification-authoring rule; the codec models this via the external `isGrouped : Nat → Bool` parameter.
* **REQ-29244-7.2.3.3-004**: Assigning distinct IE types to Grouped IEs used for different purposes at the same message level is a schema-design rule on the clause 7/8 IE catalogue, outside the framing codec.
