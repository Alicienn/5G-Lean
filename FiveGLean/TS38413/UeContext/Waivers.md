# Waivers of the UeContext group (TS 38.413 clause 8.3)

Normative sentences that are not formalized as machine behaviour, with the reason.
Every other requirement of clause 8.3 is linked with `@[req]` to a declaration.

| Requirement | Reason |
| --- | --- |
| REQ-38413-8.3.1.2-010 | Behaviour of the SMF (removal of the Additional Transport Layer Information); the SMF is outside the NG-RAN node and AMF models. |
| REQ-38413-8.3.6.2-007 | The sentence refers to the HANDOVER REQUEST message, which does not belong to the CONNECTION ESTABLISHMENT INDICATION procedure; it is handled by the handover group and the Ranging and Sidelink Positioning service is outside the model. |
| REQ-38413-8.3.12.2-005 | Behaviour of the SMF (QoS Flow Failed to Resume List); the SMF is outside the model. The AMF only forwards the list built by the SMF. |
| REQ-38413-8.3.12.2-008 | The AMF considers that the NG-RAN node requests an immediate transition to RRC IDLE with Suspend as specified in TS 23.502: an AMF-internal decision, supplied to the model by the `AmfEnv` resume decision input. |
