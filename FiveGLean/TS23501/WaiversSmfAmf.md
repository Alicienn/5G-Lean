# Waivers and abstractions: TS 23.501 AMF/SMF packet

All requirements in clauses 5.6.2, 5.6.3, 5.7.6, and 5.7.7 are linked with `@[req]` except
the following sentence, whose behavior is defined by a different clause:

* **REQ-23501-5.6.2-002**: this sentence refers to the general reachability behavior for
  other control-plane network functions in clause 5.21. That shared NF behavior is outside
  this packet's AMF/SMF and QoS model.

The packet-filter criteria are represented as supported criterion catalogs. PDU-set QoS
values are represented as optional directional fields; numeric wire encodings and 5G-AN
implementation behavior are outside these clauses' modeled decisions.
