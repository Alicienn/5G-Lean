# Waivers and abstractions: TS 38.414

Every normative sentence of TS 38.414 is linked with `@[req]`; none is waived.

* **Lower layers as hypotheses.** GTP-U, UDP, IPv4/IPv6, IP fragmentation and assembly, DiffServ marking and the O&M configurability of the DSCP mapping are booleans of `UpCaps` (REQ-38414-5.1-001, 5.2-001, 5.3-001, 5.3-003, 5.3-004, 5.4-001, 5.4-002). `checkCaps` reports the missing ones.
* **TS 29.281 values.** The text refers to TS 29.281 for the UDP port (REQ-38414-5.3-002). The value 2152, the extension header type 0x85 (133) of the PDU Session Container and the G-PDU message type are defaults of `GtpuParams`; the checker compares with the parameter. A byte-level GTP-U codec is TS 29.281 and is not part of this module: the GTP-U header is modelled by its fields (`GtpuHeader`), the PDU Session Container content is an opaque byte string (a TS 38.415 frame, formalized with TS 38.415).
* **REQ-38414-4-001** (any data link protocol that fulfils the requirements may be used): `DataLink` is a parameter that no check examines (`checkCaps_link_irrel`, `checkPacket_link_irrel`).
* **REQ-38414-5.3-003** (fragmentation and assembly): modelled by `fragment` and `assemble` with the round trip `assemble_fragment` and `fragment_last`. Fragments are assembled in order; reordering and loss of fragments are IP-layer behaviour and are not modelled.
* **REQ-38414-5.3-005** (one or several IP addresses): `Config.localAddrs` and `Session` address lists are lists of any length; `checkCaps` only checks that each address is well formed.
* **REQ-38414-5.3-006 and 5.3-007**: `checkPacket` takes the NG-RAN node and 5GC addresses (and TEIDs) of the session as received in NGAP (`Session`). The TEID check is an addition justified by the sentence that the transport bearer is identified by TEIDs and IP addresses (not a numbered requirement).
* **REQ-38414-5.4-002 and 5.4-003**: the mapping from traffic parameters (5QI, priority level, ARP) to DSCP is `Config.dscpMap`, any function; traffic categories are not fixed. ECN bits are not constrained (`checkPacket_ecn_irrel`): TS 38.414 has no ECN requirement.
* The Transport Layer Address bit string (32, 128 or 160 bits) has a codec with round trip (`TlAddr.decode_encode`). The text of this list has no requirement ID; it is linked to REQ-38414-5.3-004.
