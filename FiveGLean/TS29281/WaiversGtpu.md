# Waivers: TS 29.281 (GTP-U, clauses 4, 5, 6, 7, 8, 11, 12, 13, A)

Each bullet records one requirement ID that is not directly linked with `@[req]` in `Gtpu.lean`, together with the specific reason it is waived or delegated to another specification.

* **REQ-29281-4.2.1-002**: Control-plane negotiation of TEID values (via GTPv1-C, GTPv2-C, RANAP, S1-AP) is outside TS 29.281 user-plane framing and belongs to the respective control-plane TSs.
* **REQ-29281-4.2.1-003**: Informative cross-reference to TS 23.060 for the maximum unfragmented T-PDU size.
* **REQ-29281-4.2.2-001**: IPv4 backbone router fragmentation behaviour with DF=0 is specified by IETF RFC 791, not by the GTP-U layer.
* **REQ-29281-4.2.2-002**: Lead-in advisory recommendation to avoid unnecessary IP fragmentation; quantitative MTU comparison is modelled by `gtpuNeedsFragmentation`.
* **REQ-29281-4.2.3-002**: Permissions for co-located non-GTP-U functions to manipulate IP packets are outside the GTP-U protocol layer.
* **REQ-29281-4.2.3-003**: Example policy/QoS enforcement and TTL updates at Gi/SGi/N6 borders belong to co-located routing and policy functions, not GTP-U.
* **REQ-29281-4.2.4-004**: Inner datagram fragmentation policy is explicitly implementation dependent and governed by RFC 791/RFC 8200.
* **REQ-29281-4.2.5-001**: Outer IPv4/IPv6 fragment reassembly algorithm is defined by IETF RFC 791 and RFC 8200, below the GTP-U codec.
* **REQ-29281-4.2.5-003**: Passing a reassembled IP datagram up the host IP/UDP/GTP-U stack is an operating-system stack boundary outside the single-layer codec model.
* **REQ-29281-4.2.6.1-001**: High-level optionality of GPRS/EPS MBMS IP multicast delivery is defined in TS 23.246 clause 6.5.
* **REQ-29281-4.2.6.1-002**: High-level optionality of 5GS individual and shared MBS delivery modes is defined in TS 23.247 clause 4.1.
* **REQ-29281-4.2.6.1-003**: Choice between multicast common GTP-U tunnels and unicast per-node tunnels for MB-UPF traffic is defined in TS 23.247 clause 6.7.
* **REQ-29281-4.2.6.2-003**: Control-plane allocation and signalling of C-TEID values across GTP-C, RANAP, S1-AP, 5GC SBIs and NGAP are specified in those control-plane protocols.
* **REQ-29281-4.2.6.2-006**: RNC IP multicast group join signalling (IGMP/MLD) is defined by IETF RFC 4604 and RFC 4607.
* **REQ-29281-4.2.6.2-007**: eNodeB IP multicast group join signalling for MBMS is defined by TS 23.246 and IETF RFC 4604/4607.
* **REQ-29281-4.2.6.2-008**: gNB IP multicast group join signalling for MBS is defined by TS 23.247 and IETF RFC 4604/4607.
* **REQ-29281-4.3.0-001**: Introductory lead-in sentence introducing the list of multi-remote-endpoint scenarios in 4.3.0-002..004.
* **REQ-29281-4.3.0-002**: Scenario cross-reference to EPS Tracking Area Update with SGW change and data forwarding in TS 23.401 clause 5.3.3.1A.
* **REQ-29281-4.3.0-003**: Scenario cross-reference to 5GC dual connectivity shared uplink F-TEID assignment in TS 23.501 clause 5.11.1.
* **REQ-29281-4.3.0-004**: Scenario cross-reference to 5GC IPv6 multihoming shared branching-point N9 F-TEID assignment in TS 23.501 clause 5.6.4.3.
* **REQ-29281-4.3.1-005**: Optional autonomous sequence-number generation at a legacy GGSN is a local node choice rather than an on-wire protocol invariant.
* **REQ-29281-4.3.1-006**: Optional omission of sequence-number relaying during buffered-packet relocation/handover with PDCP extension headers is an implementation option.
* **REQ-29281-4.4.2.0-001**: Recommendation to choose UDP Source Port or IPv6 Flow Label dynamically for ECMP load balancing is a transport-network optimization (RFC 6437), not a strict wire invariant.
* **REQ-29281-4.6-001**: Meta-statement that the specification may define new functions in future releases; imposes no runtime check.
* **REQ-29281-4.6-002**: General backwards-compatibility objective with pre-Rel-8 TS 29.060 nodes; concrete mechanisms are formalized in `gtpuExtBackwardsCompatible` (4.6-003) and `gtpuNewIeBackwardsCompatible` (4.6-004).
* **REQ-29281-5.1-006**: Informative note warning that GTP' (TS 32.295) may interpret header fields differently from GTP-U; PT bit itself is modelled in `GtpuHeader.pt`.
* **REQ-29281-5.1-018**: Cryptographic/random unpredictability of PGW S5/S8/S2a/S2b TEID allocation belongs to entropy/CSPRNG requirements in TS 33.250, outside a deterministic protocol model.
* **REQ-29281-5.2.2.3-001**: GERAN A/Gb radio-utilisation use of the Service Class Indicator is specified in TS 23.060 clause 5.3.5.3.
* **REQ-29281-7.1-002**: Control-plane negotiation of TEID during GTP-C Create PDP Context and RAB assignment is specified in TS 29.060/25.413, not TS 29.281.
* **REQ-29281-7.1-003**: Restates the C-TEID control-plane allocation/signalling rule of clause 4.2.6, which belongs to the control-plane protocols.
* **REQ-29281-7.2.3-001**: Peer retry policy for probing whether an endpoint has been upgraded to support extension headers is an operator/implementation policy choice.
* **REQ-29281-7.2.3-002**: Implementation guidance to avoid repeatedly sending unknown extension headers is a non-mandatory heuristic (`should`).
* **REQ-29281-7.3.2.2-001**: EPS trigger conditions for sending End Markers (last G-PDU or End Marker Indication) are defined by TS 23.401 and TS 23.402 clause 5.7.1.
* **REQ-29281-7.3.2.2-002**: Per-tunnel End Marker transmission rule for EPS procedures excluding E-UTRAN Initiated E-RAB modification is orchestrated by the EPS control plane in TS 23.401.
* **REQ-29281-7.3.2.2-004**: Lead-in enumerating the two EPS procedures in which an MME may receive End Markers over S11-U.
* **REQ-29281-7.3.2.2-005**: Inter-MME TAU procedure orchestration is defined in TS 23.401, not TS 29.281.
* **REQ-29281-7.3.2.2-006**: S1-U bearer establishment during Control Plane CIoT EPS optimisation is defined in TS 23.401, not TS 29.281.
* **REQ-29281-7.3.2.2-008**: Optional release of S11-U resources at the MME after discarding End Markers is explicitly marked implementation dependent.
* **REQ-29281-8.1-004**: General editorial statement that some IE fields may be marked spare; individual spare-field rules are formalized in `GtpuIE.encode` and `decodeGtpuIE`.
* **REQ-29281-13.4-001**: Inter-SGSN Routeing Update buffered T-PDU forwarding procedure is specified in TS 23.060.
* **REQ-29281-13.4-002**: Descriptive statement that in-flight T-PDUs from GGSN/PGW may still arrive at the old SGSN during tunnel switching.
* **REQ-29281-13.4-003**: Forwarding of in-flight T-PDUs from the old SGSN to the new SGSN is orchestrated by the TS 23.060 Inter-SGSN Routeing Update procedure.
