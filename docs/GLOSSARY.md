# Glossary

Acronyms used in the documentation. "Defining TS" is the main specification to read; many terms are used across several.

| Term | Expansion | Meaning | Defining TS |
|---|---|---|---|
| 5GC | 5G Core | The 5G core network, based on network functions and SBA. | 23.501 |
| 5GMM | 5GS Mobility Management | NAS procedures for registration, authentication, identity, security mode. | 24.501 |
| 5GS | 5G System | NG-RAN plus 5GC plus UE. | 23.501 |
| 5GSM | 5GS Session Management | NAS procedures for PDU sessions. | 24.501 |
| 5G-AKA | 5G Authentication and Key Agreement | Primary authentication method of 5GS, evolution of EPS-AKA with home network control. | 33.501 |
| 5G-GUTI | 5G Globally Unique Temporary Identifier | Temporary UE identity allocated by the AMF. | 23.003 |
| 5G-S-TMSI | 5G S-Temporary Mobile Subscriber Identity | Shortened 5G-GUTI used for paging and RRC access. | 23.003 |
| 5G-TMSI | 5G Temporary Mobile Subscriber Identity | The UE-specific part of the 5G-GUTI. | 23.003 |
| AKA | Authentication and Key Agreement | Challenge-response protocol based on the shared USIM key. | 33.501 |
| AMF | Access and Mobility Management Function | Terminates N1 and N2; registration, connection, mobility. Replaces MME mobility part. | 23.501 |
| ASN.1 | Abstract Syntax Notation One | Notation used to define RRC, NGAP, F1AP, etc. messages. | ITU-T X.680 (used in 38.331, 38.413) |
| AUSF | Authentication Server Function | Performs UE authentication with UDM. | 23.501, 29.509 |
| CM | Connection Management | CM-IDLE and CM-CONNECTED: whether a NAS signalling connection exists. | 23.501 |
| CU | Centralized Unit | Part of a gNB hosting RRC, SDAP, PDCP. | 38.401 |
| CU-CP | CU Control Plane | gNB-CU part for RRC and PDCP of signalling bearers. | 38.401 |
| CU-UP | CU User Plane | gNB-CU part for SDAP and PDCP of data bearers. | 38.401 |
| CUPS | Control and User Plane Separation | Split of SGW/PGW control and user plane (4G), native in 5G with SMF/UPF. | 23.214, 23.501 |
| DN | Data Network | External network, e.g. Internet. | 23.501 |
| DNN | Data Network Name | 5G equivalent of the APN. | 23.003 |
| DRB | Data Radio Bearer | Radio bearer carrying user data. | 38.331 |
| DU | Distributed Unit | Part of a gNB hosting RLC, MAC, PHY. | 38.401 |
| EPC | Evolved Packet Core | 4G core. | 23.401 |
| EPS | Evolved Packet System | 4G system. | 23.401 |
| F1 | F1 interface | Interface between gNB-CU and gNB-DU. | 38.473 |
| FDD / TDD | Frequency / Time Division Duplex | Paired spectrum vs one spectrum split in time. | 38.101 |
| GTP-U | GPRS Tunnelling Protocol, User plane | Tunnels user IP packets on N3, N9, F1-U, Xn-U. | 29.281 |
| GUAMI | Globally Unique AMF Identifier | PLMN, AMF Region ID, AMF Set ID, AMF Pointer. | 23.003 |
| gNB | next generation Node B | NR base station. | 38.300 |
| HSS | Home Subscriber Server | 4G subscriber database, replaced by UDM/UDR. | 23.401 |
| IMEI | International Mobile Equipment Identity | Device identity. | 23.003 |
| IMSI | International Mobile Subscriber Identity | Permanent subscriber identity of 2G/3G/4G. | 23.003 |
| LDPC | Low-Density Parity-Check | Channel code for NR data channels. | 38.212 |
| LTS | Labelled Transition System | Formal model of a state machine, used by the Lean framework. | project term |
| MAC | Medium Access Control | Layer 2 sublayer for scheduling, HARQ, random access. | 38.321 |
| MIB | Master Information Block | First system information, on PBCH. | 38.331 |
| MME | Mobility Management Entity | 4G control node, replaced by AMF and SMF. | 23.401 |
| N1, N2, N3, N4, N6, N9 | Reference points | See [MAP.md](MAP.md) section 3. | 23.501 |
| NAS | Non-Access Stratum | Signalling between UE and core, through the RAN. | 24.501 |
| NEF | Network Exposure Function | Exposes network capabilities. | 23.501, 29.522 |
| NG | NG interface | Interface between NG-RAN and 5GC (NG-C = N2, NG-U = N3). | 38.410 |
| NG-RAN | Next Generation RAN | The set of gNBs and ng-eNBs. | 38.300 |
| NGAP | NG Application Protocol | Control protocol on N2. | 38.413 |
| NR | New Radio | 5G radio access technology. | 38.300 |
| NRF | Network Repository Function | Registry and discovery of network functions. | 29.510 |
| NSA / SA | Non-Standalone / Standalone | NSA uses an LTE anchor with EN-DC; SA uses the 5G core. | 37.340, 23.501 |
| NSSAI | Network Slice Selection Assistance Information | Set of S-NSSAIs. | 23.003 |
| NSSF | Network Slice Selection Function | Selects slices and AMF set. | 23.501, 29.531 |
| NTN | Non-Terrestrial Network | Satellite access. | 38.300 |
| OFDM | Orthogonal Frequency Division Multiplexing | Waveform of NR (CP-OFDM; DFT-s-OFDM for uplink option). | 38.211 |
| PCF | Policy Control Function | Policy and charging control decisions. | 23.503, 29.512 |
| PCRF | Policy and Charging Rules Function | 4G policy node, replaced by PCF. | 23.203 |
| PDCP | Packet Data Convergence Protocol | Ciphering, integrity, header compression, reordering. | 38.323 |
| PDU | Protocol Data Unit / PDU session | A PDU session is the 5G connectivity service between UE and DN. | 23.501 |
| PEI | Permanent Equipment Identifier | IMEI-based device identity in 5GS. | 23.003 |
| PFCP | Packet Forwarding Control Protocol | Protocol of N4 between SMF and UPF. | 29.244 |
| PHY | Physical layer | Layer 1. | 38.201, 38.211 |
| PLMN | Public Land Mobile Network | Operator network, identified by MCC and MNC. | 23.003 |
| PRACH | Physical Random Access Channel | Channel for the random access preamble. | 38.211 |
| PSS / SSS | Primary / Secondary Synchronization Signal | Used for cell search. | 38.211 |
| QFI | QoS Flow Identifier | Identifies a QoS flow within a PDU session. | 23.501 |
| RAN | Radio Access Network | | 38.300 |
| REQ | Requirement | A normative sentence with a stable ID in this project. | project term |
| RLC | Radio Link Control | ARQ and segmentation; modes TM, UM, AM. | 38.322 |
| RNTI | Radio Network Temporary Identifier | Radio-level identifier (C-RNTI, P-RNTI, RA-RNTI, I-RNTI, ...). | 38.321, 38.331 |
| RRC | Radio Resource Control | Radio signalling between UE and gNB. | 38.331 |
| S-NSSAI | Single NSSAI | Slice identifier: SST and optional SD. | 23.003 |
| SBA | Service-Based Architecture | Core network functions interact through service-based interfaces. | 23.501 |
| SCTP | Stream Control Transmission Protocol | Transport of NGAP, F1AP, E1AP, XnAP. | RFC 9260 (used in 38.412) |
| SDAP | Service Data Adaptation Protocol | Maps QoS flows to DRBs. | 37.324 |
| SGW / PGW | Serving / PDN Gateway | 4G user plane anchors, replaced by UPF (with SMF). | 23.401 |
| SIB | System Information Block | Broadcast system information. | 38.331 |
| SMF | Session Management Function | PDU session management, UE IP allocation, controls UPF. | 23.501, 29.502 |
| SQN | Sequence Number | Freshness counter in AKA. | 33.102, 33.501 |
| SST / SD | Slice/Service Type / Slice Differentiator | Components of an S-NSSAI. | 23.003 |
| SUCI | Subscription Concealed Identifier | Encrypted form of the SUPI sent over the air. | 23.003, 33.501 |
| SUPI | Subscription Permanent Identifier | Permanent 5G subscriber identity. | 23.003 |
| TA / TAI | Tracking Area / TA Identity | Paging and registration area. | 23.003 |
| TLV | Type-Length-Value | Information element encoding in NAS. | 24.007, 24.501 |
| TS | Technical Specification | A 3GPP specification document. | 3GPP |
| UDM | Unified Data Management | Subscription data and authentication credentials handling. | 23.501, 29.503 |
| UDR | Unified Data Repository | Storage for UDM, PCF data. | 29.504 |
| UE | User Equipment | The device. | 23.501 |
| UPF | User Plane Function | Packet routing, forwarding, QoS enforcement, N3/N6/N9 anchor. | 23.501 |
| USIM | Universal Subscriber Identity Module | Holds SUPI and long-term key. | 31.102 |
| Xn | Xn interface | Interface between NG-RAN nodes. | 38.420, 38.423 |
