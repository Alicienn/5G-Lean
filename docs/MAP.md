# Map of the 5G system, starting from 4G

This map assumes you know LTE/EPC. Each section ends with the TS that defines the topic and the milestone that formalizes it (J1 to J11, see [README.md](README.md)). Clause numbers are omitted unless certain; open the TS and `raw/` for details.

Stage 2 (architecture) is TS 23.501 (system) and TS 23.502 (procedures). Stage 3 (protocols) is spread over the 24.xxx, 29.xxx, 36.xxx/38.xxx series.

## 1. Node mapping from 4G to 5G

| 4G (EPS) | 5G (5GS) | What changes | Main TS | Milestone |
|---|---|---|---|---|
| eNodeB | gNB (NR) / ng-eNB (LTE connected to 5GC) | Together called NG-RAN. A gNB may be split into CU and DU. | 38.300, 38.401 | J5, J6, J7 |
| (monolithic eNodeB) | gNB-CU-CP, gNB-CU-UP, gNB-DU | CU-CP: RRC and control part of PDCP. CU-UP: SDAP and user part of PDCP. DU: RLC, MAC, PHY. | 38.401, 38.473 (F1AP), 38.463 (E1AP) | J6 |
| MME (mobility and session management) | AMF (access and mobility) + SMF (sessions) | Split of MME functions: registration, connection and mobility in AMF; session management in SMF. | 23.501, 23.502 | J8 |
| SGW + PGW | UPF (user plane) + SMF (control) | CUPS was introduced late in EPC; in 5G the split is native. UPF is controlled by SMF over N4 (PFCP). | 23.501, 29.244 | J8 |
| HSS | UDM + UDR + AUSF | UDM holds subscriber logic, UDR the storage, AUSF performs authentication. | 23.501, 29.503, 29.504, 29.509 | J8 |
| PCRF | PCF | Policy and charging control rules, access and mobility policy, UE policy. | 23.503, 29.512 | J8 |
| (DNS, static config) | NRF | Service registration and discovery between network functions. | 29.510 | J8 |
| (none) | NSSF | Network slice selection. | 29.531 | J8 |
| SCEF | NEF | Exposure of capabilities to external applications. | 29.522 | J8 |
| (none) | SMSF, LMF, GMLC, UDSF, N3IWF, TNGF, etc. | SMS over NAS, location, non-3GPP access. Many of these are later waves. | 23.501, 23.273 | J8, J11 |
| MME-SGW S11 | AMF-SMF N11 | | 23.501 | J8 |

Notes:

- **Slices.** A network slice is identified by an S-NSSAI (SST plus optional SD). This concept has no direct 4G equivalent (DECOR/eDECOR were partial predecessors). Defined in TS 23.501 and TS 23.003.
- **Session model.** 4G has EPS bearers (default and dedicated). 5G has PDU sessions containing QoS flows, identified by QFI. The radio bearer is called DRB and the SDAP layer maps QoS flows to DRBs. TS 23.501, TS 37.324.
- **Service-based architecture (SBA).** Control plane network functions in the core talk to each other through HTTP/2 REST APIs (OpenAPI), not point-to-point Diameter/GTPv2-C. TS 29.500 and TS 29.501 give the general rules. N4 (PFCP) and N2/NG (NGAP) are not service based.

## 2. Identities

| 4G | 5G | Meaning | Defined in | Milestone |
|---|---|---|---|---|
| IMSI | SUPI | Permanent subscription identifier. SUPI can be an IMSI or a network-specific identifier (NAI). | TS 23.003 | J1 |
| (IMSI sent in clear on attach if no GUTI) | SUCI | SUPI concealed with an ECIES public-key scheme (home network public key), so the permanent identity is never sent in clear over the radio. | TS 23.003, TS 33.501 (Annex C) | J1, J3 |
| GUTI | 5G-GUTI | Temporary identity allocated by the AMF. Contains GUAMI (PLMN, AMF Region ID, AMF Set ID, AMF Pointer) and 5G-TMSI. | TS 23.003 | J1 |
| S-TMSI | 5G-S-TMSI | Shortened form (AMF Set ID, AMF Pointer, 5G-TMSI) used for paging and in the RRC connection request. | TS 23.003 | J1 |
| IMEI | PEI | Equipment identifier (IMEI or IMEISV). | TS 23.003 | J1 |
| C-RNTI, P-RNTI, etc. | C-RNTI, P-RNTI, RA-RNTI, I-RNTI, ... | Radio-level identifiers. I-RNTI is new: it identifies a UE in RRC_INACTIVE. | TS 38.321, TS 38.331 | J5, J7 |
| TAI, ECGI | TAI, NR CGI | Tracking area and cell identity. | TS 23.003 | J1 |
| APN | DNN | Data network name. | TS 23.003 | J1 |
| (none) | S-NSSAI | Slice identifier. | TS 23.003 | J1 |

## 3. Reference points and service-based interfaces

### 3.1 Reference points

| Name | Between | Protocol | TS | Milestone |
|---|---|---|---|---|
| Uu | UE and gNB | NR radio (PHY, MAC, RLC, PDCP, SDAP, RRC) | 38.2xx, 38.3xx | J5, J7, J9 |
| N1 | UE and AMF (through the RAN, transparent) | NAS (5GMM, 5GSM) | 24.501 | J4 |
| N2 (NG-C) | gNB and AMF | NGAP over SCTP | 38.413 | J6 |
| N3 (NG-U) | gNB and UPF | GTP-U over UDP/IP | 29.281, 38.415 | J8 |
| N4 | SMF and UPF | PFCP | 29.244 | J8 |
| N6 | UPF and data network | IP (or Ethernet) | 23.501 | J8 |
| N9 | UPF and UPF | GTP-U | 29.281 | J8 |
| N11 | AMF and SMF | Service-based (Nsmf, Namf) | 29.502, 29.518 | J8 |
| N14 | AMF and AMF | Service-based (Namf) | 29.518 | J8 |
| N26 | AMF and MME | GTPv2-C, EPS interworking | 23.501, 29.274 | J11 |
| Xn | gNB and gNB | XnAP (Xn-C), GTP-U (Xn-U) | 38.423 | J6 |
| F1 | gNB-CU and gNB-DU | F1AP (F1-C), GTP-U (F1-U) | 38.473 | J6 |
| E1 | gNB-CU-CP and gNB-CU-UP | E1AP | 38.463 | J6 |
| S1 / X2 (4G) | eNodeB-MME / eNodeB-eNodeB | S1AP, X2AP | 36.413, 36.423 | J11 |

Other N-numbers (N7 SMF-PCF, N8 UDM-AMF, N10 UDM-SMF, N12 AMF-AUSF, N13 UDM-AUSF, N15 PCF-AMF, N22 NSSF-AMF) are the reference-point names of service-based exchanges; see TS 23.501 for the full list.

### 3.2 Service-based interfaces

| Service-based interface | Provided by | Example service | API TS | Milestone |
|---|---|---|---|---|
| Namf | AMF | Namf_Communication | 29.518 | J8 |
| Nsmf | SMF | Nsmf_PDUSession | 29.502 | J8 |
| Nudm | UDM | Nudm_UEAuthentication, Nudm_SubscriberDataManagement | 29.503 | J8 |
| Nudr | UDR | Nudr_DataRepository | 29.504 | J8 |
| Nausf | AUSF | Nausf_UEAuthentication | 29.509 | J8 |
| Npcf | PCF | Npcf_SMPolicyControl | 29.512 | J8 |
| Nnrf | NRF | Nnrf_NFManagement, Nnrf_NFDiscovery | 29.510 | J8 |
| Nnssf | NSSF | Nnssf_NSSelection | 29.531 | J8 |
| Nnef | NEF | exposure APIs | 29.522 | J8 |

Common data types: TS 29.571. HTTP/2 and SBA mechanics: TS 29.500, 29.501. The OpenAPI descriptions published with these TS are used by the J2 generator.

## 4. Protocol stacks

### 4.1 Control plane

```
UE                         gNB                        AMF
+---------+                                         +---------+
|  NAS    |<------------- N1 (transparent) -------->|  NAS    |
+---------+          +---------+  +---------+       +---------+
|  RRC    |<-- Uu -->|  RRC    |  |  NGAP   |<- N2->|  NGAP   |
+---------+          +---------+  +---------+       +---------+
|  PDCP   |          |  PDCP   |  |  SCTP   |       |  SCTP   |
|  RLC    |          |  RLC    |  |  IP     |       |  IP     |
|  MAC    |          |  MAC    |  |  L1/L2  |       |  L1/L2  |
|  PHY    |          |  PHY    |  +---------+       +---------+
+---------+          +---------+
```

NAS: TS 24.501. RRC: TS 38.331. PDCP: TS 38.323. RLC: TS 38.322. MAC: TS 38.321. PHY: TS 38.211 to 38.214. NGAP: TS 38.413, transported over SCTP (TS 38.412).

### 4.2 User plane

```
UE                         gNB                         UPF
+---------+                                          +---------+
| App/IP  |<----------- PDU session (IP) ----------->| IP / N6 |
+---------+          +---------+  +---------+        +---------+
|  SDAP   |<-- Uu -->|  SDAP   |  |  GTP-U  |<- N3 ->|  GTP-U  |
|  PDCP   |          |  PDCP   |  |  UDP/IP |        |  UDP/IP |
|  RLC    |          |  RLC    |  |  L1/L2  |        |  L1/L2  |
|  MAC    |          |  MAC    |  +---------+        +---------+
|  PHY    |          |  PHY    |
+---------+          +---------+
```

SDAP: TS 37.324. GTP-U: TS 29.281.

### 4.3 gNB internal split

```mermaid
flowchart LR
  AMF -- "N2 / NGAP" --> CUCP[gNB-CU-CP]
  UPF -- "N3 / GTP-U" --> CUUP[gNB-CU-UP]
  CUCP -- "E1 / E1AP" --> CUUP
  CUCP -- "F1-C / F1AP" --> DU[gNB-DU]
  CUUP -- "F1-U / GTP-U" --> DU
  DU -- "Uu" --> UE
  CUCP -- "Xn-C / XnAP" --> other[other gNB]
```

Reference: TS 38.401 (architecture), TS 38.300 (overall description).

## 5. Core network picture

```mermaid
flowchart LR
  UE -- N1 --> AMF
  RAN["(R)AN"] -- N2 --> AMF
  RAN -- N3 --> UPF
  AMF -- N11 --> SMF
  SMF -- N4 --> UPF
  UPF -- N6 --> DN[Data network]
  AMF --- AUSF
  AMF --- UDM
  SMF --- UDM
  AMF --- PCF
  SMF --- PCF
  UDM --- UDR
  PCF --- UDR
  NRF -. discovery .- AMF
  NSSF --- AMF
```

## 6. Short life of a UE

Each step lists the spec to read and the milestone that formalizes it. Message names are from the respective TS.

| Step | What happens | Specs | Milestone |
|---|---|---|---|
| 1. Power on, PLMN selection | UE chooses a PLMN according to stored lists and its USIM data. | TS 23.122 | J11 (idle-mode NAS functions) |
| 2. Cell search and selection | UE detects PSS/SSS (cell identity), decodes the MIB and SIB1, applies cell selection criteria and camps. | TS 38.211, TS 38.213, TS 38.331, TS 38.304 | J5, J9 |
| 3. Random access | UE sends a PRACH preamble, receives the random access response, and continues with contention resolution. | TS 38.213, TS 38.321 | J7, J9 |
| 4. RRC setup | RRCSetupRequest, RRCSetup, RRCSetupComplete. The Complete message carries the first NAS message (Registration Request) and the selected PLMN. | TS 38.331 | J5 |
| 5. NG setup of the UE context | gNB forwards the NAS PDU in NGAP INITIAL UE MESSAGE; AMF later sends INITIAL CONTEXT SETUP REQUEST. | TS 38.413 | J6 |
| 6. Registration and authentication | UE sends REGISTRATION REQUEST with SUCI (or 5G-GUTI). AMF asks AUSF/UDM (Nausf, Nudm), AUSF/UDM compute the 5G-AKA challenge, UE answers it, then NAS and AS security mode commands activate ciphering and integrity. AMF sends REGISTRATION ACCEPT with a new 5G-GUTI and the UE returns REGISTRATION COMPLETE. | TS 24.501, TS 33.501, TS 29.509, TS 29.503, TS 35.206 (Milenage) | J3, J4, J8 |
| 7. PDU session establishment | UE sends PDU SESSION ESTABLISHMENT REQUEST in a UL NAS TRANSPORT message. AMF selects an SMF, SMF gets policy (PCF) and subscription (UDM), selects a UPF and sets up the N4 session (PFCP). AMF then sends the N2 resource setup to the gNB, and RRCReconfiguration gives the UE its DRB and SDAP configuration. | TS 24.501, TS 23.502, TS 29.502, TS 29.244, TS 38.413, TS 38.331 | J4, J5, J6, J8 |
| 8. Data transfer | IP packets travel UE - Uu (SDAP/PDCP/RLC/MAC/PHY) - gNB - N3 (GTP-U) - UPF - N6. | TS 37.324, TS 38.323, TS 38.322, TS 38.321, TS 29.281 | J7, J8 |
| 9. Measurement and handover | Network configures measurements (RRCReconfiguration), UE reports, source gNB decides. Xn-based handover: HANDOVER REQUEST over XnAP, RRCReconfiguration with synchronisation info to the UE, random access on the target, then PATH SWITCH REQUEST toward the AMF. If there is no Xn, an NG-based handover through the AMF is used. | TS 38.331, TS 38.423, TS 38.413, TS 38.300, TS 23.502 | J5, J6, J10 |
| 10. Release | RRC release (to idle or to RRC_INACTIVE with suspend config) and, at the core, PDU session release or deregistration. | TS 38.331, TS 24.501, TS 23.502 | J4, J5, J8 |

RRC states in 5G are RRC_IDLE, RRC_INACTIVE (new, the UE context is kept in the RAN) and RRC_CONNECTED. NAS states are 5GMM-DEREGISTERED, 5GMM-REGISTERED (with connected or idle connection management states, CM-IDLE and CM-CONNECTED). 4G only had RRC_IDLE and RRC_CONNECTED.

## 7. Where the rest fits

| Topic | TS | Milestone |
|---|---|---|
| EPS interworking (N26, handover 4G to 5G, EPS fallback) | TS 23.501, TS 23.502, TS 24.301, TS 36.300, TS 36.331 | J11 |
| Dual connectivity, EN-DC (NSA), NR-DC | TS 37.340 | J5, J11 |
| Non-terrestrial networks (NTN) | TS 38.300 and others | J11 |
| Sidelink and V2X | TS 23.287, TS 38.300 | J11 |
| Multicast and broadcast (MBS) | TS 23.247 | J11 |
| Positioning | TS 23.273, TS 38.305 | J11 |
| RedCap | TS 38.300 and others | J11 |
| RF requirements and conformance | TS 38.101, TS 38.104, TS 38.141, TS 38.521 and others | J11 |
| UE capabilities | TS 38.306 | J5 |
| Radio resource management requirements | TS 38.133 | J11 |
