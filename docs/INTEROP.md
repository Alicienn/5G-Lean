# Interoperability replay: results

`lake exe interop` replays the captures of `tools/interop/traces/`, produced by the lab of
`tools/interop/`, through the codecs, the security functions, the NG-RAN node machines and the NAS
authentication and security machines of this repository. The core is Open5GS 2.7.5, unless said
otherwise. The gNB and UE are UERANSIM 3.2.6 or PacketRusher at revision `7836091`, with two gNBs.
The 4G captures (`eps_`) are of the EPC of Open5GS with the eNB and UE of srsRAN 4G 23.11.

| Captures | gNB and UE | What happens |
|---|---|---|
| `session`, `wrong_key`, `wrong_dnn`, `wrong_slice` | UERANSIM | A full session; a wrong key, an unknown DNN, a slice that is not allowed |
| `n2_handover`, `xn_handover` | PacketRusher | Two handovers, there and back |
| `service_request` | PacketRusher | One service request of the UE, one after paging |
| `free5gc_n2_handover`, `free5gc_xn_handover`, `free5gc_service_request` | PacketRusher | The same against free5GC v4.3.0, without paging |
| `ho_refused`, `ho_cancelled`, `ho_expired` and their `free5gc_` forms | PacketRusher | An N2 handover fails, then is tried again: the target answers HANDOVER FAILURE, the source cancels after HANDOVER COMMAND, or the target is silent and TNGRELOCprep expires |
| `paging_lost`, `paging_silent` | PacketRusher | The first paging does not reach the UE and the AMF pages again; none does, the AMF gives up with UE_NOT_RESPONDING to the SMF and the UE comes back on its own |
| `auth_mac_failure`, `auth_resync`, `plmn_rejected` | PacketRusher | A wrong key (#20, AUTHENTICATION REJECT); a sequence number ahead of the network (#21, AUTS, a second challenge); REGISTRATION REJECT #11 |
| `eps_session` | srsRAN 4G | Attach with a default bearer, user data, release for inactivity, paging and service request, a second release and service request, detach |
| `eps_wrong_key`, `eps_wrong_apn` | srsRAN 4G | A USIM with another key; an APN that the subscription does not have |

PacketRusher cannot fail a handover nor lose a paging, so the lab patches it
(`lab/packetrusher_faults.patch`): the failing node is ours, the answers of the core are not. See
[E2E_PLAN.md](E2E_PLAN.md).

## What agrees

* Every NGAP, NAS, PFCP and GTP-U message of the captures decodes and encodes back to the same octets.
* Every NGAP message of the captures follows the object set of its message: known IEs, the specified
  criticality, the order of TS 38.413 9.4.1 and the mandatory IEs. The same check is applied to the
  messages that the machines of this repository build.
* Every NAS MAC verifies; the 5G AKA values computed here equal those of Open5GS (XRES*, HXRES*,
  KAUSF, KSEAF) and of the UE (RES*); KgNB and the security capabilities match.
* Tunnel endpoints, QoS flow identifiers, UE addresses and SMF containers agree across NGAP, PFCP,
  GTP-U, NAS and SBI.
* The NG-RAN node machine of TS 38.413 8.3, fed with the AMF's messages, answers as UERANSIM does.
* The PDU session machine of the NG-RAN node (TS 38.413 8.2, `InteropHarness/PduSessions.lean`)
  reads the captured setup request transfer from its octets and, answered as UERANSIM answered,
  sends the same PDU SESSION RESOURCE SETUP RESPONSE, transfer octets included. The captures hold
  one such exchange; the codec maps only the information elements that it uses.
* The model AMF and SMF (`InteropHarness/Network.lean`) decide again what Open5GS decided, where
  the specification fixes the answer: the indications of the CONFIGURATION UPDATE COMMAND, the PDU
  session type, SSC mode, 5GSM cause and always-on indication of the establishment accept, and the
  PTI, cause and completion of the UE-requested release. QoS rules, bit rates, addresses and names
  are taken from the capture.
* A model UE and a model AMF (the 5G AKA and security mode control machines and the acceptance rules
  of TS 24.501 4.4.4, `InteropHarness/Endpoints.lean`) receive the captured NAS octets. The model UE
  sends the same RES* and the same SECURITY MODE COMPLETE as UERANSIM, octet for octet; the model
  AMF's SECURITY MODE COMMAND has the header type, MAC and sequence number of Open5GS's. The content
  of the command and of the NAS message container are choices of the captured nodes and are taken
  from the capture.
* On the captured REGISTRATION ACCEPT the model UE needs a REGISTRATION COMPLETE, as UERANSIM
  sends one; on the PDU SESSION ESTABLISHMENT ACCEPT the model UE machine accepts Open5GS's QoS
  rules and flow descriptions without error handling (`InteropHarness/Sessions.lean`).
* One model UE is carried from the REGISTRATION ACCEPT to the end of the capture
  (`InteropHarness/Lifecycle.lean`): it sends a CONFIGURATION UPDATE COMPLETE when UERANSIM does,
  answers the PDU SESSION RELEASE COMMAND of the UE-requested release with the captured PSI and PTI,
  and builds the DEREGISTRATION REQUEST that UERANSIM meant to send (finding F4), with the 5G-GUTI
  of the last configuration update.
* In the N2 and Xn handovers (`InteropHarness/Handover.lean`) the transparent containers, the
  handover type, the PDU sessions, their S-NSSAI and transfers, and the source UE NGAP ID arrive
  unchanged; every {NCC, NH} of the AMF is the next one of the chain of TS 33.501 A.10 that starts
  at KgNB; the downlink tunnel of the target reaches the UPF. The NG-RAN node machine of TS 38.413
  8.4, in the place of the source and of the target, sends the same HANDOVER REQUIRED, HANDOVER
  REQUEST ACKNOWLEDGE, HANDOVER NOTIFY and PATH SWITCH REQUEST as PacketRusher, and accepts what
  Open5GS sends it. Its decisions (cause, target, admission result, location) are taken from the
  capture.
* In `auth_resync` and `auth_mac_failure` the model UE, with the SQN_MS or the key of the captured
  USIM, sends the same AUTHENTICATION FAILURE, AUTS included, octet for octet; its MAC-S verifies
  with the network's key and the next challenge is accepted.
* In the failed handovers, the AMF of the model (TS 38.413 8.4, on the source connection) sends the
  same HANDOVER PREPARATION FAILURE and HANDOVER CANCEL ACKNOWLEDGE as the captured AMF; the target
  and source nodes of the model send the same HANDOVER FAILURE and HANDOVER CANCEL, the latter when
  their own TNGRELOCprep expires in `ho_expired`. With Open5GS the second attempt succeeds and
  continues the {NCC, NH} chain. A release that names the AMF UE NGAP ID alone reaches a target
  that gave no RAN UE NGAP ID, and no HANDOVER COMMAND follows a refusal or a cancellation.
* In `service_request` PacketRusher protects the initial NAS message as TS 24.501 4.4.6 requires,
  the 5G-S-TMSI in NGAP and NAS is that of the 5G-GUTI, and the downlink packets buffered during
  idle mode arrive on the new tunnel.

## What agrees in EPS

No deviation was found in the three 4G captures. `InteropHarness/Eps.lean` checks:

* Every S1AP, GTPv2-C, PFCP and GTP-U message decodes and encodes back to the same octets; the
  S1AP messages follow their object sets; every GTPv2-C message has the mandatory IEs of its table
  of TS 29.274 and no IE that the table does not have.
* The authentication vector of the HSS is that of MILENAGE and of the K_ASME derivation of
  TS 33.401 A.2; the challenge and the response of the UE agree with it; the AVPs of 3GPP have the
  M flag of TS 29.272 table 7.3.1/1.
* Every protected NAS message has a right EIA2 MAC and the next NAS COUNT of its direction, and
  deciphers with EEA2; the short MAC of each SERVICE REQUEST verifies.
* K_eNB is derived from the NAS COUNT of the SECURITY MODE COMPLETE at attach and of the SERVICE
  REQUEST afterwards; the eNB gets the security capabilities of the UE.
* The S1-U and S5 tunnels and the UE address are the same in S1AP, GTPv2-C, PFCP and the user
  plane; GTPv2-C responses carry the sequence number of their request and the TEID of their
  receiver.

* Every plain NAS message, those of the ESM message containers included, is decoded by
  `FiveGLean/TS24301/Codec` (the tables of TS 24.301 clause 8) and written back to the same octets,
  with no IE that its table does not have.
* The APN that the UE asks for is that of S11; the APN, the UE address and the EPS bearer identity
  of the default bearer are those of GTPv2-C and S1AP; paging and the service requests name the UE
  by the MME code and M-TMSI of the GUTI of the ATTACH ACCEPT.

The values of the NAS information elements other than these are not interpreted. Gx and the
answers of S6a other than the authentication vector are decoded but not checked against a model.
S10, N26 and S1 handover are not captured.

## Deviations of the captured implementations

Each one is pinned in `tools/interop/traces/expected.txt`.

| ID | Implementation | Capture, packet | Behaviour | Clause | Consequence in the capture |
|---|---|---|---|---|---|
| F1 | UERANSIM UE | session, 513 | The NAS message container of SERVICE REQUEST is not ciphered | TS 24.501 4.4.6 | Open5GS deciphers it, reads message type 0xDC and rejects with cause #95; this replay obtains the same octets |
| F2 | UERANSIM gNB | session, 513 | The 5G-S-TMSI in INITIAL UE MESSAGE has TMSI `00000655` instead of `c0000655` | TS 38.413 9.3.3.20, TS 23.003 2.11 | None here; an AMF that selects the UE context by 5G-S-TMSI would not find it (pycrate decodes the same value) |
| F3 | Open5GS AMF | session, 678 | KgNB is derived from NAS COUNT 0 although a SERVICE REQUEST started the connection | TS 33.501 6.8.1.2.2 | The UE and the node would hold different keys. Only reached after F1 |
| F4 | UERANSIM UE | session, 736 | DEREGISTRATION REQUEST is sent in clear under an "integrity protected and ciphered" header | TS 24.501 4.4.5 | Open5GS deciphers it, reads protocol discriminator 0xE3 and drops it: the deregistration never happens |
| F5 | UERANSIM UE | wrong_key, 98 | With a wrong key the UE reports a synchronisation failure (#21) instead of a MAC failure (#20) | TS 33.102 6.3.3, TS 33.501 6.1.3.3 | The network attempts a resynchronisation that cannot verify, then rejects |
| F6 | Open5GS AMF | wrong_dnn, 247 | An unsupported DNN is answered with 5GMM STATUS #91 instead of returning the 5GSM message in DL NAS TRANSPORT | TS 24.501 5.4.5.2.5, 5.4.5.3.2 | The UE cannot tie the failure to its request |
| F7 | Open5GS AMF, UERANSIM UE | wrong_slice, 125 and 268 | REGISTRATION REJECT (#62) is sent without protection after security mode control, and the UE processes it (it then registers again without its security context) | TS 24.501 4.4.4.1, 4.4.4.2 | A UE must discard it; a forged reject of this kind would be accepted |
| F8 | PacketRusher UE | n2_handover 265, xn_handover 234, service_request 235 | CONFIGURATION UPDATE COMPLETE is sent although the command asks for no acknowledgement | TS 24.501 5.4.4.3 | None |
| F9 | PacketRusher UE | n2_handover 581, xn_handover 535, service_request 637 | No PDU SESSION RELEASE COMPLETE answers the release command | TS 24.501 6.3.3.3 | The SMF would retransmit the command; the UE deregisters first |

Seen in a lab run but in no committed capture: PacketRusher ignores the new 5G-GUTI of a
CONFIGURATION UPDATE COMMAND (TS 24.501 5.4.4.3). Its service request after a paging one then uses
the old 5G-S-TMSI and Open5GS rejects it (cause #9), so `service_request` asks for the paging one
last.

## Paging

| ID | Implementation | Capture, packet | Behaviour | Clause | Consequence in the capture |
|---|---|---|---|---|---|
| F12 | PacketRusher UE | service_request 552, paging_lost 513 | The SERVICE REQUEST that answers a paging has the service type "data" | TS 24.501 5.6.1.2.1 ("mobile terminated services") | None here: Open5GS serves it |

The UERANSIM UE of `session` uses the required service type.

## free5GC as a second core

| ID | Implementation | Capture, packet | Behaviour | Clause | Consequence in the capture |
|---|---|---|---|---|---|
| F10 | free5GC SMF (`go-pfcp`) | every PFCP SESSION MODIFICATION REQUEST | The message priority is written into the whole of octet 16, so its value 12 lands in the spare bits and the priority reads 0 | TS 29.244 7.2.2.1 (spare bits are sent as 0) | None: a receiver ignores spare bits; the message is not re-encoded to the same octets |
| F11 | free5GC AMF v4.3.0 | free5gc_ho_refused 1140, free5gc_ho_cancelled 1186, free5gc_ho_expired 1144 | After a refused or cancelled handover, the next HANDOVER REQUIRED of the UE gets neither a command nor a failure: the AMF keeps the source linked to the old target | TS 38.413 8.4.1 (class 1 procedure) | The UE cannot be handed over any more on this connection |

In v4.3.0 the AMF unlinks the target only on its UE CONTEXT RELEASE COMPLETE, which the target of
this lab does not send after a refusal or a silence, as it holds no context. In `ho_cancelled` it
does send it, and the AMF worker panics on it (in its log, not on the wire; see
[free5gc#1242](https://github.com/free5gc/free5gc/issues/1242)). The main branch of free5GC has
rewritten this code (`releaseHandoverTarget`); that was read, not tested here.

F10 is pinned in `expected.txt` as `n4.reencode`. F8 and F9 of PacketRusher show again, at other packet
numbers. The other checks agree as with Open5GS.

The lab differs from the release of free5GC in three places, so these captures say nothing about them:

* The AMF has one fix. In v4.3.0, every N2 handover with a PDU session ends in HANDOVER
  PREPARATION FAILURE, because the slice check on the HANDOVER REQUEST ACKNOWLEDGE compares with a
  TAI of the target UE context that is not set yet
  ([free5gc#1365](https://github.com/free5gc/free5gc/issues/1365), open).
* The UPF of free5GC needs a kernel module, so it runs with a forwarder that parses the rules and
  forwards nothing (`build_free5gc.sh`). There is no user plane and no paging.
* The SCTP library of the AMF is replaced on a kernel without SCTP, as for PacketRusher.

The Open5GS UPF could not take this place: it rejects the PFCP SESSION ESTABLISHMENT REQUEST of
free5GC, whose PDRs list two QER IDs, which TS 29.244 table 7.5.2.2-1 allows (cause "Mandatory IE
incorrect", offending IE QER ID).

## Gaps found in this repository

| Gap | Fix |
|---|---|
| `releaseRequest` and `mtRequest` put a transfer in list items that hold only a PDU session ID; the messages could not be encoded | `pduIdList` |
| `HoRequestContent.sessions` had no S-NSSAI, which is mandatory in HANDOVER REQUEST | S-NSSAI added |
| UE CONTEXT RESUME RESPONSE listed failed sessions with octets instead of a cause | `ResumeDecision.failed` carries causes |
| Nothing turned NGAP octets into the messages of the machines; NAS security had no real algorithms | `InteropHarness/`, `FiveGLean/Interop/` |
| NG SETUP REQUEST, NG SETUP RESPONSE, RAN and AMF CONFIGURATION UPDATE had empty slice support lists, which the ASN.1 does not allow: the first procedure of N2 could not be encoded by either node | Slice lists in `SetupReq`, `RanCfgUpdate`, `AmfCfg`, `AmfCfgUpdate` |
| Further IEs given by the environment were appended at the end of PAGING, DOWNLINK NAS TRANSPORT, NG SETUP REQUEST and the configuration updates, out of the order that a receiver requires (TS 38.413 10.3.6) | `inSetOrder` |
| BROADCAST SESSION TRANSPORT FAILURE lacked its mandatory failure transfer, and a failure that carried it was refused | IE 417 added |
| NG RESET ACKNOWLEDGE could carry an empty connection list | The list is left out |
| The harness did not know the IEs written as `OCTET STRING (CONTAINING ...)` and would have reported a capture that holds one | `ieType` |
| The harness read the 5G-S-TMSI of SERVICE REQUEST at the wrong position, so the comparison with the 5G-GUTI had never run | `InteropHarness/Replay.lean`; the captures now require the rule |
| Many rules passed on a capture without being required by `expected.txt` (254 pairs of capture and rule), so they could have stopped running unnoticed, as the one above | All are listed, and the replay fails on a passing rule that is not (`InteropHarness/Main.lean`). Rules that only report failures are not covered by this |
| The capture extractor took the ICMP errors that quote a GTP-U or PFCP datagram for messages of the protocol | `extract_trace.py` |
| The harness kept one UE context machine per RAN UE NGAP ID, so two gNBs shared it | One per node and ID |
| The harness expected every UPF tunnel to be allocated by the UPF and did not read the F-TEIDs that the SMF of free5GC allocates in the PDI (TS 29.244 5.5) | `InteropHarness/Replay.lean`; a mutation checks that a wrong tunnel is still reported |
| The harness refused a PDU SESSION RESOURCE SETUP REQUEST TRANSFER with Additional UL NG-U UP TNL Information, so the model node asked for no resources | The optional IE is accepted and left unused (`InteropHarness/PduSessions.lean`) |
| The F1AP, E1AP, XnAP and S1AP message tables lacked 27 IEs of that same form, several of them mandatory (for instance the S1-Message of REROUTE NAS REQUEST), so the error handling built on them did not know IEs that a valid message carries | `tools/gen_ranap_tables.py`; `InteropHarness/Tables.lean` compares every table with its schema |

Open: the RAN status transfer and early status transfer containers are octet strings in the model
while the ASN.1 gives structured types, so those four messages cannot be encoded and the AMF machine
would forward an empty container for a decoded one; the further IEs of HANDOVER REQUEST and PATH
SWITCH REQUEST ACKNOWLEDGE can be out of order.

## Limits

The network side of the registration, the de-registration and the service request machines are
not driven by the captures; the AMF handover machine is driven on the source connection only, in the
handovers. Two cores, one UE, IPv4, the null SUCI
scheme, NEA2 and NIA2. PacketRusher has no radio interface: its transparent containers are dummies,
it sends no RAN status transfer, and its refusals and cancellations are those of our patch. The PacketRusher captures
have no uplink user data. There is no roaming and no IMS. The 4G lab has one eNB, no S1 handover and no S10. Field values are compared across
interfaces, not against a second ASN.1 decoder (`tools/asn1_diff.py` compares the codec with
pycrate on generated values).
