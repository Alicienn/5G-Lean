# End-to-end test plan

This plan says which end-to-end scenarios the repository must cover, what each one must show, and
what exists today. Scenario identifiers (`E2E-<NAME>`) are stable: other documents may cite them.

## Two kinds of evidence

| Kind | Where | What it shows | What it cannot show |
|---|---|---|---|
| Proof over all schedules | `FiveGLean/E2E/`, see [E2E.md](E2E.md) | The procedure machines, composed, keep their invariants under every interleaving and the listed losses | That the machines read real messages: they exchange abstract values |
| Replay of real captures | `InteropHarness/`, `FiveGLean/Interop/`, `tools/interop/` | The codecs, the security functions and some procedure machines agree with another implementation, octet for octet | Anything the captured run did not do; one schedule only |

A scenario is complete when it has both.

### Where the bricks did not talk to each other

Found while preparing this plan:

| Seam | State |
|---|---|
| No path from NGAP octets to the `NgMsg` of the procedure machines | Closed: `InteropHarness/Ngap.lean` |
| The NAS security procedures took abstract algorithms; no run used NEA2 and NIA2 | Closed: `FiveGLean/Interop/Crypto.lean` |
| No NGAP message built by a machine was ever encoded | Closed (`InteropHarness/Builders.lean`): the builders are checked against the object set of their message and the values they make are encoded |
| The handover status transfer containers are octets in the model, and the further IEs of HANDOVER REQUEST and PATH SWITCH REQUEST ACKNOWLEDGE are appended after GUAMI and Allowed NSSAI | Open |
| The PDU Session Resource machines take an abstract transfer codec; only toy codecs exist | Closed for the setup procedure (`InteropHarness/PduSessions.lean`); no codec yet for modify, notify and release |
| The NAS authentication and security mode control machines were never driven by decoded NAS messages | Closed: `InteropHarness/Endpoints.lean` |
| REGISTRATION ACCEPT and PDU SESSION ESTABLISHMENT ACCEPT never reached the UE machines as octets | Closed: `InteropHarness/Sessions.lean` |
| The UE side of configuration update, session release and de-registration never ran on decoded NAS messages | Closed: `InteropHarness/Lifecycle.lean` |
| The network side of configuration update, session establishment and release never ran on decoded NAS messages | Closed: `InteropHarness/Network.lean` |
| The network side of registration and de-registration and the service request machines are never driven by decoded NAS messages | Open |
| The F1AP, E1AP, XnAP and S1AP message tables of the error handling were never compared with the ASN.1 schemas | Closed (`InteropHarness/Tables.lean`): 27 IEs were missing, now generated |
| SBI messages are read as JSON by the harness; no model of the SBI services is run | Open |
| RRC is absent from every composition | Open |

## Rules for the tests

1. **The oracle is the specification or another implementation**, never the model under test. In a
   capture the expected values are those of Open5GS, UERANSIM, PacketRusher and srsRAN, checked against each other across
   interfaces (RES* computed by the UE against XRES* computed by the UDM, KgNB against KAMF and the
   NAS COUNT, TEIDs of NGAP against PFCP and GTP-U).
2. **Bytes cross every brick.** A message is decoded from the captured octets and encoded back to the
   same octets before its content is used.
3. **A known deviation of a peer is pinned** in `tools/interop/traces/expected.txt` and described in
   [INTEROP.md](INTEROP.md); a finding about the standard itself goes to `docs/findings/`. The run
   fails if a pinned deviation disappears.
4. **A check must be able to fail.** `mutations.txt` corrupts the captures (forged MAC, replay,
   loss, reordering, wrong tunnel, wrong key) and requires each corruption to be caught.
5. A gap found in a brick is fixed in the brick.

## Scenarios

Risk ranks the damage of an undetected error times its likelihood: security and user plane first.
"Realized by" lists Lean theorems (proofs) and `test:<capture>` (a replay of
`tools/interop/traces/<capture>.tsv`); empty means planned.

| Scenario | Risk | State | Realized by |
|---|---|---|---|
| `E2E-REG-AKA` initial registration, 5G AKA, NAS security | 1 | proof and capture | `FiveGLean.E2E.registration_sound`, `FiveGLean.E2E.registration_loss_sound`, `test:session` |
| `E2E-AUTH-FAILURE` wrong subscriber key, sequence number out of range | 1 | capture | `test:wrong_key`, `test:auth_mac_failure`, `test:auth_resync` |
| `E2E-PDU-SESSION` PDU session establishment and user plane | 1 | proof and capture | `FiveGLean.E2E.session_sound`, `FiveGLean.E2E.session_loss_sound`, `test:session` |
| `E2E-SERVICE-REQUEST` paging and service request | 1 | proof and capture | `FiveGLean.E2E.Paging.paging_sound`, `test:service_request`, `test:free5gc_service_request`, `test:session` |
| `E2E-REJECT-SLICE` slice not allowed | 3 | capture | `test:wrong_slice` |
| `E2E-REJECT-PLMN` PLMN not allowed | 3 | capture | `test:plmn_rejected` |
| `E2E-REJECT-DNN` DNN not supported | 3 | capture | `test:wrong_dnn` |
| `E2E-AN-RELEASE` release of the access network connection | 2 | capture | `test:session` |
| `E2E-PDU-RELEASE` release of a PDU session | 2 | proof and capture | `FiveGLean.E2E.Release.ue_release_sound`, `test:session` |
| `E2E-DEREGISTRATION` UE and network deregistration | 3 | proof; the capture loses the request (finding F4) | `FiveGLean.E2E.Dereg.dereg_sound`, `FiveGLean.E2E.DeregNetwork.dereg_sound` |
| `E2E-XN-HANDOVER` Xn handover and path switch | 1 | proof and capture (N2 side; Xn is internal to the simulator) | `FiveGLean.E2E.xnHandover_sound`, `FiveGLean.E2E.xn_loss_sound`, `test:xn_handover`, `test:free5gc_xn_handover` |
| `E2E-N2-HANDOVER` N2 handover | 1 | proof and capture | `FiveGLean.E2E.n2Handover_sound`, `FiveGLean.E2E.n2_loss_sound`, `test:n2_handover`, `test:free5gc_n2_handover`, `test:ho_refused`, `test:ho_cancelled`, `test:ho_expired` |
| `E2E-QOS-POLICY` QoS flow setup from a policy change | 2 | policy association proof only | `FiveGLean.E2E.Policy.establish_policies` |
| `E2E-ROAMING` home routed registration and session through the SEPP | 2 | planned | |
| `E2E-EPS-ATTACH` EPS attach, EPS AKA, NAS security, default bearer | 2 | capture | `test:eps_session`, `test:eps_wrong_apn` |
| `E2E-EPS-AUTH-FAILURE` wrong subscriber key in EPS | 2 | capture | `test:eps_wrong_key` |
| `E2E-EPS-SERVICE-REQUEST` release, paging and service request in EPS | 2 | capture | `test:eps_session` |
| `E2E-EPS-INTERWORKING` handover and idle mobility between 5GS and EPS | 2 | key derivations and GUTI mapping only; no capture (see its sheet) | `FiveGLean.TS23003.Guti.mapFiveGGutiToGuti_mapGutiToFiveGGuti` |
| `E2E-IMS-VOICE` IMS registration and a voice call | 3 | planned | |
| `E2E-EMERGENCY` emergency registration and emergency session | 2 | planned | |
| `E2E-LTE-HANDOVER` X2 and S1 handover, EN-DC | 3 | proof only | `FiveGLean.E2E.Lte.X2.x2_completes`, `FiveGLean.E2E.Lte.S1.s1_completes`, `FiveGLean.E2E.Lte.EnDc.endc_loss_sound` |
| `E2E-PBCH` broadcast channel: MIB bits to the SS/PBCH block and back | 2 | proof, and two independent implementations (srsRAN run by hand) | `FiveGLean.E2E.Pbch.receive_transmit` |

## Scenario sheets

### `E2E-REG-AKA`

* **Procedure:** TS 23.502 4.2.2.2.2; TS 24.501 5.4.1, 5.4.2, 5.5.1.2; TS 33.501 6.1.3.2, 6.7.2.
* **Bricks:** NAS codec, NAS security, the 5G AKA and security mode control machines, MILENAGE and
  KDFs, NGAP codec, UE context machine of the NG-RAN node, SBI (N12, N13, N35) values.
* **Messages:** REGISTRATION REQUEST, AUTHENTICATION REQUEST and RESPONSE, SECURITY MODE COMMAND and
  COMPLETE, INITIAL CONTEXT SETUP, REGISTRATION ACCEPT and COMPLETE.
* **Observable:** every MAC verifies with a NAS COUNT used once; RES*, XRES*, HXRES*, KAUSF and KSEAF
  agree; KgNB is that of A.9; the model node accepts the context setup and answers as the capture.
* **Failures tested:** forged MAC and ciphertext, replayed message, lost SECURITY MODE COMMAND,
  reordered response, wrong AUTN. **Not yet:** timer expiry on real messages (only in the proofs).
* **Does not prove:** SUCI concealment (the lab uses the null scheme), EAP-AKA', the RRC and AS
  security that use KgNB.

### `E2E-AUTH-FAILURE`

* **Procedure:** TS 33.501 6.1.3.3; TS 33.102 6.3.3; TS 24.501 5.4.1.3.7.
* **Bricks:** NAS codec, MILENAGE (f1*, f5*), SBI.
* **Observable:** the UE reports a MAC failure (#20) and the network sends AUTHENTICATION REJECT
  (`auth_mac_failure`), or a synchronisation failure (#21) with an AUTS whose MAC-S verifies, after
  which a second challenge succeeds (`auth_resync`). The model UE sends the same failure, octet for
  octet.
* **Does not prove:** the SQN array and the freshness limit of TS 33.102 annex C (the model USIM
  accepts any sequence number above SQN_MS); the identification procedure that the AMF may run
  instead of rejecting.

### `E2E-PDU-SESSION`

* **Procedure:** TS 23.502 4.3.2.2.1; TS 24.501 6.4.1; TS 38.413 8.2.1, 8.3.1; TS 29.244 7.5;
  TS 29.281; TS 38.415.
* **Bricks:** NAS, NGAP and its transfer IEs, PFCP, GTP-U, PDU Session Container, SBI containers
  (TS 29.502, TS 29.518).
* **Observable:** the UPF's F-TEID reaches the node in NGAP; the node's TEID reaches the UPF in PFCP;
  G-PDUs use those TEIDs with the QFI of the setup; the UE address is the same in NAS, PFCP and the
  user packets; the SMF's NAS and NGAP containers are delivered unchanged.
* **Failures tested:** wrong TEID, QFI, address and truncated messages. **Not yet:** setup failure of
  one QoS flow, lost PFCP message on real messages (proofs only).
* **Does not prove:** the choice of QoS parameters by the policy, charging, IPv6.

### `E2E-SERVICE-REQUEST`

* **Procedure:** TS 23.502 4.2.3.2 to 4.2.3.3; TS 24.501 5.6.1, 5.6.2; TS 38.413 8.6.
* **Bricks:** PFCP session report, paging, NAS initial message protection (TS 24.501 4.4.6), 5G-S-TMSI.
* **Observable:** downlink data raises a PFCP report, the AMF pages with the 5G-S-TMSI of the GUTI, the
  UE answers with a protected SERVICE REQUEST, the user plane comes back.
* **State:** `service_request` holds a successful UE-triggered and a successful paging-triggered
  service request (PacketRusher). The UERANSIM capture `session` stops at SERVICE REJECT because of
  finding F1. `free5gc_service_request` has the UE-triggered one only.
* **Failures tested:** a lost paging that the AMF repeats (`test:paging_lost`), a paging that no UE
  answers, reported to the SMF (`test:paging_silent`), a paging of a connected UE and the wrong
  tracking area (mutations). The harness does not see time: T3513 itself is proved only
  (`FiveGLean.E2E.Paging`). **Not yet:** SERVICE REJECT on real messages other than F1.
* **Does not prove:** the network-side service request machine on decoded messages.

### `E2E-N2-HANDOVER` and `E2E-XN-HANDOVER`

* **Procedure:** TS 23.502 4.9.1.3 and 4.9.1.2; TS 38.413 8.4; TS 33.501 6.9.2.3; TS 29.502.
* **Bricks:** NGAP and its transfer IEs, the NG-RAN node mobility machine, NH derivation, PFCP, SBI
  containers.
* **Observable:** containers, sessions and identifiers are carried unchanged; {NCC, NH} follow the
  chain of A.10; the target's downlink tunnel reaches the UPF; the source context is released.
* **Failures tested:** wrong next hop, container, session, S-NSSAI, tunnel, source ID and UE NGAP ID.
  Preparation failure, cancellation and TNGRELOCprep expiry of the N2 handover on real messages
  (`test:ho_refused`, `test:ho_cancelled`, `test:ho_expired` and their `free5gc_` forms), each
  followed by a second attempt. **Not yet:** expiry of TNGRELOCoverall, failure of the path switch.
* **Does not prove:** the radio side, data forwarding, the Xn interface, the AMF machine on the
  target connection.

### Releases and rejections

`E2E-AN-RELEASE` (TS 23.502 4.2.6) checks the release request, command and complete of the node
machine. `E2E-PDU-RELEASE` (4.3.4) checks the 5GSM messages and their delivery.
`E2E-REJECT-SLICE` (cause #62) and `E2E-REJECT-DNN` (cause #91, TS 24.501 5.4.5) check the cause and,
for the DNN, how the refused 5GSM message returns to the UE. `E2E-DEREGISTRATION` (4.2.2.3): the
captured request is lost (finding F4); the model UE builds the request that was meant, and the
failure cases are in the proofs.

### `E2E-EPS-ATTACH`, `E2E-EPS-AUTH-FAILURE` and `E2E-EPS-SERVICE-REQUEST`

* **Procedure:** TS 23.401 5.3.2.1, 5.3.4, 5.3.5; TS 24.301 4.4, 5.4, 5.5.1, 5.6; TS 33.401 6.1,
  7.2.
* **Bricks:** S1AP, NAS (TS 24.301), GTPv2-C (with its presence tables), PFCP and GTP-U codecs,
  the S6a AVP table, MILENAGE, the EPS KDFs, 128-EEA2 and 128-EIA2.
* **Observable:** see "What agrees in EPS" in [INTEROP.md](INTEROP.md).
* **Failures tested:** wrong vector, challenge, response, MAC, NAS COUNT, short MAC, K_eNB,
  capability, tunnel, UE address, APN, bearer identity, S-TMSI, unknown NAS IEI, GTPv2-C sequence
  number, TEID and missing IE (mutations); a wrong key and an unknown APN (captures).
* **Does not prove:** the coding inside the NAS information elements beyond those compared, the
  EPS NAS state machines on these messages, S1 handover, the radio side.

### `E2E-EPS-INTERWORKING`

No free implementation of N26 is known to us (neither Open5GS 2.7.5 nor free5GC 4.3.0 has it), so
no exchange of octets can be captured. What exists: the K_ASME and K_AMF derivations of TS 33.501
A.14 and A.15 with fixed vectors (`FiveGLean/Crypto/Kdf.lean`), which an independent HMAC-SHA-256
computation reproduces, the 5G-GUTI and
GUTI mapping of TS 23.003 2.10.2 (`FiveGLean/TS23003/Guti.lean`) and the procedure functions of
`FiveGLean/TS33501/Interworking.lean`. The standard gives no test data for them.

### `E2E-PBCH`

* **Procedure:** TS 38.212 7.1 (payload, scrambling, CRC, polar code, rate matching); TS 38.211
  7.3.3 (scrambling, QPSK) and 7.4.3 (SS/PBCH block).
* **Bricks:** `TS38212.bchEncode`, `TS38211.Pbch` (mapping), `E2E.Pbch.transmit` and `receive`.
* **Proved:** for every cell, block index, transport block, SFN and half frame bit, a noiseless
  receiver reads the block back and gets the MIB bits and the timing bits that were sent.
* **Compared:** 9 whole blocks (PSS, SSS, PBCH, DM-RS) with the same length and checksum as those
  built by py3gpp 0.6.0 (`E2E/PbchVectors.lean`, checked at every build), and 60 blocks of the model
  decoded by the srsRAN 4G receiver, which finds the block index from the reference signals,
  estimates an unknown flat channel and checks the CRC (`tools/interop/pbch_srsran_rx.c`, run on
  2026-12-24: 60 of 60; a corrupted copy of the blocks fails).
* **Does not show:** the OFDM signal itself (the block is a grid, not samples), noise and fading,
  the choice of the block position in a carrier, `L̄max` 10 and 20 (neither implementation was
  used for them), the meaning of the MIB fields (TS 38.331).

## Next steps, in order

1. **The remaining 5GMM state machines** on the decoded NAS messages of the captures: the network
   side of the registration and of the de-registration, and the service request. The UE side and the
   network side of the configuration update and of the session establishment and release are done.
2. **The other scenarios against free5GC** (registration with user plane and paging need its UPF,
   hence a kernel with the gtp5g module); the handovers and the UE-triggered service request are done.
3. **A QoS flow added by a policy change**, and a handover that is cancelled or refused.
4. **The EPS NAS machines of `FiveGLean/TS24301`** on the decoded NAS messages of the EPS
   captures.
5. **Roaming** with two PLMNs and SEPP (TS 33.501 13, TS 29.573 N32), then IMS and emergency
   sessions.

## Running the replay

`tools/interop/README.md` explains the lab that produces the captures. To replay the committed ones:

```
python3 -I tools/asn1_export.py && python3 -I tools/asn1_to_lean.py
lake exe cache get && lake exe interop
```
