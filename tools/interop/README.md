# Interoperability lab and captures

## Replaying (no Docker needed)

`traces/<name>.tsv` holds one message per line: packet number, protocol (`ngap`, `pfcp`, `gtpu`,
`sbi`; `s1ap`, `gtpv2`, `diam` in the EPS captures), source, destination and the octets in hexadecimal (for SBI, a JSON object). They come from our
own lab runs; the subscriber keys are the public test values of TS 35.207 test set 1.

`lake exe interop` (after generating the ASN.1 schemas, see `tools/README.md`) replays them.
`traces/expected.txt` pins the known deviations and the rules each capture must exercise (every rule
that passes on a capture must be listed);
`traces/mutations.txt` lists corruptions that must be detected.

## Producing new captures

Needs Docker, the images `gradiant/open5gs:2.7.5`, `gradiant/ueransim:3.2.6` and `mongo:7`, and
`dumpcap`.

```
tools/interop/lab/run_lab.sh            # see the script for the scenarios and variables
python3 -I tools/interop/extract_trace.py capture.pcapng > tools/interop/traces/name.tsv
```

The handover and service request captures (`n2_handover`, `xn_handover`, `service_request`) use
PacketRusher as gNBs and UE, which also needs git and Go:

```
tools/interop/lab/build_packetrusher.sh /tmp/packetrusher
PACKETRUSHER=/tmp/packetrusher tools/interop/lab/run_lab.sh <output directory> n2_handover xn_handover service_request
```

`CORE=free5gc` runs the same scenarios against free5GC v4.3.0 (images `free5gc/{nrf,udr,udm,ausf,
pcf,nssf,smf,amf,upf,webui}:v4.3.0`). The AMF and the UPF are built from source first, for the
reasons given in `lab/build_free5gc.sh`:

```
tools/interop/lab/build_free5gc.sh /tmp/free5gc
CORE=free5gc F5GC_BIN=/tmp/free5gc PACKETRUSHER=/tmp/packetrusher tools/interop/lab/run_lab.sh <output directory> n2_handover xn_handover service_request
```

The captures of that core are named `free5gc_<scenario>`.

The failed handovers (`ho_refused`, `ho_cancelled`, `ho_expired`) use the same binary:
`lab/packetrusher_faults.patch` adds the failures, selected by the scenario. The same patch makes
pagings get lost in `paging_lost` and `paging_silent` (Open5GS only). `auth_mac_failure`,
`auth_resync` and `plmn_rejected` change only the configuration of PacketRusher or of the AMF
(Open5GS only).

The `eps_` captures come from a 4G lab: Open5GS as EPC and the eNB and UE of srsRAN 4G
(`gradiant/srsran-4g:23_11`), joined by srsRAN's ZeroMQ radio, so no radio hardware is needed:

```
tools/interop/lab/run_eps_lab.sh <output directory>
```

It takes `eps_session`, `eps_wrong_key` and `eps_wrong_apn`, and uses the same `SCTP_SHIM` for S1AP.
`InteropHarness/Eps.lean` replays them.

On a kernel without SCTP (some cloud containers) build `sctp_shim.c` and pass it in `SCTP_SHIM`:
it carries NGAP over TCP for Open5GS and UERANSIM. PacketRusher is then built with `lab/sctp_over_tcp/`
(set `SCTP_SHIM` for `build_packetrusher.sh` and `build_free5gc.sh` too), which frames the messages
in the same way; the AMF of free5GC then uses `lab/sctp_over_tcp_free5gc/`.

```
gcc -O2 -Wall -shared -fPIC -fno-stack-protector tools/interop/sctp_shim.c -o sctp_shim.so
```
