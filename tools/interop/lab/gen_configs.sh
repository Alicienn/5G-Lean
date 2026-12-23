#!/bin/sh
# Writes the Open5GS and UERANSIM configurations of the interop lab into $1.
set -eu
out="$1"
mkdir -p "$out"
NRF=172.30.0.10
sbi() { # address
  cat <<S
  sbi:
    server:
      - address: $1
        port: 7777
    client:
      nrf:
        - uri: http://$NRF:7777
S
}
head_() { printf 'logger:\n  level: info\nglobal:\n'; }
{ head_; printf 'nrf:\n  serving:\n    - plmn_id:\n        mcc: 999\n        mnc: 70\n  sbi:\n    server:\n      - address: %s\n        port: 7777\n' "$NRF"; } > "$out/nrf.yaml"
{ head_; printf 'ausf:\n'; sbi 172.30.0.11; } > "$out/ausf.yaml"
{ head_; printf 'udm:\n'; sbi 172.30.0.12; } > "$out/udm.yaml"
{ printf 'db_uri: mongodb://172.30.0.9/open5gs\n'; head_; printf 'udr:\n'; sbi 172.30.0.13; } > "$out/udr.yaml"
{ printf 'db_uri: mongodb://172.30.0.9/open5gs\n'; head_; printf 'pcf:\n'; sbi 172.30.0.14; } > "$out/pcf.yaml"
{ head_; printf 'nssf:\n'; sbi 172.30.0.15; printf '      nsi:\n        - uri: http://%s:7777\n          s_nssai:\n            sst: 1\n' "$NRF"; } > "$out/nssf.yaml"
{ printf 'db_uri: mongodb://172.30.0.9/open5gs\n'; head_; printf 'bsf:\n'; sbi 172.30.0.16; } > "$out/bsf.yaml"
{ head_; cat <<A
amf:
$(sbi 172.30.0.20)
  ngap:
    server:
      - address: 172.30.0.20
  guami:
    - plmn_id: {mcc: 999, mnc: 70}
      amf_id: {region: 2, set: 1}
  tai:
    - plmn_id: {mcc: 999, mnc: 70}
      tac: 1
  plmn_support:
    - plmn_id: {mcc: 999, mnc: 70}
      s_nssai:
        - sst: 1
  security:
    integrity_order: [NIA2]
    ciphering_order: [NEA2]
  network_name: {full: Open5GS}
  amf_name: open5gs-amf0
  time:
    t3512: {value: 540}
A
} > "$out/amf.yaml"
{ head_; cat <<A
smf:
$(sbi 172.30.0.21)
  pfcp:
    server:
      - address: 172.30.0.21
    client:
      upf:
        - address: 172.30.0.22
  gtpu:
    server:
      - address: 172.30.0.21
  session:
    - subnet: 10.45.0.0/16
      gateway: 10.45.0.1
      dnn: internet
  dns: [8.8.8.8]
  mtu: 1400
A
} > "$out/smf.yaml"
{ head_; cat <<A
upf:
  pfcp:
    server:
      - address: 172.30.0.22
  gtpu:
    server:
      - address: 172.30.0.22
  session:
    - subnet: 10.45.0.0/16
      gateway: 10.45.0.1
      dnn: internet
      dev: ogstun
A
} > "$out/upf.yaml"
cat > "$out/gnb.yaml" <<G
mcc: '999'
mnc: '70'
nci: '0x000000010'
idLength: 32
tac: 1
linkIp: 172.30.0.30
ngapIp: 172.30.0.30
gtpIp: 172.30.0.30
amfConfigs:
  - address: 172.30.0.20
    port: 38412
slices:
  - sst: 1
ignoreStreamIds: true
G
ue() { # file, K, DNN, SST
  cat > "$out/$1" <<U
supi: 'imsi-999700000000001'
mcc: '999'
mnc: '70'
protectionScheme: 0
homeNetworkPublicKey: '5a8d38864820197c3394b92613b20b91633cbd897119273bf8e4a6f4eec0a650'
homeNetworkPublicKeyId: 1
routingIndicator: '0000'
key: '$2'
op: 'CDC202D5123E20F62B6D676AC72CB318'
opType: 'OP'
amf: '8000'
imei: '356938035643803'
imeiSv: '4370816125816151'
gnbSearchList: [172.30.0.30]
uacAic: {mps: false, mcs: false}
uacAcc: {normalClass: 0, class11: false, class12: false, class13: false, class14: false, class15: false}
sessions:
  - type: 'IPv4'
    apn: '$3'
    slice: {sst: $4}
configured-nssai:
  - sst: $4
default-nssai:
  - sst: $4
integrity: {IA1: true, IA2: true, IA3: true}
ciphering: {EA1: true, EA2: true, EA3: true}
integrityMaxRate: {uplink: 'full', downlink: 'full'}
U
}
# The subscriber keys are test set 1 of TS 35.207.
ue ue.yaml 465B5CE8B199B49FAA5F0A2EE238A6BC internet 1
ue ue-wrong-key.yaml 465B5CE8B199B49FAA5F0A2EE238A6BD internet 1
ue ue-wrong-dnn.yaml 465B5CE8B199B49FAA5F0A2EE238A6BC corporate 1
ue ue-wrong-slice.yaml 465B5CE8B199B49FAA5F0A2EE238A6BC internet 2
# PacketRusher: the same subscriber (OPc of test set 1), two gNBs whose
# identifiers are consecutive from gnbid and whose addresses are consecutive
# from the one below.
cat > "$out/packetrusher.yml" <<P
gnodeb:
  controlif: {ip: '172.30.0.32', port: 9487}
  dataif: {ip: '172.30.0.32', port: 2152}
  plmnlist: {mcc: '999', mnc: '70', tac: '000001', gnbid: '000008'}
  slicesupportlist: {sst: '01'}
ue:
  msin: '0000000001'
  hplmn: {mcc: '999', mnc: '70'}
  routingindicator: '0000'
  protectionScheme: 0
  key: '465B5CE8B199B49FAA5F0A2EE238A6BC'
  opc: 'CD63CB71954A9F4E48A5994E37A02BAF'
  amf: '8000'
  sqn: '00000000'
  dnn: 'internet'
  snssai: {sst: '01'}
  integrity: {nia2: true}
  ciphering: {nea2: true}
amfif:
  - ip: '172.30.0.20'
    port: 38412
logs:
  level: 4
P
sed "s/key: '465B5CE8B199B49FAA5F0A2EE238A6BC'/key: '465B5CE8B199B49FAA5F0A2EE238A6BD'/" \
  "$out/packetrusher.yml" > "$out/packetrusher-wrong-key.yml"
sed "s/sqn: '00000000'/sqn: '000000100000'/" "$out/packetrusher.yml" > "$out/packetrusher-resync.yml"
# The same AMF, which rejects the PLMN of the subscriber (5GMM cause #11).
sed 's/^  time:/  access_control:\n    - plmn_id: {mcc: 999, mnc: 70, reject_cause: 11}\n  time:/' \
  "$out/amf.yaml" > "$out/amf-plmn.yaml"
