#!/bin/sh
# Writes the Open5GS and PacketRusher configurations of the roaming lab into $1: a visited network
# (PLMN 999/70) and a home network (PLMN 001/01), each with its NRF, SCP and SEPP, the two SEPPs
# joined over N32 without TLS so that a capture can be read.
# The SBI of every function is on port 80: the Open5GS 2.7.5 SEPP drops a request whose
# 3gpp-Sbi-Target-apiRoot carries a port (it reads the PLMN from the end of the whole apiRoot),
# and only for port 80 is none written.
set -eu
out="$1"
mkdir -p "$out"
V=5gc.mnc070.mcc999.3gppnetwork.org
H=5gc.mnc001.mcc001.3gppnetwork.org

head_() { printf 'logger:\n  level: info\nglobal:\n'; }
db() { printf 'db_uri: mongodb://172.30.0.9/open5gs\n'; }
# name, network domain, address: the SBI of a function, reached through the SCP of its network
sbi() {
  printf '  sbi:\n    server:\n      - address: %s\n        advertise: %s.%s\n        port: 80\n' "$3" "$1" "$2"
  printf '    client:\n      scp:\n        - uri: http://scp.%s\n' "$2"
}
nrf() { # file, mcc, mnc, domain, address
  { head_; printf 'nrf:\n  serving:\n    - plmn_id:\n        mcc: %s\n        mnc: %s\n' "$2" "$3"
    printf '  sbi:\n    server:\n      - address: %s\n        advertise: nrf.%s\n        port: 80\n' "$5" "$4"
  } > "$out/$1.yaml"
}
scp() { # file, domain, address
  { head_; printf 'scp:\n  sbi:\n    server:\n      - address: %s\n        advertise: scp.%s\n        port: 80\n' "$3" "$2"
    printf '    client:\n      nrf:\n        - uri: http://nrf.%s\n' "$2"
  } > "$out/$1.yaml"
}
sepp() { # file, domain, peer domain, address
  { head_; printf 'sepp:\n'; sbi sepp "$2" "$4"
    printf '  n32:\n    server:\n      - sender: sepp.%s\n        address: %s\n        port: 7778\n' "$2" "$4"
    printf '    client:\n      sepp:\n        - receiver: sepp.%s\n          uri: http://sepp.%s:7778\n' "$3" "$3"
  } > "$out/$1.yaml"
}
nf() { # file, type, domain, address, extra lines
  { case "$2" in udr|pcf|bsf) db ;; esac
    head_; printf '%s:\n' "$2"; sbi "$2" "$3" "$4"; printf '%b' "${5:-}"
  } > "$out/$1.yaml"
}

nrf v-nrf 999 70 "$V" 172.30.0.10
nrf h-nrf 001 01 "$H" 172.30.0.60
scp v-scp "$V" 172.30.0.18
scp h-scp "$H" 172.30.0.61
sepp v-sepp "$V" "$H" 172.30.0.19
sepp h-sepp "$H" "$V" 172.30.0.62

nf h-ausf ausf "$H" 172.30.0.65
nf h-udm udm "$H" 172.30.0.66
nf h-udr udr "$H" 172.30.0.67
nf h-pcf pcf "$H" 172.30.0.64
nf h-bsf bsf "$H" 172.30.0.68
nf v-pcf pcf "$V" 172.30.0.14
nf v-bsf bsf "$V" 172.30.0.16
nf v-nssf nssf "$V" 172.30.0.15 "      nsi:\n        - uri: http://nrf.$V\n          s_nssai:\n            sst: 1\n"

nf v-amf amf "$V" 172.30.0.20 "  ngap:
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
"

smf() { # file, domain, address, upf address, pool
  nf "$1" smf "$2" "$3" "  pfcp:
    server:
      - address: $3
    client:
      upf:
        - address: $4
  gtpu:
    server:
      - address: $3
  session:
    - subnet: $5.0.0/16
      gateway: $5.0.1
      dnn: internet
  dns: [8.8.8.8]
  mtu: 1400
"
}
upf() { # file, address, pool
  { head_; printf 'upf:\n  pfcp:\n    server:\n      - address: %s\n  gtpu:\n    server:\n      - address: %s\n' "$2" "$2"
    printf '  session:\n    - subnet: %s.0.0/16\n      gateway: %s.0.1\n      dnn: internet\n      dev: ogstun\n' "$3" "$3"
  } > "$out/$1.yaml"
}
smf v-smf "$V" 172.30.0.21 172.30.0.22 10.46
smf h-smf "$H" 172.30.0.71 172.30.0.72 10.45
upf v-upf 172.30.0.22 10.46
upf h-upf 172.30.0.72 10.45

# PacketRusher: a UE of the home network on a gNB of the visited one.
cat > "$out/roaming-ue.yml" <<P
gnodeb:
  controlif: {ip: '172.30.0.32', port: 9487}
  dataif: {ip: '172.30.0.32', port: 2152}
  plmnlist: {mcc: '999', mnc: '70', tac: '000001', gnbid: '000008'}
  slicesupportlist: {sst: '01'}
ue:
  msin: '0000000001'
  hplmn: {mcc: '001', mnc: '01'}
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
sed "s/A6BC'/A6BD'/" "$out/roaming-ue.yml" > "$out/roaming-ue-wrong-key.yml"
