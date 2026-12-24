#!/bin/bash
# Writes the configuration of the EPS lab (run_eps_lab.sh) into <directory>:
# the Open5GS EPC network functions, their Diameter peers and the srsRAN files.
#
#   gen_eps_configs.sh <directory> <open5gs image> <srsran image>
set -euo pipefail
out="$1"
O5GS="$2"
SRSRAN="$3"
mkdir -p "$out/srs"

# Diameter: the files of the image, with peers by address, over TCP and IPv4.
for n in mme hss smf pcrf; do
  docker run --rm --entrypoint /bin/cat "$O5GS" "/opt/open5gs/etc/freeDiameter/$n.conf" |
    sed -e '/No_SCTP/d' -e 's/^Realm.*/&\nNo_SCTP;\nNo_IPv6;\nNoRelay;/' \
      -e 's/ConnectTo = "hss"/ConnectTo = "172.30.0.40"/' \
      -e 's/ConnectTo = "mme"/ConnectTo = "172.30.0.41"/' \
      -e 's/ConnectTo = "smf"/ConnectTo = "172.30.0.44"/' \
      -e 's/ConnectTo = "pcrf"/ConnectTo = "172.30.0.46"/' > "$out/$n.conf"
done

# srsRAN: the files of the image, the parameters left to the command line.
docker run --rm --entrypoint /bin/bash "$SRSRAN" -c \
  'cd /etc/srsran && tar c enb.conf rr.conf sib.conf rb.conf ue.conf' | tar x -C "$out/srs"
sed -i 's/\${TAC}/0x0001/' "$out/srs/rr.conf"
sed -i 's/^[a-z_0-9]* *= *.*\${.*$/# &/' "$out/srs/enb.conf" "$out/srs/ue.conf"

head_() { printf 'logger:\n  level: info\nglobal:\n  max: {ue: 4}\n'; }
db() { printf 'db_uri: mongodb://172.30.0.9/open5gs\n'; }
{ db; head_; printf 'hss:\n  freeDiameter: /cfg/hss.conf\n'; } > "$out/hss.yaml"
{ db; head_; printf 'pcrf:\n  freeDiameter: /cfg/pcrf.conf\n'; } > "$out/pcrf.yaml"
{ head_; cat <<A
mme:
  freeDiameter: /cfg/mme.conf
  s1ap: {server: [{address: 172.30.0.41}]}
  gtpc:
    server: [{address: 172.30.0.41}]
    client:
      sgwc: [{address: 172.30.0.42}]
      smf: [{address: 172.30.0.44}]
  gummei: [{plmn_id: {mcc: 999, mnc: 70}, mme_gid: 2, mme_code: 1}]
  tai: [{plmn_id: {mcc: 999, mnc: 70}, tac: 1}]
  security:
    integrity_order: [EIA2]
    ciphering_order: [EEA2]
  network_name: {full: Open5GS}
  mme_name: open5gs-mme0
  time:
    t3412: {value: 540}
A
} > "$out/mme.yaml"
{ head_; cat <<A
sgwc:
  gtpc: {server: [{address: 172.30.0.42}]}
  pfcp:
    server: [{address: 172.30.0.42}]
    client:
      sgwu: [{address: 172.30.0.43}]
A
} > "$out/sgwc.yaml"
{ head_; cat <<A
sgwu:
  pfcp: {server: [{address: 172.30.0.43}]}
  gtpu: {server: [{address: 172.30.0.43}]}
A
} > "$out/sgwu.yaml"
{ head_; cat <<A
smf:
  freeDiameter: /cfg/smf.conf
  pfcp:
    server: [{address: 172.30.0.44}]
    client:
      upf: [{address: 172.30.0.45}]
  gtpc: {server: [{address: 172.30.0.44}]}
  gtpu: {server: [{address: 172.30.0.44}]}
  session: [{subnet: 10.45.0.0/16, gateway: 10.45.0.1, dnn: internet}]
  dns: [8.8.8.8]
  mtu: 1400
A
} > "$out/smf.yaml"
{ head_; cat <<A
upf:
  pfcp: {server: [{address: 172.30.0.45}]}
  gtpu: {server: [{address: 172.30.0.45}]}
  session: [{subnet: 10.45.0.0/16, gateway: 10.45.0.1, dnn: internet, dev: ogstun}]
A
} > "$out/upf.yaml"
