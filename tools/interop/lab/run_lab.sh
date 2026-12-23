#!/bin/bash
# Records the traces of the interop lab: Open5GS (5G core) and UERANSIM (gNB and
# UE), two independent implementations, over a Docker bridge. One capture per
# scenario. Needs Docker, /dev/net/tun and dumpcap (package wireshark-common).
#
#   tools/interop/lab/run_lab.sh <output directory> [scenario...]
#
# The handover and service request scenarios (n2_handover, xn_handover,
# service_request) use PacketRusher as gNBs and UE instead of UERANSIM: set
# PACKETRUSHER to its binary (see build_packetrusher.sh).
#
# On a kernel without SCTP, set SCTP_SHIM to the shared object built from
# ../sctp_shim.c; NGAP then runs over framed TCP (see that file).
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
out="$(mkdir -p "$1" && cd "$1" && pwd)"
shift
scenarios="${*:-session wrong_key wrong_dnn wrong_slice}"
O5GS=gradiant/open5gs:2.7.5
UERANSIM=gradiant/ueransim:3.2.6
work="$(mktemp -d)"
cfg="$work/cfg"
"$here/gen_configs.sh" "$cfg"

shim=()
if [ -n "${SCTP_SHIM:-}" ]; then
  cp "$SCTP_SHIM" "$work/sctpshim.so"
  shim=(-v "$work/sctpshim.so:/shim.so:ro" -e LD_PRELOAD=/shim.so)
fi

save_logs() { # scenario
  mkdir -p "$out/logs/$1"
  for c in amf smf upf gnb ue ausf udm packetrusher; do
    docker logs "interop-$c" > "$out/logs/$1/$c.log" 2>&1 || true
  done
}

cleanup() {
  docker rm -f $(docker ps -aq --filter label=interop) >/dev/null 2>&1 || true
  docker network rm interop >/dev/null 2>&1 || true
}

start() { # name, address, image, extra docker options..., -- command
  local name=$1 ip=$2 image=$3
  shift 3
  local opts=()
  while [ "$1" != "--" ]; do opts+=("$1"); shift; done
  shift
  docker run -d --label interop --name "interop-$name" --network interop --ip "$ip" \
    -v "$cfg:/cfg:ro" "${opts[@]}" --entrypoint /bin/bash "$image" -c "$*" >/dev/null
}

nf() { # name, address, extra options...
  local name=$1 ip=$2
  shift 2
  start "$name" "$ip" $O5GS "$@" -- "exec open5gs-${name}d -c /cfg/$name.yaml"
}

wait_log() { # container, pattern, seconds
  for _ in $(seq "$3"); do
    if docker logs "interop-$1" 2>&1 | grep -q "$2"; then return 0; fi
    sleep 1
  done
  echo "timeout: '$2' not in the log of $1" >&2
  docker logs "interop-$1" 2>&1 | tail -30 >&2
  return 1
}

core_up() {
  cleanup
  docker network create --subnet 172.30.0.0/24 interop >/dev/null
  start mongo 172.30.0.9 mongo:7 --network-alias mongo -- "exec mongod --bind_ip_all"
  for _ in $(seq 60); do
    docker exec interop-mongo mongosh --quiet --eval 'db.runCommand({ping:1})' >/dev/null 2>&1 && break
    sleep 1
  done
  docker exec -i interop-mongo mongosh --quiet open5gs < "$here/subscriber.js" >/dev/null
  nf nrf 172.30.0.10
  nf ausf 172.30.0.11
  nf udm 172.30.0.12
  nf udr 172.30.0.13
  nf pcf 172.30.0.14
  nf nssf 172.30.0.15
  nf bsf 172.30.0.16
  start upf 172.30.0.22 $O5GS --privileged --user 0 -- \
    "ip tuntap add name ogstun mode tun && ip addr add 10.45.0.1/16 dev ogstun && ip link set ogstun up && exec open5gs-upfd -c /cfg/upf.yaml"
  sleep 2
  nf smf 172.30.0.21
  nf amf 172.30.0.20 "${shim[@]}"
  wait_log amf "ngap_server" 30
  wait_log smf "PFCP associated" 30
  sleep 3
}

capture_start() { # scenario
  local br
  br="br-$(docker network inspect interop -f '{{.Id}}' | cut -c1-12)"
  dumpcap -q -i "$br" -w "$work/$1.pcapng" >/dev/null 2>&1 &
  CAP=$!
  sleep 2
}

capture_stop() { # scenario
  sleep 3
  kill -INT $CAP
  wait $CAP 2>/dev/null || true
  cp "$work/$1.pcapng" "$out/$1.pcapng"
}

gnb_up() {
  start gnb 172.30.0.30 $UERANSIM "${shim[@]}" --privileged -- "exec nr-gnb -c /cfg/gnb.yaml"
  wait_log gnb "NG Setup procedure is successful" 20
}

ue_up() { # configuration file
  start ue 172.30.0.31 $UERANSIM "${shim[@]}" --privileged -- "exec nr-ue -c /cfg/$1"
}

ue_cli() { docker exec interop-ue nr-cli imsi-999700000000001 -e "$1" >/dev/null; }

# Registration, authentication (with the first SQN resynchronisation), security
# mode, PDU session, user data, AN release, paging by downlink data, service
# request, user data, PDU session release, a second session, deregistration.
session() {
  gnb_up
  ue_up ue.yaml
  wait_log ue "TUN interface" 30
  local addr
  addr="$(docker logs interop-ue 2>&1 | grep -o 'uesimtun0, [0-9.]*' | head -1 | awk '{print $2}')"
  sleep 1
  docker exec interop-ue env -u LD_PRELOAD ping -I uesimtun0 -c 2 -W 2 10.45.0.1 >"$out/ping-$current.txt" 2>&1 || true
  docker exec interop-gnb nr-cli UERANSIM-gnb-999-70-1 -e "ue-release 1" >/dev/null
  sleep 3
  docker exec interop-upf ping -c 2 -W 3 "$addr" >/dev/null || true
  sleep 3
  docker exec interop-ue env -u LD_PRELOAD ping -I uesimtun0 -c 1 -W 2 10.45.0.1 >"$out/ping-$current.txt" 2>&1 || true
  ue_cli "ps-release-all"
  sleep 3
  ue_cli "ps-establish IPv4 --sst 1 --dnn internet"
  sleep 3
  ue_cli "deregister normal"
  sleep 3
}

wrong_key() { gnb_up; ue_up ue-wrong-key.yaml; sleep 8; }
wrong_dnn() { gnb_up; ue_up ue-wrong-dnn.yaml; sleep 8; }
wrong_slice() { gnb_up; ue_up ue-wrong-slice.yaml; sleep 8; }

# PacketRusher: one UE and two gNBs (172.30.0.32 and .33) in one process, driven
# through its control socket. The radio link and Xn are internal to it, so the
# captures hold NGAP, the core interfaces and no user plane.
pr_up() {
  : "${PACKETRUSHER:?set PACKETRUSHER to the PacketRusher binary}"
  start packetrusher 172.30.0.32 $UERANSIM --privileged \
    -v "$PACKETRUSHER:/packetrusher:ro" -- \
    "ip addr add 172.30.0.33/24 dev eth0 && exec /packetrusher --config /cfg/packetrusher.yml multi-ue --number-of-ues 1 --number-of-gnbs 2 --control-socket /tmp/pr.sock"
  wait_log packetrusher "control" 20
  sleep 3
  pr wait
}

pr() { # action, extra options...
  local action=$1
  shift
  docker exec interop-packetrusher /packetrusher control --socket /tmp/pr.sock \
    --ue 1 --action "$action" "$@" >>"$out/control-$current.txt" 2>&1
  sleep 3
}

n2_handover() {
  pr_up
  pr ng-handover --target 000009
  pr ng-handover --target 000008
  pr deregister
}

xn_handover() {
  pr_up
  pr xn-handover --target 000009
  pr xn-handover --target 000008
  pr deregister
}

# A service request that the UE triggers itself, then one triggered by paging
# (downlink data while the UE is idle). In this order: after paging, the AMF
# allocates a new 5G-GUTI, which PacketRusher ignores, so that a later service
# request would be rejected.
service_request() {
  pr_up
  local addr
  addr="$(docker logs interop-smf 2>&1 | grep -o 'IPv4\[[0-9.]*' | head -1 | cut -d'[' -f2)"
  pr idle
  pr reconnect
  pr idle
  docker exec interop-upf ping -c 2 -W 3 "$addr" >/dev/null 2>&1 || true
  sleep 5
  pr deregister
}

current=none
trap 'save_logs "$current"; [ -n "${KEEP:-}" ] || cleanup' EXIT
for s in $scenarios; do
  echo "== $s"
  current="$s"
  core_up
  capture_start "$s"
  "$s"
  capture_stop "$s"
  save_logs "$s"
done
