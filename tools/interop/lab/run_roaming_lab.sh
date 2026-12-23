#!/bin/bash
# Records the traces of the roaming lab: two Open5GS networks, visited (999/70) and home (001/01),
# joined by their SEPPs, and PacketRusher as gNB of the visited network and UE of the home one
# (UERANSIM 3.2.6 selects no cell of another network). One capture per scenario; the user plane
# is not exercised. Needs Docker, /dev/net/tun, dumpcap and the binary of build_packetrusher.sh.
#
#   PACKETRUSHER=<binary> tools/interop/lab/run_roaming_lab.sh <output directory> [scenario...]
#
# On a kernel without SCTP, set SCTP_SHIM to the shared object built from ../sctp_shim.c.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
out="$(mkdir -p "$1" && cd "$1" && pwd)"
shift
scenarios="${*:-roam_session roam_wrong_key}"
O5GS=gradiant/open5gs:2.7.5
: "${PACKETRUSHER:?set PACKETRUSHER to the PacketRusher binary}"
# only used for its shell and `ip`
RAN=gradiant/ueransim:3.2.6
V=5gc.mnc070.mcc999.3gppnetwork.org
H=5gc.mnc001.mcc001.3gppnetwork.org
work="$(mktemp -d)"
cfg="$work/cfg"
"$here/gen_roaming_configs.sh" "$cfg"
NAMES="v-nrf v-scp v-sepp v-pcf v-bsf v-nssf v-smf v-upf v-amf packetrusher h-nrf h-scp h-sepp h-ausf h-udm h-udr h-pcf h-bsf h-smf h-upf"

shim=()
if [ -n "${SCTP_SHIM:-}" ]; then
  cp "$SCTP_SHIM" "$work/sctpshim.so"
  shim=(-v "$work/sctpshim.so:/shim.so:ro" -e LD_PRELOAD=/shim.so)
fi

save_logs() { # scenario
  mkdir -p "$out/logs/$1"
  for c in $NAMES; do docker logs "interop-$c" > "$out/logs/$1/$c.log" 2>&1 || true; done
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
  # a function of a network is also known by its name in the domain of that network
  local domain=$V
  [[ "$name" != h-* ]] || domain=$H
  docker run -d --label interop --name "interop-$name" --network interop --ip "$ip" \
    --network-alias "$name" --network-alias "${name#?-}.$domain" -v "$cfg:/cfg:ro" "${opts[@]}" \
    --entrypoint /bin/bash "$image" -c "$*" >/dev/null
}

nf() { # name, address, extra options...
  local name=$1 ip=$2
  shift 2
  start "$name" "$ip" $O5GS "$@" -- "exec open5gs-${name#?-}d -c /cfg/$name.yaml"
}

upf() { # name, address, pool
  start "$1" "$2" $O5GS --privileged --user 0 -- \
    "ip tuntap add name ogstun mode tun && ip addr add $3.0.1/16 dev ogstun && ip link set ogstun up && exec open5gs-upfd -c /cfg/$1.yaml"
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
  start mongo 172.30.0.9 mongo:7 -- "exec mongod --bind_ip_all"
  for _ in $(seq 60); do
    docker exec interop-mongo mongosh --quiet --eval 'db.runCommand({ping:1})' >/dev/null 2>&1 && break
    sleep 1
  done
  sed 's/999700000000001/001010000000001/' "$here/subscriber.js" |
    docker exec -i interop-mongo mongosh --quiet open5gs >/dev/null
}

# The network functions start after the capture, so that it holds the N32 handshake.
functions_up() {
  nf h-nrf 172.30.0.60
  nf v-nrf 172.30.0.10
  sleep 1
  nf h-scp 172.30.0.61
  nf v-scp 172.30.0.18
  nf h-sepp 172.30.0.62
  nf v-sepp 172.30.0.19
  sleep 2
  nf h-ausf 172.30.0.65
  nf h-udm 172.30.0.66
  nf h-udr 172.30.0.67
  nf h-pcf 172.30.0.64
  nf h-bsf 172.30.0.68
  nf v-pcf 172.30.0.14
  nf v-bsf 172.30.0.16
  nf v-nssf 172.30.0.15
  upf h-upf 172.30.0.72 10.45
  upf v-upf 172.30.0.22 10.46
  sleep 2
  nf h-smf 172.30.0.71
  nf v-smf 172.30.0.21
  nf v-amf 172.30.0.20 "${shim[@]}"
  wait_log v-amf "ngap_server" 30
  wait_log v-smf "PFCP associated" 30
  sleep 5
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
  CAP=
}

ue_up() { # configuration
  start packetrusher 172.30.0.32 $RAN --privileged -v "$PACKETRUSHER:/packetrusher:ro" -- \
    "exec /packetrusher --config /cfg/$1.yml multi-ue --number-of-ues 1 --number-of-gnbs 1 --control-socket /tmp/pr.sock"
  wait_log packetrusher "control" 20
}

# Registration through both networks, a PDU session, deregistration.
roam_session() {
  ue_up roaming-ue
  wait_log packetrusher "PDU session 1 address" 40
  sleep 3
  docker exec interop-packetrusher /packetrusher control --socket /tmp/pr.sock \
    --ue 1 --action deregister >"$out/control-$current.txt" 2>&1
  sleep 4
}

# The USIM holds another key.
roam_wrong_key() {
  ue_up roaming-ue-wrong-key
  sleep 10
}

current=none
CAP=
trap '[ -z "$CAP" ] || kill -INT "$CAP" 2>/dev/null; save_logs "$current"; [ -n "${KEEP:-}" ] || cleanup' EXIT
for s in $scenarios; do
  echo "== $s"
  current="$s"
  core_up
  capture_start "$s"
  functions_up
  "$s"
  capture_stop "$s"
  save_logs "$s"
done
