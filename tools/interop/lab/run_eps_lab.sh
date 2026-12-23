#!/bin/bash
# Records the traces of the EPS lab: Open5GS as EPC (MME, HSS, SGW, PGW, PCRF)
# and srsRAN 4G as eNB and UE, two independent implementations, over a Docker
# bridge. The radio link is srsRAN's ZeroMQ one, so no radio hardware is needed.
# One capture per scenario. Needs Docker, /dev/net/tun and dumpcap.
#
#   tools/interop/lab/run_eps_lab.sh <output directory> [scenario...]
#
# On a kernel without SCTP, set SCTP_SHIM to the shared object built from
# ../sctp_shim.c; S1AP then runs over framed TCP (see that file).
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
out="$(mkdir -p "$1" && cd "$1" && pwd)"
shift
scenarios="${*:-eps_session eps_wrong_key eps_wrong_apn}"
O5GS=gradiant/open5gs:2.7.5
SRSRAN=gradiant/srsran-4g:23_11
work="$(mktemp -d)"
cfg="$work/cfg"
"$here/gen_eps_configs.sh" "$cfg" "$O5GS" "$SRSRAN"

shim=()
if [ -n "${SCTP_SHIM:-}" ]; then
  cp "$SCTP_SHIM" "$work/sctpshim.so"
  shim=(-v "$work/sctpshim.so:/shim.so:ro" -e LD_PRELOAD=/shim.so)
fi

save_logs() { # scenario
  mkdir -p "$out/logs/$1"
  for c in mme hss sgwc sgwu smf upf pcrf enb ue; do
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
  docker run -d --label interop --name "interop-$name" --network interop --network-alias "$name" \
    --ip "$ip" -v "$cfg:/cfg:ro" "${opts[@]}" --entrypoint /bin/bash "$image" -c "$*" >/dev/null
}

nf() { # name, address, extra options...
  local name=$1 ip=$2
  shift 2
  start "$name" "$ip" $O5GS "$@" -- "cd /opt/open5gs && exec open5gs-${name}d -c /cfg/$name.yaml"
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
  docker exec -i interop-mongo mongosh --quiet open5gs < "$here/subscriber.js" >/dev/null
  nf hss 172.30.0.40
  nf pcrf 172.30.0.46
  nf sgwu 172.30.0.43
  start upf 172.30.0.45 $O5GS --privileged --user 0 -- \
    "ip tuntap add name ogstun mode tun && ip addr add 10.45.0.1/16 dev ogstun && ip link set ogstun up && cd /opt/open5gs && exec open5gs-upfd -c /cfg/upf.yaml"
  nf sgwc 172.30.0.42
  nf smf 172.30.0.44
  nf mme 172.30.0.41 "${shim[@]}"
  wait_log mme "CONNECTED TO 'hss" 30
  wait_log smf "CONNECTED TO 'pcrf" 30
  sleep 3
}

capture_start() { # scenario
  local br
  br="br-$(docker network inspect interop -f '{{.Id}}' | cut -c1-12)"
  # the radio link of srsRAN (ZeroMQ, ports 2000 and 2001) is left out
  dumpcap -q -i "$br" -f "not port 2000 and not port 2001" -w "$work/$1.pcapng" >/dev/null 2>&1 &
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

enb_up() {
  start enb 172.30.0.50 $SRSRAN "${shim[@]}" --privileged -- \
    "cd /cfg/srs && exec srsenb enb.conf --enb.mcc 999 --enb.mnc 70 --enb.mme_addr 172.30.0.41 \
      --enb.gtp_bind_addr 172.30.0.50 --enb.s1c_bind_addr 172.30.0.50 --enb.enb_id 0x19B \
      --enb.n_prb 25 --rf.device_name=zmq --rf.tx_gain 80 --rf.rx_gain 40 \
      --rf.device_args='fail_on_disconnect=true,tx_port=tcp://*:2000,rx_port=tcp://172.30.0.51:2001,id=enb,base_srate=5.76e6' \
      --expert.rrc_inactivity_timer=8000 --log.all_level=warning --log.filename=stdout"
  wait_log enb "eNodeB started" 30
}

ue_up() { # key, APN
  start ue 172.30.0.51 $SRSRAN --privileged -- \
    "cd /cfg/srs && exec srsue ue.conf --rf.device_name=zmq \
      --rf.device_args='tx_port=tcp://*:2001,rx_port=tcp://172.30.0.50:2000,id=ue,base_srate=5.76e6' \
      --rat.eutra.dl_earfcn=3350 --rf.freq_offset=0 --usim.algo=milenage \
      --usim.opc=CD63CB71954A9F4E48A5994E37A02BAF --usim.k=$1 --usim.imsi=999700000000001 \
      --usim.imei=353490069873319 --nas.apn=$2 --log.all_level=warning --log.filename=stdout"
}

KEY=465B5CE8B199B49FAA5F0A2EE238A6BC

# Attach with a default bearer, user data, release for inactivity, paging by
# downlink data and service request, a second release, service request for
# uplink data, then detach when the UE is stopped.
eps_session() {
  enb_up
  ue_up $KEY internet
  wait_log ue "Network attach successful" 40
  local addr
  addr="$(docker logs interop-ue 2>&1 | grep -o 'attach successful. IP: [0-9.]*' | awk '{print $NF}')"
  sleep 1
  docker exec interop-ue ping -I tun_srsue -c 2 -W 2 10.45.0.1 >"$out/ping-eps.txt" 2>&1 || true
  sleep 14
  docker exec interop-upf ping -c 2 -W 3 "$addr" >/dev/null 2>&1 || true
  sleep 16
  docker exec interop-ue ping -I tun_srsue -c 2 -W 3 10.45.0.1 >>"$out/ping-eps.txt" 2>&1 || true
  sleep 3
  docker kill -s INT interop-ue >/dev/null
  sleep 6
}

# The USIM holds another key.
eps_wrong_key() { enb_up; ue_up 465B5CE8B199B49FAA5F0A2EE238A6BD internet; sleep 20; }
# The UE asks for an APN that the subscription does not have.
eps_wrong_apn() { enb_up; ue_up $KEY corporate; sleep 20; }

current=none
CAP=
trap '[ -z "$CAP" ] || kill -INT "$CAP" 2>/dev/null; save_logs "$current"; [ -n "${KEEP:-}" ] || cleanup' EXIT
for s in $scenarios; do
  echo "== $s"
  current="$s"
  core_up
  capture_start "$s"
  "$s"
  capture_stop "$s"
  save_logs "$s"
done
