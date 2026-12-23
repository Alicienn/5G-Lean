#!/usr/bin/env python3
"""Turns a capture of the interop lab into a text fixture.

One message per line, tab separated, in capture order:

    <packet> ngap  <source> <destination> <NGAP PDU, hex>
    <packet> pfcp  <source> <destination> <PFCP message, hex>
    <packet> gtpu  <source> <destination> <GTP-U message, hex>
    <packet> sbi   <source> <destination> <JSON object: method, path, status, type, location,
                                           body (hex), apiroot if the request names one>
    <packet> s1ap  <source> <destination> <S1AP PDU, hex>
    <packet> gtpv2 <source> <destination> <GTPv2-C message, hex>
    <packet> diam  <source> <destination> <Diameter message, hex>

Sources and destinations are the node names of the lab. The NGAP framing is
the one of `sctp_shim.c`, or SCTP DATA chunks on a host with SCTP (NGAP only). Heartbeats,
NRF traffic and repeated captures are left out.

    python3 -I tools/interop/extract_trace.py capture.pcapng > fixture.txt
"""

import json
import subprocess
import sys

NODES = {
    "172.30.0.9": "db", "172.30.0.10": "nrf", "172.30.0.11": "ausf", "172.30.0.12": "udm",
    "172.30.0.13": "udr", "172.30.0.14": "pcf", "172.30.0.15": "nssf", "172.30.0.16": "bsf",
    "172.30.0.20": "amf", "172.30.0.21": "smf", "172.30.0.22": "upf", "172.30.0.30": "gnb",
    "172.30.0.31": "ue",
    # The roaming lab (run_roaming_lab.sh): the visited functions keep their names above.
    "172.30.0.18": "scp", "172.30.0.19": "sepp",
    "172.30.0.60": "h-nrf", "172.30.0.61": "h-scp", "172.30.0.62": "h-sepp",
    "172.30.0.64": "h-pcf", "172.30.0.65": "h-ausf", "172.30.0.66": "h-udm",
    "172.30.0.67": "h-udr", "172.30.0.68": "h-bsf", "172.30.0.71": "h-smf",
    "172.30.0.72": "h-upf",
    # PacketRusher: its two gNBs (its UE has no address of its own).
    "172.30.0.32": "gnb", "172.30.0.33": "gnb2",
    # The EPS lab (run_eps_lab.sh).
    "172.30.0.40": "hss", "172.30.0.41": "mme", "172.30.0.42": "sgwc", "172.30.0.43": "sgwu",
    "172.30.0.44": "pgwc", "172.30.0.45": "pgwu", "172.30.0.46": "pcrf", "172.30.0.50": "enb",
    "172.30.0.51": "radio",
}
NGAP_PORT = 38412
S1AP_PORT = 36412
DIAMETER_PORT = 3868
# The SBI ports: of the labs, of the roaming lab, and of its N32 between the two SEPPs.
SBI_PORTS = (7777, 80, 7778)
SEPPS = ("sepp", "h-sepp")


def node(ip):
    return NODES.get(ip, ip)


def tshark(path, display_filter, fields, extra=()):
    cmd = ["tshark", "-r", path, "-Y", display_filter, "-T", "fields", "-E", "separator=/t"]
    cmd += list(extra)
    for f in fields:
        cmd += ["-e", f]
    out = subprocess.run(cmd, check=True, capture_output=True, text=True).stdout
    return [line.split("\t") for line in out.splitlines()]


def tcp_streams(path, port):
    """The payload of each direction of the TCP connections on `port`, reassembled,
    with the frame at which each offset starts."""
    streams = {}
    rows = tshark(path, f"tcp.port=={port} && tcp.len>0",
                  ["frame.number", "ip.src", "ip.dst", "tcp.srcport", "tcp.dstport", "tcp.seq_raw",
                   "tcp.payload"],
                  ["--disable-protocol", "ngap", "--disable-protocol", "s1ap",
                   "--disable-protocol", "diameter", "-d", f"tcp.port=={port},data"])
    for frame, src, dst, sport, dport, seq, payload in rows:
        s = streams.setdefault((src, dst, sport, dport), {"next": None, "buf": b"", "marks": []})
        data = bytes.fromhex(payload.replace(":", ""))
        seq = int(seq)
        if s["next"] is not None and seq != s["next"]:
            if seq < s["next"]:
                continue  # retransmission
            raise SystemExit(f"gap in the stream of port {port} at packet {frame}")
        s["next"] = seq + len(data)
        s["marks"].append((len(s["buf"]), int(frame)))
        s["buf"] += data
    for (src, dst, _, _), s in streams.items():
        yield node(src), node(dst), s["buf"], s["marks"]


def frame_of(marks, at):
    return max(f for off, f in marks if off <= at)


def framed(path, port, proto):
    """NGAP or S1AP over the TCP framing of the shim."""
    for src, dst, buf, marks in tcp_streams(path, port):
        at = 0
        while at + 10 <= len(buf):
            n = int.from_bytes(buf[at:at + 4], "big")
            yield (frame_of(marks, at), proto, src, dst, buf[at + 10:at + 10 + n].hex())
            at += 10 + n
        if at != len(buf):
            raise SystemExit(f"truncated {proto} frame")


def diameter(path):
    """Diameter over TCP: the length is in octets 2 to 4 of each message. The watchdog
    (command 280) is left out."""
    for src, dst, buf, marks in tcp_streams(path, DIAMETER_PORT):
        at = 0
        while at + 20 <= len(buf):
            n = int.from_bytes(buf[at + 1:at + 4], "big")
            if int.from_bytes(buf[at + 5:at + 8], "big") != 280:
                yield (frame_of(marks, at), "diam", src, dst, buf[at:at + n].hex())
            at += n
        if at != len(buf):
            raise SystemExit("truncated Diameter message")


def ngap_sctp(path):
    """NGAP over SCTP: the DATA chunks with the NGAP payload protocol identifier 60
    (fragmented messages do not occur at the sizes of the lab)."""
    rows = tshark(path, "sctp.data_payload_proto_id==60",
                  ["frame.number", "ip.src", "ip.dst", "data.data"],
                  ["--disable-protocol", "ngap"])
    for frame, src, dst, payloads in rows:
        for p in payloads.split(","):
            yield (int(frame), "ngap", node(src), node(dst), p.replace(":", ""))


def udp(path, port, proto):
    # An ICMP error quotes the datagram that caused it: that is not a message of the protocol.
    rows = tshark(path, f'udp.dstport=={port} && !(frame.protocols contains "ip:icmp:ip")', ["frame.number", "ip.src", "ip.dst", "udp.payload"])
    for frame, src, dst, payload in rows:
        data = bytes.fromhex(payload.replace(":", "").split(",")[0])
        # PFCP message types 1 and 2 are the heartbeats, as are the GTPv2-C echoes.
        if proto in ("pfcp", "gtpv2") and data[1] in (1, 2):
            continue
        yield (int(frame), proto, node(src.split(",")[0]), node(dst.split(",")[0]), data.hex())


def as_list(x):
    return x if isinstance(x, list) else [x]


def sbi(path):
    decode = [a for port in SBI_PORTS for a in ("-d", f"tcp.port=={port},http2")]
    out = subprocess.run(
        ["tshark", "-r", path, *decode, "-Y", "http2", "-T", "json", "--no-duplicate-keys"],
        check=True, capture_output=True, text=True).stdout
    msgs = {}
    done = []
    for pkt in json.loads(out):
        layers = pkt["_source"]["layers"]
        frame = int(layers["frame"]["frame.number"])
        src, dst = node(layers["ip"]["ip.src"]), node(layers["ip"]["ip.dst"])
        tcp = (src, layers["tcp"]["tcp.srcport"], dst, layers["tcp"]["tcp.dstport"])
        for h2 in as_list(layers["http2"]):
            for st in as_list(h2.get("http2.stream", h2)):
                if "http2.type" not in st:
                    continue
                kind, sid = int(st["http2.type"]), int(st["http2.streamid"])
                flags = int(st.get("http2.flags", "0"), 0)
                if sid == 0 or kind not in (0, 1):
                    continue
                key = (tcp, sid)
                m = msgs.setdefault(key, {"frame": frame, "src": src, "dst": dst, "stream": key,
                                          "headers": {}, "body": b""})
                if kind == 1:
                    for hd in as_list(st.get("http2.header", [])):
                        m["headers"][hd["http2.header.name"]] = hd["http2.header.value"]
                elif "http2.data.data" in st:
                    m["body"] += bytes.fromhex(st["http2.data.data"].replace(":", ""))
                if flags & 0x1:  # END_STREAM
                    done.append(msgs.pop(key))
    left_out = set()  # the streams whose request is left out: so is their response
    for m in done:
        h = m["headers"]
        path_ = h.get(":path", "")
        (a, ap, b, bp), sid = m["stream"]
        if not path_ and ((b, bp, a, ap), sid) in left_out:
            continue
        # NRF traffic is left out, except the discovery that crosses the two SEPPs.
        ends = {m["src"], m["dst"]}
        between_sepps = ends == set(SEPPS)
        if not between_sepps and (ends & {"nrf", "h-nrf"} or path_.startswith("/nnrf")):
            left_out.add(m["stream"])
            continue
        obj = {"method": h.get(":method", ""), "path": path_, "status": h.get(":status", ""),
               "type": h.get("content-type", ""), "location": h.get("location", ""),
               "body": m["body"].hex()}
        # Where a SEPP or an SCP is to send the request (TS 29.500 clause 6.10.2).
        if "3gpp-sbi-target-apiroot" in h:
            obj["apiroot"] = h["3gpp-sbi-target-apiroot"]
        yield (m["frame"], "sbi", m["src"], m["dst"],
               json.dumps(obj, sort_keys=True, separators=(",", ":")))


def main():
    path = sys.argv[1]
    has_sctp = tshark(path, "sctp", ["frame.number"])
    rows = list(ngap_sctp(path) if has_sctp else framed(path, NGAP_PORT, "ngap"))
    rows += list(framed(path, S1AP_PORT, "s1ap"))
    rows += list(diameter(path))
    rows += list(udp(path, 2123, "gtpv2"))
    rows += list(udp(path, 8805, "pfcp"))
    rows += list(udp(path, 2152, "gtpu"))
    rows += list(sbi(path))
    for row in sorted(rows, key=lambda r: r[0]):
        print("\t".join(str(x) for x in row))


if __name__ == "__main__":
    main()
