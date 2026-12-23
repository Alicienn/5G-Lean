#!/bin/bash
# Builds PacketRusher (https://github.com/HewlettPackard/PacketRusher, Apache-2.0)
# at the revision of the committed captures, as a static binary. Needs git and Go.
#
#   tools/interop/lab/build_packetrusher.sh <binary>
#
# packetrusher_faults.patch adds the failures that PacketRusher cannot produce
# (refusing or silent handover target, cancelling source, lost paging). Nothing
# changes unless PR_FAULT is set.
#
# With SCTP_SHIM set (a kernel without SCTP, see run_lab.sh), its SCTP library is
# replaced by sctp_over_tcp/: a Go program cannot be reached through LD_PRELOAD.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
binary="$(mkdir -p "$(dirname "$1")" && cd "$(dirname "$1")" && pwd)/$(basename "$1")"
revision=78360917e6f7a3b21a5e6846d2f794c4dc08b20c
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
git init -q "$work"
git -C "$work" fetch -q --depth 1 https://github.com/HewlettPackard/PacketRusher "$revision"
git -C "$work" checkout -q FETCH_HEAD
cd "$work"
git apply "$here/packetrusher_faults.patch"
if [ -n "${SCTP_SHIM:-}" ]; then
  go mod edit -replace "github.com/ishidawataru/sctp=$here/sctp_over_tcp"
fi
CGO_ENABLED=0 go build -o "$binary" ./cmd
