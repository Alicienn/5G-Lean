#!/bin/bash
# Builds the two free5GC network functions (Apache-2.0) that the lab cannot take
# from the v4.3.0 images, at the revisions of those images. Needs git and Go.
#
#   tools/interop/lab/build_free5gc.sh <output directory>
#
# upf: the UPF with a forwarder "none" added: it parses every rule with the code
# of the gtp5g driver and installs nothing, so that it speaks PFCP without the
# gtp5g kernel module. No packet is forwarded.
# amf: the AMF with one fix. In v4.3.0 and later, every N2 handover fails its
# final slice check, because the TAI of the target UE context is not set yet
# (https://github.com/free5gc/free5gc/issues/1365); the fix takes the TAI of the
# target gNB, which in the lab serves one. With SCTP_SHIM set (kernel without
# SCTP), its SCTP library is also replaced by sctp_over_tcp_free5gc/.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
out="$(mkdir -p "$1" && cd "$1" && pwd)"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT

fetch() { # repository, revision
  git init -q "$work/$1"
  git -C "$work/$1" fetch -q --depth 1 "https://github.com/free5gc/$1" "$2"
  git -C "$work/$1" checkout -q FETCH_HEAD
}

fetch amf 9fc0ac3f7f178136266896ab41c2b5206af19943
(cd "$work/amf" &&
  sed -i 's/^\ttargetTai := targetUe\.Tai$/&\n\tif targetTai.Tac == "" \&\& len(ran.SupportedTAList) == 1 {\n\t\ttargetTai = ran.SupportedTAList[0].Tai\n\t}/' internal/ngap/handler.go &&
  grep -q 'targetTai = ran.SupportedTAList' internal/ngap/handler.go &&
  { [ -z "${SCTP_SHIM:-}" ] || go mod edit -replace "github.com/free5gc/sctp=$here/sctp_over_tcp_free5gc"; } &&
  CGO_ENABLED=0 go build -o "$out/amf" ./cmd)

fetch go-upf 616a4ff6cbd2e7de2bccd39399f37425f373bcc8
cat > "$work/go-upf/internal/forwarder/none.go" <<'GO'
package forwarder

import "github.com/free5gc/go-upf/internal/report"

// none parses rules as Gtp5g does (the Build*Plan methods) and installs nothing.
type none struct{ *Gtp5g }

func (none) Close()                                           {}
func (none) QueryURR(uint64, uint32) ([]report.USAReport, error) { return nil, nil }
func (none) HandleReport(report.Handler)                      {}
func (none) ExecuteModificationPlan(*ModificationPlan) (*ExecutionResult, error) {
	return NewExecutionResult(), nil
}
func (none) ExecuteEstablishmentPlan(*ModificationPlan) (*ExecutionResult, error) {
	return NewExecutionResult(), nil
}
GO
(cd "$work/go-upf" &&
  sed -i 's/valid:"required,in(gtp5g)"/valid:"required,in(gtp5g|none)"/' pkg/factory/config.go &&
  sed -i 's/^\tif cfgGtpu.Forwarder == "gtp5g" {$/\tif cfgGtpu.Forwarder == "none" {\n\t\treturn none{\&Gtp5g{}}, nil\n\t}\n&/' internal/forwarder/driver.go &&
  grep -q 'return none{&Gtp5g{}}, nil' internal/forwarder/driver.go &&
  CGO_ENABLED=0 go build -o "$out/upf" ./cmd)
