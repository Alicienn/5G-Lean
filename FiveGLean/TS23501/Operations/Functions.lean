/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.Operations.TsnAnnexes

/-!
# TS 23.501: network functions (clause 6.2)

Functionalities are lists of the capabilities a single instance may support.
-/

namespace FiveGLean.TS23501.Operations

open FiveGLean.Spec

/-- AMF functions (part 1). -/
@[req "REQ-23501-6.2.1-001" "REQ-23501-6.2.1-002" "REQ-23501-6.2.1-003" "REQ-23501-6.2.1-004"]
def amfFunctions1 : List String :=
  ["n2-termination", "nas-termination", "registration", "connection"]

/-- AMF functions (part 2). -/
@[req "REQ-23501-6.2.1-005" "REQ-23501-6.2.1-006" "REQ-23501-6.2.1-007" "REQ-23501-6.2.1-008"]
def amfFunctions2 : List String :=
  ["reachability", "mobility", "lawful-intercept", "sm-transport"]

/-- AMF functions (part 3). -/
@[req "REQ-23501-6.2.1-009" "REQ-23501-6.2.1-010" "REQ-23501-6.2.1-011" "REQ-23501-6.2.1-012"]
def amfFunctions3 : List String :=
  ["sm-proxy", "access-authentication", "access-authorization", "sms-transport"]

/-- AMF functions (part 4). -/
@[req "REQ-23501-6.2.1-013" "REQ-23501-6.2.1-014" "REQ-23501-6.2.1-015" "REQ-23501-6.2.1-016"]
def amfFunctions4 : List String :=
  ["seaf", "location", "lmf-transport", "ebi-allocation"]

/-- AMF functions (part 5). -/
@[req "REQ-23501-6.2.1-017" "REQ-23501-6.2.1-018" "REQ-23501-6.2.1-019" "REQ-23501-6.2.1-020"]
def amfFunctions5 : List String :=
  ["mobility-events", "snssai-ta-mapping", "cp-ciot", "up-ciot"]

/-- AMF functions (part 6). -/
@[req "REQ-23501-6.2.1-021" "REQ-23501-6.2.1-022" "REQ-23501-6.2.1-023" "REQ-23501-6.2.1-024"]
def amfFunctions6 : List String :=
  ["ec-restriction", "external-parameters", "nssaa"]

/-- AMF functions (part 7). -/
@[req "REQ-23501-6.2.1-025" "REQ-23501-6.2.1-026" "REQ-23501-6.2.1-027"]
def amfFunctions7 : List String :=
  ["charging", "time-distribution", "sync-status-control"]

/-- AMF functions. -/
def amfFunctions : List String := amfFunctions1 ++ amfFunctions2 ++ amfFunctions3 ++ amfFunctions4 ++ amfFunctions5 ++ amfFunctions6 ++ amfFunctions7

/-- AMF non-3GPP access functions (part 1). -/
@[req "REQ-23501-6.2.1-028" "REQ-23501-6.2.1-029" "REQ-23501-6.2.1-030" "REQ-23501-6.2.1-031"]
def amfNon3Gpp1 : List String :=
  ["n2-n3iwf-tngf", "non-3gpp-specific-ie", "nas-over-n3iwf", "no-paging-untrusted"]

/-- AMF non-3GPP access functions (part 2). -/
@[req "REQ-23501-6.2.1-032" "REQ-23501-6.2.1-033" "REQ-23501-6.2.1-034" "REQ-23501-6.2.1-035"]
def amfNon3Gpp2 : List String :=
  ["n3iwf-authentication", "separate-security-contexts", "coordinated-rm-context", "dedicated-cm-context"]

/-- AMF non-3GPP access functions (part 3). -/
@[req "REQ-23501-6.2.1-036" "REQ-23501-6.2.1-037" "REQ-23501-6.2.1-038" "REQ-23501-6.2.1-039"]
def amfNon3Gpp3 : List String :=
  ["gateway-slice-check", "am-policy", "inter-plmn-n14"]

/-- AMF non-3GPP access functions. -/
def amfNon3Gpp : List String := amfNon3Gpp1 ++ amfNon3Gpp2 ++ amfNon3Gpp3

/-- AMF monitoring, slicing, disaster, SNPN and backhaul functions (part 1). -/
@[req "REQ-23501-6.2.1-040" "REQ-23501-6.2.1-041" "REQ-23501-6.2.1-042" "REQ-23501-6.2.1-043"]
def amfRoaming1 : List String :=
  ["report-normalization", "roaming-monitoring-charging", "nwdaf-overload-control"]

/-- AMF monitoring, slicing, disaster, SNPN and backhaul functions (part 2). -/
@[req "REQ-23501-6.2.1-044" "REQ-23501-6.2.1-045" "REQ-23501-6.2.1-046" "REQ-23501-6.2.1-047"]
def amfRoaming2 : List String :=
  ["disaster-roaming", "nsac-max-ues"]

/-- AMF monitoring, slicing, disaster, SNPN and backhaul functions (part 3). -/
@[req "REQ-23501-6.2.1-048" "REQ-23501-6.2.1-049" "REQ-23501-6.2.1-050"]
def amfRoaming3 : List String :=
  ["snpn-onboarding", "satellite-backhaul-category"]

/-- AMF monitoring, slicing, disaster, SNPN and backhaul functions. -/
def amfRoaming : List String := amfRoaming1 ++ amfRoaming2 ++ amfRoaming3

/-- AMF satellite, slicing, sharing, offloading and energy functions (part 1). -/
@[req "REQ-23501-6.2.1-051" "REQ-23501-6.2.1-052" "REQ-23501-6.2.1-053" "REQ-23501-6.2.1-054"]
def amfRelease191 : List String :=
  ["ng-removal", "serving-satellite-report", "slice-instance-change"]

/-- AMF satellite, slicing, sharing, offloading and energy functions (part 2). -/
@[req "REQ-23501-6.2.1-055" "REQ-23501-6.2.1-056" "REQ-23501-6.2.1-057" "REQ-23501-6.2.1-058"]
def amfRelease192 : List String :=
  ["partial-slice-support", "ns-aos-mismatch", "slice-replacement"]

/-- AMF satellite, slicing, sharing, offloading and energy functions (part 3). -/
@[req "REQ-23501-6.2.1-059" "REQ-23501-6.2.1-060" "REQ-23501-6.2.1-061" "REQ-23501-6.2.1-062"]
def amfRelease193 : List String :=
  ["ladn-service-area", "ins-smf-selection", "ins-slicing"]

/-- AMF satellite, slicing, sharing, offloading and energy functions (part 4). -/
@[req "REQ-23501-6.2.1-063" "REQ-23501-6.2.1-064" "REQ-23501-6.2.1-065"]
def amfRelease194 : List String :=
  ["lom-ismf", "energy"]

/-- AMF satellite, slicing, sharing, offloading and energy functions. -/
def amfRelease19 : List String := amfRelease191 ++ amfRelease192 ++ amfRelease193 ++ amfRelease194

/-- SMF functions (part 1). -/
@[req "REQ-23501-6.2.2-001" "REQ-23501-6.2.2-002" "REQ-23501-6.2.2-003" "REQ-23501-6.2.2-004"]
def smfFunctions1 : List String :=
  ["session-management", "ip-allocation", "ip-from-upf-or-dn", "dhcp"]

/-- SMF functions (part 2). -/
@[req "REQ-23501-6.2.2-005" "REQ-23501-6.2.2-006" "REQ-23501-6.2.2-007" "REQ-23501-6.2.2-008"]
def smfFunctions2 : List String :=
  ["arp-nd-proxy", "upf-selection", "traffic-steering", "5g-vn"]

/-- SMF functions (part 3). -/
@[req "REQ-23501-6.2.2-009" "REQ-23501-6.2.2-010" "REQ-23501-6.2.2-011" "REQ-23501-6.2.2-012"]
def smfFunctions3 : List String :=
  ["policy-interfaces", "lawful-intercept", "charging", "upf-charging-control"]

/-- SMF functions (part 4). -/
@[req "REQ-23501-6.2.2-013" "REQ-23501-6.2.2-014" "REQ-23501-6.2.2-015" "REQ-23501-6.2.2-016"]
def smfFunctions4 : List String :=
  ["sm-nas", "downlink-notification", "an-sm-information", "ssc-mode"]

/-- SMF functions (part 5). -/
@[req "REQ-23501-6.2.2-017" "REQ-23501-6.2.2-018" "REQ-23501-6.2.2-019" "REQ-23501-6.2.2-020"]
def smfFunctions5 : List String :=
  ["cp-ciot", "header-compression", "i-smf", "external-parameters"]

/-- SMF functions (part 6). -/
@[req "REQ-23501-6.2.2-021" "REQ-23501-6.2.2-022" "REQ-23501-6.2.2-023" "REQ-23501-6.2.2-024"]
def smfFunctions6 : List String :=
  ["p-cscf", "vplmn-qos", "vplmn-charging"]

/-- SMF functions (part 7). -/
@[req "REQ-23501-6.2.2-025" "REQ-23501-6.2.2-026" "REQ-23501-6.2.2-027" "REQ-23501-6.2.2-028"]
def smfFunctions7 : List String :=
  ["vplmn-li", "external-dn-auth", "redundant-transmission"]

/-- SMF functions (part 8). -/
@[req "REQ-23501-6.2.2-029" "REQ-23501-6.2.2-030" "REQ-23501-6.2.2-031"]
def smfFunctions8 : List String :=
  ["tsc-assistance", "bat-feedback", "sm-policy"]

/-- SMF functions. -/
def smfFunctions : List String := smfFunctions1 ++ smfFunctions2 ++ smfFunctions3 ++ smfFunctions4 ++ smfFunctions5 ++ smfFunctions6 ++ smfFunctions7 ++ smfFunctions8

/-- SMF roaming, edge, slicing and satellite functions (part 1). -/
@[req "REQ-23501-6.2.2-032" "REQ-23501-6.2.2-033" "REQ-23501-6.2.2-034" "REQ-23501-6.2.2-035"]
def smfOptional1 : List String :=
  ["report-normalization", "roaming-monitoring-charging", "easdf-selection"]

/-- SMF roaming, edge, slicing and satellite functions (part 2). -/
@[req "REQ-23501-6.2.2-036" "REQ-23501-6.2.2-037" "REQ-23501-6.2.2-038" "REQ-23501-6.2.2-039"]
def smfOptional2 : List String :=
  ["easdf-usage", "nsac-pdu-sessions", "nsac-ues"]

/-- SMF roaming, edge, slicing and satellite functions (part 3). -/
@[req "REQ-23501-6.2.2-040" "REQ-23501-6.2.2-041" "REQ-23501-6.2.2-042" "REQ-23501-6.2.2-043"]
def smfOptional3 : List String :=
  ["non-3gpp-assistance", "pdu-set", "slice-replacement"]

/-- SMF roaming, edge, slicing and satellite functions (part 4). -/
@[req "REQ-23501-6.2.2-044" "REQ-23501-6.2.2-045" "REQ-23501-6.2.2-046" "REQ-23501-6.2.2-047"]
def smfOptional4 : List String :=
  ["indirect-upf-exposure", "nwdaf-overload", "energy"]

/-- SMF roaming, edge, slicing and satellite functions (part 5). -/
@[req "REQ-23501-6.2.2-048" "REQ-23501-6.2.2-049" "REQ-23501-6.2.2-050"]
def smfOptional5 : List String :=
  ["satellite-backhaul", "serving-satellite"]

/-- SMF roaming, edge, slicing and satellite functions. -/
def smfOptional : List String := smfOptional1 ++ smfOptional2 ++ smfOptional3 ++ smfOptional4 ++ smfOptional5

/-- UPF functions (part 1). -/
@[req "REQ-23501-6.2.3-001" "REQ-23501-6.2.3-002" "REQ-23501-6.2.3-003" "REQ-23501-6.2.3-004"]
def upfFunctions1 : List String :=
  ["mobility-anchor", "ip-allocation", "dn-interconnect", "routing"]

/-- UPF functions (part 2). -/
@[req "REQ-23501-6.2.3-005" "REQ-23501-6.2.3-006" "REQ-23501-6.2.3-007" "REQ-23501-6.2.3-008"]
def upfFunctions2 : List String :=
  ["inspection", "policy-enforcement", "lawful-intercept", "usage-reporting"]

/-- UPF functions (part 3). -/
@[req "REQ-23501-6.2.3-009" "REQ-23501-6.2.3-010" "REQ-23501-6.2.3-011" "REQ-23501-6.2.3-012"]
def upfFunctions3 : List String :=
  ["qos", "uplink-verification", "transport-marking", "dl-buffering"]

/-- UPF functions (part 4). -/
@[req "REQ-23501-6.2.3-013" "REQ-23501-6.2.3-014" "REQ-23501-6.2.3-015" "REQ-23501-6.2.3-016"]
def upfFunctions4 : List String :=
  ["end-marker", "arp-nd-response", "arp-nd-mac", "duplication"]

/-- UPF functions (part 5). -/
@[req "REQ-23501-6.2.3-017" "REQ-23501-6.2.3-018" "REQ-23501-6.2.3-019" "REQ-23501-6.2.3-020"]
def upfFunctions5 : List String :=
  ["nw-tt", "high-latency", "atsss"]

/-- UPF functions. -/
def upfFunctions : List String := upfFunctions1 ++ upfFunctions2 ++ upfFunctions3 ++ upfFunctions4 ++ upfFunctions5

/-- SCP functions (part 1). -/
@[req "REQ-23501-6.2.19-001" "REQ-23501-6.2.19-002" "REQ-23501-6.2.19-003" "REQ-23501-6.2.19-004"]
def scpFunctions1 : List String :=
  ["indirect-communication", "delegated-discovery", "routing"]

/-- SCP functions (part 2). -/
@[req "REQ-23501-6.2.19-005" "REQ-23501-6.2.19-006" "REQ-23501-6.2.19-007" "REQ-23501-6.2.19-008"]
def scpFunctions2 : List String :=
  ["next-scp-routing", "security-load-overload", "udr-group-resolution"]

/-- SCP functions (part 3). -/
@[req "REQ-23501-6.2.19-009" "REQ-23501-6.2.19-010" "REQ-23501-6.2.19-011" "REQ-23501-6.2.19-012"]
def scpFunctions3 : List String :=
  ["storm-mitigation", "event-exposure", "network-protection"]

/-- SCP functions (part 4). -/
@[req "REQ-23501-6.2.19-013"]
def scpFunctions4 : List String :=
  ["distributed", "nrf-registration", "local-config"]

/-- SCP functions. -/
def scpFunctions : List String := scpFunctions1 ++ scpFunctions2 ++ scpFunctions3 ++ scpFunctions4

/-- TSCTSF functions (part 1). -/
@[req "REQ-23501-6.2.29-001" "REQ-23501-6.2.29-002" "REQ-23501-6.2.29-003" "REQ-23501-6.2.29-004"]
def tsctsfFunctions1 : List String :=
  ["ptp-preconfiguration", "instance-reference", "ptp-profile", "ptp-domain"]

/-- TSCTSF functions (part 2). -/
@[req "REQ-23501-6.2.29-005" "REQ-23501-6.2.29-006" "REQ-23501-6.2.29-007" "REQ-23501-6.2.29-008"]
def tsctsfFunctions2 : List String :=
  ["sync-status", "pmic-umic", "bridge-availability", "assistance-container"]

/-- TSCTSF functions (part 3). -/
@[req "REQ-23501-6.2.29-009" "REQ-23501-6.2.29-010" "REQ-23501-6.2.29-011" "REQ-23501-6.2.29-012"]
def tsctsfFunctions3 : List String :=
  ["requested-pdb", "amf-discovery-area", "gnb-sync-subscription"]

/-- TSCTSF functions (part 4). -/
@[req "REQ-23501-6.2.29-013" "REQ-23501-6.2.29-014" "REQ-23501-6.2.29-015" "REQ-23501-6.2.29-016"]
def tsctsfFunctions4 : List String :=
  ["node-sync-status", "spatial-validity", "bat-feedback"]

/-- TSCTSF functions (part 5). -/
@[req "REQ-23501-6.2.29-017" "REQ-23501-6.2.29-018"]
def tsctsfFunctions5 : List String :=
  ["detnet-translator", "router-exposure", "detnet-mapping"]

/-- TSCTSF functions. -/
def tsctsfFunctions : List String := tsctsfFunctions1 ++ tsctsfFunctions2 ++ tsctsfFunctions3 ++ tsctsfFunctions4 ++ tsctsfFunctions5

/-- NEF functions (part 1). -/
@[req "REQ-23501-6.2.5.0-001" "REQ-23501-6.2.5.0-002" "REQ-23501-6.2.5.0-003" "REQ-23501-6.2.5.0-004"]
def nefFunctions1 : List String :=
  ["secure-exposure", "af-authorization-throttling", "pfd"]

/-- NEF functions (part 2). -/
@[req "REQ-23501-6.2.5.0-005" "REQ-23501-6.2.5.0-006" "REQ-23501-6.2.5.0-007" "REQ-23501-6.2.5.0-008"]
def nefFunctions2 : List String :=
  ["5g-vn-group", "nwdaf-exposure", "external-data-collection"]

/-- NEF functions (part 3). -/
@[req "REQ-23501-6.2.5.0-009"]
def nefFunctions3 : List String :=
  ["member-selection", "subset-of-apis", "vplmn-interfaces"]

/-- NEF functions. -/
def nefFunctions : List String := nefFunctions1 ++ nefFunctions2 ++ nefFunctions3

/-- A function instance may support any part of the list: the supported set must
stay inside the standard one. -/
def supportsOnly (supported standard : List String) : Bool := supported.all standard.contains

theorem supportsOnly_nil (s : List String) : supportsOnly [] s = true := rfl

/-! ## Other functions -/

/-- AFs not allowed direct access use the NEF; the NSSF may restrict slices from
analytics; inter-PLMN control messages may pass IPX entities. -/
@[req "REQ-23501-6.2.10-001" "REQ-23501-6.2.14-001" "REQ-23501-6.2.17-001"
  "REQ-23501-6.2.5.1-001"]
def afPath (allowedDirect : Bool) : String := if allowedDirect then "direct" else "nef"

/-- The UCMF notifies the AMF of assigned IDs, stores both radio formats as
configured and a manufacturer dictionary with paging capabilities. -/
@[req "REQ-23501-6.2.21-001" "REQ-23501-6.2.21-002" "REQ-23501-6.2.21-003"
  "REQ-23501-6.2.21-004"]
structure UcmfEntry where
  vendor : Nat
  tacs : List Nat
  formats : List String
  pagingCapability : List (Nat × Nat)
  deriving Repr

@[req "REQ-23501-6.2.21-005"]
def UcmfEntry.hasPagingFor (e : UcmfEntry) (rat : Nat) : Bool := (e.pagingCapability.lookup rat).isSome

/-- A third party AAA server is reached through an AAA proxy. -/
@[req "REQ-23501-6.2.23-001" "REQ-23501-6.2.23-002"]
def aaaPath (thirdParty : Bool) : List String :=
  if thirdParty then ["nssaaf", "aaa-p", "aaa-s"] else ["nssaaf", "aaa-s"]

/-- TSC traffic pattern parameters may come from PSFP. -/
@[req "REQ-23501-6.2.32-001"]
def trafficPatternSources : List String := ["af", "psfp"]

/-- The NRF may adjust discovery from analytics, notifies subscribers of NF and
SCP changes, and is deployed per network with visited and home NRFs. -/
@[req "REQ-23501-6.2.6.1-001" "REQ-23501-6.2.6.1-002" "REQ-23501-6.2.6.1-003"
  "REQ-23501-6.2.6.1-004"]
inductive NrfRole where
  | visited
  | home
  | target
  deriving DecidableEq, Repr

@[req "REQ-23501-6.2.6.1-005" "REQ-23501-6.2.6.1-006"]
def nrfChain (roaming targetPlmn : Bool) : List NrfRole :=
  if roaming then (if targetPlmn then [.visited, .home, .target] else [.visited, .home]) else [.home]

/-- UDM logic over UDR data lets different UDMs serve the same user; the N3IWF
marks ECN for L4S. -/
@[req "REQ-23501-6.2.7-001"]
def udmStateless : Bool := true

@[req "REQ-23501-6.2.9-001"]
def markCe (l4sEnabled congested : Bool) : Bool := l4sEnabled && congested

end FiveGLean.TS23501.Operations
