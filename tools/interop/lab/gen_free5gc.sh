#!/bin/sh
# Writes the free5GC configurations of the interop lab into $1: the same PLMN,
# slice, addresses and SBI port as the Open5GS ones of gen_configs.sh.
set -eu
out="$1"
mkdir -p "$out/cert"
NRF=http://172.30.0.10:7777
head_() { # version
  printf 'info: {version: %s}\nlogger: {enable: true, level: info, reportCaller: false}\nconfiguration:\n' "$1"
}
sbi() { # address
  printf '  sbi: {scheme: http, registerIPv4: %s, bindingIPv4: %s, port: 7777}\n' "$1" "$1"
  printf '  nrfUri: %s\n  nrfCertPem: cert/nrf.pem\n' "$NRF"
}
db='{name: free5gc, url: mongodb://172.30.0.9:27017}'
{ head_ 1.0.2; cat <<A
  MongoDBName: free5gc
  MongoDBUrl: mongodb://172.30.0.9:27017
  sbi:
    scheme: http
    registerIPv4: 172.30.0.10
    bindingIPv4: 172.30.0.10
    port: 7777
    cert: {pem: cert/nrf.pem, key: cert/nrf.key}
    rootcert: {pem: cert/root.pem, key: cert/root.key}
    oauth: false
  DefaultPlmnId: {mcc: "999", mnc: "70"}
  serviceNameList: [nnrf-nfm, nnrf-disc]
A
} > "$out/nrf.yaml"
{ head_ 1.0.3; sbi 172.30.0.11; cat <<A
  serviceNameList: [nausf-auth]
  plmnSupportList: [{mcc: "999", mnc: "70"}]
  groupId: ausfGroup001
  eapAkaSupiImsiPrefix: false
A
} > "$out/ausf.yaml"
{ head_ 1.0.3; sbi 172.30.0.12; cat <<A
  serviceNameList: [nudm-sdm, nudm-uecm, nudm-ueau, nudm-ee, nudm-pp]
  SuciProfile:
    - ProtectionScheme: 1
      PrivateKey: c53c22208b61860b06c62e5406a7b330c2b577aa5558981510d128247d38bd1d
      PublicKey: 5a8d38864820197c3394b92613b20b91633cbd897119273bf8e4a6f4eec0a650
A
} > "$out/udm.yaml"
{ head_ 1.1.0; sbi 172.30.0.13; printf '  dbConnectorType: mongodb\n  mongodb: %s\n' "$db"; } > "$out/udr.yaml"
{ head_ 1.0.2; sbi 172.30.0.14; cat <<A
  pcfName: PCF
  timeFormat: 2019-01-02 15:04:05
  defaultBdtRefId: BdtPolicyId-
  serviceList:
    - serviceName: npcf-am-policy-control
    - serviceName: npcf-smpolicycontrol
      suppFeat: 3fff
    - serviceName: npcf-callback
  mongodb: $db
  locality: area1
A
} > "$out/pcf.yaml"
{ head_ 1.0.2; sbi 172.30.0.15; cat <<A
  nssfName: NSSF
  serviceNameList: [nnssf-nsselection, nnssf-nssaiavailability]
  supportedPlmnList: [{mcc: "999", mnc: "70"}]
  supportedNssaiInPlmnList:
    - plmnId: {mcc: "999", mnc: "70"}
      supportedSnssaiList: [{sst: 1}]
  nsiList:
    - snssai: {sst: 1}
      nsiInformationList: [{nrfId: $NRF/nnrf-nfm/v1/nf-instances, nsiId: 10}]
  amfSetList: []
  amfList: []
  taList:
    - tai: {plmnId: {mcc: "999", mnc: "70"}, tac: 1}
      accessType: 3GPP_ACCESS
      supportedSnssaiList: [{sst: 1}]
  mappingListFromPlmn: []
A
} > "$out/nssf.yaml"
{ head_ 1.0.9; sbi 172.30.0.20; cat <<A
  amfName: AMF
  ngapIpList: [172.30.0.20]
  ngapPort: 38412
  serviceNameList: [namf-comm, namf-evts, namf-mt, namf-loc, namf-oam]
  servedGuamiList: [{plmnId: {mcc: "999", mnc: "70"}, amfId: cafe00}]
  supportTaiList: [{plmnId: {mcc: "999", mnc: "70"}, tac: "000001"}]
  plmnSupportList: [{plmnId: {mcc: "999", mnc: "70"}, snssaiList: [{sst: 1}]}]
  supportDnnList: [internet]
  security:
    integrityOrder: [NIA2]
    cipheringOrder: [NEA2]
  networkName: {full: free5GC, short: free}
  t3502Value: 720
  t3512Value: 540
  non3gppDeregTimerValue: 3240
  t3513: {enable: true, expireTime: 6s, maxRetryTimes: 4}
  t3522: {enable: true, expireTime: 6s, maxRetryTimes: 4}
  t3550: {enable: true, expireTime: 6s, maxRetryTimes: 4}
  t3555: {enable: true, expireTime: 6s, maxRetryTimes: 4}
  t3560: {enable: true, expireTime: 6s, maxRetryTimes: 4}
  t3565: {enable: true, expireTime: 6s, maxRetryTimes: 4}
  t3570: {enable: true, expireTime: 6s, maxRetryTimes: 4}
  locality: area1
  sctp: {numOstreams: 3, maxInstreams: 5, maxAttempts: 2, maxInitTimeout: 2}
  defaultUECtxReq: false
A
} > "$out/amf.yaml"
{ head_ 1.0.7; sbi 172.30.0.21; cat <<A
  smfName: SMF
  serviceNameList: [nsmf-pdusession, nsmf-event-exposure, nsmf-oam]
  snssaiInfos:
    - sNssai: {sst: 1}
      dnnInfos: [{dnn: internet, dns: {ipv4: 8.8.8.8}}]
  plmnList: [{mcc: "999", mnc: "70"}]
  locality: area1
  pfcp: {nodeID: 172.30.0.21, listenAddr: 172.30.0.21, externalAddr: 172.30.0.21}
  userplaneInformation:
    upNodes:
      gNB1: {type: AN}
      UPF:
        type: UPF
        nodeID: 172.30.0.22
        addr: 172.30.0.22
        sNssaiUpfInfos:
          - sNssai: {sst: 1}
            dnnUpfInfoList: [{dnn: internet, pools: [{cidr: 10.45.0.0/16}]}]
        interfaces:
          - {interfaceType: N3, endpoints: [172.30.0.22], networkInstances: [internet]}
    links: [{A: gNB1, B: UPF}]
  t3591: {enable: true, expireTime: 16s, maxRetryTimes: 3}
  t3592: {enable: true, expireTime: 16s, maxRetryTimes: 3}
  urrPeriod: 10
  urrThreshold: 1000
  requestedUnit: 1000
A
} > "$out/smf.yaml"
printf 'info: {version: 1.0.7}\nueRoutingInfo: {}\n' > "$out/uerouting.yaml"
{ head_ 1.0.3; cat <<A
  mongodb: $db
  nrfUri: $NRF
  nrfCertPem: cert/nrf.pem
  webServer: {scheme: http, ipv4Address: 0.0.0.0, port: 5000}
  billingServer: {enable: true, hostIPv4: 172.30.0.17, listenPort: 2121, port: 2122, portRange: {start: 2123, end: 2130}, basePath: /tmp/webconsole, cert: {pem: cert/nrf.pem, key: cert/nrf.key}}
A
} > "$out/webui.yaml"
# The UPF of build_free5gc.sh, without a forwarder (see there). This replaces the
# Open5GS upf.yaml of gen_configs.sh.
cat > "$out/upf.yaml" <<A
version: 1.0.3
pfcp: {addr: 172.30.0.22, nodeID: 172.30.0.22, retransTimeout: 1s, maxRetrans: 3}
gtpu:
  forwarder: none
  ifList: [{addr: 172.30.0.22, type: N3}]
dnnList: [{dnn: internet, cidr: 10.45.0.0/16}]
logger: {enable: true, level: info, reportCaller: false}
A
for name in nrf root; do
  openssl req -x509 -newkey rsa:2048 -nodes -days 30 -subj "/CN=free5gc-lab" \
    -keyout "$out/cert/$name.key" -out "$out/cert/$name.pem" 2>/dev/null
done
