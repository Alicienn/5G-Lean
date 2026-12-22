# Waivers and abstractions: TS 29.518 clauses 5.6 to 5.8

Every requirement of clauses 5.6 (Namf_MBSBroadcast), 5.7 (Namf_MBSCommunication)
and 5.8 (Namf_AIoT) is linked with `@[req]` in `MbsBroadcast.lean`, `MbsComm.lean`
and `Aiot.lean`. No requirement ID is waived.

## Modelling abstractions

* **NG-RAN.** NGAP procedures (TS 38.413) are events received by the AMF; N2
  containers are opaque strings tagged with their kind.
* **Error statuses.** The statuses 403 (duplicate context) and 404 (unknown
  context) are the ones chosen by the model; the per-operation cause tables are
  defined by the API clauses 6.5 to 6.7.
