# Waivers and abstractions: TS 23.502 clause 4.2.3.2

Requirements not linked with `@[req]` are listed one per bullet with the reason. The model covers the AMF/UE decisions and the content of the N2 Request and the Nsmf requests; the internals of the RAN, the UPF and the PCF are outside it.

* REQ-23502-4.2.3.2-030: optional NCR-MT authorization information in the UE Context is an opaque UE context attribute; it does not influence the procedure.
* REQ-23502-4.2.3.2-032: how the RAN uses the recommended list to allocate the RAN Notification Area is RAN behaviour (the inclusion by the AMF is linked, REQ-23502-4.2.3.2-031).
* REQ-23502-4.2.3.2-041: optional immediate sending of the MO Exception Data Counter is an SMF/AMF counter report with no state in this model.
* REQ-23502-4.2.3.2-044: optional SMF instruction to the UPF to discard downlink data and stop Data Notifications (N4 behaviour, TS 29.244).
* REQ-23502-4.2.3.2-045: optional change of the CN Tunnel Info of the PSA UPF (N4 and UPF selection, outside this procedure model).
* REQ-23502-4.2.3.2-046: optional second tunnel endpoint for buffered downlink data with a new I-UPF (N4 behaviour).
* REQ-23502-4.2.3.2-047: optional UPF buffering of downlink data received from the PSA UPF (user plane behaviour).
* REQ-23502-4.2.3.2-048: optional second tunnel endpoint when the I-UPF is removed (N4 behaviour).
* REQ-23502-4.2.3.2-049: optional PSA UPF buffering of downlink data from N6 (user plane behaviour).
* REQ-23502-4.2.3.2-065: how the NG-RAN uses the recommended list for the RAN Notification Area (RAN behaviour).
* REQ-23502-4.2.3.2-067: NG-RAN retrieval of the UE Radio Capability ID mapping with a non-UE associated NGAP procedure (TS 38.413).
* REQ-23502-4.2.3.2-068: optional Core Network Assistance Information is an opaque parameter of the N2 Request.
* REQ-23502-4.2.3.2-069: meaning of the Extended Connected Time value for the RAN (RAN behaviour; the AMF side is linked, REQ-23502-4.2.3.2-070).
* REQ-23502-4.2.3.2-071: the RAN keeping the UE in RRC_CONNECTED for the Extended Connected Time is RAN behaviour.
* REQ-23502-4.2.3.2-072: establishment of the AS security context is RRC behaviour (TS 38.331, TS 36.331).
* REQ-23502-4.2.3.2-073: the content of the N2 response (AN Tunnel Info) is an NGAP message detail.
* REQ-23502-4.2.3.2-074: optional separate N2 response messages are NGAP behaviour; the AMF forwarding is linked, REQ-23502-4.2.3.2-075.
* REQ-23502-4.2.3.2-079: optional PCF policy updates are not modelled (Npcf service).
* REQ-23502-4.2.3.2-081: optional N4 Session Modification after updated PCC rules is N4 behaviour.
