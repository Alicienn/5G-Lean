# Waivers and abstractions: TS 29.509 (AUSF services)

All 316 requirements of TS 29.509 are linked with `@[req]`; none is waived. Many links
are of a structural kind (resource tables, data types), and the following are abstractions.

* **External formats.** EAP packets (RFC 3748, RFC 5216, RFC 9048), the parsing of RES,
  the TLS handshake, KNR_ProSe and CP-PRUK derivations, the SOR header, the steering
  list and the UPU data (TS 24.501) are parameters of the model.
* **Peers.** The UDM and PAnF are represented by their answers, passed as arguments.
  The requests sent to the UDM are returned as `UdmRequest` values.
* **HTTP, OpenAPI, OAuth2.** Represented by the facts the AUSF depends on (version,
  content type, token, status code), not by their own semantics.
* **Feature obligations** are implications between a feature bit and a capability.
* **Request content.** The models do not reject a malformed request with 400; the
  `Ok` predicates (`infoOk`, `proSeInfoOk`, `sorInfoOk`, `upuInfoOk`) state what a
  well formed one is.
* **FN-RG.** The AUSF returns success only if the UDM says authentication is not
  required and the W-AGF authenticated the FN-RG; TS 29.509 does not say what happens
  otherwise, the model answers 403 `AUTHENTICATION_REJECTED`.
