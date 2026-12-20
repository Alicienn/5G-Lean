# Waivers and abstractions: TS 29.510 clauses 5.4 and 5.5

48 of the 50 requirements of clauses 5.4 and 5.5 are linked with `@[req]` in
`FiveGLean/TS29510/AccessToken.lean`; the 2 below are waived.

## Waived requirements

Each waived ID sits outside the scope of an application-layer, computable NRF
model (one ID per bullet):

* **REQ-29510-5.4.2.2.1-004**: TLS mutual authentication between the NF Service
  Consumer and the NRF when the PLMN uses transport-layer protection belongs to
  the transport handshake specified in TS 33.501 clause 13.3.1; the model
  receives the authentication outcome via `AuthContext.transportAuthenticated`.
* **REQ-29510-5.4.2.2.1-005**: falling back to NDS or physical security when
  transport-layer protection is absent is specified in TS 33.501 clause 13.3.1
  and lies outside an application-layer NRF state machine; its outcome is
  likewise supplied through `AuthContext.transportAuthenticated`.

## Abstractions

* **HTTP and form/JSON encoding.** Token, Retrieve Key, and Bootstrapping
  messages are typed Lean records (`AccessTokenReq`, `AccessTokenRsp`,
  `AccessTokenErr`, `RetrieveKeyReq`, `RetrieveKeyRsp`, `BootstrappingInfo`)
  reusing `HttpMethod`, `statusClassOf`, `StatusClass`, and `ProblemDetails`
  from `FiveGLean/TS29500/StatusCodes.lean`. `x-www-form-urlencoded` and JSON
  wire codecs are abstracted to structured fields and `encodeClaimsJson`.
* **Reused NRF profile and routing types.** `NrfTokenState` wraps `NrfState`
  from `FiveGLean/TS29510/Management.lean`; authorization allowlists
  (`allowedNfTypes`, `allowedNfDomains`, `allowedPlmns`) are read from
  `NfProfile.other`. `PlmnId` and `NextHopSource` are reused from
  `FiveGLean/TS29510/Discovery.lean`.
* **JWT/JWS signing and compact serialization.** `buildSignedToken` takes a
  pluggable signing function `sign : JwsAlg → String → String` (defaulting to
  `placeholderSign` for executable tests) rather than performing RSA/ECDSA/HMAC
  cryptography inside the NRF model. `jwsCompactSerialize` produces the
  three-segment dot-separated compact representation without base64url encoding.
* **Client certificate verification.** PKI certificate parsing (TS 33.310) is
  abstracted to `AuthContext.certNfType` and `AuthContext.certNfInstanceId`;
  `verifyClientCert` enforces equality against the request attributes and
  `decideTokenRequest` rejects mismatches with `400 invalid_client`.
* **Multi-NRF hops.** Forwarding (`executeForwardFlow`) and redirection
  (`executeRedirectFlow`) evaluate NRF-1, NRF-2, and NRF-3 sequentially as pure
  functions without modelling network sockets or arbitrary multi-tier loops.
* **Key material representation.** Raw public keys, X.509 certificates, and CMS
  certificate chains are represented as tagged strings in `KeyMaterial`.
