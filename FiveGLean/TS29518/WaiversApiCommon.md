# Waivers and abstractions: conventions common to the Namf APIs (TS 29.518 clause 6)

`ApiCommon.lean` formalizes once the rules that every Namf API repeats.

## Modelling abstractions

* **External specifications.** HTTP/2, OpenAPI, JSON, RFC 6902, RFC 9457 and
  OAuth2 are represented by the facts the AMF depends on (version, content type,
  token scope), not by their own semantics.
* **Feature obligations.** A sentence of the form "a party supporting feature X
  shall support procedure Y" is an implication between the feature bit and a
  boolean capability. The procedure Y itself is not formalized by this
  declaration.
* **Error tables.** The API specific causes are transcribed from the clause 6.x.7.3
  tables; common causes come from `FiveGLean.TS29500.serverErrorTable`.
