# Waivers and abstractions: TS 23.502 clauses 4.3.2.1 and 4.3.2.2

Every requirement of clauses 4.3.2.1 and 4.3.2.2 (167 of 172) is linked with `@[req]` in
`FiveGLean/TS23502/PduEstablishment.lean`, except the following five cross-references and
RAN-internal details.

* **REQ-23502-4.3.2.2.1-072**: pure cross-reference pointing to TS 23.501 clause 5.7 for
  the definition of QoS profiles and QFIs; the N2 SM message carries `PduEstQosProfile`
  entries without duplicating TS 23.501 clause 5.7.
* **REQ-23502-4.3.2.2.1-078**: pure cross-reference pointing to TS 23.501 clause 5.33.2.1
  for how the NG-RAN uses the RSN and PDU Session Pair ID; the model forwards both fields in
  `PduEstN2SmInfo.redundancy`.
* **REQ-23502-4.3.2.2.1-109**: informative example illustrating NG-RAN RRC Connection
  Reconfiguration, a radio-layer procedure defined in TS 38.331 rather than TS 23.502.
* **REQ-23502-4.3.2.2.1-110**: NG-RAN Dual Connectivity split of QFIs between Master and
  Secondary RAN nodes, which is internal RAN behaviour defined in TS 37.340.
* **REQ-23502-4.3.2.2.2-015**: cross-reference stating that H-SMF response fields mirror
  step 11 of Figure 4.3.2.2.1-1, already formalized by `PduEstN1Accept` and `PduEstN2SmInfo`.
