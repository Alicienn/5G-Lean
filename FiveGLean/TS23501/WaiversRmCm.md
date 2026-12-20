# Waivers and abstractions: TS 23.501 RM and CM

Every requirement of clauses 5.3.2 and 5.3.3 is now linked to a declaration in
`RmCm.lean`, `RmCmRegistration.lean` or `RmCmConnection.lean`. No requirement is waived.
The following abstractions apply.

* The state transition functions are total and deterministic. The AMF deregistration
  invariant is explicitly proved.
* Optional behavior ("may", local configuration, UE or network preference) is modelled as an
  explicit input or policy value, so that every allowed choice is a value of the model.
* References to procedures of other specifications (Service Request, AN Release, NAS
  signalling recovery, location reporting) are modelled as actions, not as the full
  procedure.
* RAT type determination takes already parsed hints; it does not decode N2 messages.
* DRX and eDRX cycles are expressed in milliseconds; the threshold is 10.24 s.
