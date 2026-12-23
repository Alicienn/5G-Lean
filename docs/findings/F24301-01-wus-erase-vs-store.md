# F24301-01: WUS assistance, "store" and "erase" both apply

**Kind:** contradiction. **Severity:** low. **Spec:** TS 24.301, clause 5.5.3.2.4
(version pinned in `specs/specs.lock`).

## What the clause says

* If the UE supports WUS assistance and the MME supports and accepts it, "the MME
  shall determine the negotiated UE paging probability information for the UE,
  store it in the EMM context of the UE" and, outside an emergency attach, include
  it in the TRACKING AREA UPDATE ACCEPT and assign a new GUTI
  (REQ-24301-5.5.3.2.4-016).
* "If the UE has not included Requested WUS assistance information IE [...] and the
  MME has stored a negotiated UE paging probability information for that UE, the
  MME shall erase the negotiated UE paging probability information and assign a
  new GUTI" (REQ-24301-5.5.3.2.4-018).

Including the Requested WUS assistance information IE is optional for a UE that
supports WUS assistance (clause 5.5.3.2.2 says "may include"; clause 5.3.21 also
forbids it in some cases).

## Consequence

A UE that supports WUS assistance, omits the Requested IE and has a stored value
meets the conditions of both sentences: the MME must store a negotiated value and
must erase it.

## Model

`wusAssistanceOutcome` in `FiveGLean/TS24301/TauAcceptMme.lean` gives priority to
the erase rule, whose condition is the more specific one. This is a reading, not
something the specification states.

## Suggested resolution

Start the first sentence with "and the UE has included the Requested WUS
assistance information IE or no value is stored", or say that the erase rule is
an exception to it.
