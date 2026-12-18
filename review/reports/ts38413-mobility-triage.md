# TS 38.413 mobility (clause 8.4) review triage

- F1 accepted: UE context storage of the HANDOVER REQUEST IEs is node-internal; see Waivers.md.
- F2 accepted: optional contents of the Handover Request Acknowledge Transfer are environment supplied.
- F3 accepted: Direct Forwarding Path Availability lives in the opaque transparent container.
- F4 accepted: NPN Access Information is part of the opaque extra IE list on the target side.
- F5 fixed: with No PDU Session Indication the setup list is ignored (no ids, no failed entries).
- F6 fixed: a demoted session now carries a Handover Resource Allocation Unsuccessful Transfer with cause "no resources"; test updated.
- F7 partly fixed: the "supported" gate is removed (sentence has none); per-DRB count and failure behaviour accepted (see Waivers.md).
- F9 accepted: absence defaults of the Mobility Restriction List are node-internal.
- F10 accepted: MDT sub-condition filtering is node-internal.
- F13 accepted: RRC INACTIVE TRANSITION REPORT sending is node-internal; only the IE hand-off is modelled.
- F14 fixed: with PDU Session ID 0 the SMF directives are no longer produced (list ignored); IAB-MT check not modelled (accepted).
- F15 fixed: with no PDU session the rules on the PDU Session Resource Switched List do not fire.
- F16 accepted: no action on TNGRELOCoverall expiry in raw; cancellation is a modelling choice.
- F19 accepted: Path Switch Request Transfer contents are environment supplied.
