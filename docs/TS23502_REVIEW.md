# TS 23.502: review of the models against the specification

A procedure is *read in full* when the whole text of its clause was compared with the model
that implements it. This is a review of behaviour by reading; it is separate from the link
validation registry (`docs/VALIDATION.md`), which judges `@[req]` links one by one.

The links of `DeregConfig`, `NwServiceRequest` and `PduModification` written by others have been
audited in the registry. The audit of the last two found two more wrong rules, now fixed: the
indication that the SMF need not re-trigger belongs to the rejection of an unreachable UE, not to
blocked paging; and the non-3GPP delay budget is added to the dynamic CN PDB, not subtracted
(TS 23.501 clause 5.44.3.4). Redundant transmission can now also be stopped on NWDAF analytics.

## Read in full (2026-12-23)

| Clause | Procedure | Module | Result |
|---|---|---|---|
| 4.2.2.3 | Deregistration (UE and network initiated) | `DeregConfig` | Fixed: a CM-IDLE UE was paged and deregistered without ever receiving the request; the UDM was not acknowledged when an emergency session blocked deregistration. |
| 4.2.3.2 | UE triggered service request | `UeServiceRequest` | Fixed: the answer to a paging was rejected while the Service Gap timer ran or in a Non-Allowed Area (TS 23.501 clause 5.3.4.1.1); a rejected, or with a Reject Paging Indication absent, Paging Restriction Information did not remove the stored one. |
| 4.2.3.3 | Network triggered service request | `NwServiceRequest` | Fixed: the Non-Allowed Area rejection was missing; a UE with a running back-off timer and no non-3GPP access ignored paging. |
| 4.2.4 | UE configuration update | `DeregConfig` | Fixed: command sent to a CM-IDLE UE; sessions of a slice no longer allowed were kept; the AMF never accepted PDU sessions again after a required registration; the UE never started that registration on entering CM-IDLE. |
| 4.2.6 | AN release | `DeregConfig` | Fixed: the optional deregistration only sent a message and kept the UE registered (also with an emergency session); secondary RAT usage data was dropped by the composed run. |
| 4.2.2.2.1, 4.2.2.2.4 | Registration introduction, onboarding in an SNPN | `RegistrationMisc` | No contradiction found. |
| 4.2.2.2.2 | General registration | `Registration` | Fixed: the AMF ignored a Release Request indication; it released the signalling connection although the UE asked for PDU Sessions to be activated or the registration started in CM-CONNECTED. |
| 4.2.2.2.3 | Registration with AMF re-allocation | `RegistrationMisc` | Fixed: a CM-CONNECTED UE could be re-allocated via the (R)AN. |
| 4.3.2.2.2 | PDU session establishment, home routed | `PduEstablishment` | Fixed: an always-on session required by the H-SMF without a UE request was never granted by the V-SMF. |
| 4.3.2.2.3, 4.3.2.2.4 | SMF selection | `PduEstablishment` | No contradiction found. |
| 4.3.2.3 | Secondary authentication by a DN-AAA server | `SecondaryAuth` | No contradiction found. |
| 4.11, 4.11.0, 4.11.0a | Interworking with EPC, changes to EPS procedures, URSP delivery in EPS | `EpsGeneral` | Fixed: the PDU Session ID created by the SMF+PGW-C for a UE without 5GC NAS could fall in the range a UE creates. Not modelled: termination of the UE Policy Association in EPS. |
| 4.11.1.2.1 | 5GS to EPS handover over N26 | `EpsN26Handover` | No contradiction found. The module is a set of separate rules: the UE deletion of the sessions and QoS rules without an EPS bearer (step 11) is not modelled. |
| 4.11.1.1, 4.11.1.2.2, 4.11.1.2.3 | Interworking principles, EPS to 5GS handover over N26, handover cancel | `EpsN26Handover` | Fixed: a downlink only bearer gets the filter that blocks uplink even when it has downlink filters; EBI allocation with UP integrity Required needs UE and AMF support. Not modelled: release of a session rejected by the target for UP security, all QoS flows of one EPS bearer having to accept indirect forwarding. |
| 4.11.1.3.1, 4.11.1.3.2, 4.11.1.3.2A, 4.11.1.6 | 5GS to EPS idle mode mobility over N26 | `EpsN26Idle` | No contradiction found. Separate rules: a bearer whose QoS flows are all marked deleted is still returned (step 5c, not modelled). |
| 4.11.2 | Interworking with EPS without N26 | `EpsWithoutN26` | No contradiction found. Separate rules: the AMF treating a mobility registration from EPC as an initial one, and the rejection of a handover of a LADN session, are not modelled. |
| 4.11.3, 4.11.3a, 4.11.4, 4.11.5, 4.11.6 | Handover with non-3GPP access, impacts on 5GC procedures, event exposure | `EpsWithoutN26` | Fixed: without S6b the N10 interface is used outside local breakout roaming, whatever the HSS+UDM feature support. Separate rules, many clauses modelled only in part. |
| 4.11.1.3.3 to 4.11.1.3.4, 4.11.1.4, 4.11.1.5 | EPS to 5GS idle mode mobility, EBI allocation, impacts on EPS procedures | `EpsN26Idle` | Fixed: a successful EBI assignment in home routed roaming prepares the CN tunnel, the model said it never did. Not modelled: rejection of a PDN connection without session continuity, the choice between two SMFs for one DNN, ARP pre-emption vulnerability. |
| 4.12.1 to 4.12.7 | Untrusted non-3GPP access | `Non3gppAccess` | Fixed: the default Child SA of a PDU Session was deleted when it lost its last QoS flow. The module is a set of separate rules. |
| 4.12.8, 4.12a, 4.12b | Change of AMF after non-3GPP registration, trusted non-3GPP access, devices behind a TWIF | `TrustedAccess` | No contradiction found. The module is a set of separate rules. |
| 4.3.2.2.1 | PDU session establishment, non-roaming and local breakout | `PduEstablishment` | Fixed: the (R)AN set up no resources when a "Preferred" user plane security policy could not be fulfilled; a failed establishment unsubscribed the session management data even with another session on the same DNN and S-NSSAI. |
| 4.3.2.4 | L2TP | `SecondaryAuth` | No contradiction found. |
| 4.3.3.2 | PDU session modification, non-roaming | `PduModification` | Fixed: a QoS flow whose modification the (R)AN rejected was removed; it keeps its previous configuration (TS 38.413 clause 8.2.3.2). |
| 4.3.3.3 | PDU session modification, home routed | `PduModification` | No contradiction found (one rule not modelled, see below). |
| 4.3.4.2, 4.3.4.3 | PDU session release, non-roaming and home routed | `PduRelease` | Fixed: the skip indicator depended on a free input, while the SMF always includes it except to change an SSC mode 2 anchor; the AMF could release the SM context alone only on a status mismatch. |
| 4.4 | N4 procedures | `N4Procedures` | No contradiction found (one rule not modelled, see below). |
| 4.9.1.2 | Xn based handover | `Handover` | No contradiction found. The module is a set of separate rules, not a state machine (see below). |
| 4.9.1.3.1 to 4.9.1.3.3 | N2 based handover | `Handover` | No contradiction found. Same limit: separate rules; the composed run is in `FiveGLean/E2E`. |
| 4.16.1 to 4.16.6 | AM and SM policy association procedures | `PolicyAssociation` | Fixed: the PCF unsubscribes from the CHF when the AM association ends; in roaming it neither alters counter reporting nor subscribes to analytics at an AM modification. Not modelled: usage deduction in the UDR, counter changes at an AMF relocation. |
| 4.16.7 to 4.16.16 | Background data transfer, spending limits, UE policy associations, application triggered policy, PDTQ, URSP enforcement reports | `PolicyServices` | Fixed: the latest activated pending policy counter status applies, whatever the order of the list. Separate rules: invalidation and removal of a BDT policy the AF does not replace are not modelled. |
| 4.15 | Network capability exposure | `EventExposure`, `AfRequests`, `ParameterProvisioning`, `TimeSyncExposure`, `UpfExposure`, `UeIdExposure`, `MemberUeSelection` | Fixed: a TSCTSF discovered from the NRF can be used; an AM influence policy without application or SM dependency is decided at once; a multi member request is sent when monitoring is not asked; the UPF ignores the termination indication for any UE; time synchronization stays active in the coverage area whatever the clock quality, and the adjusted area presence follows the Registration Area; the sponsoring status of a chargeable party request is kept. The parameter tables were not compared field by field. Not modelled: unsubscription at the maximum number of reports, removal of the UEs without resources in a multi member session. |
| 5 | Network function services | `AmfServices`, `SmfServices`, `UdmServices`, `NefServices`, `NrfServices`, `PolicyServices`, `OtherServices` | No contradiction found in what is modelled: the catalogue items were matched by script against the text of their clauses (mismatches in wording checked by hand), and each executable rule was read beside its linked sentence. `ServiceParameters` lists the input and output parameter names of the 342 service operations, required, optional or conditional; it is a catalogue without requirement links. The names are generated from the specification, with hand-written lists for the irregular lines (`tools/ts23502_service_parameters.txt`). A script checks against the docx that every listed name occurs in its line and that no input or output line is empty; it cannot show that no name is missing, so completeness of the irregular lines is not claimed. |

## Not read in this review

Modules not named above. Some were
covered by earlier audits; this document makes no claim about them.

## Known gaps in the procedures read

These rules of the specification are not modelled. No behaviour of the model contradicts them
as far as the review saw, but no theorem speaks about them.

- 4.2.2.3.3: failure of the paging that precedes a network initiated deregistration (the
  model keeps the request pending).
- 4.2.3.3 step 3b: rejection of a second request while a paging is in progress; the stored
  indication that the SMF was told the UE is unreachable.
- 4.2.4.2: the AMF choosing to wait, instead of paging, for a UE that is CM-IDLE over 3GPP.
- 4.2.6 step 1: keeping the connection when the AMF expects mobile terminated traffic.
- 4.9.1.2.2 step 2: release of a PDU session rejected for a "Required" user plane security
  policy; LADN presence handling.
- 4.3.4.2 step 1c: the composed release run builds an N1 command also for a release the AMF
  starts without SM signalling.
- 4.3.4.2 step 5: the composed run never starts the UE slice deregistration inactivity timer.
- 4.3.4.3 step 1d: in the home routed run a (R)AN indication always releases the session; the
  choice to keep it with the user plane deactivated is not there.
- 4.2.3.2 step 5b: the choices of the SMF on an intermediate UPF and the re-establishment of
  the PDU session are not part of the composed service request.
- 4.3.2.2.1 step 2: rejection of a move between accesses when the SMF belongs to another PLMN
  than the AMF and the HPLMN.
- 4.3.2.2.1 step 14: the update of the UE QoS rules after the (R)AN rejected QoS flows.
- 4.3.3.3 step 3: the H-SMF changing a PDU session to always-on without a UE request, and the
  V-SMF decision on it.
- 4.4.3.5: the removal of PFDs from the UPF and the push of updated ones; only the provision of
  missing PFDs is modelled.
- 4.15.6.10: a route selection precedence with spatial validity that does not match the UE falls
  back to the default precedence; the text can also be read as the parameter set not applying.
