# Waivers and abstractions: TS 38.410

All ten requirements are linked with `@[req]`, none is waived; the table says how each is formalized, since several are `may` statements about the architecture.

| Requirement | Formalization |
|---|---|
| REQ-38410-4.1-001 (several NG access points) | `NgNode` is a list of any length; `conforms_append`. |
| REQ-38410-4.1-002 (each access point independently fulfils the NG specifications) | `NgNode.conforms` is the conjunction over access points (`conforms_cons`), each one checked with the TS 38.411 layer 1 check (`l1Ok`), the TS 38.412 and TS 38.414 checkers (`ngcOk`, `nguOk`) and the TS 38.413 AP ID table consistency (`apTableOk`); `AccessPoint.conforms_iff`. The NGAP message-level behaviour (TS 38.413 receivers) and the TS 38.415 frames are separate trace-based models and are not part of this static predicate. |
| REQ-38410-4.1-003, 4.1-004 (multiple NG-C and NG-U logical interfaces) | `AccessPoint` has lists of NG-C and NG-U interfaces; `conforms_more_interfaces`. The selection of the NG-C interface by the NAS node selection function is `selectAmf`; the selection of the NG-U interface is done in the 5GC and signalled in NGAP (see TS 38.414, `Session`). |
| REQ-38410-5.7-001 (other information may be used to determine the AMF) | `selectAmf` with a policy parameter `SelectPolicy`: a valid temporary identifier decides; otherwise the policy on other information (slicing, onboarding indication) decides. The `may` is the freedom of `byOther`. The country-serving rule and the NR Femto GW sentence of clause 5.7 have no requirement ID and are not modelled. |
| REQ-38410-5.9-001, 6.2-001, 6.20-001, 6.20-002 (`may` capabilities) | These describe NGAP procedures (PWS Failure Indication, RRC Inactive Transition Report, Connection Establishment Indication, UE Radio Capability Info Indication). Their behaviour is in the TS 38.413 models; here the theorems `pws_failure_class2`, `rrc_state_report_class2`, `radio_capability_procs_class2`, `report_procs_listed` check that they exist as class 2 procedures, so none is forced. The rule that a missing UE Radio Capability "may trigger" a request to the UE is a node choice and is not constrained. |
| REQ-38410-8.1-001 (TS 38.411 specifies the physical layer technologies that may be used) | `layer1_technology_free`: the layer 1 technique is a free parameter (`FiveGLean/TS38411/Layer1.lean`). |

## Contested reading as a configuration parameter

REQ-38410-6.20-002 (a missing UE Radio Capability "may trigger" a request to the UE): the
parameter `RadioCapReading` selects `optional` (default: any behaviour of the NG-RAN node is
acceptable) or `triggers` (a missing capability must be followed by a request). Both are
implemented by `radioCapBehaviourOk`; `radioCap_readings` relates them (AMB-6505).
