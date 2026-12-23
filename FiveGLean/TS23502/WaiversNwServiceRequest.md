# Waivers and abstractions: TS 23.502 clause 4.2.3.3

Every requirement of the clause is linked with `@[req]` except the following ones.

* **REQ-23502-4.2.3.3-001**: the replacement of the SMF and UPF by another triggering NF is a naming rule of the figure; the model of the AMF decision is independent of the requesting NF.
* **REQ-23502-4.2.3.3-034**: paging strategies configured in the (R)AN for RRC_INACTIVE are internal to the NG-RAN, outside the core network model.
* **REQ-23502-4.2.3.3-035**: prioritisation of paging by the (R)AN is internal to the NG-RAN; the AMF only supplies the priority (`NgapPaging.priority`).
* **REQ-23502-4.2.3.3-039**: the LP-WUS Disabled indication is an optional RAN hint defined in TS 23.501 clause 5.4.12a.1 and is not modelled.
* **REQ-23502-4.2.3.3-044**: introductory sentence of the paging optimisations; the means are formalized by the requirements that follow it.
* **REQ-23502-4.2.3.3-048**: use of the paging attempt count by the (R)AN is RAN behaviour; the AMF side (same count for all nodes) is modelled.
* **REQ-23502-4.2.3.3-055**: the NG-RAN choice of paging cells from the PLMN and CAG information is internal to the NG-RAN (TS 38.413).
* **REQ-23502-4.2.3.3-067**: a Multi-USIM UE implementation constraint that may prevent the Service Request; only the availability flag `threeGppAvailable` of `ueOnIndication` abstracts it.
* **REQ-23502-4.2.3.3-010**: not formalized; the notification to the UPF to discard data or stop Data Notifications for a LADN PDU Session depends on TS 23.501 clause 5.6.5.
