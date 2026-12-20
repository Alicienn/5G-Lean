# Waivers and abstractions: TS 29.244 clause 5.2.2 (URR handling)

Of the 142 normative sentences in TS 29.244 clause 5.2.2 and its sub-clauses,
137 are linked with `@[req]` in `Urr.lean` (96.5%). The remaining 5 sentences
are waived below with specific reasons:

* **REQ-29244-5.2.2.3.1-019**: States that Monitoring Time usage reports are sent soon after the occurrence of the Monitoring Time. This is a real-time scheduling and load-smoothing timing requirement that is not represented in the discrete state-transition model.
* **REQ-29244-5.2.2.3.1-058**: Describes the CP function optionally initiating a PFCP Session Modification procedure after receiving a Usage Report as a result of PCRF or OCS interaction defined in TS 23.214 clause 5.3, which is external to TS 29.244 UP function URR handling.
* **REQ-29244-5.2.2.3.1-059**: Lists modifying a URR as an illustrative example of the optional TS 23.214 clause 5.3 CP-side follow-up action waived under REQ-29244-5.2.2.3.1-058.
* **REQ-29244-5.2.2.3.1-060**: Lists creating or modifying a FAR as an illustrative example of the optional TS 23.214 clause 5.3 CP-side follow-up action waived under REQ-29244-5.2.2.3.1-058.
* **REQ-29244-5.2.2.3.1-061**: Lists modifying QER(s) as an illustrative example of the optional TS 23.214 clause 5.3 CP-side follow-up action waived under REQ-29244-5.2.2.3.1-058.
