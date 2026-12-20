# Waivers and abstractions: TS 29.244 clauses 6.2.2, 6.2.3, 6.2.4, and 6.2.5

One hundred and ten of the one hundred and seventeen normative sentences of TS 29.244 clauses 6.2.2, 6.2.3, 6.2.4, and 6.2.5 are linked with `@[req]` in `NodeProc.lean`. The remaining seven requirements are non-functional performance, implementation-internal calculation, real-time propagation delay, or network-wide deployment recommendations outside the computable protocol state machine and are waived below:

* **REQ-29244-6.2.3.2-002**: Load Control Information calculation is explicitly implementation dependent, and the non-significant additional load bound is a non-functional performance requirement outside the state machine model.
* **REQ-29244-6.2.3.3.2.2-002**: Choosing which internal resource metrics (CPU, memory, session capacity) feed the Load Metric is an implementation-internal calculation; the model treats the resulting percentage as an input in `[0, 100]`.
* **REQ-29244-6.2.3.3.3-001**: Propagating updated Load Control Information within an acceptable real-time delay is a deployment/timing SLA rather than a discrete message-transition invariant.
* **REQ-29244-6.2.4.2-002**: Overload Control Information calculation is explicitly implementation dependent, and the non-significant additional load bound is a non-functional performance requirement outside the state machine model.
* **REQ-29244-6.2.4.2-003**: Avoiding severe impact of Overload Control Information calculation on UP function resource utilization is a non-functional performance requirement outside the state machine model.
* **REQ-29244-6.2.4.3.3-001**: Propagating updated Overload Control Information within an acceptable real-time delay is a deployment/timing SLA rather than a discrete message-transition invariant.
* **REQ-29244-6.2.4.5.2-009**: Homogeneous deployment of header message priority across CP and UP functions in a network is an operational deployment recommendation rather than a single-node protocol rule.
