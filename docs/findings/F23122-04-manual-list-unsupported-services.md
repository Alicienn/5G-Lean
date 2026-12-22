# F23122-04: PLMNs with unsupported services are both listed and not considered

* **Spec:** TS 23.122 V19.7.0 (Rel-19), clause 4.4.3.1.2 and clause 4.4.3.1.1 j), k), l).
* **Kind:** contradiction.
* **Severity:** low.

## What the clause says

Clause 4.4.3.1.2 first says that the MS indicates the available PLMNs, and that this
"includes PLMNs in" several lists, among them "PLMNs which only offer services not
supported by the MS". It then says that "PLMNs meeting the criteria above are presented"
in the order i) to v-0, and that "In i to v-0, requirements j), k) and l) in clause
4.4.3.1.1 apply".

Requirements j), k) and l) say that the MS "shall not consider" PLMNs (or PLMN and access
technology combinations) which do not advertise support for the only service the MS can
use (EMM-REGISTERED without PDN connection, control plane CIoT optimizations, eCall over
IMS). Items i) to v-0 are the only places where a PLMN can be presented, so such a PLMN
has to be indicated and cannot be presented.

## Model choice

`SelContext.presentable` applies j), k) and l), so these PLMNs are not in
`SelContext.manualList`.

## Suggested resolution

Say either that the manual list ignores j), k) and l), with the missing service indicated
to the user, or remove "PLMNs which only offer services not supported by the MS" from the
first list.
