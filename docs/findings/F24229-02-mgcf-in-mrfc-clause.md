# F24229-02: the MRFC clause assigns a priority rule to the MGCF

* **Spec:** TS 24.229 V19.7.0 (Rel-19), clause 5.8.1.
* **Kind:** editorial (wrong functional entity).
* **Severity:** low.

## What the clause says

Clause 5.8 defines the procedures of the MRFC. In clause 5.8.1: "If priority is supported, the
MGCF shall adjust the priority treatment of transactions or dialogs according to the most
recently received authorized Resource-Priority header field or backwards indication value."

The same rule is stated for the MGCF in its own clause.

## Model choice

The sentence is not used to link any MRFC behaviour.

## Suggested resolution

Replace "MGCF" by "MRFC".
