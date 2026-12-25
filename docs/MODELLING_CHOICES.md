# Modelling choices

Explanations of the rows of [FROM_MEMORY.md](FROM_MEMORY.md) whose check status is `choice`: the
specification leaves the point open, or its source document was not obtained. Each entry gives what
the specification says, the alternative that was not taken and what could differ because of it.

## 38.305 round trip time

* Specification: TS 38.305 8.10 says the LMF determines the RTT from the two Rx-Tx time differences without giving the formula.
* Alternative not taken: A combination with calibration or turnaround corrections.
* Possible effect: Positioning results only: the modelled RTT can differ from an implementation by the omitted corrections.

## 38.305 height from pressure

* Specification: No conversion from pressure to height is given.
* Alternative not taken: The barometric formula of the standard atmosphere.
* Possible effect: Heights are only approximate; no protocol behaviour depends on the value.

## 29.565 PTP port states

* Specification: TS 29.565 names Leader, Follower and Passive.
* Alternative not taken: Listing only the three named states.
* Possible effect: If IEEE 1588 names differ, a peer could send a state the model refuses or never produces. IEEE 1588 was not obtained.

## 37.355 factor K

* Specification: `normInv` is used but not defined.
* Alternative not taken: A signed quantile, or a one sided allocation.
* Possible effect: Integrity bounds would differ in sign or by a constant factor.

## 37.355 neighbour slot

* Specification: No formula is given for the neighbour slot.
* Alternative not taken: A modulus that depends on the numerology.
* Possible effect: The computed slot would be wrong for a frame with another number of slots.

## 37.213 random draw

* Specification: A uniform draw in a range.
* Alternative not taken: A probabilistic model of the draw.
* Possible effect: Theorems hold for every draw, but say nothing about collision probabilities.

## 38.413 capacity formulas

* Specification: "Linear relation" and "linear scale", without a formula.
* Alternative not taken: Another linear scale with a different origin or rounding.
* Possible effect: Two nodes following different scales would compare capacities differently; no message is rejected.

## 29.503 method for N5GC devices

* Specification: An EAP based method is required (TS 33.501 annex O).
* Alternative not taken: Selecting EAP-AKA'.
* Possible effect: A deployment expecting EAP-AKA' for these devices gets EAP-TLS when 5G AKA or nothing is provisioned.

## 29.501 host syntax

* Specification: No FQDN or IP syntax is defined.
* Alternative not taken: The full grammar of RFC 3986 and RFC 1123.
* Possible effect: Unusual but valid host names or IPv6 literals may be classified wrongly.

## 29.501 naming rules

* Specification: Naming rules are given by examples.
* Alternative not taken: A linguistic dictionary inside the model. The caller gives the words of a camel case name and says which names are nouns, plurals or verbs.
* Possible effect: A wrong word split or dictionary makes the check accept or flag a name a human would judge differently.

## 29.504 status codes

* Specification: 405, 400 and the https scheme are not stated in the clause.
* Alternative not taken: Leaving these cases undefined.
* Possible effect: An implementation may answer with another 4xx code and still conform.

## 33.501 path wildcards

* Specification: "Wildcards may be used to specify paths", without syntax.
* Alternative not taken: A trailing `**` matching any number of segments.
* Possible effect: A SEPP policy written for a multi segment wildcard would protect fewer paths in the model.

## 29.512 unknown resource

* Specification: The Delete clauses do not state the code.
* Alternative not taken: Treating a repeated delete as success.
* Possible effect: A client retrying a delete sees 404 in the model.

## 29.573 certificate with several names

* Specification: The NOTE speaks of a certificate for different SEPPs.
* Alternative not taken: Grouping names that belong to one SEPP.
* Possible effect: A SEPP with two names in one certificate is narrowed by `Via` although it is one peer.

## 29.573 PING timing

* Specification: Only keeping the connection alive is required.
* Alternative not taken: Any earlier sending time.
* Possible effect: None for correctness; more or fewer PING frames.

## 33.501 NIA0 selection

* Specification: The rules for NIA0 are those of clause 10.
* Alternative not taken: Keeping NIA0 in the list and relying on operator configuration.
* Possible effect: The model is stricter: it never selects NIA0 outside the allowed cases.

## 33.501 replayed capabilities

* Specification: The capabilities sent by the AMF must match the stored ones.
* Alternative not taken: Also modelling the replayed EPS capabilities of TS 24.501.
* Possible effect: A bidding down on the EPS capabilities alone is not detected by the model.

## 33.501 null algorithms in emergencies

* Specification: EIA0, EEA0, NIA0 and NEA0 are separate capability bits.
* Alternative not taken: Two lists, one per radio access type.
* Possible effect: The model cannot express a UE that supports a null algorithm for one access only.

## 33.501 key chaining

* Specification: The clauses leave these points open (finding F33501-K1).
* Alternative not taken: The other reading of each point.
* Possible effect: Another implementation may desynchronise where the model does not, or the reverse.

## 33.501 key separation hypothesis

* Specification: Keys are derived with HMAC-SHA-256.
* Alternative not taken: Proving separation without a hypothesis, which is impossible for a hash;
  assuming freedom from collisions for all inputs, which is false for a 32 octet output and would
  make the theorems vacuous.
* Possible effect: Each separation theorem is conditional on the absence of a collision between the
  two input strings it compares.

## 23.228 reserved realm names

* Specification: Only reserved realm names are asked for.
* Alternative not taken: Leaving the names as parameters.
* Possible effect: If TS 29.079 reserves other strings, a real peer would not recognise these names. The strings were not found in TS 29.079 V19.0.0.

## 29.531 partly unsupported update

* Specification: The clause does not say what happens when only some S-NSSAIs are unsupported.
* Alternative not taken: Accepting the supported ones.
* Possible effect: A consumer must resend a corrected body; a tolerant server would have stored part of it.

## 33.501 ECIES padding

* Specification: No padding is defined.
* Alternative not taken: Proving lengths from the hash implementation.
* Possible effect: None on real digests, which already have the full length.

## 29.122 day names

* Specification: Only Monday (1) and Sunday (7) are named.
* Alternative not taken: Numbers without names.
* Possible effect: None on the wire, which carries numbers.

## 23.122 ping-pong protection

* Specification: Only a mechanism is asked for; TS 38.304 ranks the serving cell with a hysteresis.
* Alternative not taken: Modelling offsets and the reselection timer of TS 38.304.
* Possible effect: The model reselects in cases where offsets or the timer would prevent it.

## 26.512 CMCD keys

* Specification: The keys of each class are in CTA-5004.
* Alternative not taken: Leaving the key sets as parameters.
* Possible effect: A wrong key set would accept or refuse reports wrongly. CTA-5004 was not obtained.

## 36.331 UTC at the UE

* Specification: The propagation delay is to be taken into account.
* Alternative not taken: Subtracting the delay.
* Possible effect: The UE clock would be off by twice the propagation delay.

## 36.331 WLAN measurement entries

* Specification: The removal step is indented under one branch only.
* Alternative not taken: Removing the entries for every failure.
* Possible effect: Stale measurement entries remain after other failures.

## 31.102 card commands

* Specification: Commands and deactivation are defined in TS 102 221 and TS 31.101.
* Alternative not taken: Modelling retry counters and blocking.
* Possible effect: PIN blocking cannot be expressed.

## 24.587 default algorithms

* Specification: Only a non null algorithm is required.
* Alternative not taken: Choosing 128-5G-IA1 or IA3.
* Possible effect: A peer preferring another algorithm would see a different selection.

## 24.587 symbolic keys

* Specification: The derivations are in TS 33.536.
* Alternative not taken: Modelling the derivations bit by bit.
* Possible effect: Properties about key values or collisions cannot be stated.

## 36.423 admission

* Specification: The text refers to the E-RAB Setup procedure of TS 36.413.
* Alternative not taken: Modelling QoS dependent admission in detail.
* Possible effect: An admission decision based on finer criteria is not captured.

## 36.423 EEA0

* Specification: EEA0 is supported by every UE (TS 33.401).
* Alternative not taken: Using only the listed algorithms.
* Possible effect: The SeNB can fall back to no ciphering where the alternative would reject.

## 36.423 capacity formulas

* Specification: A linear scale and a range are asked for.
* Alternative not taken: Another scale or rounding.
* Possible effect: Load balancing decisions could differ; no message is rejected.

## 36.413 warning failure

* Specification: The MME behaviour is delegated to TS 23.041.
* Alternative not taken: Modelling retransmission of the warning.
* Possible effect: Recovery of failed cells is not expressed.

## 36.413 reports

* Specification: The behaviour is delegated to TS 23.401.
* Alternative not taken: Modelling charging and location in detail.
* Possible effect: Properties about charging data are only about the appended list.

## 36.413 trace

* Specification: The behaviour is delegated to TS 32.422.
* Alternative not taken: Retrying a failed trace activation.
* Possible effect: A retry would not be captured.

## 36.413 SON reports

* Specification: The behaviour is delegated to TS 36.300 and TS 38.300.
* Alternative not taken: Modelling the SON function.
* Possible effect: Nothing can be stated about what is done with a report.

## 36.213 frame structure type 3

* Specification: TS 36.211 gives the offset for types 1 and 2 only.
* Alternative not taken: Offset 0 for type 3.
* Possible effect: Uplink timing on a type 3 cell would differ by 624 T_s.

## 33.220 function code for 2G GBA

* Specification: The derivation refers to the KDF of annex B without restating FC.
* Alternative not taken: Another value of the range 0x00 to 0x0F.
* Possible effect: Keys would not interoperate with an implementation using another FC.

## 38.413 messages before NG Setup

* Specification: NG Setup is the first NGAP procedure; nothing is said about earlier messages.
* Alternative not taken: Answering with ERROR INDICATION.
* Possible effect: A peer sending too early gets no answer in the model and could wait for its timer.
