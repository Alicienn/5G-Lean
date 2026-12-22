# F23122-01: signal level enhanced network selection does not filter bullet iv

* **Spec:** TS 23.122 V19.7.0 (Rel-19), clauses 1.2 ("High quality signal"), 3.11 and
  4.4.3.1.1, requirement v).
* **Kind:** omission that defeats the feature for the technology it targets.
* **Severity:** medium (the periodic search of clause 4.4.3.5 recovers later).

## What the clauses say

* 4.4.3.1.1 v): the signal threshold removes candidates "In i), ii), iii), v), and v-0)".
  Bullet iv ("other PLMN/access technology combinations with received high quality signal
  in random order") is not listed.
* 3.11: signal level enhanced network selection applies only to NB-IoT, EC-GSM-IoT and
  Category M1 or M2 of E-UTRA.
* 1.2, "High quality signal": for EC-GSM-IoT "any found cell supporting EC-GSM-IoT is
  considered to be received with high quality signal", and similarly for a UE using
  enhanced coverage in WB-S1 or WB-N1 mode.

## Consequence

For EC-GSM-IoT every "other" combination is in bullet iv, so none reaches bullet v and the
threshold never applies to them: an MS can register on a PLMN far below the threshold
while another one above it is available. The same holds for enhanced coverage. Only the
periodic attempts of clause 4.4.3.5 (which apply the threshold to bullets i to v-0,
including iv) move the MS away afterwards, at the cost of a second registration.

## Evidence in Lean

`FiveGLean.TS23122.Tests.sense_selects_below_threshold`: for every implementation choice,
the combination at -110 dBm is selected although one at -80 dBm (threshold -100 dBm) is
available.

## Modelling error ruled out

The model copies the list of requirement v) (`catI`, `catII`, `catIII`, `catV`, `catV0`
use `strong`; `catIV` does not), and clause 4.4.3.5 is the only other place where the
threshold applies to bullet iv.

## Suggested resolution

Add iv) to the bullets of requirement v).
