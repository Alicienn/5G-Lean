# F33501-K1: key handling when a new K_AMF is active but the AS keys are not re-keyed

**Kind:** missing rule / wording ambiguity. **Severity:** low to medium. **Spec:** TS 33.501 V20.3.0 (Rel-20), clauses 6.9.2.3.2, 6.9.2.3.4, 6.9.4.4, A.10.

## What the clauses say

* 6.9.2.3.2: when the AMF has activated a new K_AMF but has not yet run a UE Context
  Modification, the Path Switch Request Acknowledge carries the NSCI and the pair
  {new initial K_gNB, NCC 0}. The gNB "shall in this case set the value of
  keySetChangeIndicator field to true in further handovers".
* 6.9.2.3.4: with keySetChangeIndicator true the UE derives the temporary K_gNB
  (6.9.4.4); otherwise the NCC decides, and a differing NCC makes the UE "synchronize
  the locally kept NH parameter by computing the function defined in Annex A.10".
* A.10 and 6.9.4.4: the NH is computed with "the K_AMF from the currently active 5G NAS
  security context".

## Points the text leaves open

1. **Which K_AMF synchronises NH.** Between the activation of a new K_AMF (NAS SMC) and
   the handover that carries the NSCI, the gNB may still hold an unused pair computed
   from the old K_AMF. A UE that follows "currently active NAS context" literally
   iterates A.10 with the new K_AMF and derives a different K_NG-RAN* than the
   network. The Lean model (`UeAs.asKamf`) keeps the K_AMF of the AS context for this
   purpose, which is the only reading under which UE and network agree
   (`sync_xnHandover`).
2. **Scope of "further handovers".** Read literally, every later handover of that gNB
   carries keySetChangeIndicator true, so the UE would re-derive the temporary key
   from K_AMF and the old SMC COUNT each time and fall off the NH chain. The model
   resets the indicator after one handover. The target gNB of an Xn handover only
   receives {K_NG-RAN*, NCC}, so it has no way to learn that the indicator applies.
3. **Two new K_AMF in a row.** Nothing says what happens when a second K_AMF is
   activated after the NSCI pair was stored and before the first handover uses it:
   the stored pair is derived from the first K_AMF while the UE holds the second.
   `asStep` excludes this case.

## Evidence in Lean

`sync_run` (AsKeyChaining.lean) proves that, under the readings above, the UE and the
network hold the same K_gNB and NCC after any sequence of Xn handovers, K_AMF
activations and AS re-keyings. The UE's NCC test of 6.9.2.3.4 alone cannot do this:
the new initial K_gNB has NCC 0, which equals the NCC of a K_gNB that is still at
NCC 0, so without the indicator the UE takes the vertical key for a horizontal one.

## Modelling error ruled out

The same state machines prove agreement in the normal regime and after re-keying, so
the three points are not artifacts of the model's bookkeeping; they are the places
where an extra assumption was needed to make the proof go through.

## Suggested resolution

State that NH synchronisation uses the K_AMF on which the current AS security context
is based, that keySetChangeIndicator is set for the first handover after the NSCI only
(or until a UE Context Modification completes), and what the AMF does on a second K_AMF
activation before that.

* **Rechecked:** 2026-12-22 against TS 33.501 V19.7.0 (the locked version, whereas the header cites V20.3.0): confirmed, same text, quotes accurate.
