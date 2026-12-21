# F4: the mitigation against forged reject messages wears out and never recovers

**Kind:** weak safeguard (a protection that is consumed). **Severity:** low to medium
(availability only). **Exploitable:** yes, by an attacker who can impersonate a cell
(fake base station) in radio range of the victim, over many sessions; no key material is
needed. Recoverable by removing the USIM (the counters are erased); switching off clears
the invalid flag only while the counter is below its maximum. **Spec:** TS 24.501 V19.8.0.

## What the clauses say

* 4.4.4.2 e) and g): the UE processes REGISTRATION REJECT and SERVICE REJECT without
  integrity protection (except causes #76, #78, #81, #82 and #76, #78), and
  AUTHENTICATION REJECT (item d) always. They are sent before security exists.
* 5.3.20.2: for a REGISTRATION REJECT or SERVICE REJECT without integrity protection with
  cause #3, #6 or #7, the UE acts only while the counter for "SIM/USIM considered invalid
  for GPRS services" events is below a UE implementation specific maximum (at most 10).
  Each such reject increments the counter and starts T3247 (30 to 60 minutes). When the
  counter has reached the maximum, the UE "proceeds as specified in clauses 5.5.1 and
  5.6.1", which is the handling of an integrity protected reject: the USIM is considered
  invalid until switch off.
* 5.4.1.3.5 item 2: the same scheme for an unprotected AUTHENTICATION REJECT, with the same
  counter. At the maximum, the USIM is considered invalid until switch off or USIM removal.
* On T3247 expiry the UE sets the USIM valid again only "if the counter has a value less
  than a UE implementation-specific maximum value".
* 5.3.20.2: the counters are kept in non-volatile memory and erased only when the UICC is
  removed. I found no clause of TS 24.501 (Scout full-text search, Rel-19) that resets the
  "invalid for GPRS services" counter after a successful registration; 5.5.1.2.4 resets only
  the PLMN-specific attempt counters. TS 24.008 V19.5.0 clause 4.1.1.6A (the legacy
  equivalent) uses the same sentence, erases the counters only on UICC removal, and its
  related clauses (4.7.3.1.4, 4.7.13.4) only set the counter to its maximum. TS 24.301 5.5.1.3.4.2
  resets the non-GPRS counter after a combined attach, which has no 5GS counterpart. So no
  reset of the "invalid for GPRS services" counter was found anywhere in the three specs.

## Consequence

The protection against forged rejects is a budget of at most 10 events per UICC. After
`counterMax` forged rejects (each at least one T3247 period apart, so a few hours of
patience), a forged unprotected reject is treated exactly like an authentic one, and
the counter stays at the maximum across power cycles. From then on every forged reject
or AUTHENTICATION REJECT makes the USIM invalid until the next switch off, and the
attacker can repeat it at every power on. The only reset is physical USIM removal. The
intent of the clause (limit the damage of unauthenticated messages) is therefore met
only temporarily.

## Evidence in Lean

`FiveGLean/TS24501/MM/SecurityProperties.lean`:

* `unprotected_cause367_saturated`: at the maximum, the unprotected reject handling equals
  `[proceed]` (the handling of an authentic reject).
* `forged_rejects_saturate`: the counter after `n` forged rejects is
  `min (g + n) max`, so `max` rejects suffice.
* `expiry_keeps_invalid`, `restart_keeps_counters`: T3247 expiry does not revalidate the
  USIM once saturated, and a restart keeps the counter.
* `auth_reject_saturated`, `auth_reject_unprotected_valid`: the same for the
  AUTHENTICATION REJECT: below the maximum the USIM stays valid, at the maximum an
  unprotected reject has the same effect as a protected one.

## Modelling error ruled out

The model copies the clause conditions (`counter < max`, `proceed` otherwise). The missing
reset is an absence in the text, so the model cannot add it; I searched the registration
accept clauses (5.5.1.2.4, 5.5.1.3.4) and found only the PLMN-specific counters reset.

## Suggested resolution

Reset the event counters after a successful, integrity protected registration (as 24.301
5.5.1.3.4.2 already does for the non-GPRS counter), or add a time-based decay, or make the
saturation of the counter cause the UE to wait for an integrity protected message before
acting on a reject.
