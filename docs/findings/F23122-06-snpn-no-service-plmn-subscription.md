# F23122-06: the end of automatic SNPN selection only covers subscriber data entries

* **Spec:** TS 23.122 V19.7.0 (Rel-19), clause 4.9.3.1.1, last paragraphs.
* **Kind:** incomplete condition.
* **Severity:** medium.

## What the clause says

The procedure also applies with "zero or more entries in the list of subscriber data" when
the MS has a USIM with a PLMN subscription and the ME has the SNPN selection parameters of
that subscription. Bullet c) then gives SNPNs reached with credentials from a credentials
holder (preferred SNPNs, GINs, open SNPNs).

The end of the procedure only speaks about SNPNs "identified by an SNPN identity in an
entry of the list of subscriber data":

* if no such SNPN is available and allowable, the MS indicates "no service" and waits for
  one to appear;
* if such SNPNs exist but registration failed, the MS selects one of them and enters limited
  service state.

## Consequence

An MS with no entry, only a PLMN subscription, that found no SNPN satisfies the first
condition for ever, and the text makes it wait for an SNPN identified by an entry, which
cannot appear. A new SNPN of bullet c) does not restart the procedure. The same holds for
an MS with entries when the only candidates come from bullet c).

## Model choice

`SnpnContext.autoOrder` lists all the candidates of bullets a0) to c); what the MS does when
the list is empty or exhausted is not modelled beyond `SnpnContext.select` returning `none`.

## Suggested resolution

Replace "identified by an SNPN identity in an entry of the list of subscriber data" by
"meeting one of the bullets a0) to c)".
