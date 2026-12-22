# F23122-03: the default value of timer T does not fit the satellite value range

* **Spec:** TS 23.122 V19.7.0 (Rel-19), clause 4.4.3.3.1.1.
* **Kind:** inconsistent default value, missing default value.
* **Severity:** low.

## What the clause says

In a VPLMN reached through satellite access with a shared MCC, T is "in the range 6
multiplied by integer M minutes to 8 multiplied by integer M hours in 6 multiplied by
integer M minutes steps", with a default of one for M.

The default of T itself is written at two places:

* For an MS that supports none of EC-GSM-IoT, Category M1 and Category NB1, the sentence
  "a default value of 60 minutes is used for T" is part of item b) ("otherwise"). Item a),
  the satellite case, gives a default for M but none for T.
* For an MS that supports both kinds of radio capabilities, the satellite sentences and the
  60 minute default are all part of item b). The default therefore applies to the satellite
  case, but 60 minutes is a multiple of 6M minutes only when M is 1, 2, 5 or 10. For any
  other M (for example M = 3, steps of 18 minutes, or M = 11, minimum 66 minutes) the
  default is not one of the values that T may take.

## Model choice

`TClass.default` returns 60 minutes for the satellite case, which follows the second item.
`TClass.default_satellite_iff` proves that this value is permitted exactly when M is 1, 2,
5 or 10.

## Suggested resolution

State the default for the satellite case in terms of M, for example "a default value of 10
multiplied by M minutes", in both places.
