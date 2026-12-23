# Protocol names and data types of the API models

The models of the service based APIs (TS 29.5xx, 29.122, 29.522, 29.548, 29.549, 29.558, 29.591
and 26.512) hold URIs, JSON attribute names, enumeration values, error causes and feature names as
string literals. The build and the audit accept an invented name as readily as a real one.
`tools/check_api_names.py` looks every literal up in the specification it models. It runs in the
CI job "Specifications and requirements".

    python3 -m pip install -r tools/requirements-api.txt
    python3 -I tools/fetch_specs.py
    python3 -I tools/convert_specs.py
    python3 -I tools/check_api_names.py

The sources of truth are the OpenAPI and ABNF files of the specification archives and the converted
specification text. `--report FILE` writes every finding as TSV, and `--elsewhere` also lists the
names that only another specification defines.

## Checks

| Check | Finding |
| --- | --- |
| `path` | a URI is not a run of segments of any API resource |
| `method` | an HTTP method written next to a URI is not defined for it |
| `status` | a success code or error status written next to an operation is not among its responses |
| `cause` | an application error cause is defined neither by its specification nor by 29.500, 29.501, 29.571 or 29.122 |
| `name` | a literal is found neither in its own specification nor in another API specification |

A finding that is correct goes to `tools/api_names_allow.txt` as `ts check value # reason`: a value
of a specification outside the checked set, a prefix that the model completes, an alphabet, sample
data, or a label of the model that never crosses an interface. Fix the model when the finding is
not one of these.

A new API specification is added to `SPECS` in the tool. Its modules are those of
`FiveGLean/TS<number>/`, test modules excluded.

## What the name check cannot detect

A green run means that the checked literals exist, not that they are right.

* Names are searched in the whole specification, then in the other API specifications, so a real
  name in the wrong place passes.
* A single lower case word (`failure`, `success`) is written somewhere in any specification.
* Only string literals are read. Names of structure fields, constructors and declarations are not
  compared with the attribute tables.
* In the predicate positions of the generated rules (atoms of conditions, contents), only words that
  look like protocol constants are checked.
* Status codes are compared only for the operation shapes written by hand (`success` and `causes`
  lists next to a method and a path), not for the generated resource tables.
* A cause is recognised from its position (a problem or cause constructor, a `cause` field, a
  `(status, "CAUSE")` pair). Elsewhere it is checked as a plain name.
* Behaviour is out of scope: a correct URI says nothing about what the model does with the request.

## Data types

`tools/check_api_types.py` checks that a name is used in the right place. It runs in the same CI
job, after the name check.

| Check | Finding |
| --- | --- |
| `attr` | a field of a structure is not an attribute of the data type it models |
| `presence` | a mandatory attribute is modelled `Option`, or an optional one as mandatory |
| `kind` | an array, boolean or integer attribute is modelled as something else |
| `value` | a wire value of an enumeration is not a value of the type |
| `missing` | the model cannot express a value of the type |
| `cause-status` | a cause is written with a status that the application error tables do not give |

A structure or enumeration is compared with the type of the same name, or with the one that
`tools/api_types_map.txt` gives (`-` excludes a structure that only shares a name). A structure
matched by name alone is skipped when fewer than half of its fields are attributes of the type.
An attribute or a presence is accepted when either the OpenAPI file or the "Definition of type"
table of the clause agrees with the model. Correct findings go to `tools/api_types_allow.txt` as
`ts check key # reason`. A field is named after its attribute; `«»`, `_` and the letter case are
ignored, and `fiveQi` stands for `5qi`.

A string kept as a number (a time, a bit rate) or as a list, and an object kept as an opaque string,
are accepted abstractions.

`--candidates` lists the structures that match no type by name but share most attributes with one.

## What the type check cannot detect

A green run means that the compared names are those of their type, not that the model is right.

* Structures that are neither named after a data type nor in the map are not compared. Most
  structures of the API modules are states and inputs of the procedures.
* An attribute that the model omits is not reported.
* The check does not tell a conditional attribute (`C`) from an optional one (`O`), and does not
  compare the condition itself.
* The data type behind a field is not compared beyond its JSON type: a field of the wrong object
  type passes.
* Response bodies and the response tables of the operations are not compared, except through the
  status codes and causes.

## Findings of the first runs

The name check found invented names in the models of the NRF, SMF, AMF, UDM, UDR, NSSF, PCF, NWDAF, AUSF,
SEAL and HSS APIs, mostly error causes, enumeration values and resource names. They are fixed.
Two of them had an effect beyond the spelling:

* the AUSF operations declared no feature controlled operation, so their `supportedFeatures` check
  accepted every request;
* the NRF profile projection removed an attribute `authRules` that no specification defines,
  instead of the authorization attributes of the NF profile.

Contradictions between a clause and its OpenAPI file are recorded in `ambiguities.md`
(AMB-2651208, AMB-2956209, AMB-2951801, AMB-2957101, AMB-2957102).

The type check found attribute names taken from the prose of a clause instead of its table (most of
them in the SMF context creation data), fields under the name of a neighbouring attribute, a list
modelled for a single identifier and two conditionally mandatory attributes that the model could
not leave out. Its 1358 pairs of status and cause all agreed with the tables.
