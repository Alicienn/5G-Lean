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
| `omitted` | a mandatory or conditional attribute of a modelled type is neither a field nor named by a rule |
| `response` | a status of a "response body" table is not written in the declarations of its clause |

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

### Omitted attributes

An attribute of a modelled type counts as modelled when a structure of the type holds it (also
through a group of fields such as `ChargingOptions`) or when a line of the specification's modules
names it together with a presence word (`required`, `shall`, `forbidden`, `Rule`...). A mandatory or
conditional attribute that is neither is a finding. An attribute kept in another form (the map
`NfProfile.other`, a derived function) goes to `tools/api_types_allow.txt`.

Omitted optional attributes are not findings, but they are listed in
[UNMODELLED_ATTRIBUTES.md](UNMODELLED_ATTRIBUTES.md). CI fails when an omitted optional attribute is
missing from that list; `--write-omitted` regenerates it.

### Response tables

For each "Data structures supported by the ... Response Body" table, the statuses must appear in the
declarations of the clause: those linked to one of its requirements or named after it
(`c7_4_1_2_11_3_1_op`), and the definitions they refer to. 29.572 has no models, so its tables are
not compared.

## Comparison with the OpenAPI files

`tools/check_api_openapi.py` compares the compiled models with the OpenAPI files alone. The files
take precedence over the tables for the encoding, and no generator of `tools/` reads them, so the
comparison is independent of the way the models were written. The model side is not read from the
Lean source: `tools/DumpApiModels.lean` dumps the values of the operation tables and the fields of
the structures from the built library. It runs in the CI job "OpenAPI comparison".

    lake env lean tools/DumpApiModels.lean > build/api_model.jsonl
    python3 -I tools/check_api_openapi.py --model build/api_model.jsonl

(after `lake build`, `fetch_specs.py` and `convert_specs.py`).

| Check | Finding |
| --- | --- |
| `operation` | no operation of the files has this method and URI |
| `status-extra`, `status-missing` | a status the operation does not define, or one that is left out (the errors common to all APIs are not required) |
| `body`, `request` | another data type for a response or request body |
| `query-extra`, `query-missing` | an undefined query parameter, or a required one left out |
| `resource` | a resource URI that no path of the files is or lies below |
| `presence` | a required attribute modelled `Option`, or an optional one modelled mandatory |
| `type`, `kind` | a field of another data type, or an array, boolean or integer modelled as something else |

A finding that is correct goes to `tools/api_openapi_allow.txt` with its reason. Where the tables
write a name or a URI differently from the files, `tools/openapi_fixes.py` makes the generators
emit the spelling of the files, and `ambiguities.md` records it (AMB-API-*).

First run: 1392 operation tables (1382 matched), 348 resource URIs and 468 structures. Real errors
found: two swapped SMF operations, `N/A` listed as a query parameter or body in about forty tables,
`(NOTE 2)` kept in query parameter names, a POST operation modelled as GET, a network identifier
typed as a PLMN identifier, and names or URIs copied from slips of the tables.

**What it does not show.** A green run says that names, shapes, presence and status codes agree
with the files. It says nothing about the sentences that describe behaviour, and it does not
validate a `@[req]` link (docs/VALIDATION.md). It does not compare:

* string formats, patterns, minimum, maximum and default values;
* a field modelled as `String`, `Nat` or `Bool` where the file has an object (plain text is an
  accepted abstraction);
* the name of an attribute (`check_api_types.py` does);
* structures that model no data type of the files, and the rules and theorems about them.

Measured on 200 random single mutations of each kind in the dumped models: wrong or invented status,
method, body type, query name or URI are detected in 98 to 100 % of the cases, a forgotten status
in 88 %, a flipped presence in 76 %, another object type for a field in 72 %, a field turned into a
number or a text in under 20 %.

## What the type check cannot detect

A green run means that the compared names are those of their type, not that the model is right.

* Structures that are neither named after a data type nor in the map are not compared. Most
  structures of the API modules are states and inputs of the procedures.
* An attribute counts as modelled when a rule names it: the check does not read the rule, so a
  wrong condition passes. Data types that no structure models are not examined.
* The check does not tell a conditional attribute (`C`) from an optional one (`O`), and does not
  compare the condition itself.
* The data type behind a field is not compared beyond its JSON type (`check_api_openapi.py` does
  for the types that structures model).
* The statuses of a response table are searched among the numbers of the clause's declarations, so
  a number that means something else (a size, a timer) can hide a missing status. Statuses written
  but absent from the table are not reported, and response body types are not compared (both are
  in `check_api_openapi.py`, for the operation tables). The error
  statuses that TS 29.500 makes mandatory for every method are not listed in the tables.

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

The omission and response checks found that the NRF discovery answered with the authorization
attributes of the profiles in `nfInstances`, even to a consumer that did not ask for complete
profiles, which Table 6.2.6.2.2-1 forbids. They also found operations without the redirect or
success statuses of their tables, about thirty conditional or mandatory attributes modelled
nowhere, and a sentence of the UE context table linked to the wrong attribute.
