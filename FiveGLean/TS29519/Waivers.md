# Waivers and abstractions: TS 29.519

All requirements of clauses 5 to 7 and annex A.1 are linked with `@[req]`; the sentences of the
OpenAPI annexes that repeat them are listed in `WaiversOpenApi.md`. Several links are shallow:

* **Method tables.** "This method shall support the query parameters / data structures of table X"
  is formalized by the table itself (`Operation`), with the generic query, body and response
  checks. The JSON schemas of the data types are not modelled: a body is its data type name.
* **Callback and HTTP level.** Error codes reuse the tables of TS 29.500; HTTP transport, OAuth2
  and feature negotiation are those of TS 29.500 and TS 29.504.
* **Data.** A representation is the list of its attribute names (conditions) or a list of
  attribute values (selections). Values are not type checked, except the formats listed in the
  modules (`BitRate`, `lower-with-hyphen`, header values, SUPI prefixes).
* **Selections.** The criteria formalize what each query parameter selects. The mapping from the
  wire encoding of a parameter to criteria is not modelled.
