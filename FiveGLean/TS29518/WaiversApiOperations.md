# Waivers and abstractions: TS 29.518 resource and notification clauses (6.x.3, 6.x.5)

No requirement of these clauses is waived.

* **Generated tables.** `ApiOperations.lean` is produced by
  `tools/gen_ts29518_api.py` from the specification tables: data type names,
  status codes, causes, headers and query parameters. The theorems state what a
  table lists; they do not prove behaviour of an implementation.
* **Behaviour.** `ApiBehaviour.lean` holds the requirements that the tables do not
  express. Notification delivery is modelled as the list of (URI, body) pairs.
