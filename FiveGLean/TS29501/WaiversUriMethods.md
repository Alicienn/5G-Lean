# Abstractions: TS 29.501 clauses 4.2, 4.4 and 4.6.1

Every requirement of clauses 4.2, 4.4 and 4.6.1 (to 4.6.1.3) is linked with `@[req]` in `FiveGLean/TS29501/Uri.lean`, `Methods.lean` and `MethodsMore.lean`; none is waived. Several sentences are design guidelines for specification authors, so they are encoded as decision functions on stated facts:

* "should" and "may" sentences about API design (4.2.1, 4.6.1.1.1.2-008 to -011, 4.6.1.1.5.1-003 and -004, 4.6.1.3) become predicates on the facts that the specification author or producer states (`designStyle`, `locationRootMayDiffer`, `queryDocumented`, `mayAcceptAsync`).
* `isIpHost` is a lexical test (dotted digits, or a `:` or `[` in the host); `hostIsFqdn` additionally requires a dot.
* `resolveLocation` implements the three reference forms used for the `Location` header (absolute URI, absolute path, relative path) of RFC 3986 clause 5, without dot-segment removal.
* The failure reply rules (4.8 of the TS) are reduced to "error status code and problem details present"; the error cause tables belong to TS 29.500 (`FiveGLean.TS29500`).
