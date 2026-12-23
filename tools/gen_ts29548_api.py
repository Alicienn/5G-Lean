#!/usr/bin/env python3
"""Generate FiveGLean/TS29548/Apis/*.lean from the converted TS 29.548.

Clause 6 (the SEALDD server APIs) uses the tables of TS 29.549, so this is the
generator of TS 29.591 with another configuration. The conditional presence
rules of the attribute descriptions are transcribed in ts29548_rules.txt.

Usage: python3 -I tools/gen_ts29548_api.py
(after fetch_specs.py and convert_specs.py --ts 29.548)
"""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import gen_ts29591_api as base  # noqa: E402

# Sentences of clause 6 formalized by hand in FiveGLean/TS29548/Constraints.lean.
HAND = {
    *(f"6.6.6.2.2-{n:03d}" for n in range(1, 7)),
    *(f"6.6.6.2.3-{n:03d}" for n in range(1, 4)),
    *(f"6.5.6.2.16-{n:03d}" for n in range(1, 7)),
    "6.1.6.2.8-004", "6.1.6.2.9-002", "6.1.6.2.14-004", "6.2.3.2.3.1-002", "6.2.3.2.3.1-005",
    "6.2.6.2.7-001", "6.2.6.2.9-001", "6.2.6.2.10-001", "6.2.6.2.11-001", "6.2.6.2.12-001",
    "6.2.6.3.2-002", "6.3.3.2.3.2-002", "6.3.3.2.3.2-003", "6.3.6.2.9-001", "6.4.3.4.3.1-002",
    "6.4.6.2.2-001", "6.4.6.2.2-002", "6.4.6.2.2-003", "6.4.6.2.2-005", "6.4.6.2.3-002",
    "6.4.6.2.3-003", "6.4.6.2.4-001", "6.4.6.2.4-002", "6.4.6.2.9-001", "6.5.6.2.2-002",
    "6.5.6.2.4-001", "6.5.6.2.6-001", "6.5.6.2.9-002", "6.5.6.2.11-002",
}

CONFIG = {
    "ts": "29.548",
    "hand": HAND,
    "title": "SEALDD server API definitions",
    "prefix": r"sdd-",
    "use": r"shall use the SDD",
    "imports": ("import FiveGLean.TS29501.Uri\nimport FiveGLean.TS29549.General\n"
                "import FiveGLean.TS29591.Sbi"),
    "negotiation": r"They shall be negotiated using the extensibility mechanism",
    "shared": [
        ("uri", r"request URIs used in HTTP requests",
         "String → String → String", 'fun apiRoot suffix => apiUri apiRoot "{api_name}" "v1" ++ "/" ++ suffix',
         "Structure of the request URIs"),
        ("apiUri", r"^The API URI of", "String → String",
         'fun apiRoot => apiUri apiRoot "{api_name}" "v1"', "The API URI"),
        ("apiRoot", r"\{apiRoot\} shall be set", "FiveGLean.TS29501.ApiUri → String",
         "FiveGLean.TS29501.apiRoot", "The `apiRoot` of TS 29.501"),
        ("suffixUri", r"shall be set as described in clause 6\.5", "String → List String → String",
         'fun apiRoot suffixes => sealUri apiRoot "{api_name}" "v1" suffixes',
         "The API specific suffixes follow the API URI (TS 29.549 clause 6.5)"),
        ("http", r"clause 6\.3 of 3GPP TS 29\.549", "Bool → Bool → HttpVersion", "negotiateHttp",
         "HTTP as for the SEAL APIs"),
        ("notifications", r"Notifications shall comply", "NotificationSupport → Bool",
         "NotificationSupport.conforms", "Delivery of notifications as for the SEAL APIs"),
        ("errors", r"error handling shall be supported", "Nat → Option String → FiveGLean.TS29591.Sbi.ErrorReply",
         "FiveGLean.TS29591.Sbi.errorReply", "Error handling"),
        ("security", r"clause 9 of 3GPP TS 29\.549", "Bool → Nat", "authorizeValServer",
         "Security as for the SEAL APIs"),
    ],
    "clauses": ("6.",),
    "files": [("Transmission", ["6.1."]), ("DataStorage", ["6.2."]), ("Ddc", ["6.3."]),
              ("Tqm", ["6.4."]), ("PolicyConfiguration", ["6.5."]), ("Bdt", ["6.6."])],
}

if __name__ == "__main__":
    base.generate(CONFIG)
