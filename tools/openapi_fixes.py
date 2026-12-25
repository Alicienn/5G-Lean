"""Names and URIs that the tables write differently from the OpenAPI file of the same specification.

The OpenAPI annex "takes precedence when being discrepant to other parts of the specification with
respect to the encoding of information elements and methods", so the generators, which read the
tables, emit the spelling of the file. ambiguities.md records each contradiction (AMB-API-*);
tools/check_api_openapi.py finds a new one.
"""

# ts -> [(text of the table, text of the OpenAPI file)], applied to the generated Lean text.
FIXES = {
    "29.518": [('uri := "/{ueContextId}/n1-n2-messages/subscriptions',
                'uri := "/ue-contexts/{ueContextId}/n1-n2-messages/subscriptions'),
               # The same slip in the resource URI line, which the check reads.
               ("<apiVersion>/{ueContextId}/n1-n2-messages/subscriptions/",
                "<apiVersion>/ue-contexts/{ueContextId}/n1-n2-messages/subscriptions/")],
    "29.522": [('"/{afId}/subscriptions/{subscriptionId}/configuration/{instanceReference}"',
                '"/{afId}/subscriptions/{subscriptionId}/configurations/{instanceReference}"')],
    "29.503": [
        ('"ext-groud-id"', '"ext-group-id"'),
        ('"/{supi}/mbs-data"', '"/{supi}/5mbs-data"'),
    ],
    "29.505": [('"ext-groud-id"', '"ext-group-id"')],
    "29.549": [("/ss-adae-pa/<apiVersion>/slice-specific-", "/ss-adae-sspa/<apiVersion>/slice-specific-")],
    "29.558": [('"eas-bdl-Id-list"', '"eas-bdl-id-list"')],
    "29.562": [
        ('"Supported-features"', '"supported-features"'),
        ('"/{ueId}/gba-subscriber-data"', '"/{ueId}/subscriber-data"'),
        ('"/{imsUeId}/ims-data/profile-data/service-trace-level-information"',
         '"/{imsUeId}/ims-data/profile-data/service-level-trace-information"'),
        ('"/{imsUeId}/psi-status"', '"/{imsUeId}/service-data/psi-status"'),
        # The response tables of the GET are repeated under the POST custom operation.
        ('def c6_5_3_2_4_2_2 : Operation :=\n  { method := "get",',
         'def c6_5_3_2_4_2_2 : Operation :=\n  { method := "post",'),
        # The API name of the resource URI in clause 6.2.3.9.2 (used to match the operation).
        ("/nhss-sdm/", "/nhss-ims-sdm/"),
    ],
}


def fix(ts, text):
    """`text` with the spellings of the OpenAPI files of `ts`."""
    for old, new in FIXES.get(ts, []):
        text = text.replace(old, new)
    return text
