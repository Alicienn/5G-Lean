# F29505-01: `dataset-names` of the UE subscribed data is optional in the OpenAPI

Severity: low. Kind: inconsistency. Spec version: TS 29.505 V19 (j60), clause
text and OpenAPI file.

## Clauses

* Clause 5.2.47.3.1, URI query parameters of the `GET` on
  `/subscription-data/{ueId}`: `dataset-names` has presence `M` and cardinality
  `1..N`.
* OpenAPI file `TS29505_Subscription_Data.yaml`, operation
  `QueryUeSubscribedData`: the query parameter `dataset-names` has no
  `required: true`, so it is optional.

## Consequence

A request without `dataset-names` is valid against the OpenAPI file and invalid
against the table. The table says nothing about the answer to such a request,
whereas the similar query of clause 5.2.26.3.1 (provisioned data) states that all
data sets are returned.

## Model

The operation table of the model (`FiveGLean/TS29505/OpsServices.lean`) follows the clause
table and records the parameter as mandatory.

## Possible correction

Add `required: true` to the OpenAPI parameter, or make the parameter optional in
the table and state what is returned without it.
