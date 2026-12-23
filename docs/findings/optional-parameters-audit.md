# Model audit: optional parameters of the service APIs

Unlike the other files of this folder, this one reports defects of the **Lean
models**, not of the specifications. It follows the defect found in the TS 29.519
audit, where an absent optional query parameter was compared as an empty list, so
that the filter returned nothing although every requirement was linked and every
theorem proved.

The search covered the query parameters of the OpenAPI files of the 29.5xx,
29.122 and 29.558 APIs and the query and PATCH functions of the models. It looked
for an absent attribute treated as empty or as a default value, `null` in a JSON
merge patch treated as absent, and a condition on paired parameters that was not
checked.

## Defects fixed

| Model | Clause | Before | Now |
|---|---|---|---|
| NRF discovery filters (`TS29510/DiscQuery.lean`) | TS 29.510 6.2.3.2.3.1 | the filters took plain lists, so an omitted parameter matched no profile; `dns-sec-protoc` omitted kept only the EASDFs without the attribute, and `snssais` omitted emptied the reported slices | each optional parameter is an `Option`; absent filters nothing |
| NRF cache reuse (`TS29510/Discovery.lean`) | TS 29.510 5.3.2.2.1 | only 5 query attributes were compared, so a query that omitted the DNN or the SUPI of the cached one was treated as an extension of it | every attribute of the query is compared |
| NRF NF list paging (`TS29510/ApiNfm.lean`) | TS 29.510 6.1.3.2.3.1 NOTE 1 | `page-size` without `page-number` was accepted | both present or both absent |
| TSCTSF event subscription patch (`TS29565/TscSession.lean`) | TS 29.565 5.3.2.3.2 NOTE 3 and 4 | `null` on `qosMon` and `usgThres` was read as absent, and the information of an event left out of the new list was kept | `null` removes it, and it goes with its event |
| PATCH of TS 29.122, TS 29.501 and TS 29.558 models | IETF RFC 7396 | a patch could not express `null`, so no attribute could be removed | `mergeDoc` of `Core/Optional.lean` |

## Proved for the filters

`Core/Optional.lean` defines `IsFilter`: omitting the parameter removes no
result, and giving it returns a sublist of the unfiltered answer. It, or a
theorem of the same content, is proved for the list filters of TS 29.510
(discovery parameters and NF list paging), TS 29.503 (`getSmfs`, `getSmData`,
`getNwdaf`), TS 29.504 (record filters and `fields`), TS 29.505 (DNN
configurations, provisioned data sets, deletion of subscriptions), TS 29.549
(`queryConfigs`) and TS 29.562 (`impi`).

For a `DELETE`, omitting a parameter widens what is deleted; the theorem states
that it deletes no less.

## Left as they are

* `requester-snssais`, the SNPN of the requester and
  `requester-plmn-specific-snssai-list` are not search filters but conditions of
  authorization: a profile restricted to some slices stays hidden from a
  requester that names none. The parameter descriptions reviewed do not say what
  the NRF does when they are absent.
* The cache theorem `matches_of_extends` covers the five attributes that
  `DiscoveryQuery.matches` models.
* TS 29.505 `dataset-names` of the UE subscribed data is recorded as mandatory,
  as in the clause (see [F29505-01](F29505-01-ue-subscribed-dataset-names.md)).
* The nullable attributes `nwdafDatas` and `snssaiReplInfos` of the TS 29.507
  update are in a `POST` body, where the model cannot express `null`.
* No query filter is modelled for TS 29.520, 29.522, 29.531 and 29.573, so
  nothing is claimed about their filtering.
