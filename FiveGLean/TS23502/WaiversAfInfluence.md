# Waivers and abstractions: TS 23.502 clauses 4.3.6 to 4.3.8

No requirements are waived. All 83 requirement IDs are linked to model declarations in
`AfInfluence.lean`.

The model abstracts network identifiers as natural numbers and represents traffic
routing, SFC, header handling, event subscriptions, and HR-SBO context by the fields
of `AfInfluenceRequest`. Analytics providers and detailed service-operation message
formats are represented only by their resulting policy inputs and actions.
