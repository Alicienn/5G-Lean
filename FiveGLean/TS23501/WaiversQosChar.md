# Waivers and abstractions: TS 23.501 QoS characteristics

All 49 requirement IDs for clauses 5.7.3 and 5.7.5 are linked to declarations in `QosChar.lean`; no requirement IDs are waived.

The QoS data model uses natural numbers for delay, averaging window and data volume, with the unit chosen consistently by the caller. PER is stored as a numerator and denominator. Standardized 5QI table values are supplied by the caller; this module models the characteristics and override rules rather than reproducing the table.

Reflective QoS is represented per session and per flow. Packet-filter derivation details from clause 5.7.5.2 and lower-layer N2, N3, N9 and TS 29.244 message encoding are outside this module; the flow model accepts a packet-filter identifier and models the associated QFI, marking, timer and binding state.
