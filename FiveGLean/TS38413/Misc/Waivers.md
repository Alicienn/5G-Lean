# Waivers for TS 38.413 clauses 8.9 to 8.20 (Misc group)

All 128 requirements of the group are linked with `@[req]`; none is waived outright.
The sentences below are linked to the field or check that carries them, but their
behavioural content lies outside the NG interface and is abstracted as follows.

| Requirement family | Abstraction |
|---|---|
| 8.9.1.2-001, -003, -008, -009, -010 (prioritise resources, broadcast on the radio interface, Primary Notification content, coordinates in the broadcast) | Radio broadcast per TS 36.331 / TS 38.331 / TS 23.041 is not modelled. The decision to broadcast is the `Eff.warnOutcome` effect with the requested and completed cell lists. |
| 8.9.1.2 area to cell mapping | `Cfg.cellsOf` parameter. |
| 8.11.1.2 MDT measurement collection (location, Bluetooth, WLAN, sensor, area scopes) | Nested MDT content comes from `Cfg.mdtItems`; the "takes into account" behaviour is the `Eff.use` effect. TS 32.422 / TS 37.320 behaviour is not modelled. |
| 8.12.1.2 UE location reporting content, aerial UE flight information | Location values are supplied by the environment (`Env.location`). |
| 8.13 to 8.15 AMF-side storage and use of capability, RIM and secondary RAT data | Modelled as `Eff.act`; the AMF behaviour defined in TS 23.501 / TS 23.502 is not modelled further. |
| 8.17, 8.18 MB-SMF / MBS user plane resource handling | The result of resource allocation is an environment decision (`Env.mbsSession`). |
| 8.19, 8.20 A-IoT device inventory and command content | Device identification and command results are environment inputs; radio-side behaviour is not modelled. |
| Open type contents (transfer IEs) | Decoded by `Cfg.decodeOpen`, whose default passes the structured value through. |
| Clause 10 (general error handling) | Assumed applied before the machine, except the UE-associated connection table (REQ 8.11.1.1-001, 8.14.2.2-001), which is modelled in `Engine.gate`. |
