# Waivers for TS 38.413 clauses 8.9 to 8.20 (Misc group)

All requirements of the group but three (8.12.1.2-004, 8.17.2.2-003 and 8.18.5.2-003, below) are
linked with `@[req]`.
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

## Not modelled

- 8.12.1.2-004 (report also on every PSCell change, and when Dual Connectivity is activated): the
  model does not tell these triggers apart from any other new location, and Dual Connectivity is
  not represented. A change-of-serving-cell request is reported on every new location.
- 8.17.2.2-003 (replace the previously provided MBS session information with the received Session
  Modification Request Transfer): the node model keeps no MBS session information beyond its
  state flags, so nothing is replaced. The received transfer is only signalled as used.
- 8.18.5.2-003 (update the stored MBS Service Area Information): no service area is stored for an
  MBS session, so nothing stored is updated. The received IE is only signalled as used.

## Review triage

Blind V3 review findings, checked against the raw clauses (see `review/reports/ts38413-misc-triage.md`).

- F3 (MN Only MDT Collection, 8.11.1.2-012): the IE is carried in the extension container of the MDT Configuration IE, itself inside the Trace Activation IE, so the nested lookup is the structural reading of "the Trace Activation IE includes the MN Only MDT Collection IE". The "set to MN only" value test was missing and is now modelled (`mdtConf?` requires `.enum 0`).
- F4 (Include PSCell, 8.12.1.2-003/-004): the PSCell-change report is no longer conditioned on Include PSCell; the value of the Additional Location Information IE is now tested (`.enum 0`).
- F6 (8.17.3.2-001, 8.18.4.2-001): the Broadcast Session Release and Multicast Session Deactivation requests are answered even when the session is not in the node table; only the release/deactivate effects depend on the session being known.
