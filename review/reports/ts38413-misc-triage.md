# TS 38.413 Misc (8.9 to 8.20) review triage

- F3 (REQ-38413-8.11.1.2-012): fixed (value test added). Location of the IE disputed: raw "If the *Trace Activation* IE includes the *MN Only MDT Collection* IE" is read as including it nested in the MDT Configuration extension; the Lean looks there. The "set to MN only" test was missing; `mdtConf?` now requires `.enum 0`.
- F4 (REQ-38413-8.12.1.2-003, -004): fixed. Raw: "If a report upon change of serving cell is requested, the NG-RAN node shall provide the report also whenever the UE changes the PSCell"; `reportsOn` no longer requires Include PSCell, and Include PSCell is tested by value.
- F6 (REQ-38413-8.17.3.2-001, 8.18.4.2-001): fixed. Both requests are now always answered with the response; effects occur only for known sessions. Test m7 updated.
