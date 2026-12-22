/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29244.Ie.Part1
import FiveGLean.TS29244.Ie.Part2
import FiveGLean.TS29244.Ie.Part10

/-!
# Tests for the clause 8.2 information element catalogue
-/

namespace FiveGLean.TS29244.Ie

open FiveGLean.TS29244

/-- An F-TEID with an IPv4 address encodes as flags, TEID and address. -/
example : (fTeid.encode [some (.num 1), some (.num 0x01020304), some (.bytes [10, 0, 0, 1]),
    none, none]).encode = [0, 21, 0, 9, 1, 1, 2, 3, 4, 10, 0, 0, 1] := by decide

/-- A CHOOSE request carries only the flags and the CHOOSE ID. -/
example : (fTeid.encode [some (.num 0x0D), none, none, none, some (.num 5)]).content =
    [0x0D, 5] := by decide

/-- Octets appended by a later release and spare bits are ignored. -/
example : fTeid.decode { kind := 21, content := [0xF1, 0, 0, 0, 7, 10, 0, 0, 1, 0xAA] } =
    some [some (.num 1), some (.num 7), some (.bytes [10, 0, 0, 1]), none, none] := by decide

/-- A Node ID of type IPv4. -/
example : (nodeId.encode [some (.num 0), some (.bytes [192, 0, 2, 1]), none, none]).content =
    [0, 192, 0, 2, 1] := by decide

/-- A dual-stack F-SEID. -/
example : fSeid.wf [some (.num 3), some (.num 42), some (.bytes [192, 0, 2, 1]),
    some (.bytes (List.replicate 16 0))] = true := by decide

/-- An FQ-CSID with two CSIDs round trips. -/
example :
    let v : Env := [some (.num 0x02), some (.bytes [192, 0, 2, 1]), none, none,
      some (.num 1), some (.num 2)] ++ List.replicate 13 none ++ [some (.num 2)]
    fqCsid.wf v = true ∧ fqCsid.decode (fqCsid.encode v) = some v := by decide

/-- Apply Action: forwarding and dropping at once is rejected. -/
example : applyAction.wf [some (.bytes [0x03])] = false := by decide

/-- A redirection to a port carries no address. -/
example : (redirectInformation.encode [some (.num 5), none, none, some (.num 8080)]).content =
    [5, 0x1F, 0x90] := by decide

/-- Expedited Transfer Indication takes exactly one of TRUE and FALSE. -/
example : expeditedTransferIndication.wf [some (.num 1)] = true ∧
    expeditedTransferIndication.wf [some (.num 3)] = false := by decide

/-- Reporting Thresholds with an empty flag octet is rejected. -/
example : reportingThresholds.wf [some (.num 0), none, none, none, none] = false := by decide

/-- A delay tolerant Reporting Suggestion carries the Reporting Time Info. -/
example : reportingSuggestionInfo.wf [some (.num 0), some (.num 60)] = true ∧
    reportingSuggestionInfo.wf [some (.num 1), some (.num 60)] = false := by decide

end FiveGLean.TS29244.Ie
