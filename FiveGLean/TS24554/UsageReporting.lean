/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 24.554 clause 7.6: usage information reporting over PC3ach

When the UE sends its usage information report list, which items a report carries, and how
the 5G DDNMF CTF (ADF) answers. Generated blocks of the same shape state, for each traffic
section of the report, which items are present.
-/

namespace FiveGLean.TS24554.Usage

/-! ## Transport (7.6.1) and general (7.6.2.1.1) -/

@[req "REQ-24554-7.6.1-001" "REQ-24554-7.6.1-002"]
def transport : String × List String := ("HTTP/1.1", ["request body", "response body"])

/-- The report is built from the configuration and sent to the ADF of the home network. -/
@[req "REQ-24554-7.6.2.1.1-001" "REQ-24554-7.6.2.1.1-002"]
def adfNetwork (snpnSubscribed : Bool) : String := if snpnSubscribed then "subscribed SNPN" else "HPLMN"

/-! ## When to send (7.6.2.1.2) -/

structure ReportState where
  inCoverage : Bool := true
  periodElapsed : Bool := true
  windowElapsed : Bool := false
  connected : Bool := false
  hasUsage : Bool := true
  deriving Repr, DecidableEq

/-- Within the reporting window only a connected UE sends; once it has elapsed the UE sends
regardless of its RRC state. -/
@[req "REQ-24554-7.6.2.1.2-001" "REQ-24554-7.6.2.1.2-002" "REQ-24554-7.6.2.1.2-003"
  "REQ-24554-7.6.2.1.2-004"]
def shallReport (s : ReportState) : Bool :=
  s.inCoverage && s.periodElapsed && s.hasUsage && (s.windowElapsed || s.connected)

@[req "REQ-24554-7.6.2.1.2-005" "REQ-24554-7.6.2.1.2-006" "REQ-24554-7.6.2.1.2-007"
  "REQ-24554-7.6.2.1.2-008"]
theorem report_after_window (s : ReportState) (a : s.inCoverage = true)
    (b : s.periodElapsed = true) (c : s.windowElapsed = true) (d : s.hasUsage = true) :
    shallReport s = true := by simp [shallReport, a, b, c, d]

/-- The configured ADF address wins over the discovered 5G DDNMF. -/
@[req "REQ-24554-7.6.2.1.2-009" "REQ-24554-7.6.2.1.2-010" "REQ-24554-7.6.2.1.2-011"]
def adfAddress (configured : Option Nat) (discovered : Nat) : Nat := configured.getD discovered

/-! ## Report contents -/

structure Config where
  timestamps : Bool := false
  radioParameters : Bool := false
  groupParameters : Bool := false
  deriving Repr, DecidableEq

inductive Item where
  | transactionId | sequenceNumber | coverageState | moveTime | cellId | cellStartTime
  | groupL2Id | groupIp | sourceIp | sourceL2 | peerIdentities
  | amount | coverageFlag | firstTimestamp | radioResources | radioFrequency
  | start | stop | parameters | newParameters | newParametersTime | newParametersAmount
  | relayedAmount | firstRelayTime | areaRadioParameters | applicationData
  deriving Repr, DecidableEq

/-- The head of a report. `moved`: the time stamps of coverage changes are configured and
there is a move to report; only then, and only when the location list is configured and the
UE camped on or used a cell (`camped`), does the move carry the cells. -/
@[req "REQ-24554-7.6.2.1.2-012" "REQ-24554-7.6.2.1.2-013" "REQ-24554-7.6.2.1.2-014"
  "REQ-24554-7.6.2.1.2-015"]
def headerItems (moved camped : Bool) : List Item :=
  [.transactionId, .sequenceNumber] ++
  (if moved then
    [.coverageState, .moveTime] ++ (if camped then [.cellId, .cellStartTime] else [])
  else [])

@[req "REQ-24554-7.6.2.1.2-016" "REQ-24554-7.6.2.1.2-017"]
theorem header_cell :
    .cellId ∈ headerItems true true ∧ .cellStartTime ∈ headerItems true true := by decide

/-- Without a configured coverage change the report head names no coverage state and no
cell. -/
theorem header_without_move (camped : Bool) :
    headerItems false camped = [.transactionId, .sequenceNumber] := rfl

/-- Group parameters and the transmitters of a group. -/
@[req "REQ-24554-7.6.2.1.2-018" "REQ-24554-7.6.2.1.2-019" "REQ-24554-7.6.2.1.2-020"
  "REQ-24554-7.6.2.1.2-021"]
def groupItems (c : Config) (sent received groupcast : Bool) : List Item :=
  (if c.groupParameters then [.groupL2Id, .groupIp, .sourceIp, .sourceL2] else []) ++
  (if (sent || received) && c.timestamps then [.firstTimestamp] else []) ++
  (if received && groupcast then [.peerIdentities] else [])

/-- The identities reported for unicast, including the relay case. -/
@[req "REQ-24554-7.6.2.1.2-062" "REQ-24554-7.6.2.1.2-063" "REQ-24554-7.6.2.1.2-064"
  "REQ-24554-7.6.2.1.2-065"]
def unicastItems (c : Config) (sent received : Bool) : List Item :=
  [.sourceIp, .sourceL2, .peerIdentities] ++
  (if (sent || received) && c.timestamps then [.firstTimestamp] else [])

@[req "REQ-24554-7.6.2.1.2-066"]
theorem unicast_identities (c : Config) (s r : Bool) :
    .peerIdentities ∈ unicastItems c s r := by simp [unicastItems]

inductive Direction where
  | tx | rx
  deriving Repr, DecidableEq

inductive Place where
  | cell | outOfCoverage | inCoverage
  deriving Repr, DecidableEq

/-- One traffic section: direction indication, amount, cell, and the optional first time
stamp and radio parameters. -/
def trafficItems (_d : Direction) (p : Place) (c : Config) : List Item :=
  [.coverageFlag, .amount] ++
  (if p = .cell then [.cellId] else []) ++
  (if c.timestamps then [.firstTimestamp] else []) ++
  (if c.radioParameters then
    (if p = .outOfCoverage then [.radioFrequency] else [.radioResources, .radioFrequency])
  else [])

def flowItems (_d : Direction) (changed : Bool) : List Item :=
  [.start, .stop, .parameters, .amount] ++
  (if changed then [.newParametersTime, .newParameters, .newParametersAmount] else [])

/-! ## Traffic and QoS flow sections -/

@[req "REQ-24554-7.6.2.1.2-022" "REQ-24554-7.6.2.1.2-023"
  "REQ-24554-7.6.2.1.2-024" "REQ-24554-7.6.2.1.2-025"]
theorem groupTxCell (c : Config) :
    .amount ∈ trafficItems .tx .cell c ∧
    (.firstTimestamp ∈ trafficItems .tx .cell c ↔ c.timestamps = true) := by
  cases h : c.timestamps <;> cases r : c.radioParameters <;> simp [trafficItems, h, r]

@[req "REQ-24554-7.6.2.1.2-026"]
theorem groupTxCell2 (c : Config) :
    .amount ∈ trafficItems .tx .cell c ∧
    (.firstTimestamp ∈ trafficItems .tx .cell c ↔ c.timestamps = true) := by
  cases h : c.timestamps <;> cases r : c.radioParameters <;> simp [trafficItems, h, r]

@[req "REQ-24554-7.6.2.1.2-027" "REQ-24554-7.6.2.1.2-028"
  "REQ-24554-7.6.2.1.2-029"]
theorem groupTxOutOfCell (c : Config) :
    .amount ∈ trafficItems .tx .outOfCoverage c ∧
    (.firstTimestamp ∈ trafficItems .tx .outOfCoverage c ↔ c.timestamps = true) := by
  cases h : c.timestamps <;> cases r : c.radioParameters <;> simp [trafficItems, h, r]

@[req "REQ-24554-7.6.2.1.2-030" "REQ-24554-7.6.2.1.2-031"
  "REQ-24554-7.6.2.1.2-032" "REQ-24554-7.6.2.1.2-033"]
theorem groupTxInCoverage (c : Config) :
    .amount ∈ trafficItems .tx .inCoverage c ∧
    (.firstTimestamp ∈ trafficItems .tx .inCoverage c ↔ c.timestamps = true) := by
  cases h : c.timestamps <;> cases r : c.radioParameters <;> simp [trafficItems, h, r]

@[req "REQ-24554-7.6.2.1.2-034" "REQ-24554-7.6.2.1.2-035"
  "REQ-24554-7.6.2.1.2-036"]
theorem groupTxOut (c : Config) :
    .amount ∈ trafficItems .tx .outOfCoverage c ∧
    (.firstTimestamp ∈ trafficItems .tx .outOfCoverage c ↔ c.timestamps = true) := by
  cases h : c.timestamps <;> cases r : c.radioParameters <;> simp [trafficItems, h, r]

@[req "REQ-24554-7.6.2.1.2-037" "REQ-24554-7.6.2.1.2-038"
  "REQ-24554-7.6.2.1.2-039" "REQ-24554-7.6.2.1.2-040"]
theorem groupRxCell (c : Config) :
    .amount ∈ trafficItems .rx .cell c ∧
    (.firstTimestamp ∈ trafficItems .rx .cell c ↔ c.timestamps = true) := by
  cases h : c.timestamps <;> cases r : c.radioParameters <;> simp [trafficItems, h, r]

@[req "REQ-24554-7.6.2.1.2-041"]
theorem groupRxCell2 (c : Config) :
    .amount ∈ trafficItems .rx .cell c ∧
    (.firstTimestamp ∈ trafficItems .rx .cell c ↔ c.timestamps = true) := by
  cases h : c.timestamps <;> cases r : c.radioParameters <;> simp [trafficItems, h, r]

@[req "REQ-24554-7.6.2.1.2-042" "REQ-24554-7.6.2.1.2-043"
  "REQ-24554-7.6.2.1.2-044"]
theorem groupRxOutOfCell (c : Config) :
    .amount ∈ trafficItems .rx .outOfCoverage c ∧
    (.firstTimestamp ∈ trafficItems .rx .outOfCoverage c ↔ c.timestamps = true) := by
  cases h : c.timestamps <;> cases r : c.radioParameters <;> simp [trafficItems, h, r]

@[req "REQ-24554-7.6.2.1.2-045" "REQ-24554-7.6.2.1.2-046"
  "REQ-24554-7.6.2.1.2-047" "REQ-24554-7.6.2.1.2-048"]
theorem groupRxInCoverage (c : Config) :
    .amount ∈ trafficItems .rx .inCoverage c ∧
    (.firstTimestamp ∈ trafficItems .rx .inCoverage c ↔ c.timestamps = true) := by
  cases h : c.timestamps <;> cases r : c.radioParameters <;> simp [trafficItems, h, r]

@[req "REQ-24554-7.6.2.1.2-049" "REQ-24554-7.6.2.1.2-050"
  "REQ-24554-7.6.2.1.2-051"]
theorem groupRxOut (c : Config) :
    .amount ∈ trafficItems .rx .outOfCoverage c ∧
    (.firstTimestamp ∈ trafficItems .rx .outOfCoverage c ↔ c.timestamps = true) := by
  cases h : c.timestamps <;> cases r : c.radioParameters <;> simp [trafficItems, h, r]

@[req "REQ-24554-7.6.2.1.2-067" "REQ-24554-7.6.2.1.2-068"
  "REQ-24554-7.6.2.1.2-069" "REQ-24554-7.6.2.1.2-070"]
theorem unicastTxCell (c : Config) :
    .amount ∈ trafficItems .tx .cell c ∧
    (.firstTimestamp ∈ trafficItems .tx .cell c ↔ c.timestamps = true) := by
  cases h : c.timestamps <;> cases r : c.radioParameters <;> simp [trafficItems, h, r]

@[req "REQ-24554-7.6.2.1.2-071"]
theorem unicastTxCell2 (c : Config) :
    .amount ∈ trafficItems .tx .cell c ∧
    (.firstTimestamp ∈ trafficItems .tx .cell c ↔ c.timestamps = true) := by
  cases h : c.timestamps <;> cases r : c.radioParameters <;> simp [trafficItems, h, r]

@[req "REQ-24554-7.6.2.1.2-072" "REQ-24554-7.6.2.1.2-073"
  "REQ-24554-7.6.2.1.2-074"]
theorem unicastTxOutOfCell (c : Config) :
    .amount ∈ trafficItems .tx .outOfCoverage c ∧
    (.firstTimestamp ∈ trafficItems .tx .outOfCoverage c ↔ c.timestamps = true) := by
  cases h : c.timestamps <;> cases r : c.radioParameters <;> simp [trafficItems, h, r]

@[req "REQ-24554-7.6.2.1.2-075" "REQ-24554-7.6.2.1.2-076"
  "REQ-24554-7.6.2.1.2-077" "REQ-24554-7.6.2.1.2-078"]
theorem unicastTxInCoverage (c : Config) :
    .amount ∈ trafficItems .tx .inCoverage c ∧
    (.firstTimestamp ∈ trafficItems .tx .inCoverage c ↔ c.timestamps = true) := by
  cases h : c.timestamps <;> cases r : c.radioParameters <;> simp [trafficItems, h, r]

@[req "REQ-24554-7.6.2.1.2-079" "REQ-24554-7.6.2.1.2-080"
  "REQ-24554-7.6.2.1.2-081"]
theorem unicastTxOut (c : Config) :
    .amount ∈ trafficItems .tx .outOfCoverage c ∧
    (.firstTimestamp ∈ trafficItems .tx .outOfCoverage c ↔ c.timestamps = true) := by
  cases h : c.timestamps <;> cases r : c.radioParameters <;> simp [trafficItems, h, r]

@[req "REQ-24554-7.6.2.1.2-082" "REQ-24554-7.6.2.1.2-083"
  "REQ-24554-7.6.2.1.2-084" "REQ-24554-7.6.2.1.2-085"]
theorem unicastRxCell (c : Config) :
    .amount ∈ trafficItems .rx .cell c ∧
    (.firstTimestamp ∈ trafficItems .rx .cell c ↔ c.timestamps = true) := by
  cases h : c.timestamps <;> cases r : c.radioParameters <;> simp [trafficItems, h, r]

@[req "REQ-24554-7.6.2.1.2-086"]
theorem unicastRxCell2 (c : Config) :
    .amount ∈ trafficItems .rx .cell c ∧
    (.firstTimestamp ∈ trafficItems .rx .cell c ↔ c.timestamps = true) := by
  cases h : c.timestamps <;> cases r : c.radioParameters <;> simp [trafficItems, h, r]

@[req "REQ-24554-7.6.2.1.2-087" "REQ-24554-7.6.2.1.2-088"
  "REQ-24554-7.6.2.1.2-089"]
theorem unicastRxOutOfCell (c : Config) :
    .amount ∈ trafficItems .rx .outOfCoverage c ∧
    (.firstTimestamp ∈ trafficItems .rx .outOfCoverage c ↔ c.timestamps = true) := by
  cases h : c.timestamps <;> cases r : c.radioParameters <;> simp [trafficItems, h, r]

@[req "REQ-24554-7.6.2.1.2-090" "REQ-24554-7.6.2.1.2-091"
  "REQ-24554-7.6.2.1.2-092" "REQ-24554-7.6.2.1.2-093"]
theorem unicastRxInCoverage (c : Config) :
    .amount ∈ trafficItems .rx .inCoverage c ∧
    (.firstTimestamp ∈ trafficItems .rx .inCoverage c ↔ c.timestamps = true) := by
  cases h : c.timestamps <;> cases r : c.radioParameters <;> simp [trafficItems, h, r]

@[req "REQ-24554-7.6.2.1.2-094" "REQ-24554-7.6.2.1.2-095"
  "REQ-24554-7.6.2.1.2-096"]
theorem unicastRxOut (c : Config) :
    .amount ∈ trafficItems .rx .outOfCoverage c ∧
    (.firstTimestamp ∈ trafficItems .rx .outOfCoverage c ↔ c.timestamps = true) := by
  cases h : c.timestamps <;> cases r : c.radioParameters <;> simp [trafficItems, h, r]

@[req "REQ-24554-7.6.2.1.2-052" "REQ-24554-7.6.2.1.2-053"
  "REQ-24554-7.6.2.1.2-054" "REQ-24554-7.6.2.1.2-055"]
theorem groupFlowTx (changed : Bool) :
    .start ∈ flowItems .tx changed ∧ .amount ∈ flowItems .tx changed ∧
    (.newParameters ∈ flowItems .tx changed ↔ changed = true) := by
  cases changed <;> decide

@[req "REQ-24554-7.6.2.1.2-056"]
theorem groupFlowTx2 (changed : Bool) :
    .start ∈ flowItems .tx changed ∧ .amount ∈ flowItems .tx changed ∧
    (.newParameters ∈ flowItems .tx changed ↔ changed = true) := by
  cases changed <;> decide

@[req "REQ-24554-7.6.2.1.2-057" "REQ-24554-7.6.2.1.2-058"
  "REQ-24554-7.6.2.1.2-059" "REQ-24554-7.6.2.1.2-060"]
theorem groupFlowRx (changed : Bool) :
    .start ∈ flowItems .rx changed ∧ .amount ∈ flowItems .rx changed ∧
    (.newParameters ∈ flowItems .rx changed ↔ changed = true) := by
  cases changed <;> decide

@[req "REQ-24554-7.6.2.1.2-061"]
theorem groupFlowRx2 (changed : Bool) :
    .start ∈ flowItems .rx changed ∧ .amount ∈ flowItems .rx changed ∧
    (.newParameters ∈ flowItems .rx changed ↔ changed = true) := by
  cases changed <;> decide

@[req "REQ-24554-7.6.2.1.2-101" "REQ-24554-7.6.2.1.2-102"
  "REQ-24554-7.6.2.1.2-103" "REQ-24554-7.6.2.1.2-104"]
theorem unicastFlowTx (changed : Bool) :
    .start ∈ flowItems .tx changed ∧ .amount ∈ flowItems .tx changed ∧
    (.newParameters ∈ flowItems .tx changed ↔ changed = true) := by
  cases changed <;> decide

@[req "REQ-24554-7.6.2.1.2-105"]
theorem unicastFlowTx2 (changed : Bool) :
    .start ∈ flowItems .tx changed ∧ .amount ∈ flowItems .tx changed ∧
    (.newParameters ∈ flowItems .tx changed ↔ changed = true) := by
  cases changed <;> decide

@[req "REQ-24554-7.6.2.1.2-106" "REQ-24554-7.6.2.1.2-107"
  "REQ-24554-7.6.2.1.2-108" "REQ-24554-7.6.2.1.2-109"]
theorem unicastFlowRx (changed : Bool) :
    .start ∈ flowItems .rx changed ∧ .amount ∈ flowItems .rx changed ∧
    (.newParameters ∈ flowItems .rx changed ↔ changed = true) := by
  cases changed <;> decide

@[req "REQ-24554-7.6.2.1.2-110"]
theorem unicastFlowRx2 (changed : Bool) :
    .start ∈ flowItems .rx changed ∧ .amount ∈ flowItems .rx changed ∧
    (.newParameters ∈ flowItems .rx changed ↔ changed = true) := by
  cases changed <;> decide

/-- What a relay reports per cell. -/
@[req "REQ-24554-7.6.2.1.2-097" "REQ-24554-7.6.2.1.2-098" "REQ-24554-7.6.2.1.2-099"
  "REQ-24554-7.6.2.1.2-100"]
def relayItems (c : Config) : List Item :=
  [.cellId, .relayedAmount, .firstRelayTime] ++
  (if c.radioParameters then [.radioResources, .radioFrequency] else [])

@[req "REQ-24554-7.6.2.1.2-111" "REQ-24554-7.6.2.1.2-112"]
def extraItems (areaParametersUsed : Bool) (applicationData : List (List UInt8)) : List Item :=
  (if areaParametersUsed then [.areaRadioParameters] else []) ++
  applicationData.map fun _ => .applicationData

/-! ## Answers of the ADF (7.6.2.1.3 to 7.6.2.1.6) -/

inductive Response where
  | accepted (transaction : Nat)
  | rejected (transaction : Nat) (cause : Nat)
  deriving Repr, DecidableEq

@[req "REQ-24554-7.6.2.1.3-001" "REQ-24554-7.6.2.1.5-001" "REQ-24554-7.6.2.1.5-002"
  "REQ-24554-7.6.2.1.5-003"]
def answer (transaction : Nat) (failure : Option Nat) : Response :=
  match failure with
  | none => .accepted transaction
  | some c => .rejected transaction c

/-- Cause #3, invalid message format, stops reporting until the UE is powered off and on
again or the USIM is removed. -/
@[req "REQ-24554-7.6.2.1.6-001"]
def reportingBlocked (cause : Nat) (poweredCycled usimRemoved : Bool) : Bool :=
  cause == 3 && !poweredCycled && !usimRemoved

/-- The procedure ends only with a response for the transaction that was sent:
`some true` on an accept, `some false` on a reject (7.6.2.1.4, 7.6.2.1.6). -/
def outcome (sent : Nat) : Response → Option Bool
  | .accepted t => if t = sent then some true else none
  | .rejected t _ => if t = sent then some false else none

theorem outcome_of_answer (sent : Nat) (failure : Option Nat) :
    outcome sent (answer sent failure) = some failure.isNone := by
  cases failure <;> simp [answer, outcome]

end FiveGLean.TS24554.Usage
