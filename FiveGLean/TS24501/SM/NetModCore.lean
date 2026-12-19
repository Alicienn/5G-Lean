/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.SM.ModRelBackoff
import FiveGLean.TS24501.SM.GenPti
import FiveGLean.TS24501.SM.EstQos

/-!
# TS 24.501 clause 6.3.2: network-requested PDU session modification, shared vocabulary

Clause map of the `NetMod*` modules:

* `NetModCore` (this file): what triggers the procedure, the 5GSM causes, the PTI of the
  command, the bounds of the procedure;
* `NetModMbs` (6.3.2.2, MBS items): the Received MBS container of the command;
* `NetModCommand` (6.3.2.2): the SMF builds the PDU SESSION MODIFICATION COMMAND;
* `NetModSmf` (6.3.2.3 SMF items, 6.3.2.4 last item, 6.3.2.5): the SMF side as a `TimedMachine`
  over `SmfTimer` (T3591, T3593);
* `NetModUeRecv` (6.3.2.3): effects of the receipt of the command in the UE (back-off timers,
  always-on, stored values, MBS, upper layers, re-establishment after cause #39);
* `NetModUeEps` (6.3.2.3): checks of the mapped EPS bearer contexts;
* `NetModUeQos` (6.3.2.4): checks of the QoS rules and QoS flow descriptions;
* `NetModUe` (6.3.2.3, 6.3.2.4, 6.3.2.6): UE decision (complete or command reject), abnormal
  cases;
* `NetModProofs`, `NetModTests`.
-/

namespace FiveGLean.TS24501.SM.NetMod

open FiveGLean.Core FiveGLean.TS24501.SM FiveGLean.TS24501.SM.ModRel FiveGLean.Spec

/-- What triggered the network-requested PDU session modification procedure: a PDU SESSION
MODIFICATION REQUEST of the UE (with its PTI), or the network itself. -/
inductive Trigger where
  | ueRequested (pti : Pti)
  | network
  deriving DecidableEq, Repr

def Trigger.byUe : Trigger → Bool
  | .ueRequested _ => true
  | .network => false

/-- The PTI of the PDU SESSION MODIFICATION COMMAND: the PTI of the PDU SESSION MODIFICATION
REQUEST when the procedure is triggered by a UE-requested procedure, "No procedure transaction
identity assigned" otherwise (reusing the PTI rules of clause 6.2.1). -/
@[req "REQ-24501-6.3.2.2-035" "REQ-24501-6.3.2.2-048"]
def commandPti : Trigger → Pti
  | .ueRequested p => Gen.ptiToSend .command 0 (.receivedRequest p)
  | .network => Gen.ptiToSend .command 0 .none

-- The 5GSM cause values of clause 6.3.2 that are not in `ModRel.Cause`.
namespace Cause
/-- #41 semantic error in the TFT operation. -/
def semanticTft : Nat := 41
/-- #42 syntactical error in the TFT operation. -/
def syntacticalTft : Nat := 42
/-- #85 invalid mapped EPS bearer identity. -/
def invalidMappedEbi : Nat := 85
/-- The causes that a PDU SESSION MODIFICATION REQUEST deleting erroneous mapped EPS bearer
contexts or QoS rules may carry (NOTE 4 of clause 6.3.2.3 and NOTE 6 of clause 6.3.2.4). -/
def deletionCauses : List Nat := [41, 42, 44, 45, 83, 84, 85]
end Cause

/-- The number of retransmissions of the PDU SESSION MODIFICATION COMMAND: it is sent again on
the first four expiries of T3591 and the procedure is aborted on the fifth. -/
@[req "REQ-24501-6.3.2.5-002"]
def maxRetransmissions : Nat := 4

/-- The single SSC mode of a PDU session (only SSC mode 3 matters in clause 6.3.2). -/
inductive Ssc where
  | mode1 | mode2 | mode3
  deriving DecidableEq, Repr

/-- The alternative S-NSSAI IE carries either an alternative S-NSSAI or the replaced S-NSSAI. -/
inductive AltSnssai where
  | alternative
  | replaced
  deriving DecidableEq, Repr

end FiveGLean.TS24501.SM.NetMod
