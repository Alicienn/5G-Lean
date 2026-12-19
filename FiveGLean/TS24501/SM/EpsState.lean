/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.SM.Core

/-!
# TS 24.501 clause 6.1.3: transitions of the 5GSM sublayer states and procedure transaction states

Clause 6.1.3 describes the states in words and gives the transitions in the overview figures
6.1.3.2.1.1, 6.1.3.2.8.1, 6.1.3.3.1.1 and 6.1.3.3.7.1 (not available as text, see AMB
24501-SM-Eps-4). The transitions below are those of the procedures of clauses 6.3 and 6.4 that the
figures summarize, as computable step functions over `UeState`, `NetState` and `PtState`:

* `ueStep : UeState → UeEvent → Option UeState` and `ptUeStep` for the UE,
* `netStep : NetState → NetEvent → Option NetState` and `ptNetStep` for the network.

`none` means that the event is not handled in that state (ignored or an abnormal case that
another clause handles). Counters and timer values are in the procedure modules; here only the
events "timer expired for the last time" (`..Abort`) and "local release" appear.
-/

namespace FiveGLean.TS24501.SM.Eps

open FiveGLean.TS24501.SM

/-- Events of the UE side of the 5GSM sublayer. -/
inductive UeEvent where
  | sendEstablishmentRequest
  | receiveEstablishmentAccept
  | receiveEstablishmentReject
  | establishmentAbort
  | sendModificationRequest
  | receiveModificationCommand
  | receiveModificationReject
  | modificationAbort
  | sendReleaseRequest
  | receiveReleaseCommand
  | receiveReleaseReject
  | releaseAbort
  | localRelease
  deriving DecidableEq, Repr

/-- Transitions of the 5GSM sublayer state of a PDU session in the UE. -/
def ueStep : UeState → UeEvent → Option UeState
  | .pduSessionInactive, .sendEstablishmentRequest => some .pduSessionActivePending
  | .pduSessionActivePending, .receiveEstablishmentAccept => some .pduSessionActive
  | .pduSessionActivePending, .receiveEstablishmentReject => some .pduSessionInactive
  | .pduSessionActivePending, .establishmentAbort => some .pduSessionInactive
  | .pduSessionActive, .sendModificationRequest => some .pduSessionModificationPending
  | .pduSessionActive, .receiveModificationCommand => some .pduSessionActive
  | .pduSessionModificationPending, .receiveModificationCommand => some .pduSessionActive
  | .pduSessionModificationPending, .receiveModificationReject => some .pduSessionActive
  | .pduSessionModificationPending, .modificationAbort => some .pduSessionActive
  | .pduSessionActive, .sendReleaseRequest => some .pduSessionInactivePending
  | .pduSessionModificationPending, .sendReleaseRequest => some .pduSessionInactivePending
  | .pduSessionActive, .receiveReleaseCommand => some .pduSessionInactive
  | .pduSessionModificationPending, .receiveReleaseCommand => some .pduSessionInactive
  | .pduSessionInactivePending, .receiveReleaseCommand => some .pduSessionInactive
  | .pduSessionInactivePending, .receiveReleaseReject => some .pduSessionActive
  | .pduSessionInactivePending, .releaseAbort => some .pduSessionInactive
  | .pduSessionInactive, .localRelease => some .pduSessionInactive
  | .pduSessionActivePending, .localRelease => some .pduSessionInactive
  | .pduSessionActive, .localRelease => some .pduSessionInactive
  | .pduSessionInactivePending, .localRelease => some .pduSessionInactive
  | .pduSessionModificationPending, .localRelease => some .pduSessionInactive
  | _, _ => none

/-- The timer running in a state of the UE: T3580 (establishment), T3581 (modification) and T3582
(release). -/
def ueTimer : UeState → Option UeTimer
  | .pduSessionActivePending => some .t3580
  | .pduSessionModificationPending => some .t3581
  | .pduSessionInactivePending => some .t3582
  | _ => none

/-- Procedure transaction state of the UE: pending exactly while a UE-requested procedure of the
PDU session is in progress. -/
def ptUeOf : UeState → PtState
  | .pduSessionActivePending | .pduSessionModificationPending | .pduSessionInactivePending =>
    .procedureTransactionPending
  | _ => .procedureTransactionInactive

/-- Events of the network (SMF) side. -/
inductive NetEvent where
  | receiveEstablishmentRequestAccept
  | receiveEstablishmentRequestReject
  | receiveModificationRequest
  | sendModificationCommand
  | receiveModificationComplete
  | receiveModificationCommandReject
  | modificationAbort
  | sendReleaseCommand
  | receiveReleaseComplete
  | releaseAbort
  | localRelease
  deriving DecidableEq, Repr

/-- Transitions of the 5GSM sublayer state of a PDU session in the network. The state
PDU SESSION ACTIVE PENDING is not a state of the network (clause 6.1.3.3 has no such state): it is
never entered. -/
def netStep : NetState → NetEvent → Option NetState
  | .pduSessionInactive, .receiveEstablishmentRequestAccept => some .pduSessionActive
  | .pduSessionInactive, .receiveEstablishmentRequestReject => some .pduSessionInactive
  | .pduSessionActive, .receiveModificationRequest => some .pduSessionActive
  | .pduSessionActive, .sendModificationCommand => some .pduSessionModificationPending
  | .pduSessionModificationPending, .receiveModificationComplete => some .pduSessionActive
  | .pduSessionModificationPending, .receiveModificationCommandReject => some .pduSessionActive
  | .pduSessionModificationPending, .modificationAbort => some .pduSessionActive
  | .pduSessionActive, .sendReleaseCommand => some .pduSessionInactivePending
  | .pduSessionModificationPending, .sendReleaseCommand => some .pduSessionInactivePending
  | .pduSessionInactivePending, .receiveReleaseComplete => some .pduSessionInactive
  | .pduSessionInactivePending, .releaseAbort => some .pduSessionInactive
  | .pduSessionInactive, .localRelease => some .pduSessionInactive
  | .pduSessionActive, .localRelease => some .pduSessionInactive
  | .pduSessionInactivePending, .localRelease => some .pduSessionInactive
  | .pduSessionModificationPending, .localRelease => some .pduSessionInactive
  | _, _ => none

/-- The timer running in a state of the network: T3591 (modification) and T3592 (release). -/
def netTimer : NetState → Option SmfTimer
  | .pduSessionModificationPending => some .t3591
  | .pduSessionInactivePending => some .t3592
  | _ => none

/-- Procedure transaction state of the network: pending while a network-requested procedure of
the PDU session is in progress. -/
def ptNetOf : NetState → PtState
  | .pduSessionModificationPending | .pduSessionInactivePending => .procedureTransactionPending
  | _ => .procedureTransactionInactive

/-- One step of the UE machine on the pair (state, transaction state). -/
def ueRun (s : UeState) (es : List UeEvent) : Option UeState :=
  es.foldlM ueStep s

/-- One run of the network machine. -/
def netRun (s : NetState) (es : List NetEvent) : Option NetState :=
  es.foldlM netStep s

end FiveGLean.TS24501.SM.Eps
