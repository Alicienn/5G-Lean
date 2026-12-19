/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.SM.NetAuthRemote

/-!
# TS 24.501 clauses 6.3.1, 6.3.1A, 6.5 and 6.6: the machines

The UE side machine (`ueMachine`, timer T3586) and the SMF side machine (`smfMachine`, timers
T3590 and T3594) are `TimedMachine`s that dispatch their inputs to the handlers of
`NetAuthAa`, `NetAuthStatus` and `NetAuthRemote`.
-/

namespace FiveGLean.TS24501.SM.NetAuth

open FiveGLean.Core FiveGLean.TS24501.SM FiveGLean.TS24501.SM.ModRel FiveGLean.Spec

/-- The inputs of the UE side machine. -/
inductive UeIn where
  | rxNet (cmd : NetCmd) (payload : Payload) (payloadType : Option Nat)
  | upperResponse (k : AaKind) (payload : Payload)
  | rxStatus (cause pti : Nat)
  | startReport (connected disconnected : List RemoteUeInfo) (overN1 : Bool)
  | rxReportResponse (pti : Nat) (eap : Option Payload)
  | rxRelCommand (psi : Nat)
  | n1Release
  deriving Repr

/-- The inputs of the SMF side machine. -/
inductive SmfIn where
  | start (k : AaKind) (payload : Payload) (payloadType : Option Nat)
  | rxComplete (k : AaKind) (payload : Payload)
  | rxRelRequest (psi : Nat)
  | result (k : AaKind) (res : Result) (payload : Payload)
  | rxStatus (cause pti : Nat)
  | rxReport (pti : Nat) (eapFromDn : Option Payload)
  deriving Repr

def ueHandle (cfg : UeConfig) (_ctx : TCtx UeTimer) (st : UeSt) : TEvent UeIn UeTimer → UeStep
  | .expiry .t3586 => ueRepExpiry cfg st
  | .expiry _ => (st, [], [])
  | .input (.rxNet c p ty) => ueRx cfg st c p ty
  | .input (.upperResponse k p) => ueComplete st k p
  | .input (.rxStatus c pti) => ueStatus st c pti
  | .input (.startReport a b o) => ueStartReport cfg st a b o
  | .input (.rxReportResponse pti e) => ueRxResponse st pti e
  | .input (.rxRelCommand psi) => ueRepRelCommand st psi
  | .input .n1Release => ueRepN1Release cfg st

def smfHandle (cfg : SmfConfig) (_ctx : TCtx SmfTimer) (st : SmfSt) :
    TEvent SmfIn SmfTimer → SmfStep
  | .expiry t => smfExpiry cfg st t
  | .input (.start k p ty) => smfStart cfg st k p ty
  | .input (.rxComplete k p) => smfRxComplete st k p
  | .input (.rxRelRequest psi) => smfRelRequest st psi
  | .input (.result k r p) => smfResult st k r p
  | .input (.rxStatus c pti) => smfStatus st c pti
  | .input (.rxReport pti e) => smfRxReport st pti e

/-- The UE machine of one PDU session. -/
def ueMachine (cfg : UeConfig) (init : UeSt) : TimedMachine UeSt UeIn Out UeTimer where
  init := init
  handle := ueHandle cfg

/-- The SMF machine of one PDU session. -/
def smfMachine (cfg : SmfConfig) (init : SmfSt) : TimedMachine SmfSt SmfIn SmfOut SmfTimer where
  init := init
  handle := smfHandle cfg

end FiveGLean.TS24501.SM.NetAuth
