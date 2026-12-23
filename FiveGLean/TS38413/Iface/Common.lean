/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38413.Iface.Types

/-!
# Shared parts of the NG-RAN node and AMF models

Error Indication (clause 8.7.5), the NG Reset items (clause 8.7.4), the
checks on the Allowed and Partially Allowed NSSAI (clauses 8.6.x.3) and the
generic "use this IE" effect.
-/

namespace FiveGLean.TS38413.Iface

open FiveGLean.ASN1 FiveGLean.TS38413 FiveGLean.Spec

/-! ## Error Indication (clause 8.7.5) -/

/-- Content of an ERROR INDICATION to send. `ids` holds the AMF UE NGAP ID and the
RAN UE NGAP ID when the procedure uses UE-associated signalling. -/
structure EiContent where
  ids : Option (Nat × Nat) := none
  cause : Option Cause := none
  diag : Option CritDiag := none
  tmsi : Option Val := none
  deriving Repr, Inhabited, BEq

/-- The ERROR INDICATION message shall contain at least the Cause or the
Criticality Diagnostics IE; with UE-associated signalling both UE NGAP IDs are
included. `none` when the content is not valid. -/
@[req "REQ-38413-8.7.5.2-001"]
def EiContent.toMsg (c : EiContent) : Option NgMsg :=
  if c.cause.isNone && c.diag.isNone then none
  else some (mkMsg .errorIndication .initiating
    ((match c.ids with
      | some (a, r) => [ie idAMFUENGAPID .ignore (.int a), ie idRANUENGAPID .ignore (.int r)]
      | none => []) ++
     (c.cause.map fun x => ie idCause .ignore (causeVal x)).toList ++
     (c.diag.map fun d => ie idCriticalityDiagnostics .ignore (critDiagVal d)).toList ++
     (c.tmsi.map fun t => ie idFiveGSTMSI .ignore t).toList))

/-- The "appropriate cause" when UE NGAP IDs are not correct: `Unknown local UE NGAP ID`
when the local ID is unknown, `Inconsistent remote UE NGAP ID` otherwise. -/
@[req "REQ-38413-8.7.5.2-004"]
def apErrorCause (tbl : List Conn) (loc : Nat) : Cause :=
  if tbl.any (fun c => c.loc == some loc) then .radioNetwork causeInconsistentRemoteUeNgapId
  else .radioNetwork causeUnknownLocalUeNgapId

/-- Received ERROR INDICATION: the UE NGAP IDs when present, the 5G-S-TMSI, cause
and diagnostics. `none` if neither the Cause nor the Criticality Diagnostics IE is present. -/
structure EiRx where
  amf : Option Nat
  ran : Option Nat
  tmsi : Option Val
  cause : Option Cause
  diag : Option CritDiag
  deriving Repr, BEq

def eiOf (m : NgMsg) : Option EiRx :=
  let cause := (m.find? idCause).bind causeOf
  let diag := (m.find? idCriticalityDiagnostics).bind critDiagOf
  if cause.isNone && diag.isNone then none
  else some ⟨m.amfUeId, m.ranUeId, m.find? idFiveGSTMSI, cause, diag⟩

/-- The UE identification of a received ERROR INDICATION: for an NB-IoT UE with Control
Plane CIoT 5GS Optimisation the 5G-S-TMSI is used to identify the UE. -/
inductive UeRef where
  | byTmsi (t : Val)
  | byIds (amf ran : Option Nat)
  deriving Repr, BEq

@[req "REQ-38413-8.7.5.2-003"]
def EiRx.ueRef (e : EiRx) : UeRef :=
  match e.tmsi with
  | some t => .byTmsi t
  | none => .byIds e.amf e.ran

/-- Whether a connection with the same identifiers is in the list. -/
def inConns (l : List Conn) (c : Conn) : Bool := l.any fun r => r.loc == c.loc && r.rem == c.rem

/-! ## NG Reset items (clause 8.7.4) -/

def ConnItem.isEmpty (it : ConnItem) : Bool := it.1.isNone && it.2.isNone

/-- The (AMF UE NGAP ID, RAN UE NGAP ID) pair of a connection, as seen by a node
(`gnb = true`: local is the RAN UE NGAP ID). -/
def connIds (gnb : Bool) (c : Conn) : ConnItem := if gnb then (c.rem, c.loc) else (c.loc, c.rem)

/-- A non-empty item identifies the connections that have the AMF UE NGAP ID and/or
the RAN UE NGAP ID it carries. -/
@[req "REQ-38413-8.7.4.4.1-001" "REQ-38413-8.7.4.4.2-001"]
def itemMatches (gnb : Bool) (it : ConnItem) (c : Conn) : Bool :=
  !it.isEmpty && (it.1.isNone || it.1 == (connIds gnb c).1) &&
    (it.2.isNone || it.2 == (connIds gnb c).2)

def scopeMatches (gnb : Bool) : ResetScope → Conn → Bool
  | .all, _ => true
  | .part items, c => items.any (itemMatches gnb · c)

/-- Split the connections into those kept and those released by the reset. -/
def splitScope (gnb : Bool) (s : ResetScope) (tbl : List Conn) : List Conn × List Conn :=
  (tbl.filter (!scopeMatches gnb s ·), tbl.filter (scopeMatches gnb s ·))

@[req "REQ-38413-8.7.4.2.1-009" "REQ-38413-8.7.4.2.1-010" "REQ-38413-8.7.4.2.2-010"
  "REQ-38413-8.7.4.2.2-011"]
def resetItemVal (it : ConnItem) : Val := mkSeq [it.1.map (.int ·), it.2.map (.int ·), none]

def resetItemOf (v : Val) : ConnItem := ((comp? v 0).bind nat?, (comp? v 1).bind nat?)

def resetScopeVal : ResetScope → Val
  | .all => .choice 0 (.enum 0)
  | .part items => .choice 1 (.seqOf (items.map fun i => resetItemVal (i.1, i.2)))

/-- The scope of a received NG RESET (`Reset Type` IE). -/
def resetScopeOf (m : NgMsg) : Option ResetScope :=
  match m.find? idResetType with
  | some (.choice 0 _) => some .all
  | some (.choice 1 (.seqOf l)) => some (.part (l.map resetItemOf))
  | _ => none

/-- The NG RESET message. -/
def resetMsg (cause : Cause) (s : ResetScope) : NgMsg :=
  mkMsg .ngReset .initiating
    [ie idCause .ignore (causeVal cause), ie idResetType .reject (resetScopeVal s)]

/-- The items of the NG RESET ACKNOWLEDGE: same order as received, unknown connections
included; empty items are returned only when `echoEmpty` (they may be omitted). Each
item carries exactly the identifiers of the received item. -/
@[req "REQ-38413-8.7.4.2.1-007" "REQ-38413-8.7.4.2.1-008" "REQ-38413-8.7.4.2.2-008"
  "REQ-38413-8.7.4.2.2-009"]
def ackItems (echoEmpty : Bool) (items : List ConnItem) : List ConnItem :=
  items.filter fun it => echoEmpty || !it.isEmpty

/-- The NG RESET ACKNOWLEDGE for a scope. -/
@[req "REQ-38413-8.7.4.2.1-006" "REQ-38413-8.7.4.2.2-007" "REQ-38413-8.7.4.4.1-002"
  "REQ-38413-8.7.4.4.2-002"]
def resetAckMsg (echoEmpty : Bool) : ResetScope → NgMsg
  | .all => mkMsg .ngReset .successful []
  | .part items =>
    -- the list is not empty in the ASN.1: it is left out when no item remains
    mkMsg .ngReset .successful
      (if (ackItems echoEmpty items).isEmpty then []
       else [ie idUEAssociatedLogicalNGConnectionList .ignore
        (.seqOf ((ackItems echoEmpty items).map fun i => resetItemVal (i.1, i.2)))])

/-- The two UE NGAP IDs of a received UE-associated message, when it carries both: an ERROR
INDICATION in response to it includes them. -/
@[req "REQ-38413-8.7.5.2-002"]
def ueIdsOf (m : NgMsg) : Option (Nat × Nat) :=
  m.amfUeId.bind fun a => m.ranUeId.map (a, ·)

/-! ## NSSAI checks of clauses 8.6.1.3, 8.6.2.3 and 8.6.5.3 -/

/-- At most eight S-NSSAIs in the Allowed and Partially Allowed NSSAI together. -/
def nssaiTooMany (allowed partial_ : List SNssai) : Bool := allowed.length + partial_.length > 8

/-- An S-NSSAI of the Partially Allowed NSSAI is also in the Allowed NSSAI. -/
def nssaiOverlap (allowed partial_ : List SNssai) : Bool := partial_.any (allowed.contains ·)

/-- The message with a Partially Allowed NSSAI IE violates one of the two limits. -/
def nssaiViolation (m : NgMsg) : Bool :=
  match (m.find? idPartiallyAllowedNSSAI).bind nssaiListOf with
  | none => false
  | some p =>
    let a := ((m.find? idAllowedNSSAI).bind nssaiListOf).getD []
    nssaiTooMany a p || nssaiOverlap a p

/-! ## "Use this IE" effects -/

/-- The IEs of `m` that a node hands to the function that uses them: those of
`always` unconditionally, those of `cond` when the node supports them. -/
def usedIes (supports : Nat → Bool) (m : NgMsg) (always cond : List Nat) : List NgIE :=
  m.ies.filter fun i => always.contains i.id || (cond.contains i.id && supports i.id)

/-- Effect list `useIe ep id v` for the used IEs. -/
def useEffects {o : Type} (mk : EP → Nat → Val → o) (supports : Nat → Bool) (m : NgMsg)
    (always cond : List Nat) : List o :=
  (usedIes supports m always cond).map fun i => mk m.ep i.id i.val

end FiveGLean.TS38413.Iface
