/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38413.Message
import FiveGLean.TS38413.Iface.Ids

/-!
# NGAP interface management, paging and NAS transport: typed views (TS 38.413)

Typed views of the messages and IEs of clauses 8.5 to 8.8 that the behaviour of
the models depends on, and the builders of the messages that the models send.

## The `ASN1.Val` shapes relied upon

The generic PER decoder (`FiveGLean/ASN1/Schema.lean`) produces `ASN1.Val`.
The views assume the following shapes, which are those of the decoder:
* `SEQUENCE`: `.seq root ext`; `root` lists the components of the root in
  the order of the ASN.1 type, an absent `OPTIONAL` component is `none`
  (the `iE-Extensions` component is the last component of the root);
* `SEQUENCE OF`: `.seqOf elems`; `ENUMERATED`: `.enum index`;
  `INTEGER`: `.int`; `OCTET STRING`: `.octets`; `BIT STRING`: `.bits`;
  character strings: `.chars`; `CHOICE`: `.choice index value`;
* the items of a list of `ProtocolIE-SingleContainer` (lists of the NG Reset
  messages) are given as the value of the item, the container wrapper
  (`id`, `criticality`, open type) being removed by the layer that builds the
  `NgMsg`.

Identifiers (PLMN identity, TAC, ...) that the models only compare are
abstracted by natural numbers computed from their octets or bits. A view
returns `none` when the value does not have the expected shape.
-/

namespace FiveGLean.TS38413.Iface

open FiveGLean.ASN1 FiveGLean.TS38413 FiveGLean.Spec

/-! ## Decoding helpers -/

/-- Big-endian number of an octet string. -/
def natOfOctets (os : List UInt8) : Nat := os.foldl (fun a b => a * 256 + b.toNat) 0

/-- Big-endian number of a bit string. -/
def natOfBits (bs : List Bool) : Nat := bs.foldl (fun a b => a * 2 + (if b then 1 else 0)) 0

/-- Big-endian octets of `n` on `k` octets. -/
def octetsOfNat (n k : Nat) : List UInt8 :=
  (List.range k).reverse.map fun i => UInt8.ofNat (n / 256 ^ i % 256)

/-- Component `i` of the root of a `SEQUENCE` value (`none` when absent). -/
def comp? (v : Val) (i : Nat) : Option Val :=
  match v with
  | .seq root _ => (root[i]?).bind id
  | _ => none

/-- The elements of a `SEQUENCE OF`. -/
def elems? : Val → Option (List Val)
  | .seqOf l => some l
  | _ => none

/-- The index of an `ENUMERATED`. -/
def enum? : Val → Option Nat
  | .enum n => some n
  | _ => none

/-- A non-negative `INTEGER`. -/
def nat? : Val → Option Nat
  | .int i => if 0 ≤ i then some i.toNat else none
  | _ => none

/-- The number of an octet string. -/
def octetsNat? : Val → Option Nat
  | .octets os => some (natOfOctets os)
  | _ => none

/-- The number of a bit string. -/
def bitsNat? : Val → Option Nat
  | .bits bs => some (natOfBits bs)
  | _ => none

/-- Builders of values. -/
def mkSeq (root : List (Option Val)) : Val := .seq root []

/-! ## Identities, abstracted -/

/-- A tracking area identity: PLMN and TAC as numbers. -/
structure Tai where
  plmn : Nat
  tac : Nat
  deriving DecidableEq, Repr, Inhabited

/-- A GUAMI: PLMN, AMF Region ID, AMF Set ID, AMF Pointer. -/
structure Guami where
  plmn : Nat
  region : Nat
  set : Nat
  ptr : Nat
  deriving DecidableEq, Repr, Inhabited

/-- An S-NSSAI. -/
structure SNssai where
  sst : Nat
  sd : Option Nat
  deriving DecidableEq, Repr, Inhabited

/-- A transport layer address (bit string) of a TNL endpoint. -/
abbrev TnlAddr := List Bool

/-- `TAI`. -/
def taiOf (v : Val) : Option Tai := do
  let p ← octetsNat? (← comp? v 0)
  let t ← octetsNat? (← comp? v 1)
  pure ⟨p, t⟩

def taiVal (t : Tai) : Val :=
  mkSeq [some (.octets (octetsOfNat t.plmn 3)), some (.octets (octetsOfNat t.tac 3)), none]

/-- `GUAMI`. -/
def guamiOf (v : Val) : Option Guami := do
  let p ← octetsNat? (← comp? v 0)
  let r ← bitsNat? (← comp? v 1)
  let s ← bitsNat? (← comp? v 2)
  let q ← bitsNat? (← comp? v 3)
  pure ⟨p, r, s, q⟩

private def bitsOfNat (n k : Nat) : List Bool :=
  (List.range k).reverse.map fun i => n / 2 ^ i % 2 == 1

def guamiVal (g : Guami) : Val :=
  mkSeq [some (.octets (octetsOfNat g.plmn 3)), some (.bits (bitsOfNat g.region 8)),
    some (.bits (bitsOfNat g.set 10)), some (.bits (bitsOfNat g.ptr 6)), none]

/-- `S-NSSAI`. -/
def snssaiOf (v : Val) : Option SNssai := do
  let sst ← octetsNat? (← comp? v 0)
  pure ⟨sst, (comp? v 1).bind octetsNat?⟩

def snssaiVal (s : SNssai) : Val :=
  mkSeq [some (.octets (octetsOfNat s.sst 1)), s.sd.map fun d => .octets (octetsOfNat d 3), none]

/-- The `TransportLayerAddress` of a `CPTransportLayerInformation`. -/
def tnlAddrOf (v : Val) : Option TnlAddr :=
  match v with
  | .choice 0 (.bits bs) => some bs
  | _ => none

def tnlAddrVal (a : TnlAddr) : Val := .choice 0 (.bits a)

/-- Items of a list, each decoded by `f`; fails if one item fails. -/
def listOf {α : Type} (f : Val → Option α) (v : Val) : Option (List α) :=
  (elems? v).bind (·.mapM f)

/-- `TAIListForPaging`. -/
def taiListOf : Val → Option (List Tai) := listOf fun it => comp? it 0 >>= taiOf

/-- `AllowedNSSAI` and `Partially-Allowed-NSSAI` (items hold the S-NSSAI first). -/
def nssaiListOf : Val → Option (List SNssai) := listOf fun it => comp? it 0 >>= snssaiOf

def nssaiListVal (l : List SNssai) : Val :=
  .seqOf (l.map fun s => mkSeq [some (snssaiVal s), none])

/-- `GUAMIList`, `ServedGUAMIList`, `UnavailableGUAMIList`: the items start with the GUAMI. -/
def guamiListOf : Val → Option (List Guami) := listOf fun it => comp? it 0 >>= guamiOf

def guamiListVal (l : List Guami) : Val :=
  .seqOf (l.map fun g => mkSeq [some (guamiVal g), none])

/-- The TACs of a `SupportedTAList`. -/
def supportedTacsOf : Val → Option (List Nat) := listOf fun it => comp? it 0 >>= octetsNat?

/-- The PLMN identities broadcast in a `SupportedTAList`
(`SupportedTAItem.broadcastPLMNList`, items start with the PLMN identity). -/
def broadcastPlmnsOf (v : Val) : Option (List Nat) := do
  let items ← elems? v
  let ls ← items.mapM fun it => do
    let bl ← comp? it 1
    listOf (fun b => comp? b 0 >>= octetsNat?) bl
  pure ls.flatten.eraseDups

/-- The PLMN identities of a `PLMNSupportList`. -/
def plmnSupportOf : Val → Option (List Nat) := listOf fun it => comp? it 0 >>= octetsNat?

/-- Builds a `SupportedTAList` with one broadcast PLMN list per TAC (the slice
support lists are abstracted to empty lists). -/
def supportedTAListVal (tacs : List Nat) (plmns : List Nat) : Val :=
  .seqOf (tacs.map fun t =>
    mkSeq [some (.octets (octetsOfNat t 3)),
      some (.seqOf (plmns.map fun p =>
        mkSeq [some (.octets (octetsOfNat p 3)), some (.seqOf []), none])), none])

/-- Builds a `PLMNSupportList`. -/
def plmnSupportListVal (plmns : List Nat) : Val :=
  .seqOf (plmns.map fun p => mkSeq [some (.octets (octetsOfNat p 3)), some (.seqOf []), none])

/-! ### Extension IEs of an item -/

/-- Whether the `iE-Extensions` component (index `i` of the root) of `v` holds an
extension with identifier `id`. The extension fields are
`SEQUENCE { id, criticality, extensionValue }`. -/
def hasExt (v : Val) (i id : Nat) : Bool :=
  match (comp? v i).bind elems? with
  | some es => es.any fun e => (comp? e 0).bind nat? == some id
  | none => false

/-- Items of the `SupportedTAList` that carry the Configured TAC Indication extension. -/
def configuredTacIndicated (v : Val) : List Nat :=
  match elems? v with
  | some items => items.filterMap fun it =>
      if hasExt it 2 idConfiguredTACIndication then (comp? it 0).bind octetsNat? else none
  | none => []

/-! ## Cause, criticality diagnostics -/

/-- `CauseProtocol` from its index. -/
def causeProtocolOf : Nat → CauseProtocol
  | 0 => .transferSyntaxError
  | 1 => .abstractSyntaxErrorReject
  | 2 => .abstractSyntaxErrorIgnoreAndNotify
  | 3 => .messageNotCompatibleWithReceiverState
  | 4 => .semanticError
  | 5 => .abstractSyntaxErrorFalselyConstructedMessage
  | _ => .unspecified

def causeProtocolIdx : CauseProtocol → Nat
  | .transferSyntaxError => 0
  | .abstractSyntaxErrorReject => 1
  | .abstractSyntaxErrorIgnoreAndNotify => 2
  | .messageNotCompatibleWithReceiverState => 3
  | .semanticError => 4
  | .abstractSyntaxErrorFalselyConstructedMessage => 5
  | .unspecified => 6

/-- `Cause` (`CHOICE` of five enumerations). -/
def causeOf : Val → Option Cause
  | .choice 0 (.enum n) => some (.radioNetwork n)
  | .choice 1 (.enum n) => some (.transport n)
  | .choice 2 (.enum n) => some (.nas n)
  | .choice 3 (.enum n) => some (.protocol (causeProtocolOf n))
  | .choice 4 (.enum n) => some (.misc n)
  | _ => none

def causeVal : Cause → Val
  | .radioNetwork n => .choice 0 (.enum n)
  | .transport n => .choice 1 (.enum n)
  | .nas n => .choice 2 (.enum n)
  | .protocol c => .choice 3 (.enum (causeProtocolIdx c))
  | .misc n => .choice 4 (.enum n)

theorem causeOf_causeVal (c : Cause) : causeOf (causeVal c) = some c := by
  cases c <;> simp [causeOf, causeVal]
  case protocol c => cases c <;> simp [causeProtocolOf, causeProtocolIdx]

def critIdx : Criticality → Nat
  | .reject => 0
  | .ignore => 1
  | .notify => 2

def critOfIdx : Nat → Option Criticality
  | 0 => some .reject
  | 1 => some .ignore
  | 2 => some .notify
  | _ => none

def msgKindIdx : MsgKind → Nat
  | .initiating => 0
  | .successful => 1
  | .unsuccessful => 2

def msgKindOfIdx : Nat → Option MsgKind
  | 0 => some .initiating
  | 1 => some .successful
  | 2 => some .unsuccessful
  | _ => none

def typeOfErrorIdx : TypeOfError → Nat
  | .notUnderstood => 0
  | .missing => 1

def typeOfErrorOfIdx : Nat → Option TypeOfError
  | 0 => some .notUnderstood
  | 1 => some .missing
  | _ => none

def critDiagItemVal (i : IEDiag) : Val :=
  mkSeq [some (.enum (critIdx i.iECriticality)), some (.int i.iEId),
    some (.enum (typeOfErrorIdx i.typeOfError)), none]

def critDiagItemOf (it : Val) : Option IEDiag := do
  let c ← (comp? it 0).bind enum? >>= critOfIdx
  let i ← (comp? it 1).bind nat?
  let t ← (comp? it 2).bind enum? >>= typeOfErrorOfIdx
  pure (IEDiag.mk c i t)

theorem critDiagItemOf_val (i : IEDiag) : critDiagItemOf (critDiagItemVal i) = some i := by
  obtain ⟨c, i, t⟩ := i
  cases c <;> cases t <;> simp [critDiagItemOf, critDiagItemVal, comp?, mkSeq, enum?, nat?,
    critOfIdx, critIdx, typeOfErrorIdx, typeOfErrorOfIdx]

/-- `CriticalityDiagnostics` as an `ASN1.Val`. -/
def critDiagVal (d : CritDiag) : Val :=
  mkSeq [d.procedureCode.map fun c => .int c, d.triggeringMessage.map fun k => .enum (msgKindIdx k),
    d.procedureCriticality.map fun c => .enum (critIdx c),
    if d.ies.isEmpty then none else some (.seqOf (d.ies.map critDiagItemVal)),
    none]

/-- `CriticalityDiagnostics` from an `ASN1.Val`. -/
def critDiagOf (v : Val) : Option CritDiag := do
  let pc := (comp? v 0).bind nat?
  let tm ← match comp? v 1 with
    | none => some none
    | some x => (enum? x).bind msgKindOfIdx |>.map some
  let pcr ← match comp? v 2 with
    | none => some none
    | some x => (enum? x).bind critOfIdx |>.map some
  let ies ← match comp? v 3 with
    | none => some []
    | some l => listOf critDiagItemOf l
  pure ⟨pc, tm, pcr, ies⟩

theorem listOf_items (l : List IEDiag) :
    listOf critDiagItemOf (.seqOf (l.map critDiagItemVal)) = some l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [listOf, elems?, Option.bind_some, List.map_cons, List.mapM_cons,
      critDiagItemOf_val] at ih ⊢
    rw [ih]; rfl

theorem critDiagOf_critDiagVal (d : CritDiag) : critDiagOf (critDiagVal d) = some d := by
  obtain ⟨pc, tm, pcr, ies⟩ := d
  have h1 : ∀ k : MsgKind, msgKindOfIdx (msgKindIdx k) = some k := by intro k; cases k <;> rfl
  have h2 : ∀ k : Criticality, critOfIdx (critIdx k) = some k := by intro k; cases k <;> rfl
  cases ies with
  | nil => cases pc <;> cases tm <;> cases pcr <;>
      simp [critDiagOf, critDiagVal, comp?, mkSeq, nat?, enum?, h1, h2]
  | cons x xs =>
    have := listOf_items (x :: xs); rw [List.map_cons] at this
    cases pc <;> cases tm <;> cases pcr <;>
      simp [critDiagOf, critDiagVal, comp?, mkSeq, nat?, enum?, h1, h2, this]

/-- `TimeToWait` in seconds (index of the enumeration). -/
def timeToWaitOf : Val → Option Nat := fun v => enum? v

/-! ## Message constructors -/

/-- An IE with its criticality. -/
def ie (id : Nat) (c : Criticality) (v : Val) : NgIE := ⟨id, c, v⟩

/-- Lifts the two UE NGAP IDs of the IE list into the message fields. -/
def NgMsg.lift (m : NgMsg) : NgMsg :=
  { m with amfUeId := (m.find? idAMFUENGAPID).bind nat?, ranUeId := (m.find? idRANUENGAPID).bind nat? }

/-- A message of procedure `ep` and kind `kind` with the given IEs. -/
def mkMsg (ep : EP) (kind : MsgKind) (ies : List NgIE) : NgMsg :=
  NgMsg.lift { ep := ep, kind := kind, ies := ies }

def amfIdIE (a : Nat) : NgIE := ie idAMFUENGAPID .reject (.int a)
def ranIdIE (r : Nat) : NgIE := ie idRANUENGAPID .reject (.int r)

/-- The optional IEs `ies` present in a message, in the order of `ids`, filtered by `keep`. -/
def pick (m : NgMsg) (ids : List Nat) : List NgIE :=
  ids.filterMap fun i => (m.ies.find? (·.id == i))

end FiveGLean.TS38413.Iface
