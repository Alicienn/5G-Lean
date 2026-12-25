/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 24.301 clauses 5.4.1, 5.4.4 and 5.4.5: GUTI reallocation, identification, EMM information

Computable model of the GUTI reallocation procedure with its timer T3450 and paging rules, the
identification procedure with T3470 and the EMM information message. Every `@[req]` declaration
cites at most four requirements, all of which it encodes.
-/

namespace FiveGLean.TS24301.Identity

open FiveGLean.Spec

/-! ## GUTI reallocation -/

/-- The content of a GUTI REALLOCATION COMMAND. -/
structure Command where
  guti : Nat
  taiList : Option (List Nat)
  dcnId : Option Nat
  deleteCapabilityIds : Bool
  capabilityId : Option Nat
  atuc : Option (List Nat)
  deriving DecidableEq, Repr

/-- The command starts T3450; it carries a GUTI and optionally a TAI list, DCN-ID and, in WB-S1
mode with RACS, a capability ID or deletion indication. -/
@[req "REQ-24301-5.4.1.2-002", req "REQ-24301-5.4.1.2-003", req "REQ-24301-5.4.1.2-004"]
def command (guti : Nat) (tai : Option (List Nat)) (dcn : Option Nat) : Command × Bool :=
  (⟨guti, tai, dcn, false, none, none⟩, true)

/-- What the MME does to start a reallocation. -/
structure Initiation where
  message : Command
  t3450Started : Bool
  deriving DecidableEq, Repr

/-- The MME sends the GUTI REALLOCATION COMMAND and starts T3450. -/
@[req "REQ-24301-5.4.1.2-001"]
def initiate (guti : Nat) (tai : Option (List Nat)) (dcn : Option Nat) : Initiation :=
  { message := (command guti tai dcn).1, t3450Started := true }

/-- The radio capability signalling of a command: one of the two, never both. -/
inductive Racs where
  | deletionRequested
  | capabilityId (id : Nat)
  deriving DecidableEq, Repr

/-- In WB-S1 mode with a UE supporting RACS the command carries a deletion indication or a UE
radio capability identity, if the network chooses to send one of them. -/
@[req "REQ-24301-5.4.1.2-005"]
def withRacs (wbS1 racs : Bool) (content : Option Racs) (c : Command) : Command :=
  if wbS1 && racs then
    match content with
    | some .deletionRequested => { c with deleteCapabilityIds := true, capabilityId := none }
    | some (.capabilityId i) => { c with deleteCapabilityIds := false, capabilityId := some i }
    | none => c
  else c

/-- What the UE stores. -/
structure UeStore where
  guti : Nat
  taiList : List Nat
  dcnList : List (Nat × Nat)
  capabilityIds : List (Nat × Nat)
  atuc : List (Nat × List Nat)
  deriving DecidableEq, Repr

/-- Store the GUTI, the TAI list (the old one staying valid otherwise), the DCN-ID per PLMN. -/
@[req "REQ-24301-5.4.1.3-002", req "REQ-24301-5.4.1.3-003", req "REQ-24301-5.4.1.3-010"]
def storeGuti (s : UeStore) (c : Command) : UeStore :=
  { s with guti := c.guti, taiList := c.taiList.getD s.taiList }

/-- The DCN-ID list entry for the registered PLMN. -/
@[req "REQ-24301-5.4.1.3-004", req "REQ-24301-5.4.1.3-011"]
def storeDcn (s : UeStore) (plmn : Nat) (c : Command) : UeStore :=
  match c.dcnId with
  | some d => { s with dcnList := (plmn, d) :: s.dcnList.filter fun e => e.1 ≠ plmn }
  | none => s

/-- The effect of the radio capability signalling on the UE. -/
structure RacsEffect where
  store : UeStore
  tauAfterCompletion : Bool
  deriving DecidableEq, Repr

/-- In WB-S1 mode with RACS, a deletion indication removes the network-assigned identities of the
registered PLMN and is followed, after the reallocation, by a tracking area update; an identity is
stored. -/
@[req "REQ-24301-5.4.1.3-005", req "REQ-24301-5.4.1.3-007"]
def onRacs (wbS1 racs : Bool) (s : UeStore) (plmn : Nat) (c : Command) : RacsEffect :=
  if !(wbS1 && racs) then { store := s, tauAfterCompletion := false }
  else if c.deleteCapabilityIds then
    { store := { s with capabilityIds := s.capabilityIds.filter fun e => e.1 ≠ plmn }
      tauAfterCompletion := true }
  else match c.capabilityId with
    | some i =>
      { store := { s with capabilityIds := (plmn, i) :: s.capabilityIds }
        tauAfterCompletion := false }
    | none => { store := s, tauAfterCompletion := false }

/-- The update that follows a deletion indication received in WB-S1 mode with RACS says that an
applicable manufacturer-assigned ID is available. -/
@[req "REQ-24301-5.4.1.3-006"]
def availabilityInUpdate (wbS1 racs : Bool) (s : UeStore) (plmn : Nat) (c : Command)
    (hasManufacturerId : Bool) : Option String :=
  if (onRacs wbS1 racs s plmn c).tauAfterCompletion && hasManufacturerId then
    some "UE radio capability ID available"
  else none

/-- Access technology utilization control: empty contents remove the entry, absence keeps it. -/
@[req "REQ-24301-5.4.1.3-008", req "REQ-24301-5.4.1.3-012"]
def atucUpdate (s : UeStore) (plmn : Nat) (supports : Bool) (c : Command) : UeStore :=
  match c.atuc with
  | some [] => if supports then { s with atuc := s.atuc.filter fun e => e.1 ≠ plmn } else s
  | some l => { s with atuc := (plmn, l) :: s.atuc.filter fun e => e.1 ≠ plmn }
  | none => s

/-- The UE's answer. -/
def complete : String := "GUTI REALLOCATION COMPLETE"

/-- The MME's records of the old and new values. -/
structure Mme where
  oldGuti : Option Nat
  guti : Nat
  oldTai : Option (List Nat)
  taiList : List Nat
  t3450 : Bool
  expiries : Nat
  atuc : Option (List Nat)
  deriving DecidableEq, Repr

/-- The complete message stops T3450 and invalidates the old values. -/
@[req "REQ-24301-5.4.1.4-001", req "REQ-24301-5.4.1.4-002", req "REQ-24301-5.4.1.4-003"]
def onComplete (m : Mme) (newAtuc : Option (List Nat)) : Mme :=
  { m with t3450 := false, oldGuti := none, oldTai := none, atuc := newAtuc.or m.atuc }

/-- What follows a failed transmission of the complete message with a TAI change. -/
structure AbortForUpdate where
  reallocationAborted : Bool
  trackingAreaUpdateInitiated : Bool
  deriving DecidableEq, Repr

/-- When the lower layers report that the complete message was not delivered, with a TAI change,
and the current TAI left the list, the reallocation is aborted and a tracking area update is
initiated. -/
@[req "REQ-24301-5.4.1.5-001"]
def onTaiChange (completeNotDelivered inList : Bool) : Option AbortForUpdate :=
  if !completeNotDelivered || inList then none
  else some { reallocationAborted := true, trackingAreaUpdateInitiated := true }

/-- The identities and lists the network holds valid. -/
structure Valid where
  gutis : List Nat
  taiLists : List (List Nat)
  deriving DecidableEq, Repr

/-- After a lower layer failure before the complete message both GUTIs and, with a new list, both
TAI lists stay valid. -/
@[req "REQ-24301-5.4.1.6-001", req "REQ-24301-5.4.1.6-002"]
def bothValid (lowerFailure completed : Bool) (m : Mme) : Valid :=
  if lowerFailure && !completed then
    { gutis := m.oldGuti.toList ++ [m.guti], taiLists := m.oldTai.toList ++ [m.taiList] }
  else { gutis := [m.guti], taiLists := [m.taiList] }

/-- Where the old S-TMSI is paged. -/
structure OldPaging where
  oldTaiListArea : List Nat
  newTaiListArea : Option (List Nat)
  deriving DecidableEq, Repr

/-- The old S-TMSI is paged in the area of the old TAI list and, when a new list went with the
command, in that of the new list too. -/
@[req "REQ-24301-5.4.1.6-003", req "REQ-24301-5.4.1.6-004"]
def oldPagingArea (m : Mme) : OldPaging :=
  { oldTaiListArea := m.oldTai.getD m.taiList
    newTaiListArea := m.oldTai.map fun _ => m.taiList }

/-- Which identity the next paging attempts use. -/
inductive PageWith where
  | oldTmsi
  | newTmsi
  | imsi
  deriving DecidableEq, Repr

/-- Paging order: old S-TMSI (in the old, or old and new, TAI list), then new, then IMSI. -/
@[req "REQ-24301-5.4.1.6-007", req "REQ-24301-5.4.1.6-010"]
def paging (oldAttemptsLeft newAttemptsLeft : Nat) (newTai : Bool) : PageWith × Bool :=
  if 0 < oldAttemptsLeft then (.oldTmsi, newTai)
  else if 0 < newAttemptsLeft then (.newTmsi, newTai)
  else (.imsi, false)

/-- With a new TAI list and new GUTI paging, the new list replaces the old. -/
def areaForNewTmsi (m : Mme) : List Nat := m.taiList

/-- A response under the new paging keeps only the new values. -/
@[req "REQ-24301-5.4.1.6-009", req "REQ-24301-5.4.1.6-011"]
def onResponse (m : Mme) (usesNewGuti : Bool) : Mme :=
  if usesNewGuti then { m with oldGuti := none, oldTai := none } else m

/-- What the network may or must do on a response during the recovery. -/
structure Reinitiation where
  mayReallocate : Bool
  shallReallocate : Bool
  mayIdentifyFirst : Bool
  deriving DecidableEq, Repr

/-- On a response the network may reallocate again, must when the tracking area is in both lists,
and may identify the UE first when it uses the old GUTI. -/
@[req "REQ-24301-5.4.1.6-005", req "REQ-24301-5.4.1.6-006", req "REQ-24301-5.4.1.6-012"]
def reinitiates (inBothLists usesOldGuti : Bool) : Reinitiation :=
  { mayReallocate := true, shallReallocate := inBothLists,
    mayIdentifyFirst := usesOldGuti }

/-- With eDRX the network may page first with the identity whose paging window comes first, and,
when no response comes, may then use the other one. -/
@[req "REQ-24301-5.4.1.6-013", req "REQ-24301-5.4.1.6-014"]
def edrxPagingOrder (edrxAccepted useFirstWindow useOtherWindow : Bool)
    (oldWindowStart newWindowStart : Nat) : List PageWith :=
  if !(edrxAccepted && useFirstWindow) then []
  else
    let order : PageWith × PageWith :=
      if oldWindowStart ≤ newWindowStart then (.oldTmsi, .newTmsi) else (.newTmsi, .oldTmsi)
    if useOtherWindow then [order.1, order.2] else [order.1]

/-- T3415 covers the paging attempts of both eDRX cycles. -/
@[req "REQ-24301-5.4.1.6-015"]
def t3415 (firstCycle secondCycle margin : Nat) : Nat := firstCycle + secondCycle + margin

/-- T3450: resend four times, abort on the fifth expiry. -/
inductive Expiry where
  | resend
  | abort
  deriving DecidableEq, Repr

/-- The `n`-th expiry: retransmission up to the fourth; on the fifth the reallocation is aborted and
the old and new values stay valid as after a lower layer failure. -/
@[req "REQ-24301-5.4.1.6-016", req "REQ-24301-5.4.1.6-017"]
def onT3450 (n : Nat) (m : Mme) : Expiry × Option Valid :=
  if n ≤ 4 then (.resend, none) else (.abort, some (bothValid true false m))

/-- A procedure colliding with the reallocation. -/
inductive Collision where
  | attach
  | detach
  | trackingAreaUpdate
  /-- An EXTENDED SERVICE REQUEST for CS fallback or 1xCS fallback. -/
  | csFallbackService
  deriving DecidableEq, Repr

/-- What the network does with it: abort the reallocation, or progress both. -/
structure Handling where
  abortReallocation : Bool
  deleteContext : Bool
  progressOther : Bool
  deriving DecidableEq, Repr

/-- Collision handling. -/
@[req "REQ-24301-5.4.1.6-018", req "REQ-24301-5.4.1.6-019", req "REQ-24301-5.4.1.6-020",
  req "REQ-24301-5.4.1.6-022"]
def onCollision : Collision → Handling
  | .attach => ⟨true, true, true⟩
  | .detach | .trackingAreaUpdate => ⟨true, false, true⟩
  | .csFallbackService => ⟨false, false, true⟩

/-- After an abort a new reallocation may follow. -/
def mayReallocateAgain (aborted : Bool) : Bool := aborted

/-- Lower layer delivery failure. -/
inductive Failure where
  | intraMmeHandoverSucceeded (targetInList : Bool)
  | handoverFailure (s1Exists : Bool)
  deriving DecidableEq, Repr

/-- The MME retransmits the command. -/
@[req "REQ-24301-5.4.1.6-023", req "REQ-24301-5.4.1.6-024"]
def retransmits : Failure → Bool
  | .intraMmeHandoverSucceeded inList => inList
  | .handoverFailure s1 => s1

/-! ## Identification -/

/-- The identity asked for. -/
inductive Kind where
  | imsi
  | imei
  | imeisv
  | tmsi
  deriving DecidableEq, Repr

/-- The identity in an IDENTITY RESPONSE. -/
inductive Reported where
  | identity (kind : Kind) (value : Nat)
  | noIdentity
  deriving DecidableEq, Repr

/-- A connected UE answers with the requested identity, or with "no identity" when it cannot
encode it. -/
@[req "REQ-24301-5.4.4.3-001", req "REQ-24301-5.4.4.3-002", req "REQ-24301-5.4.4.3-003",
  req "REQ-24301-5.4.4.5-001"]
def respond (connected : Bool) (held : Kind → Option Nat) (k : Kind) : Option Reported :=
  if connected then
    some (match held k with
      | some v => .identity k v
      | none => .noIdentity)
  else none

/-- The procedure that triggered the identification. -/
inductive Trigger where
  | trackingAreaUpdate
  | attach
  | serviceRequest
  deriving DecidableEq, Repr

/-- What the UE does after aborting a disturbed identification. -/
inductive Restart where
  | tau
  | attach
  | upToUe
  | tauForTai
  deriving DecidableEq, Repr

/-- A failed transmission of the response: an update or an attach that triggered the
identification is initiated again; after a service request, a TAI that left the list gives a
tracking area update and otherwise the UE chooses. -/
@[req "REQ-24301-5.4.4.5-002", req "REQ-24301-5.4.4.5-003", req "REQ-24301-5.4.4.5-004",
  req "REQ-24301-5.4.4.5-005"]
def abortOnResponseTransmissionFailure (trigger : Trigger) (taiChanged inList : Bool) :
    Restart :=
  match trigger with
  | .trackingAreaUpdate => .tau
  | .attach => .attach
  | .serviceRequest => if taiChanged && !inList then .tauForTai else .upToUe

/-- Other disturbances leave the re-run to the UE. -/
def otherAbort : Restart := .upToUe

/-- What the network does at an expiry of T3470. -/
inductive T3470Action where
  | retransmitAndRestart
  | abortIdentificationAndEmmProcedure
  deriving DecidableEq, Repr

/-- The request is retransmitted four times; the fifth expiry aborts the identification and any
ongoing EMM procedure. -/
@[req "REQ-24301-5.4.4.6-002", req "REQ-24301-5.4.4.6-003"]
def onT3470 (n : Nat) : T3470Action :=
  if n ≤ 4 then .retransmitAndRestart else .abortIdentificationAndEmmProcedure

/-- A lower layer failure before the response aborts any ongoing EMM procedure. -/
@[req "REQ-24301-5.4.4.6-001"]
def abortsEmmProcedure (lowerFailure responseReceived : Bool) : Bool :=
  lowerFailure && !responseReceived

/-- What the network does with an ATTACH REQUEST received during identification. -/
inductive AttachHandling where
  | proceedWithAttach
  | notTreatedFurther
  deriving DecidableEq, Repr

/-- An attach request arriving during identification: the network proceeds with it, except when an
attach is already pending and the information elements do not differ. -/
@[req "REQ-24301-5.4.4.6-004", req "REQ-24301-5.4.4.6-005", req "REQ-24301-5.4.4.6-006"]
def onAttachDuring (attachPending differs : Bool) : AttachHandling :=
  if attachPending && !differs then .notTreatedFurther else .proceedWithAttach

/-- A procedure the UE starts while it is being identified. -/
inductive During where
  | detach (switchOff : Bool)
  | trackingAreaUpdate
  | extendedService
  deriving DecidableEq, Repr

/-- What the network does with both procedures. -/
structure DuringHandling where
  identificationAborted : Bool
  otherProgressed : Bool
  deriving DecidableEq, Repr

/-- A detach for switch off aborts the identification; after any other detach, a tracking area
update or a CS fallback service request the identification goes on and both are handled. -/
@[req "REQ-24301-5.4.4.6-007", req "REQ-24301-5.4.4.6-008", req "REQ-24301-5.4.4.6-009"]
def onOther : During → DuringHandling
  | .detach switchOff => { identificationAborted := switchOff, otherProgressed := true }
  | .trackingAreaUpdate | .extendedService =>
    { identificationAborted := false, otherProgressed := true }

/-- An EXTENDED SERVICE REQUEST for CS fallback or 1xCS fallback before the identification is
completed: both procedures are progressed. Other service types are not covered. -/
@[req "REQ-24301-5.4.4.6-010"]
def onExtendedServiceDuring (forCsFallbackOr1xCs : Bool) : Option DuringHandling :=
  if forCsFallbackOr1xCs then
    some { identificationAborted := false, otherProgressed := true }
  else none

/-- The MME retransmits the IDENTITY REQUEST after an intra-MME handover, successful or failed. -/
@[req "REQ-24301-5.4.4.6-011", req "REQ-24301-5.4.4.6-012"]
def retransmitsIdentity : Failure → Bool
  | .intraMmeHandoverSucceeded inList => inList
  | .handoverFailure s1 => s1

/-! ## EMM information -/

/-- The network may send information at any time during an EMM context. -/
def mayInform (emmContext : Bool) : Bool := emmContext

/-- What the UE does with an EMM INFORMATION message. -/
structure Information where
  accepted : Bool
  contentUsable : List Nat
  emmStatusCause : Option Nat
  deriving DecidableEq, Repr

/-- A UE supporting the message accepts it and may use the content; another one ignores the
content and returns EMM STATUS with cause #97. -/
@[req "REQ-24301-5.4.5.1-001", req "REQ-24301-5.4.5.3-001", req "REQ-24301-5.4.5.3-002"]
def onInformation (supports : Bool) (content : List Nat) : Information :=
  if supports then { accepted := true, contentUsable := content, emmStatusCause := none }
  else { accepted := false, contentUsable := [], emmStatusCause := some 97 }

/-- The MME retransmits the EMM INFORMATION after an intra-MME handover, successful or failed. -/
@[req "REQ-24301-5.4.5.4-001", req "REQ-24301-5.4.5.4-002"]
def retransmitsInformation : Failure → Bool
  | .intraMmeHandoverSucceeded inList => inList
  | .handoverFailure s1 => s1

end FiveGLean.TS24301.Identity
