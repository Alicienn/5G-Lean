/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clauses 5.6.1 to 5.6.4, 5.6.21 and 5.6.28: transfer and report
procedures

What the UE does with a `DLInformationTransfer`, what it sends in the uplink
transfer messages, how it reports failures of RLC or DAPS handover, and the
capability transfer rules that are not covered by the capability module.
-/

namespace FiveGLean.TS36331.Procs.InfoTransfer

/-! ## DL information transfer (5.6.1) -/

/-- The kind of the dedicated information. -/
inductive DedicatedInfo where
  | nas
  | cdma1xrtt
  | cdmaHrpd
  deriving Repr, DecidableEq

/-- The parts of `DLInformationTransfer` the UE acts on. -/
structure DlTransfer where
  dedicated : Option DedicatedInfo := none
  /-- `timeReferenceInfo`, with whether it has an `uncertainty`. -/
  timeReference : Option Bool := none
  f1c : Bool := false
  deriving Repr, DecidableEq

/-- What the UE does on reception. -/
inductive DlAction where
  | forwardToNas
  | forwardToCdma2000
  | calculateTimeReference
  | calculateInaccuracy
  | informUpperLayers (withInaccuracy : Bool)
  | forwardToIabDu
  deriving Repr, DecidableEq

/-- The time reference part: calculate it, its inaccuracy when there is an
uncertainty, and inform the upper layers. -/
@[req "REQ-36331-5.6.1.3-004" "REQ-36331-5.6.1.3-005" "REQ-36331-5.6.1.3-006"]
def timeActions : Option Bool → List DlAction
  | none => []
  | some uncertainty =>
    [.calculateTimeReference] ++ (if uncertainty then [.calculateInaccuracy] else []) ++
      [.informUpperLayers uncertainty]

/-- The IAB-MT forwards the F1-C information to the IAB-DU. -/
@[req "REQ-36331-5.6.1.3-007" "REQ-36331-5.6.1.3-008"]
def iabActions (iabMt : Bool) (m : DlTransfer) : List DlAction :=
  if iabMt && m.f1c then [.forwardToIabDu] else []

/-- On reception of `DLInformationTransfer`. -/
@[req "REQ-36331-5.6.1.3-001" "REQ-36331-5.6.1.3-002" "REQ-36331-5.6.1.3-003"]
def onDlTransfer (nbIot iabMt : Bool) (m : DlTransfer) : List DlAction :=
  (match m.dedicated with
    | some .nas => [.forwardToNas]
    | some _ => [.forwardToCdma2000]
    | none => if nbIot then [.forwardToNas] else []) ++
  timeActions m.timeReference ++ iabActions iabMt m

theorem no_inaccuracy_without_uncertainty (nb iab : Bool) (m : DlTransfer)
    (h : m.timeReference = some false) :
    .calculateInaccuracy ∉ onDlTransfer nb iab m := by
  unfold onDlTransfer timeActions iabActions
  rcases m with ⟨d, t, f⟩
  cases h
  rcases d with _ | (_ | _ | _) <;> cases nb <;> cases iab <;> cases f <;> simp

/-! ## UL information transfer (5.6.2) -/

/-- Why the UE has something to send. -/
inductive UlNeed where
  | nas
  | cdma2000
  | f1c
  deriving Repr, DecidableEq

/-- Whether the UE (or IAB-MT) may initiate the transfer: CDMA2000 and F1-C
information need SRB2. -/
@[req "REQ-36331-5.6.2.2-001" "REQ-36331-5.6.2.2-002" "REQ-36331-5.6.2.2-003"]
def mayInitiate (connected srb2Established iabMt : Bool) : UlNeed → Bool
  | .nas => connected
  | .cdma2000 => connected && srb2Established
  | .f1c => connected && iabMt && srb2Established

theorem cdma_needs_srb2 (c i : Bool) : mayInitiate c false i .cdma2000 = false := by
  simp [mayInitiate]

/-- The field of `ULInformationTransfer` that carries the NAS information. -/
inductive NasField where
  | dedicatedInfoNas
  | dedicatedInfoType
  deriving Repr, DecidableEq

/-- NB-IoT uses `dedicatedInfoNAS`, other UEs `dedicatedInfoType`. -/
@[req "REQ-36331-5.6.2.3-002" "REQ-36331-5.6.2.3-003"]
def nasField (nbIot : Bool) : NasField :=
  if nbIot then .dedicatedInfoNas else .dedicatedInfoType

/-- The UE stops using UL gaps in FDD from connection establishment when it uses
the control plane CIoT optimisation and needs no gaps. -/
@[req "REQ-36331-5.6.2.3-006"]
def stopsUlGaps (establishment cpCiot needsGaps fdd : Bool) : Bool :=
  establishment && cpCiot && !needsGaps && fdd

/-- The steps of the uplink transfer. -/
inductive UlAction where
  | setNas (field : NasField)
  | setCdma2000
  | includeF1c
  | submit
  deriving Repr, DecidableEq

@[req "REQ-36331-5.6.2.3-001" "REQ-36331-5.6.2.3-007" "REQ-36331-5.6.2.3-008"]
def ulTransfer (nbIot : Bool) (needs : List UlNeed) : List UlAction :=
  (needs.map fun
    | .nas => .setNas (nasField nbIot)
    | .cdma2000 => .setCdma2000
    | .f1c => .includeF1c) ++ [.submit]

theorem ulTransfer_submits_last (nb : Bool) (n : List UlNeed) :
    (ulTransfer nb n).getLast? = some .submit := by
  simp [ulTransfer]

/-- Whether the UE tells the upper layers that the transferred information may
not have been delivered. -/
@[req "REQ-36331-5.6.2.4-001"]
def informsDeliveryFailure (nbIot securityStarted radioLinkFailure mobility delivered
    onlyF1c : Bool) : Bool :=
  !delivered && ((nbIot && !securityStarted && radioLinkFailure) || mobility) && !onlyF1c

theorem delivered_needs_no_indication (a b c d e : Bool) :
    informsDeliveryFailure a b c d true e = false := by
  simp [informsDeliveryFailure]

/-- The MR-DC transfer puts the NR message in `ul-DCCH-MessageNR`. -/
@[req "REQ-36331-5.6.2.4-003" "REQ-36331-5.6.2.4-005"]
def mrdcTransfer {α : Type} (nrMessage : Option α) : Option α × List UlAction :=
  (nrMessage, [.submit])

/-- The inter-RAT transfer does the same with the NR information. -/
@[req "REQ-36331-5.6.28.3-001" "REQ-36331-5.6.28.3-002" "REQ-36331-5.6.28.3-003"]
def interRatTransfer {α : Type} (nrInfo : Option α) : Option α × List UlAction :=
  mrdcTransfer nrInfo

/-! ## UE capability transfer (5.6.3) -/

/-- The UE asks for new NAS procedures when its E-UTRAN capabilities change. -/
@[req "REQ-36331-5.6.3.1-001"]
def requestsNasUpdate {α : Type} [DecidableEq α] (registered current : α) : Bool :=
  decide (registered ≠ current)

/-- What E-UTRAN does with the capabilities of a UE. -/
structure CapabilityHandling where
  /-- E-UTRAN should retrieve them now. -/
  mayRetrieve : Bool
  /-- E-UTRAN forwards what it retrieves now to the CN. -/
  forwards : Bool
  deriving Repr, DecidableEq

/-- Retrieval and forwarding both wait for AS security, except with the control
plane CIoT EPS optimisation. -/
@[req "REQ-36331-5.6.3.2-001"]
def capabilityHandling (controlPlaneCiot securityActivated : Bool) : CapabilityHandling :=
  ⟨controlPlaneCiot || securityActivated, controlPlaneCiot || securityActivated⟩

/-- The contents of the NB-IoT capability message and its submission, `none`
for another UE. -/
@[req "REQ-36331-5.6.3.3-001" "REQ-36331-5.6.3.3-002" "REQ-36331-5.6.3.3-003"
  "REQ-36331-5.6.3.3-004"]
def nbCapabilityContents (nbIot : Bool) : Option (List String × List UlAction) :=
  if nbIot then some (["ue-Capability", "ue-RadioPagingInfo"], [.submit]) else none

/-- The features a UE reports: the common field, and the additions for one
duplex mode. -/
structure XddSplit where
  common : List Nat
  fddAdditions : List Nat
  tddAdditions : List Nat
  deriving Repr, DecidableEq

/-- The common fields carry what both modes support, the `XDD-Add` fields only
the additional functionality of one mode. -/
@[req "REQ-36331-5.6.3.3-006" "REQ-36331-5.6.3.3-007" "REQ-36331-5.6.3.3-008"]
def splitXdd (fdd tdd : List Nat) : XddSplit :=
  let common := fdd.filter tdd.contains
  ⟨common, fdd.filter fun f => !common.contains f, tdd.filter fun f => !common.contains f⟩

theorem splitXdd_fdd (fdd tdd : List Nat) (f : Nat) :
    f ∈ fdd ↔ f ∈ (splitXdd fdd tdd).common ∨ f ∈ (splitXdd fdd tdd).fddAdditions := by
  simp only [splitXdd, List.mem_filter, List.contains_eq_mem, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_iff]
  by_cases ht : f ∈ tdd
  · simp [ht]
  · simp [ht]

/-! ## CDMA2000 parameters (5.6.4) -/

/-- The request is submitted to lower layers. -/
@[req "REQ-36331-5.6.4.3-002"]
def csfbRequest : List UlAction := [.submit]

/-! ## Failure information (5.6.21) -/

/-- What the UE reports. -/
inductive Failure where
  | rlc (logicalChannel cellGroup failureType : Nat)
  | dapsHandover
  deriving Repr, DecidableEq

/-- The contents of `FailureInformation`. -/
structure FailureInformation where
  logicalChannelIdentity : Option Nat := none
  cellGroupIndication : Option Nat := none
  failureType : Option (Sum Nat String) := none
  deriving Repr, DecidableEq

@[req "REQ-36331-5.6.21.3-001" "REQ-36331-5.6.21.3-002" "REQ-36331-5.6.21.3-003"
  "REQ-36331-5.6.21.3-004"]
def rlcReport (logicalChannel cellGroup failureType : Nat) : FailureInformation :=
  ⟨some logicalChannel, some cellGroup, some (.inl failureType)⟩

@[req "REQ-36331-5.6.21.3-005"]
def dapsReport : FailureInformation := { failureType := some (.inr "dapsHO-failure") }

/-- Initiating the procedure sends the message with the contents for the
failure. -/
@[req "REQ-36331-5.6.21.2-001" "REQ-36331-5.6.21.2-002" "REQ-36331-5.6.21.3-006"]
def onFailure : Failure → FailureInformation × List UlAction
  | .rlc l c t => (rlcReport l c t, [.submit])
  | .dapsHandover => (dapsReport, [.submit])

theorem daps_report_names_no_channel :
    (onFailure .dapsHandover).1.logicalChannelIdentity = none := rfl

end FiveGLean.TS36331.Procs.InfoTransfer
