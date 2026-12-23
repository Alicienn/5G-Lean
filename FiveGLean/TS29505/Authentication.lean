/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29505.Common
import FiveGLean.TS29571.Identifiers

/-!
# TS 29.505: authentication data (clauses 5.2.1, 5.2.2, 5.4.2.2, 5.4.2.23 and 5.4.3.9)

The authentication subscription of a UE with the presence conditions of its table, the only
modification it accepts (the sequence number), and the states of an update that waits for the
acknowledgement of the UE.
-/

namespace FiveGLean.TS29505

open FiveGLean.TS29504 (applyPatch)

/-! ## The PATCH of the authentication subscription (clause 5.2.1) -/

/-- The attributes of the authentication subscription that may be modified: the sequence number,
as a whole or a part of it. -/
@[req "REQ-29505-5.2.1-001"]
def sqnAllowed (pointer : String) : Bool :=
  pointer == "/sequenceNumber" || "/sequenceNumber/".toList.isPrefixOf pointer.toList

/-- The PATCH of `AuthenticationSubscription`: any other attribute makes the UDR refuse it. -/
@[req "REQ-29505-5.2.1-002"]
def patchAuthSubscription (doc : Doc) (items : List PatchItem) : Doc × PatchOutcome :=
  patchDoc sqnAllowed doc items

/-- Modifications of the keys in `ops` leave every other key as it was. -/
theorem lookup_applyPatch_other (ops : List (String × Option String)) (d : Doc) (k : String)
    (h : ∀ o ∈ ops, o.1 ≠ k) : (applyPatch ops d).lookup k = d.lookup k := by
  unfold applyPatch
  induction ops generalizing d with
  | nil => rfl
  | cons a t ih =>
    have hak : a.1 ≠ k := h a (List.mem_cons_self ..)
    rw [List.foldl_cons, ih _ fun o ho => h o (List.mem_cons_of_mem _ ho)]
    have hf : ∀ l : Doc, (l.filter (·.1 != a.1)).lookup k = l.lookup k := by
      intro l
      induction l with
      | nil => rfl
      | cons x xs ihx =>
        obtain ⟨xk, xv⟩ := x
        by_cases hx : xk = a.1
        · have : (k == a.1) = false := by simpa using Ne.symm hak
          simp [hx, List.lookup, this, ihx]
        · simp [hx, List.lookup, ihx]
    cases a.2 with
    | none => exact hf d
    | some v =>
      have : (k == a.1) = false := by simpa using Ne.symm hak
      simp [List.lookup_append, hf, List.lookup, this]

/-- Whatever the request, every attribute but the sequence number keeps its value. -/
theorem patchAuthSubscription_preserves (doc : Doc) (items : List PatchItem) (k : String)
    (hk : sqnAllowed k = false) :
    (patchAuthSubscription doc items).1.lookup k = doc.lookup k := by
  unfold patchAuthSubscription patchDoc
  split
  · rename_i h
    rw [List.all_eq_true] at h
    apply lookup_applyPatch_other
    intro o ho e
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ho
    have := h i hi
    simp only at e
    rw [e, hk] at this
    exact Bool.false_ne_true this
  · rfl

/-- A request that touches another attribute is refused and changes nothing. -/
theorem patchAuthSubscription_refuses (doc : Doc) (items : List PatchItem) (i : PatchItem)
    (hi : i ∈ items) (h : sqnAllowed i.path = false) :
    patchAuthSubscription doc items = (doc, .rejected (refused sqnAllowed items)) := by
  apply patchDoc_refused
  intro hall
  rw [hall i hi] at h
  exact Bool.false_ne_true h.symm

/-! ## Sequence number (clause 5.4.2.23) -/

/-- `SqnScheme` (clause 5.4.3.7). -/
inductive SqnScheme where
  | general | nonTimeBased | timeBased
  deriving DecidableEq, Repr

/-- `Sign` (clause 5.4.3.8). -/
inductive Sign where
  | positive | negative
  deriving DecidableEq, Repr

/-- `SequenceNumber`. -/
structure SequenceNumber where
  sqnScheme : SqnScheme
  /-- 48 bits in hexadecimal, the IND part being zero. -/
  sqn : Option String := none
  /-- Last IND used per node type. -/
  lastIndexes : Option (List (String × Nat)) := none
  indLength : Option Nat := none
  difSign : Option Sign := none
  deriving DecidableEq, Repr

/-- The default number of bits of IND. -/
def SequenceNumber.ind (s : SequenceNumber) : Nat := s.indLength.getD 5

/-- The default sign of DIF. -/
def SequenceNumber.sign (s : SequenceNumber) : Sign := s.difSign.getD .negative

/-- `sqn` and `lastIndexes` may be absent while the UDR has none (right after provisioning); once
they exist they are present. -/
@[req "REQ-29505-5.4.2.23-001" "REQ-29505-5.4.2.23-002"]
def SequenceNumber.complete (udrHasSqn udrHasIndexes : Bool) (s : SequenceNumber) : Bool :=
  (!udrHasSqn || s.sqn.isSome) && (!udrHasIndexes || s.lastIndexes.isSome)

/-- A freshly provisioned subscriber may have neither. -/
theorem SequenceNumber.complete_fresh (s : SequenceNumber) : s.complete false false = true := rfl

/-! ## Authentication subscription (clause 5.4.2.2) -/

/-- `AuthMethod` (clause 5.4.3.3); see AMB-2950501 for the wire value of EAP-TLS. -/
inductive AuthMethod where
  | aka5G | eapAkaPrime | eapTls | eapTtls | unsignalled
  deriving DecidableEq, Repr

/-- The wire value (OpenAPI). -/
def AuthMethod.wire : AuthMethod → String
  | .aka5G => "5G_AKA"
  | .eapAkaPrime => "EAP_AKA_PRIME"
  | .eapTls => "EAP_TLS"
  | .eapTtls => "EAP_TTLS"
  | .unsignalled => "NONE"

/-- The 5G AKA based methods. -/
def AuthMethod.akaBased : AuthMethod → Bool
  | .aka5G | .eapAkaPrime => true
  | _ => false

/-- `AuthenticationSubscription`. -/
structure AuthSubscription where
  authenticationMethod : AuthMethod
  encPermanentKey : Option String := none
  protectionParameterId : Option String := none
  sequenceNumber : Option SequenceNumber := none
  authenticationManagementField : Option String := none
  algorithmId : Option String := none
  encOpcKey : Option String := none
  encTopcKey : Option String := none
  hssGroupId : Option String := none
  vectorGenerationInHss : Option Bool := none
  n5gcDeviceAuthMethod : Option AuthMethod := none
  rgAuthenticationInd : Bool := false
  supi : Option String := none
  akmaAllowed : Bool := false
  routingId : Option String := none
  nswoAllowed : Bool := false
  fiveGKeyHierarSupp : Option Bool := none
  deriving DecidableEq, Repr

/-- The UDM generates the vectors unless the HSS is asked to: absent means the UDM. -/
@[req "REQ-29505-5.4.2.2-011"]
def AuthSubscription.hssGenerates (a : AuthSubscription) : Bool := a.vectorGenerationInHss.getD false

/-- The key material and parameters are needed for AKA based methods, unless the HSS generates
the vectors. -/
def AuthSubscription.needsKeys (a : AuthSubscription) : Bool :=
  a.authenticationMethod.akaBased && !a.hssGenerates

/-- The presence conditions of the key, its parameter set, the SQN and the AMF field. -/
@[req "REQ-29505-5.4.2.2-003" "REQ-29505-5.4.2.2-004" "REQ-29505-5.4.2.2-005"
  "REQ-29505-5.4.2.2-006"]
def AuthSubscription.keyMaterialOk (a : AuthSubscription) : Bool :=
  !a.needsKeys || (a.encPermanentKey.isSome && a.protectionParameterId.isSome &&
    a.sequenceNumber.isSome && a.authenticationManagementField.isSome)

/-- The algorithm parameter set is present under the same condition. -/
@[req "REQ-29505-5.4.2.2-007"]
def AuthSubscription.algorithmOk (a : AuthSubscription) : Bool :=
  !a.needsKeys || a.algorithmId.isSome

/-- Vector generation in the HSS needs a 5G AKA based method. -/
@[req "REQ-29505-5.4.2.2-002"]
def AuthSubscription.hssMethodOk (a : AuthSubscription) : Bool :=
  !a.hssGenerates || a.authenticationMethod.akaBased

/-- The method that applies to a device: the 5G capable one, or the one of a non 5G capable
device behind a cable RG. -/
@[req "REQ-29505-5.4.2.2-001" "REQ-29505-5.4.2.2-012"]
def AuthSubscription.methodFor (a : AuthSubscription) (fiveGCapable : Bool) : Option AuthMethod :=
  if fiveGCapable then some a.authenticationMethod else a.n5gcDeviceAuthMethod

/-- The OPc used: the stored value when present, else derived from OP and K. -/
@[req "REQ-29505-5.4.2.2-008"]
def AuthSubscription.opc (a : AuthSubscription) (decrypt : String → String) (derived : String) :
    String := (a.encOpcKey.map decrypt).getD derived

/-- The TOPc used: the stored value when present, else derived from TOP and K. -/
@[req "REQ-29505-5.4.2.2-009"]
def AuthSubscription.topc (a : AuthSubscription) (decrypt : String → String) (derived : String) :
    String := (a.encTopcKey.map decrypt).getD derived

/-- The HSS group identity may be given when the HSS generates the vectors. -/
@[req "REQ-29505-5.4.2.2-010"]
def AuthSubscription.hssGroupAllowed (a : AuthSubscription) : Bool :=
  a.hssGroupId.isNone || a.hssGenerates

/-- A SUPI, when given, is an IMSI based one; it is required when the subscription may be
identified by a pseudonym. -/
@[req "REQ-29505-5.4.2.2-013" "REQ-29505-5.4.2.2-014"]
def AuthSubscription.supiOk (a : AuthSubscription) (pseudonymAllowed : Bool) : Bool :=
  (a.supi.all fun s => FiveGLean.TS29571.Supi.classify s == .imsi) &&
  (!pseudonymAllowed || a.supi.isSome)

/-- AKMA needs the Routing Indicator, and it is the one of the SUCI. -/
@[req "REQ-29505-5.4.2.2-015" "REQ-29505-5.4.2.2-016"]
def AuthSubscription.akmaOk (a : AuthSubscription) (suciRoutingIndicator : String) : Bool :=
  (!a.akmaAllowed || a.routingId.isSome) && a.routingId.all (· == suciRoutingIndicator)

/-- All conditions of the table. -/
def AuthSubscription.valid (a : AuthSubscription) (pseudonymAllowed : Bool)
    (suciRoutingIndicator : String) : Bool :=
  a.keyMaterialOk && a.algorithmOk && a.hssMethodOk && a.hssGroupAllowed &&
  a.supiOk pseudonymAllowed && a.akmaOk suciRoutingIndicator

/-- A valid subscription whose vectors the UDM generates with AKA carries every input the
generation needs. -/
theorem AuthSubscription.valid_inputs (a : AuthSubscription) (p : Bool) (ri : String)
    (h : a.valid p ri = true) (hk : a.needsKeys = true) :
    a.encPermanentKey.isSome = true ∧ a.protectionParameterId.isSome = true ∧
      a.sequenceNumber.isSome = true ∧ a.authenticationManagementField.isSome = true ∧
      a.algorithmId.isSome = true := by
  simp only [valid, keyMaterialOk, algorithmOk, hk, Bool.not_true, Bool.false_or,
    Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, -⟩, -⟩, -⟩, -⟩ := h
  exact ⟨h1, h2, h3, h4, h5⟩

/-- AKMA is only allowed with a routing indicator equal to the one of the SUCI. -/
theorem AuthSubscription.valid_akma (a : AuthSubscription) (p : Bool) (ri : String)
    (h : a.valid p ri = true) (hk : a.akmaAllowed = true) : a.routingId = some ri := by
  simp only [valid, akmaOk, hk, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
  obtain ⟨_, h2, h3⟩ := h
  cases hr : a.routingId with
  | none => simp [hr] at h2
  | some r => simpa [hr] using h3

/-- The SUPI of a UE identified by `ueId`: the stored one when the `ueId` is a pseudonym in SUPI
format, else the `ueId` itself. -/
@[req "REQ-29505-5.2.2.2-002"]
def AuthSubscription.supiOfUeId (a : AuthSubscription) (ueId : String) : String := a.supi.getD ueId

/-! ## Acknowledgement of an update by the UE (clause 5.4.3.9) -/

/-- `UeUpdateStatus`. -/
inductive UeUpdateStatus where
  | notSent | sentNoAckRequired | waitingForAck | ackReceived | negativeAckReceived
  deriving DecidableEq, Repr

/-- What is updated. -/
inductive UpdateKind where
  | sor | upu | nssai | cag
  deriving DecidableEq, Repr

/-- An update record: its state and the MACs that go with it. -/
structure UeUpdate where
  kind : UpdateKind
  status : UeUpdateStatus
  xmacIue : Option String := none
  macIue : Option String := none
  deriving DecidableEq, Repr

/-- While waiting, SoR and UPU keep the expected MAC. -/
@[req "REQ-29505-5.4.3.9-001" "REQ-29505-5.4.3.9-002"]
def UeUpdate.waitingOk (u : UeUpdate) : Bool :=
  !(u.status == .waitingForAck && (u.kind == .sor || u.kind == .upu)) || u.xmacIue.isSome

/-- Once acknowledged, SoR and UPU keep the expected and the received MAC. -/
@[req "REQ-29505-5.4.3.9-003" "REQ-29505-5.4.3.9-004"]
def UeUpdate.acknowledgedOk (u : UeUpdate) : Bool :=
  !(u.status == .ackReceived && (u.kind == .sor || u.kind == .upu)) ||
    (u.xmacIue.isSome && u.macIue.isSome)

/-- The conditions of the state. "Sent without acknowledgement" does not apply to NSSAI and CAG
updates. -/
def UeUpdate.valid (u : UeUpdate) : Bool :=
  u.waitingOk && u.acknowledgedOk &&
  !(u.status == .sentNoAckRequired && (u.kind == .nssai || u.kind == .cag))

/-- The expected MAC of `SorData` and `UpuData` is present while the acknowledgement is awaited
and once received, the received one once received. -/
@[req "REQ-29505-5.4.2.9-001" "REQ-29505-5.4.2.9-002" "REQ-29505-5.4.2.9A-001"
  "REQ-29505-5.4.2.9A-002"]
theorem UeUpdate.macs_present (u : UeUpdate) (h : u.valid = true)
    (hk : u.kind = .sor ∨ u.kind = .upu) :
    (u.status = .waitingForAck ∨ u.status = .ackReceived → u.xmacIue.isSome = true) ∧
      (u.status = .ackReceived → u.macIue.isSome = true) := by
  simp only [valid, waitingOk, acknowledgedOk, Bool.and_eq_true] at h
  have hk' : (u.kind == .sor || u.kind == .upu) = true := by
    rcases hk with hk | hk <;> simp [hk]
  obtain ⟨⟨hw, ha⟩, -⟩ := h
  simp only [hk', Bool.and_true] at hw ha
  constructor
  · rintro (hs | hs)
    · simpa [hs] using hw
    · have : (u.xmacIue.isSome && u.macIue.isSome) = true := by simpa [hs] using ha
      simp only [Bool.and_eq_true] at this
      exact this.1
  · intro hs
    have : (u.xmacIue.isSome && u.macIue.isSome) = true := by simpa [hs] using ha
    simp only [Bool.and_eq_true] at this
    exact this.2

/-- Sending a SoR or UPU update that asks for an acknowledgement. -/
def UeUpdate.send (kind : UpdateKind) (xmac : String) : UeUpdate :=
  ⟨kind, .waitingForAck, some xmac, none⟩

/-- Receiving the acknowledgement of the UE: the received MAC must be the expected one. -/
def UeUpdate.acknowledge (u : UeUpdate) (mac : String) : Option UeUpdate :=
  if u.status == .waitingForAck && u.xmacIue == some mac then
    some { u with status := .ackReceived, macIue := some mac }
  else none

/-- The update that was sent satisfies the conditions, and so does its acknowledgement. -/
theorem UeUpdate.send_valid (kind : UpdateKind) (xmac : String) :
    (UeUpdate.send kind xmac).valid = true := by
  cases kind <;> rfl

theorem UeUpdate.acknowledge_valid (u u' : UeUpdate) (mac : String)
    (h : u.acknowledge mac = some u') : u'.valid = true := by
  unfold acknowledge at h
  split at h
  · rename_i hc
    obtain rfl := Option.some.inj h
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    simp [valid, waitingOk, acknowledgedOk, hc.2]
  · simp at h

end FiveGLean.TS29505
