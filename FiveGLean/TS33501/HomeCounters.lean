/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33501.Privacy

/-!
# TS 33.501 clauses 6.13 to 6.15: counter check, Steering of Roaming and UE
parameters update

CounterSoR and CounterUPU are 16-bit counters tied to K_AUSF, with the same
rules: the AUSF starts at 1, the UE at 0, the UE accepts only a greater value,
and the AUSF suspends the service before the counter wraps. The theorems show
that a protected message is accepted at most once.
-/

namespace FiveGLean.TS33501

open FiveGLean.Crypto.Kdf

/-! ## PDCP COUNT check (clause 6.13) -/

/-- The UE answers a Counter Check request with its COUNT values. -/
@[req "REQ-33501-6.13-001"]
def ueCounterCheckResponse (counts : List (Nat × Nat)) : List (Nat × Nat) := counts

/-- The gNB may release or report when the values differ from its own. -/
@[req "REQ-33501-6.13-002"]
def gnbOnCounterCheck (mine theirs : List (Nat × Nat)) : Bool := mine != theirs

/-! ## The two counters -/

/-- The AUSF side: the counter for the next MAC, `none` once suspended. -/
structure AusfCounter where
  next : Option Nat
  deriving DecidableEq, Repr

/-- A new K_AUSF sets the counter to 1 and resumes the service. -/
def AusfCounter.onNewKausf : AusfCounter := ⟨some 1⟩

/-- Compute a MAC: use the current value and increment; after `0xFFFF` the
service is suspended rather than wrapping to 0. -/
def AusfCounter.use (c : AusfCounter) : Option (Nat × AusfCounter) :=
  match c.next with
  | some v => some (v, ⟨if v < 0xFFFF then some (v + 1) else none⟩)
  | none => none

@[req "REQ-33501-6.14.2.3-007" "REQ-33501-6.14.2.3-013" "REQ-33501-6.14.2.3-014" "REQ-33501-6.14.2.3-017"]
def ausfSorUse (c : AusfCounter) : Option (Nat × AusfCounter) := c.use

@[req "REQ-33501-6.15.2.2-007" "REQ-33501-6.15.2.2-013" "REQ-33501-6.15.2.2-014" "REQ-33501-6.15.2.2-017"]
def ausfUpuUse (c : AusfCounter) : Option (Nat × AusfCounter) := c.use

/-- The counter values used are never 0 and always increase. -/
@[req "REQ-33501-6.14.2.3-015" "REQ-33501-6.15.2.2-015"]
theorem AusfCounter.use_increases (c c' c'' : AusfCounter) (a b : Nat) (h0 : c.next ≠ some 0)
    (h : c.use = some (a, c')) (h' : c'.use = some (b, c'')) : 0 < a ∧ a < b := by
  unfold AusfCounter.use at h h'
  cases hn : c.next with
  | none => simp [hn] at h
  | some v =>
    simp [hn] at h
    obtain ⟨rfl, rfl⟩ := h
    by_cases hv : v < 0xFFFF
    · simp [hv] at h'
      obtain ⟨rfl, _⟩ := h'
      refine ⟨?_, by omega⟩
      rcases Nat.eq_zero_or_pos v with rfl | p
      · exact absurd hn h0
      · exact p
    · simp [hv] at h'

/-- At the last value the service is suspended. -/
@[req "REQ-33501-6.14.2.3-016" "REQ-33501-6.15.2.2-016"]
theorem AusfCounter.suspends_at_end : (AusfCounter.use ⟨some 0xFFFF⟩).map (·.2.next) = some none := by
  decide

/-- The UE side. -/
structure UeCounter where
  stored : Nat := 0
  deriving DecidableEq, Repr

/-- The UE accepts a message only with a greater counter and a valid MAC, and
only then stores the value. -/
def UeCounter.accept (u : UeCounter) (counter : Nat) (macOk : Bool) : Option UeCounter :=
  if u.stored < counter ∧ macOk = true then some ⟨counter⟩ else none

/-- A new K_AUSF sets the UE counter to 0. -/
@[req "REQ-33501-6.14.2.3-002" "REQ-33501-6.15.2.2-002"]
def UeCounter.onNewKausf : UeCounter := {}

@[req "REQ-33501-6.14.2.3-009" "REQ-33501-6.14.2.3-010" "REQ-33501-6.14.2.3-003"]
def ueSorAccept (u : UeCounter) (counter : Nat) (macOk : Bool) : Option UeCounter :=
  u.accept counter macOk

@[req "REQ-33501-6.15.2.2-009" "REQ-33501-6.15.2.2-010" "REQ-33501-6.15.2.2-003"]
def ueUpuAccept (u : UeCounter) (counter : Nat) (macOk : Bool) : Option UeCounter :=
  u.accept counter macOk

/-- A protected message is accepted at most once. -/
theorem UeCounter.no_replay (u u' : UeCounter) (c : Nat) (m m' : Bool)
    (h : u.accept c m = some u') : u'.accept c m' = none := by
  unfold UeCounter.accept at h ⊢
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    simp
  · simp at h

/-- A failed MAC check leaves the stored counter unchanged. -/
theorem UeCounter.bad_mac (u : UeCounter) (c : Nat) : u.accept c false = none := by
  simp [UeCounter.accept]

/-- Both counters are associated with K_AUSF, kept as long as it, sent with the
MAC that used them, and stored by the UE on the USIM when it has the extended 5G
parameters storage, else in non-volatile memory. -/
@[req "REQ-33501-6.14.2.3-001" "REQ-33501-6.14.2.3-006" "REQ-33501-6.14.2.3-008" "REQ-33501-6.14.2.3-012"]
structure KausfCounters where
  kausf : Octets
  sor : AusfCounter := .onNewKausf
  upu : AusfCounter := .onNewKausf
  deriving DecidableEq, Repr

@[req "REQ-33501-6.15.2.2-001" "REQ-33501-6.15.2.2-006" "REQ-33501-6.15.2.2-008" "REQ-33501-6.15.2.2-012"]
def ausfOnNewKausf (k : Octets) : KausfCounters := { kausf := k }

@[req "REQ-33501-6.14.2.3-004" "REQ-33501-6.14.2.3-005" "REQ-33501-6.15.2.2-004" "REQ-33501-6.15.2.2-005"]
def counterStorage (basic extended : Bool) : Storage := keyStorage (basic && extended)

/-- The AUSF stores the latest K_AUSF when SoR or UPU is supported. -/
@[req "REQ-33501-6.14.1-001" "REQ-33501-6.15.1-001"]
def mustStoreKausf (sorSupported upuSupported : Bool) : Bool := sorSupported || upuSupported

/-! ## Protecting and checking the information (clauses 6.14.2 and 6.15.2) -/

/-- Protected information from the home network. -/
structure HomeMessage where
  payload : Octets
  counter : Nat
  mac : Octets
  ackRequested : Bool
  deriving DecidableEq, Repr

/-- The UE verifies the MAC computed as the AUSF does (`macOf`, Annex A.17 or
A.19) and the counter; when an acknowledgement was requested it answers with
MAC-I_UE (`ackOf`, Annex A.18 or A.20) using the stored counter. -/
@[req "REQ-33501-6.14.2.1-010" "REQ-33501-6.14.2.1-011" "REQ-33501-6.14.2.1-012" "REQ-33501-6.14.2.3-011"]
def ueOnSor (macOf ackOf : Nat → Octets → Octets) (u : UeCounter) (m : HomeMessage) :
    UeCounter × Option Octets :=
  match u.accept m.counter (macOf m.counter m.payload == m.mac) with
  | some u' => (u', if m.ackRequested then some (ackOf u'.stored m.payload) else none)
  | none => (u, none)

@[req "REQ-33501-6.15.2.1-014" "REQ-33501-6.15.2.1-018" "REQ-33501-6.15.2.1-019" "REQ-33501-6.15.2.2-011"]
def ueOnUpu (macOf ackOf : Nat → Octets → Octets) (u : UeCounter) (m : HomeMessage) :
    UeCounter × Option Octets := ueOnSor macOf ackOf u m

/-- No acknowledgement without a successful verification. -/
theorem no_ack_without_accept (f g : Nat → Octets → Octets) (u : UeCounter) (m : HomeMessage)
    (h : (f m.counter m.payload == m.mac) = false) : ueOnSor f g u m = (u, none) := by
  simp [ueOnSor, h, UeCounter.bad_mac]

/-- The UDM stores the expected XMAC-I_UE only when it asks for an
acknowledgement, and compares it with what comes back. -/
@[req "REQ-33501-6.14.2.1-004" "REQ-33501-6.14.2.1-006" "REQ-33501-6.14.2.1-014" "REQ-33501-6.14.2.2-012"]
def udmCheckAck (expected : Option Octets) (received : Octets) : Bool :=
  expected == some received

@[req "REQ-33501-6.15.2.1-008" "REQ-33501-6.15.2.1-010" "REQ-33501-6.15.2.1-022"]
def udmStoreExpected (ackRequested : Bool) (xmac : Octets) : Option Octets :=
  if ackRequested then some xmac else none

/-- The UDM asks the AUSF that holds the latest K_AUSF. -/
@[req "REQ-33501-6.14.2.1-003" "REQ-33501-6.14.2.2-002" "REQ-33501-6.15.2.1-007" "REQ-33501-6.14.2.1-002"]
def udmSelectAusf (latest : Option Nat) : Option Nat := latest

/-- The UDM may refresh a counter nearing its end by a new authentication. -/
@[req "REQ-33501-6.14.2.1-015" "REQ-33501-6.15.2.1-024"]
def udmShouldReauthenticate (threshold counter : Nat) : Bool := threshold ≤ counter

/-- The AMF relays the transparent container, or builds it from the individual
information elements, and returns the UE's acknowledgement. -/
@[req "REQ-33501-6.14.2.2-006" "REQ-33501-6.15.2.1-011" "REQ-33501-6.15.2.1-012" "REQ-33501-6.15.2.1-013"]
def amfContainer (fromUdm : Option Octets) (build : Unit → Octets) : Octets :=
  fromUdm.getD (build ())

@[req "REQ-33501-6.14.2.1-013" "REQ-33501-6.14.2.2-011" "REQ-33501-6.15.2.1-021" "REQ-33501-6.14.2.2-010"]
def amfRelayAck (container : Option Octets) : Option Octets := container

/-- UE parameters for the USIM travel in a secured packet the ME forwards; the
others the ME stores itself. -/
structure UpuData where
  securedForUsim : Option Octets
  forMe : Option Octets
  header : Option Octets
  deriving DecidableEq, Repr

@[req "REQ-33501-6.15.2.1-015" "REQ-33501-6.15.2.1-016" "REQ-33501-6.15.2.1-017"]
def meApplyUpu (verified : Bool) (d : UpuData) : Option Octets × Option Octets :=
  if verified then (d.securedForUsim, d.forMe) else (none, none)

/-- The header is protected only when the UE's support is known; when unknown an
acknowledgement is required. -/
@[req "REQ-33501-6.15.2.1-004" "REQ-33501-6.15.2.1-005" "REQ-33501-6.15.2.1-020" "REQ-33501-6.15.2.1-023"]
def udmHeaderProtection (ueSupport : Option Bool) : Bool × Bool :=
  match ueSupport with
  | some true => (true, false)
  | some false => (false, false)
  | none => (false, true)

/-- Data for the USIM is protected by a secured packet inside the UPU Data, sent
once the UE is authenticated and registered. -/
@[req "REQ-33501-6.15.2.1-001" "REQ-33501-6.15.2.1-002" "REQ-33501-6.15.2.1-003"]
def udmPrepareUpu (registered : Bool) (secure : Octets → Octets) (usimData meData : Option Octets) :
    Option UpuData :=
  if registered then some { securedForUsim := usimData.map secure, forMe := meData, header := none }
  else none

/-! ## Steering of Roaming message flow (clauses 6.14.2.1 and 6.14.2.2) -/

/-- What the UDM hands to the AMF: a ready transparent container when the AMF
supports it, else the individual elements. -/
inductive SorDelivery where
  | container (bytes : Octets)
  | individual (ackRequested : Bool) (listOrPacket : Option Octets) (mac : Octets) (counter : Nat)
  deriving DecidableEq, Repr

/-- The UDM obtains the MAC and counter from the AUSF (`protect`), keeps the
expected XMAC-I_UE when it asked for an acknowledgement, and delivers either
form. -/
@[req "REQ-33501-6.14.2.2-001" "REQ-33501-6.14.2.2-003" "REQ-33501-6.14.2.2-004" "REQ-33501-6.14.2.2-005"]
def udmDeliverSor (amfSupportsContainer ackRequested : Bool) (listOrPacket : Option Octets)
    (protect : Unit → Octets × Nat) (xmac : Nat → Octets) (encode : SorDelivery → Octets) :
    SorDelivery × Option Octets :=
  let (mac, counter) := protect ()
  let d := SorDelivery.individual ackRequested listOrPacket mac counter
  (if amfSupportsContainer then .container (encode d) else d,
    udmStoreExpected ackRequested (xmac counter))

/-- The AMF sends the container on unchanged, or builds it from the elements,
including the MAC and counter, and carries it to the UE. -/
@[req "REQ-33501-6.14.2.1-005" "REQ-33501-6.14.2.1-007" "REQ-33501-6.14.2.1-008" "REQ-33501-6.14.2.1-009"]
def amfSorToUe (encode : SorDelivery → Octets) : SorDelivery → Octets
  | .container b => b
  | d => encode d

/-- The UDM may leave Steering of Roaming out when the UE is configured not to
expect it and the list in the UE needs no change. -/
@[req "REQ-33501-6.14.2.1-001"]
def udmMayOmitSor (ueExpects listChanged : Bool) : Bool := !ueExpects && !listChanged

/-- After verifying the MAC and counter (`ueOnSor`), the UE answers over the
UL NAS Transport with MAC-I_UE in the transparent container. -/
@[req "REQ-33501-6.14.2.2-007" "REQ-33501-6.14.2.2-008" "REQ-33501-6.14.2.2-009"]
def ueSorUplink (macOf ackOf : Nat → Octets → Octets) (u : UeCounter) (m : HomeMessage) :
    Option Octets := (ueOnSor macOf ackOf u m).2

/-- The UPU procedure uses the same two delivery forms. -/
@[req "REQ-33501-6.15.2.1-006" "REQ-33501-6.15.2.1-009"]
def udmDeliverUpu (amfSupportsContainer ackRequested : Bool) (upuData : Option Octets)
    (protect : Unit → Octets × Nat) (xmac : Nat → Octets) (encode : SorDelivery → Octets) :
    SorDelivery × Option Octets :=
  udmDeliverSor amfSupportsContainer ackRequested upuData protect xmac encode

end FiveGLean.TS33501
