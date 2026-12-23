/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24302.Common

/-!
# TS 24.302 clauses 7.2.3, 7.2.4, 7.4.2 and 7.4.3: modification and disconnection of the tunnel

The security associations of the UE and the ePDG as two lists that a DELETE payload empties,
MOBIKE address updates with the return routability check, and the local releases that send
nothing.
-/

namespace FiveGLean.TS24302.Teardown

open FiveGLean.Spec FiveGLean.TS24302

/-! ## Security associations -/

/-- The security associations one end holds: the IKE SA and, for each IPsec ESP SA, the SPI of
the incoming and of the outgoing direction. -/
structure Sas where
  ikeOpen : Bool
  /-- (incoming SPI, outgoing SPI) pairs. -/
  esp : List (UInt32 × UInt32)
  deriving DecidableEq, Repr

/-- The DELETE payload: the IKE SA (protocol ID 1, no SPI) or ESP SAs (protocol ID 3) named by
the sender's incoming SPIs. -/
inductive Delete where
  | ikeSa
  | esp (spis : List UInt32)
  deriving DecidableEq, Repr

def Delete.protocolId : Delete → Nat
  | .ikeSa => 1
  | .esp _ => 3

/-- The DELETE the sender builds for closing the whole tunnel or some of its ESP SAs: with
multiple bearers, the SPIs of all bearer contexts. -/
@[req "REQ-24302-7.2.4.1-003" "REQ-24302-7.2.4.1-004" "REQ-24302-7.2.4.1-005"
  "REQ-24302-7.2.4.1-006"]
def buildDelete (s : Sas) (wholeTunnel multipleBearers : Bool) (chosen : List UInt32) : Delete :=
  if wholeTunnel then .ikeSa
  else if multipleBearers then .esp (s.esp.map (·.1))
  else .esp (chosen.filter fun x => s.esp.any (·.1 == x))

/-- The SPIs named are incoming SPIs of the sender. -/
theorem delete_names_incoming (s : Sas) (w m : Bool) (c l : List UInt32)
    (h : buildDelete s w m c = .esp l) : ∀ x ∈ l, ∃ p ∈ s.esp, p.1 = x := by
  unfold buildDelete at h
  split at h
  · cases h
  split at h
  · injection h with h; subst h
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    exact ⟨p, hp, rfl⟩
  · injection h with h; subst h
    intro x hx
    obtain ⟨_, ha⟩ := List.mem_filter.1 hx
    obtain ⟨p, hp, hq⟩ := List.any_eq_true.1 ha
    exact ⟨p, hp, by simpa using hq⟩

/-- The sender closes its incoming SAs and asks the peer to do the same. -/
@[req "REQ-24302-7.2.4.1-001" "REQ-24302-7.2.4.1-002" "REQ-24302-7.4.3.1-001"
  "REQ-24302-7.4.3.1-002"]
def closeInitiator (s : Sas) : Delete → Sas
  | .ikeSa => ⟨false, []⟩
  | .esp l => { s with esp := s.esp.filter fun p => !l.contains p.1 }

/-- The receiver closes the SAs named in the DELETE (its outgoing ones) and the incoming
ones that go with them; a DELETE of the IKE SA without SPIs closes everything. -/
@[req "REQ-24302-7.2.4.2-002" "REQ-24302-7.2.4.2-003" "REQ-24302-7.2.4.2-004"
  "REQ-24302-7.4.3.2-003"]
def closeResponder (s : Sas) : Delete → Sas
  | .ikeSa => ⟨false, []⟩
  | .esp l => { s with esp := s.esp.filter fun p => !l.contains p.2 }

/-- The INFORMATIONAL response lists what was deleted: the incoming SPIs of the responder. -/
@[req "REQ-24302-7.2.4.2-001" "REQ-24302-7.2.4.2-005" "REQ-24302-7.2.4.2-006"
  "REQ-24302-7.4.3.2-005"]
def deletedSpis (s : Sas) : Delete → List UInt32
  | .ikeSa => []
  | .esp l => (s.esp.filter fun p => l.contains p.2).map (·.1)

/-- Two ends are consistent when one's incoming SPIs are the other's outgoing ones. -/
def Mirror (a b : Sas) : Prop :=
  b.esp = a.esp.map fun p => (p.2, p.1)

/-- A DELETE exchange keeps both ends consistent: after it they hold the same associations. -/
@[req "REQ-24302-7.4.3.2-002" "REQ-24302-7.4.3.2-004" "REQ-24302-7.4.3.2-006"]
theorem delete_consistent (a b : Sas) (h : Mirror a b) (d : Delete) :
    Mirror (closeInitiator a d) (closeResponder b d) := by
  cases d with
  | ikeSa => simp [closeInitiator, closeResponder, Mirror]
  | esp l =>
    simp only [Mirror, closeInitiator, closeResponder] at h ⊢
    rw [h, List.filter_map]
    congr 1

theorem ike_delete_closes_all (s : Sas) : (closeResponder s .ikeSa).esp = [] ∧
    (closeResponder s .ikeSa).ikeOpen = false := ⟨rfl, rfl⟩

/-- A DELETE with no SPIs for protocol 1 is the IKE SA. -/
theorem ike_protocol (d : Delete) : d.protocolId = 1 ↔ d = .ikeSa := by
  cases d <;> simp [Delete.protocolId]

/-- What a responder unable to comply answers with: INVALID_SPI when it does not know an SPI,
otherwise a more general Notify (implementation dependent). -/
inductive Failure where
  | invalidSpi | general
  deriving DecidableEq, Repr

@[req "REQ-24302-7.2.4.2-007" "REQ-24302-7.2.4.2-008" "REQ-24302-7.2.4.2-009"
  "REQ-24302-7.2.4.2-010"]
def failureNotify (s : Sas) : Delete → Option Failure
  | .ikeSa => if s.ikeOpen then none else some .general
  | .esp l => if l.all (fun x => s.esp.any (·.2 == x)) then none else some .invalidSpi

@[req "REQ-24302-7.4.3.2-007" "REQ-24302-7.4.3.2-008" "REQ-24302-7.4.3.2-009"
  "REQ-24302-7.4.3.2-010"]
theorem invalid_spi_iff (s : Sas) (l : List UInt32) :
    failureNotify s (.esp l) = some .invalidSpi ↔ ∃ x ∈ l, ∀ p ∈ s.esp, p.2 ≠ x := by
  have key : (l.all fun x => s.esp.any (·.2 == x)) = true ↔ ∀ x ∈ l, ∃ p ∈ s.esp, p.2 = x := by
    simp [List.all_eq_true]
  unfold failureNotify
  dsimp only
  cases hall : l.all fun x => s.esp.any (·.2 == x)
  · have : ¬ ∀ x ∈ l, ∃ p ∈ s.esp, p.2 = x := fun h => by
      rw [key.2 h] at hall; cases hall
    obtain ⟨x, hx⟩ := Classical.not_forall.1 this
    obtain ⟨hm, hn⟩ := Classical.not_imp.1 hx
    exact ⟨fun _ => ⟨x, hm, fun p hp hc => hn ⟨p, hp, hc⟩⟩, fun _ => by simp⟩
  · constructor
    · intro h; simp at h
    · rintro ⟨x, hx, hne⟩
      obtain ⟨p, hp, he⟩ := key.1 hall x hx
      exact absurd he (hne p hp)

/-! ## Reactivation and local release -/

/-- A DELETE may carry REACTIVATION_REQUESTED_CAUSE, which the ePDG includes when the PDN GW
asked for it on S2b; the UE then re-establishes the tunnel. -/
@[req "REQ-24302-7.4.3.1-007" "REQ-24302-7.4.3.1-008"]
def withReactivation (fromPgw : Bool) (d : Delete) : Delete × Bool := (d, fromPgw)

@[req "REQ-24302-7.2.4.2-011"]
def reestablishes (cause : Bool) : Bool := cause

theorem reactivation_reestablishes (d : Delete) :
    reestablishes (withReactivation true d).2 = true := rfl

/-- A local release closes the IKE SA without sending any message to the peer. -/
structure LocalRelease where
  sas : Sas
  messagesSent : Nat
  peerUnreachable : Bool
  deriving DecidableEq, Repr

@[req "REQ-24302-7.2.4.3-001" "REQ-24302-7.2.4.3-002" "REQ-24302-7.2.4.3-003"]
def releaseForAccess3gpp : LocalRelease := ⟨⟨false, []⟩, 0, true⟩

@[req "REQ-24302-7.4.3.3-001" "REQ-24302-7.4.3.3-002" "REQ-24302-7.4.3.3-003"]
def releaseFromPgw (cause : String) : Option LocalRelease :=
  if cause == "local release" then some ⟨⟨false, []⟩, 0, true⟩ else none

theorem local_release_silent (c : String) (r : LocalRelease) (h : releaseFromPgw c = some r) :
    r.messagesSent = 0 ∧ r.sas.ikeOpen = false := by
  unfold releaseFromPgw at h
  split at h
  · injection h with h; subst h; exact ⟨rfl, rfl⟩
  · cases h

/-! ## MOBIKE (7.2.3, 7.4.2.2) -/

/-- The address of the UE held by the IKE SA and by the IPsec SAs. -/
structure Addresses where
  ike : String
  esp : String
  deriving DecidableEq, Repr

/-- The UE moves both to the new address and then sends UPDATE_SA_ADDRESSES. -/
@[req "REQ-24302-7.2.3.1-001" "REQ-24302-7.2.3.1-002"]
def ueUpdate (_a : Addresses) (new : String) : Addresses × String :=
  (⟨new, new⟩, "UPDATE_SA_ADDRESSES")

/-- A COOKIE2 the UE receives is copied into its response. -/
@[req "REQ-24302-7.2.3.1-003"]
def cookieResponse (request : Option (List UInt8)) : Option (List UInt8) := request

/-- The ePDG takes the address of the IP header, may check that the UE is reachable there with a
COOKIE2, closes the IKE SA when the echo differs, and only then moves the IPsec SAs. -/
structure Update where
  addresses : Addresses
  closed : Bool
  deriving DecidableEq, Repr

@[req "REQ-24302-7.4.2.2-001" "REQ-24302-7.4.2.2-002" "REQ-24302-7.4.2.2-003"
  "REQ-24302-7.4.2.2-004"]
def epdgUpdate (a : Addresses) (headerAddress : String) (cookie echo : Option (List UInt8)) :
    Update :=
  let ike := headerAddress
  match cookie with
  | none => ⟨⟨ike, ike⟩, false⟩
  | some c =>
    if echo == some c then ⟨⟨ike, ike⟩, false⟩ else ⟨⟨ike, a.esp⟩, true⟩

/-- The IPsec SAs move only when no check was made or it succeeded. -/
@[req "REQ-24302-7.4.2.2-005" "REQ-24302-7.4.2.2-006"]
theorem esp_moves_only_checked (a : Addresses) (h : String) (c e : Option (List UInt8))
    (hm : (epdgUpdate a h c e).addresses.esp ≠ a.esp) : c = none ∨ e = c := by
  cases c with
  | none => exact .inl rfl
  | some c =>
    refine .inr ?_
    cases he : (e == some c)
    · exact absurd (by simp [epdgUpdate, he]) hm
    · exact eq_of_beq he

theorem wrong_cookie_closes (a : Addresses) (h : String) (c e : List UInt8) (hne : e ≠ c) :
    (epdgUpdate a h (some c) (some e)).closed = true := by
  simp [epdgUpdate, hne]

/-- The UE's echo passes the check: an honest UE is never dropped. -/
theorem honest_ue_kept (a : Addresses) (h : String) (c : List UInt8) :
    (epdgUpdate a h (some c) (cookieResponse (some c))).closed = false ∧
      (epdgUpdate a h (some c) (cookieResponse (some c))).addresses = ⟨h, h⟩ := by
  simp [epdgUpdate, cookieResponse]

/-! ## ePDG initiated modification (7.4.2.1) and its UE side (7.2.3.2) -/

/-- The INFORMATIONAL request of the ePDG. -/
structure ModificationRequest where
  pcscf4 : Option (List UInt32)
  pcscf6 : Option (List UInt64)
  nbifom : Option (List UInt8)
  /-- PTI Notify: the Message ID of the UE request that triggered this one. -/
  relatedMessageId : Option UInt32
  deriving DecidableEq, Repr

/-- The ePDG forwards the P-CSCF addresses of the PDN GW, adds the NBIFOM container when
triggered by NBIFOM, and the PTI Notify when triggered by a UE request. -/
@[req "REQ-24302-7.4.2.1-001" "REQ-24302-7.4.2.1-002" "REQ-24302-7.4.2.1-003"
  "REQ-24302-7.4.2.1-004"]
def epdgModification (pcscf4 : Option (List UInt32)) (nbifom : Option (List UInt8))
    (triggeredBy : Option UInt32) : ModificationRequest :=
  ⟨pcscf4, none, nbifom, triggeredBy⟩

theorem related_message_id (p : Option (List UInt32)) (n : Option (List UInt8)) (m : UInt32) :
    (epdgModification p n (some m)).relatedMessageId = some m := rfl

/-- The UE's INFORMATIONAL response: the P-CSCF attributes received are echoed, with no value
and length zero; NBIFOM answered when required. -/
structure ModificationResponse where
  pcscf4 : Option (List UInt32)
  nbifom : Option (List UInt8)
  deriving DecidableEq, Repr

@[req "REQ-24302-7.2.3.2-001" "REQ-24302-7.2.3.2-002" "REQ-24302-7.2.3.2-003"
  "REQ-24302-7.2.3.2-004"]
def ueModificationResponse (restorationSupported : Bool) (r : ModificationRequest)
    (nbifomReply : Option (List UInt8)) : ModificationResponse :=
  ⟨if restorationSupported then r.pcscf4.map (fun _ => []) else none,
    if r.nbifom.isSome then nbifomReply else none⟩

theorem echoed_empty (r : ModificationRequest) (n : Option (List UInt8)) (l : List UInt32)
    (h : r.pcscf4 = some l) : (ueModificationResponse true r n).pcscf4 = some [] := by
  simp [ueModificationResponse, h]

@[req "REQ-24302-7.2.3.2-005" "REQ-24302-7.2.3.2-006" "REQ-24302-7.4.2.2-007"
  "REQ-24302-7.4.2.2-008"]
theorem nbifom_only_when_requested (s : Bool) (r : ModificationRequest) (n : Option (List UInt8))
    (h : r.nbifom = none) : (ueModificationResponse s r n).nbifom = none := by
  simp [ueModificationResponse, h]

/-- A UE-initiated modification triggered by NBIFOM carries the container. -/
@[req "REQ-24302-7.2.3.1-004" "REQ-24302-7.2.3.1-005"]
def ueModificationContainer (triggered : Bool) (content : List UInt8) : Option (List UInt8) :=
  if triggered then some content else none

/-- A DELETE may name the reason the IKE SA is closed by the ePDG: IKEv2 disconnection
procedures. -/
@[req "REQ-24302-7.4.3.1-003" "REQ-24302-7.4.3.1-004" "REQ-24302-7.4.3.1-005"
  "REQ-24302-7.4.3.1-006"]
def epdgDelete (wholeTunnel : Bool) (spis : List UInt32) : Delete :=
  if wholeTunnel then .ikeSa else .esp spis

theorem epdg_delete_shape (s : List UInt32) :
    epdgDelete true s = .ikeSa ∧ epdgDelete false s = .esp s := ⟨rfl, rfl⟩

end FiveGLean.TS24302.Teardown
