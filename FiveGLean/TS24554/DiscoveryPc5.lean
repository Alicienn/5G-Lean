/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24554.DiscoveryUpdate

/-!
# TS 24.554 clause 6.2.14: direct discovery over PC5

The announcing, monitoring, discoverer and discoveree UE procedures. Scrambling,
confidentiality protection and the MIC (TS 33.503) are parameters; code and filter matching
is modelled on the octets of the code.
-/

namespace FiveGLean.TS24554.Discovery

/-- PC5 discovery message types (tables 10.2.1.1 to 10.2.1.4). -/
inductive Pc5Type where
  | announceOpen | announceRestricted | solicitation | response
  deriving Repr, DecidableEq

structure Pc5Message where
  type : Pc5Type
  code : List UInt8
  mic : List UInt8
  counterLsb : BitVec 4
  metadata : Option (List UInt8) := none
  discovereeInfo : Option Nat := none
  deriving Repr, DecidableEq

/-- What the message is passed to the lower layers with. -/
structure Pc5Send where
  message : Pc5Message
  sourceL2 : Nat
  destinationL2 : Nat
  deriving Repr, DecidableEq

structure Pc5Security where
  /-- MIC with the discovery key and the UTC-based counter. -/
  mic : List UInt8 → BitVec 32 → List UInt8
  /-- Scrambling and confidentiality protection with DUSK and DUCK, or none. -/
  protect : BitVec 32 → List UInt8 → List UInt8 := fun _ x => x

/-- A valid counter is within Max Offset of the time of the UE's ProSe clock. -/
def withinOffset (counter clock maxOffset : Nat) : Bool :=
  decide (max counter clock - min counter clock ≤ maxOffset)

structure Sender where
  served : Bool := true
  idle : Bool := false
  /-- A service request or registration obtained resources. -/
  resources : Bool := true
  counter : BitVec 32
  clock : Nat
  maxOffset : Nat
  codeTimerRunning : Bool := true
  defaultDestinationL2 : Nat
  sourceL2 : Nat

/-- An idle UE served by NG-RAN that needs resources obtains them first. -/
def resourcesReady (s : Sender) : Bool := !(s.served && s.idle) || s.resources

def maySend (s : Sender) : Bool :=
  resourcesReady s && withinOffset s.counter.toNat s.clock s.maxOffset && s.codeTimerRunning

def build (sec : Pc5Security) (s : Sender) (type : Pc5Type) (code : List UInt8)
    (metadata : Option (List UInt8)) (discoveree : Option Nat) : Pc5Message :=
  { type, code := sec.protect s.counter code, mic := sec.mic code s.counter,
    counterLsb := s.counter.extractLsb' 0 4, metadata, discovereeInfo := discoveree }

/-! ## Announcing UE -/

/-- The announcement: nothing is sent unless the counter and validity timer allow it. -/
@[req "REQ-24554-6.2.14.2.1.2-001" "REQ-24554-6.2.14.2.1.2-002" "REQ-24554-6.2.14.2.1.2-003"
  "REQ-24554-6.2.14.2.1.2-004"]
def announceSend (sec : Pc5Security) (s : Sender) (restricted : Bool) (code : List UInt8)
    (metadata : Option (List UInt8)) : Option Pc5Send :=
  if maySend s then
    some { message := build sec s (if restricted then .announceRestricted else .announceOpen)
             code metadata none,
           sourceL2 := s.sourceL2, destinationL2 := s.defaultDestinationL2 }
  else none

@[req "REQ-24554-6.2.14.2.1.2-005" "REQ-24554-6.2.14.2.1.2-006" "REQ-24554-6.2.14.2.1.2-007"
  "REQ-24554-6.2.14.2.1.2-008"]
theorem announceSend_fields (sec : Pc5Security) (s : Sender) (r : Bool) (c : List UInt8)
    (m : Option (List UInt8)) (p : Pc5Send) (h : announceSend sec s r c m = some p) :
    p.message.code = sec.protect s.counter c ∧ p.message.mic = sec.mic c s.counter ∧
    p.message.metadata = m ∧ p.message.counterLsb = s.counter.extractLsb' 0 4 := by
  unfold announceSend at h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl, rfl⟩
  · cases h

@[req "REQ-24554-6.2.14.2.1.2-009" "REQ-24554-6.2.14.2.1.2-010" "REQ-24554-6.2.14.2.1.2-011"]
theorem announceSend_l2 (sec : Pc5Security) (s : Sender) (r : Bool) (c : List UInt8)
    (m : Option (List UInt8)) (p : Pc5Send) (h : announceSend sec s r c m = some p) :
    p.sourceL2 = s.sourceL2 ∧ p.destinationL2 = s.defaultDestinationL2 := by
  unfold announceSend at h
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  · cases h

/-- The code announced is the one received, or one with an application-controlled suffix. -/
@[req "REQ-24554-6.2.14.2.1.2-012" "REQ-24554-6.2.14.2.1.2-013"]
def chosenCode (received : List UInt8) (suffix : Option (List UInt8)) : List UInt8 :=
  alertCode received suffix

/-- The same message keeps being passed down while the request is in place and the timer
runs; then the UE stops and, when connected, tells the lower layers. -/
@[req "REQ-24554-6.2.14.2.1.2-014" "REQ-24554-6.2.14.2.1.3-001" "REQ-24554-6.2.14.2.1.3-002"]
def keepSending (requested timerRunning : Bool) : Bool := requested && timerRunning

theorem keepSending_stops (t : Bool) : keepSending false t = false := rfl

/-! ## Monitoring UE -/

structure DiscoveryMask where
  code : List UInt8
  masks : List (List UInt8)
  deriving Repr, DecidableEq

def andOctets (a b : List UInt8) : List UInt8 := List.zipWith (· &&& ·) a b

/-- A match: for some mask, the code and the filter code agree on the masked bits. -/
@[req "REQ-24554-6.2.14.2.1.4-005" "REQ-24554-6.2.14.2.1.4-006" "REQ-24554-6.2.14.2.1.4-007"
  "REQ-24554-6.2.14.2.1.4-008"]
def filterMatches (f : DiscoveryMask) (code : List UInt8) : Bool :=
  f.masks.any (fun m => andOctets code m == andOctets f.code m)

@[req "REQ-24554-6.2.14.2.1.4-009" "REQ-24554-6.2.14.2.1.4-012" "REQ-24554-6.2.14.2.1.4-013"
  "REQ-24554-6.2.14.2.1.4-014"]
def anyMatch (filters : List DiscoveryMask) (code : List UInt8) : Bool :=
  filters.any (filterMatches · code)

/-- The filters of the authorised targets (restricted discovery) are all applied. -/
@[req "REQ-24554-6.2.14.2.1.4-010" "REQ-24554-6.2.14.2.1.4-011"]
theorem anyMatch_append (a b : List DiscoveryMask) (c : List UInt8) :
    anyMatch (a ++ b) c = (anyMatch a c || anyMatch b c) := by
  simp [anyMatch, List.any_append]

/-- A filter whose mask has all bits set accepts exactly its own code. -/
theorem full_mask_exact (c d : List UInt8) (h : c.length = d.length) :
    filterMatches ⟨c, [List.replicate c.length 0xFF]⟩ d = true ↔ d = c := by
  have full : ∀ x : List UInt8, andOctets x (List.replicate x.length 0xFF) = x := by
    intro x
    induction x with
    | nil => rfl
    | cons a t ih =>
      have ha : a &&& 0xFF = a := by
        apply UInt8.toBitVec_inj.1
        show a.toBitVec &&& 0xFF#8 = a.toBitVec
        bv_decide
      simp only [andOctets, List.length_cons, List.replicate_succ, List.zipWith_cons_cons] at ih ⊢
      rw [ha, ih]
  have hd : andOctets d (List.replicate c.length 0xFF) = d := h ▸ full d
  simp [filterMatches, hd, full c]

structure Monitor where
  requested : Bool := true
  /-- Authorised to monitor (served, or allowed outside NG-RAN). -/
  authorised : Bool := true
  /-- The counter of the discovery slot is within max offset of the ProSe clock. -/
  counterInOffset : Bool := true
  /-- T5060 or T5062 has not expired. -/
  codeTimerRunning : Bool := true
  duskReceived : Bool := false
  duikReceived : Bool := false

@[req "REQ-24554-6.2.14.2.1.4-001"]
def startsMonitoring (m : Monitor) : Bool :=
  m.requested && m.authorised && m.counterInOffset && m.codeTimerRunning

/-- Unprotect with the DUSK and DUCK, then check the MIC with the DUIK, in that order. -/
@[req "REQ-24554-6.2.14.2.1.4-002" "REQ-24554-6.2.14.2.1.4-003" "REQ-24554-6.2.14.2.1.4-004"]
def openMessage (m : Monitor) (unprotect : List UInt8 → List UInt8)
    (verify : List UInt8 → List UInt8 → Bool) (msg : Pc5Message) : Option (List UInt8) :=
  let code := if m.duskReceived then unprotect msg.code else msg.code
  if m.duikReceived && !verify code msg.mic then none else some code

@[req "REQ-24554-6.2.14.2.1.5-001" "REQ-24554-6.2.14.2.1.5-002"]
def stopsMonitoring (requested timerRunning : Bool) : Bool := !requested || !timerRunning

/-! ## Discoverer UE -/

@[req "REQ-24554-6.2.14.2.2.2-001" "REQ-24554-6.2.14.2.2.2-002" "REQ-24554-6.2.14.2.2.2-003"
  "REQ-24554-6.2.14.2.2.2-004"]
def solicit (sec : Pc5Security) (s : Sender) (queryCode : List UInt8)
    (discoveree : Option Nat) : Option Pc5Send :=
  if maySend s then
    some { message := build sec s .solicitation queryCode none discoveree,
           sourceL2 := s.sourceL2, destinationL2 := s.defaultDestinationL2 }
  else none

@[req "REQ-24554-6.2.14.2.2.2-005" "REQ-24554-6.2.14.2.2.2-006" "REQ-24554-6.2.14.2.2.2-007"
  "REQ-24554-6.2.14.2.2.2-008"]
theorem solicit_fields (sec : Pc5Security) (s : Sender) (q : List UInt8) (d : Option Nat)
    (p : Pc5Send) (h : solicit sec s q d = some p) :
    p.message.type = .solicitation ∧ p.message.mic = sec.mic q s.counter ∧
    p.message.counterLsb = s.counter.extractLsb' 0 4 ∧ p.message.discovereeInfo = d := by
  unfold solicit at h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl, rfl⟩
  · cases h

@[req "REQ-24554-6.2.14.2.2.2-009" "REQ-24554-6.2.14.2.2.2-010" "REQ-24554-6.2.14.2.2.2-011"]
theorem solicit_passed_down (sec : Pc5Security) (s : Sender) (q : List UInt8) (d : Option Nat)
    (p : Pc5Send) (h : solicit sec s q d = some p) :
    p.sourceL2 = s.sourceL2 ∧ p.destinationL2 = s.defaultDestinationL2 ∧
    p.message.code = sec.protect s.counter q := by
  unfold solicit at h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl⟩
  · cases h

@[req "REQ-24554-6.2.14.2.2.2-012" "REQ-24554-6.2.14.2.2.2-013" "REQ-24554-6.2.14.2.2.2-014"]
def keepSoliciting (requested t5070Running : Bool) : Bool := keepSending requested t5070Running

inductive ResponseOutcome where
  | discarded
  /-- A MIC check indicator: the DDNMF checks the MIC (clause 6.2.10). -/
  | matchReport (code : List UInt8)
  | discovered (code : List UInt8) (metadata : Option (List UInt8))
  deriving Repr, DecidableEq

@[req "REQ-24554-6.2.14.2.2.2-015" "REQ-24554-6.2.14.2.2.2-016" "REQ-24554-6.2.14.2.2.2-017"
  "REQ-24554-6.2.14.2.2.2-018"]
def onResponse (m : Monitor) (filters : List DiscoveryMask) (micIndicator : Bool)
    (unprotect : List UInt8 → List UInt8) (verify : List UInt8 → List UInt8 → Bool)
    (msg : Pc5Message) : ResponseOutcome :=
  match openMessage m unprotect verify msg with
  | none => .discarded
  | some code =>
    if anyMatch filters code then
      if micIndicator then .matchReport code else .discovered code msg.metadata
    else .discarded

@[req "REQ-24554-6.2.14.2.2.2-019"]
theorem discovered_matches (m : Monitor) (fs : List DiscoveryMask) (i : Bool)
    (u : List UInt8 → List UInt8) (v : List UInt8 → List UInt8 → Bool) (msg : Pc5Message)
    (c : List UInt8) (md : Option (List UInt8))
    (h : onResponse m fs i u v msg = .discovered c md) : anyMatch fs c = true := by
  unfold onResponse at h
  split at h
  · cases h
  · split at h
    · split at h <;> cases h
      assumption
    · cases h

@[req "REQ-24554-6.2.14.2.2.3-001" "REQ-24554-6.2.14.2.2.3-002"]
def stopsSoliciting (requested t5070Running : Bool) : Bool :=
  stopsMonitoring requested t5070Running

/-! ## Discoveree UE -/

structure Discoveree where
  applicationLayerId : Nat
  responseCode : List UInt8
  queryFilters : List DiscoveryMask

/-- Whether a solicitation is answered: it passes the query filters and, if it names a
discoveree, names this UE. -/
@[req "REQ-24554-6.2.14.2.2.4-001" "REQ-24554-6.2.14.2.2.4-002" "REQ-24554-6.2.14.2.2.4-003"
  "REQ-24554-6.2.14.2.2.4-004"]
def answers (d : Discoveree) (m : Monitor) (unprotect : List UInt8 → List UInt8)
    (verify : List UInt8 → List UInt8 → Bool) (msg : Pc5Message) : Bool :=
  match openMessage m unprotect verify msg with
  | none => false
  | some code =>
    msg.type == .solicitation && anyMatch d.queryFilters code &&
    msg.discovereeInfo.all (· == d.applicationLayerId)

@[req "REQ-24554-6.2.14.2.2.4-005" "REQ-24554-6.2.14.2.2.4-006" "REQ-24554-6.2.14.2.2.4-007"
  "REQ-24554-6.2.14.2.2.4-008"]
theorem answers_names_me (d : Discoveree) (m : Monitor) (u : List UInt8 → List UInt8)
    (v : List UInt8 → List UInt8 → Bool) (msg : Pc5Message) (i : Nat)
    (h : answers d m u v msg = true) (e : msg.discovereeInfo = some i) :
    i = d.applicationLayerId := by
  unfold answers at h
  split at h
  · cases h
  · simp [e] at h
    exact h.2

/-- The response goes back to the source of the solicitation, with the response code. -/
@[req "REQ-24554-6.2.14.2.2.4-009" "REQ-24554-6.2.14.2.2.4-010" "REQ-24554-6.2.14.2.2.4-011"
  "REQ-24554-6.2.14.2.2.4-012"]
def respond (sec : Pc5Security) (s : Sender) (d : Discoveree) (metadata : Option (List UInt8))
    (solicitationSource : Nat) : Option Pc5Send :=
  if maySend s then
    some { message := build sec s .response d.responseCode metadata none,
           sourceL2 := s.sourceL2, destinationL2 := solicitationSource }
  else none

@[req "REQ-24554-6.2.14.2.2.4-013" "REQ-24554-6.2.14.2.2.4-014" "REQ-24554-6.2.14.2.2.4-015"
  "REQ-24554-6.2.14.2.2.4-016"]
theorem respond_fields (sec : Pc5Security) (s : Sender) (d : Discoveree)
    (md : Option (List UInt8)) (src : Nat) (p : Pc5Send) (h : respond sec s d md src = some p) :
    p.message.type = .response ∧ p.message.code = sec.protect s.counter d.responseCode ∧
    p.message.mic = sec.mic d.responseCode s.counter ∧ p.message.metadata = md := by
  unfold respond at h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl, rfl⟩
  · cases h

@[req "REQ-24554-6.2.14.2.2.4-017" "REQ-24554-6.2.14.2.2.4-018" "REQ-24554-6.2.14.2.2.4-019"
  "REQ-24554-6.2.14.2.2.4-020"]
theorem respond_to_source (sec : Pc5Security) (s : Sender) (d : Discoveree)
    (md : Option (List UInt8)) (src : Nat) (p : Pc5Send) (h : respond sec s d md src = some p) :
    p.destinationL2 = src ∧ p.sourceL2 = s.sourceL2 ∧
    p.message.counterLsb = s.counter.extractLsb' 0 4 := by
  unfold respond at h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl⟩
  · cases h

/-- Each match event is answered at least once, while the response code is valid. -/
@[req "REQ-24554-6.2.14.2.2.4-021" "REQ-24554-6.2.14.2.2.4-022"]
def responsesPerMatch (timerRunning : Bool) (configured : Nat) : Nat :=
  if timerRunning then max 1 configured else 0

theorem responds_at_least_once (n : Nat) : 1 ≤ responsesPerMatch true n := by
  simp [responsesPerMatch]; omega

@[req "REQ-24554-6.2.14.2.2.5-001" "REQ-24554-6.2.14.2.2.5-002"]
def discovereeStops (requested timerRunning : Bool) : Bool :=
  stopsMonitoring requested timerRunning

@[req "REQ-24554-6.2.14.1-001"]
def mayUsePc5Drx (servedByNgRan : Bool) : Bool := !servedByNgRan

end FiveGLean.TS24554.Discovery
