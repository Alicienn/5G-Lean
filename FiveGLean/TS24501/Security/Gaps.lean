/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.Security.Smc

/-!
# TS 24.501 clauses 4.4 and 5.4.2: decisions not covered by the NAS security modules

Small computable decision functions for the sentences of the NAS security
clauses that the context, protection and security mode control models leave
to their callers: the creation of contexts and their records (4.4.2.1), the
mapped contexts of inter-system change (4.4.2.2, 4.4.2.4), the handover
(4.4.2.3), the initial NAS messages (4.4.2.5, 4.4.6), the NAS COUNT wrap
around (4.4.3.5), the integrity check failure of the AMF (4.4.4.3), the
ciphering configuration (4.4.5) and the choices of the security mode control
procedure (5.4.2).

Key derivations of TS 33.501 are parameters (functions on octet strings).
-/

namespace FiveGLean.TS24501.Security.Gaps

open FiveGLean.Core FiveGLean.TS24501.Security

/-! ## Creation of contexts and records (clauses 4.4.2.1.1 to 4.4.2.1.3) -/

/-- The ways a new 5G NAS security context is created. -/
inductive Creation where
  | primaryAuthentication
  | n1ToN1Handover
  | s1ToN1Mapped
  deriving DecidableEq, Repr

/-- Whether a creation is possible. A handover creates a context in any case;
a mapped context from an EPS security context needs the UE in
single-registration mode and an AMF that does not support interworking
without N26 (a configuration of the network, see AMB-G5-01). -/
@[req "REQ-24501-4.4.2.1.1-001" "REQ-24501-4.4.2.1.1-002"]
def mayCreate (singleReg amfNoIwWithoutN26 : Bool) : Creation → Bool
  | .primaryAuthentication => true
  | .n1ToN1Handover => true
  | .s1ToN1Mapped => singleReg && amfNoIwWithoutN26

/-- The security contexts of a UE in dual-registration mode: the EPS security
context (kept as an opaque value) and the 5G NAS security context, maintained
independently. -/
structure Dual (E : Type) where
  eps : Option E
  five : Store

/-- Procedures that take a context into use in dual-registration mode. -/
inductive DualProc where
  | epsAttach
  | initialRegistration
  deriving DecidableEq, Repr

/-- An EPS attach takes an EPS security context into use and leaves the 5G
NAS security contexts alone (TS 24.301 handles the former). -/
@[req "REQ-24501-4.4.2.1.1-006"]
def Dual.attach {E : Type} (d : Dual E) (e : E) : Dual E := { d with eps := some e }

/-- An initial registration takes a 5G NAS security context into use and
leaves the EPS security context alone. -/
@[req "REQ-24501-4.4.2.1.1-007"]
def Dual.initialReg {E : Type} (d : Dual E) (s : Store) : Dual E := { d with five := s }

/-- The records of 5G NAS security contexts of one access on the USIM, for a UE
that supports multiple records (`multi`, TS 31.102; a capability of the UE).
The first record is the current context of the access. -/
structure Records where
  multi : Bool
  recs : List SecCtx

/-- A new context taken into use replaces the previously current one stored in
the first record when it is activated for the same PLMN and access (item 1) or
for a different PLMN but the previous context is not associated with the 5G-GUTI
of the other access (item 1a); otherwise (different PLMN, previous context
associated with the 5G-GUTI of the other access) the previous context moves to
the second record and the new one is stored in the first (item 2). -/
@[req "REQ-24501-4.4.2.1.1-011" "REQ-24501-4.4.2.1.1-012" "REQ-24501-4.4.2.5-019"]
def Records.replaceFirst (r : Records) (samePlmnAndAccess previousAssociatedWithOtherAccessGuti : Bool)
    (new : SecCtx) : Records :=
  if r.multi then
    if samePlmnAndAccess || !previousAssociatedWithOtherAccessGuti then
      { r with recs := new :: r.recs.drop 1 }
    else { r with recs := new :: r.recs.take 1 }
  else r

/-- The two accesses of a UE capable of both: both contexts are marked invalid
together, when the UE is deregistered over both accesses, was last registered on
the same PLMN over both and initiates an initial registration or leaves
5GMM-DEREGISTERED for a state other than 5GMM-NULL;
`deregisteredBoth` is the precondition that the UE is in 5GMM-DEREGISTERED over
both accesses. -/
@[req "REQ-24501-4.4.2.1.2-002"]
def markBothInvalid (capableBoth lastSamePlmn deregisteredBoth initiatesInitialRegistration
    leavesDeregisteredNotToNull : Bool) (a b : Stored) : Stored × Stored :=
  if capableBoth && lastSamePlmn && deregisteredBoth &&
      (initiatesInitialRegistration || leavesDeregisteredNotToNull) then
    (a.markInvalid, b.markInvalid)
  else (a, b)

/-- The same for storing: both current native contexts are stored and marked
valid when the UE enters 5GMM-DEREGISTERED from a state other than 5GMM-NULL
while registered on the same PLMN over both accesses, or when the UE aborts the
initial registration without having left 5GMM-DEREGISTERED over both accesses
(`abortedInitial`). -/
@[req "REQ-24501-4.4.2.1.3-002"]
def storeBoth (capableBoth samePlmn enteredDereg abortedInitial : Bool) (a b : Stored)
    (ca cb : Option SecCtx) (emA emB : Bool) : Stored × Stored :=
  if capableBoth && samePlmn && (enteredDereg || abortedInitial) then (a.storeCurrent ca emA, b.storeCurrent cb emB)
  else (a, b)

/-! ## Selection of algorithms and mapped contexts (clauses 4.4.2.2, 4.4.2.4) -/

/-- The AMF selects the algorithm it prefers first among those the UE supports
(operator configured preference order). -/
def selectAlg (prefs : List (Fin 8)) (supported : Fin 8 → Bool) : Option (Fin 8) :=
  prefs.find? supported

/-- The S1 mode to N1 mode NAS transparent container (clause 9.11.2.9). -/
structure S1N1Container where
  mac : Bytes
  algs : Algs
  ncc : Fin 8
  ksi : Ksi
  deriving DecidableEq, Repr

/-- The mapped context of the AMF: K'_AMF derived from the K_ASME of the EPS
context (`kdf`), the ngKSI value of the associated security context and the
NAS COUNTs zero; the downlink NAS COUNT then counts the container. -/
@[req "REQ-24501-4.4.2.2-001"]
def amfMapped (kdf : Bytes → Bytes) (kasme : Bytes) (v : Fin 7) (algs : Algs) : SecCtx :=
  ⟨⟨.mapped, v⟩, kdf kasme, some algs, Tx.fresh, Rx.fresh, none⟩

/-- The mapped context of the AMF with its ngKSI: the value is taken from the eKSI
of K_ASME, the type is "mapped security context", and the ngKSI is associated with
the new context. -/
@[req "REQ-24501-4.4.2.2-003"]
def amfMappedWithKsi (kdf : Bytes → Bytes) (kasme : Bytes) (eKsiValue : Fin 7) (algs : Algs) :
    SecCtx :=
  { amfMapped kdf kasme eKsiValue algs with ksi := SecCtx.ngKsiOfMapped eKsiValue }

/-- The container the AMF sends: the MAC, the selected algorithms, the NCC and
the generated ngKSI (type "mapped security context"). -/
@[req "REQ-24501-4.4.2.2-004"]
def amfContainer (mac : Bytes) (ncc : Fin 8) (c : SecCtx) : S1N1Container :=
  ⟨mac, c.algs.getD Algs.null, ncc, c.ksi⟩

/-- A PDN connection for emergency bearer services without an EPS security
context: the AMF selects 5G-IA0 and 5G-EA0, creates a local K'_AMF and sets
the ngKSI value "000" and the type "mapped security context". -/
@[req "REQ-24501-4.4.2.2-009" "REQ-24501-4.4.2.2-010" "REQ-24501-4.4.2.2-011"]
def amfEmergencyMapped (singleReg n26 emergencyPdn hasCurrentEpsContext : Bool) (localKamf : Bytes) :
    Option SecCtx :=
  if singleReg && n26 && emergencyPdn && !hasCurrentEpsContext then
    some ⟨⟨.mapped, 0⟩, localKamf, some Algs.null, Tx.fresh, Rx.fresh, none⟩
  else none

/-- Result of the UE's processing of a container. -/
inductive ContainerResult where
  | context (c : SecCtx)
  /-- Content discarded, the lower layers are told that the container is
  invalid. -/
  | invalid
  deriving DecidableEq, Repr

/-- The UE derives K'_AMF from the K_ASME, the 5G NAS keys follow from the
selected algorithms, the context is associated with the received ngKSI; the
NAS MAC is then verified (`macOk`), if not the container is invalid. An
emergency PDN connection with null algorithms gives a local K'_AMF and keeps
the received KSI value. -/
@[req "REQ-24501-4.4.2.2-005" "REQ-24501-4.4.2.2-006" "REQ-24501-4.4.2.2-007"
  "REQ-24501-4.4.2.2-008" "REQ-24501-4.4.2.2-012" "REQ-24501-4.4.2.2-013"]
def ueMapped (kdf : Bytes → Bytes) (kasme localKamf : Bytes) (emergencyPdn macOk : Bool)
    (c : S1N1Container) : ContainerResult :=
  if emergencyPdn && c.algs == Algs.null then
    .context ⟨⟨.mapped, c.ksi.value⟩, localKamf, some Algs.null, Tx.fresh, Rx.fresh, none⟩
  else if macOk then
    .context ⟨⟨.mapped, c.ksi.value⟩, kdf kasme, some c.algs, Tx.fresh, Rx.fresh, none⟩
  else .invalid

/-- Mode of the NAS signalling connection over the other access. -/
inductive OtherMode where
  | idle
  | connected
  deriving DecidableEq, Repr

/-- The two accesses. -/
inductive Acc where
  | threeGpp
  | nonThreeGpp
  deriving DecidableEq, Repr

/-- What the AMF and the UE do for the other access after a context was taken
into use over one access: activate it after the REGISTRATION ACCEPT (idle), or
send a SECURITY MODE COMMAND over the access where the context is to be
activated, with the ngKSI that identifies the context (connected). -/
inductive OtherAction where
  | activateAfterRegistrationAccept
  | sendSmc (over : Acc) (ksi : Ksi)
  deriving DecidableEq, Repr

/-- The action for the other access, given the mode of the connection over it. -/
def otherAccess (target : Acc) (c : SecCtx) : OtherMode → OtherAction
  | .idle => .activateAfterRegistrationAccept
  | .connected => .sendSmc target c.ksi

/-- After a context change over the current access (or a handover), the other access
is treated as in `otherAccess` when the UE is registered with the same PLMN over both
accesses. -/
@[req "REQ-24501-5.4.2.3-017" "REQ-24501-5.4.2.3-018" "REQ-24501-5.4.2.3-021"
  "REQ-24501-5.4.2.3-022"]
def otherAccessIfSamePlmn (registeredSamePlmnBoth : Bool) (target : Acc) (c : SecCtx)
    (m : OtherMode) : Option OtherAction :=
  if registeredSamePlmnBoth then some (otherAccess target c m) else none

/-- A mapped context was taken into use over the 3GPP access after a successful
change from S1 mode to N1 mode in 5GMM-CONNECTED mode, the UE is registered with
the same PLMN over both accesses and a native context is used over the non-3GPP
access (`used`): in 5GMM-IDLE mode over that access the new context is activated
for it after the REGISTRATION ACCEPT; in 5GMM-CONNECTED mode the AMF sends a
SECURITY MODE COMMAND over the 3GPP access with the ngKSI of the native context. -/
@[req "REQ-24501-4.4.2.2-014" "REQ-24501-4.4.2.2-017" "REQ-24501-4.4.2.2-018"]
def otherAccessNativeInUse (changeSucceeded registeredSamePlmnBoth : Bool) (used : SecCtx)
    (m : OtherMode) : Option OtherAction :=
  if changeSucceeded && registeredSamePlmnBoth && used.isNative then
    some (otherAccess .threeGpp used m)
  else none

/-- The same when a mapped context is used over the non-3GPP access (`used`): in
5GMM-IDLE mode the new mapped context (`new`) is activated after the REGISTRATION
ACCEPT; in 5GMM-CONNECTED mode the AMF sends a SECURITY MODE COMMAND over the
access where `new` is to be activated, with the ngKSI that identifies it. -/
@[req "REQ-24501-4.4.2.2-019" "REQ-24501-4.4.2.2-020" "REQ-24501-4.4.2.2-021"]
def otherAccessMappedInUse (changeSucceeded registeredSamePlmnBoth : Bool) (used new : SecCtx)
    (m : OtherMode) : Option OtherAction :=
  if changeSucceeded && registeredSamePlmnBoth && used.isMapped then
    some (otherAccess .nonThreeGpp new m)
  else none

/-- After a successful N1 mode to N1 mode handover, with the UE registered with the
same PLMN over both accesses, the new context is activated over the non-3GPP
access: after the REGISTRATION ACCEPT in 5GMM-IDLE mode, by a SECURITY MODE COMMAND
over the non-3GPP access in 5GMM-CONNECTED mode. -/
@[req "REQ-24501-4.4.2.3-009" "REQ-24501-4.4.2.3-011"]
def otherAccessAfterHandover (handoverSucceeded registeredSamePlmnBoth : Bool) (new : SecCtx)
    (m : OtherMode) : Option OtherAction :=
  if handoverSucceeded && registeredSamePlmnBoth then some (otherAccess .nonThreeGpp new m)
  else none

/-- The native context used over the non-3GPP access is kept as its non-current
native context when the mapped one is taken into use for it: after a successful
change from S1 mode to N1 mode in 5GMM-CONNECTED mode, with the UE registered with
the same PLMN over both accesses and in 5GMM-IDLE mode over the non-3GPP access.
The non-current context can be re-activated later by a security mode control
procedure. -/
@[req "REQ-24501-4.4.2.2-015"]
def keepNativeAsNonCurrent (changeSucceeded registeredSamePlmnBoth nonThreeGppIdle : Bool)
    (s : Store) (m : SecCtx) (algs : Algs) : Store :=
  if changeSucceeded && registeredSamePlmnBoth && nonThreeGppIdle then s.takeMappedIntoUse m algs
  else s

/-- A failed inter-system change from S1 mode to N1 mode in 5GMM-CONNECTED mode
deletes the new mapped context (UE and AMF in single-registration mode, network
supporting N26): the native context taken as non-current when the mapped one was
taken into use is restored. -/
@[req "REQ-24501-4.4.2.2-022"]
def s1ToN1Failed (singleReg n26 completedSuccessfully : Bool) (s : Store) : Store :=
  if singleReg && n26 && !completedSuccessfully then s.deleteMapped else s

/-- An inter-system change from N1 mode to S1 mode that is not completed
successfully deletes the new mapped EPS context. -/
@[req "REQ-24501-4.4.2.4-009"]
def mappedEpsAfterN1ToS1 {E : Type} (completedSuccessfully : Bool) (newMapped : Option E) :
    Option E :=
  if completedSuccessfully then newMapped else none

/-- The AMF selects the NAS algorithms (integrity, ciphering) of the target MME
after an inter-system change from N1 mode to S1 mode, each as its first
preferred algorithm that the UE supports; none if one of them is missing. -/
@[req "REQ-24501-4.4.2.4-003"]
def amfSelectEpsAlgs (intPrefs cipPrefs : List (Fin 8)) (intOk cipOk : Fin 8 → Bool) : Option Algs :=
  match selectAlg intPrefs intOk, selectAlg cipPrefs cipOk with
  | some i, some c => some ⟨i, c⟩
  | _, _ => none

/-- The mapped EPS security context of the AMF for the target MME: K'_ASME
(derived with the downlink NAS COUNT), and the uplink and downlink NAS COUNT
(in this order) of the current 5G NAS security context: the uplink count is the
largest received count of the AMF (zero before any message) and the downlink
count is the next sending count. -/
@[req "REQ-24501-4.4.2.4-001"]
def amfMappedEps (kdf : Bytes → NasCount → Bytes) (c : SecCtx) : Bytes × NasCount × NasCount :=
  (kdf c.kamf c.tx.next, c.rx.largest.getD NasCount.zero, c.tx.next)

/-- The UE derives K'_ASME from K_AMF with a downlink NAS COUNT estimated from
the sequence number of the container, sets the new uplink and downlink NAS
COUNT (in this order in the result) to those of the current 5G context (uplink:
the next sending count, downlink: the largest received count), and keeps the EPS
algorithms of the 5G context; a container without a valid NAS COUNT (`none`) is
invalid. -/
@[req "REQ-24501-4.4.2.4-005" "REQ-24501-4.4.2.4-006"]
def ueMappedEps (kdf : Bytes → NasCount → Bytes) (c : SecCtx) (dl : Option NasCount) :
    Option (Bytes × NasCount × NasCount × Option Algs) :=
  match dl with
  | some d => some (kdf c.kamf d, c.tx.next, c.rx.largest.getD NasCount.zero, c.epsAlgs)
  | none => none

/-- The UE's processing of an N1 mode to S1 mode container: without a valid NAS
COUNT its content is discarded, and the second component tells the lower layers
that the container is invalid. -/
@[req "REQ-24501-4.4.2.4-008"]
def ueMappedEpsChecked (kdf : Bytes → NasCount → Bytes) (c : SecCtx) (dl : Option NasCount) :
    Option (Bytes × NasCount × NasCount × Option Algs) × Bool :=
  (ueMappedEps kdf c dl, dl.isNone)

/-! ## Handover (clause 4.4.2.3) -/

/-- The target AMF derives a new 5G NAS security context at handover. -/
@[req "REQ-24501-4.4.2.3-001"]
def targetAmfDerives (c : SecCtx) (newKamf : Option Bytes) : SecCtx :=
  SecCtx.amfIntraN1Container c newKamf |>.2

/-- The UE's handling of the Intra N1 mode container: if the NAS COUNT is not
valid or the MAC fails, the content is discarded and the current context is
kept; the second component tells the lower layers that the container is
invalid. -/
@[req "REQ-24501-4.4.2.3-008"]
def ueIntraN1Checked (countValid macOk : Bool) (c : SecCtx) (newKamf : Option Bytes) :
    SecCtx × Bool :=
  if countValid && macOk then (SecCtx.ueIntraN1 c newKamf, false) else (c, true)

/-- NAS COUNTs of the other access after a handover or a security mode control
procedure that created the context over the first access: zero if a new K_AMF
was created (`fresh`), unchanged otherwise. -/
@[req "REQ-24501-5.4.2.3-016" "REQ-24501-5.4.2.3-020"]
def otherAccessCounts (fresh : Bool) (c : SecCtx) : SecCtx := if fresh then c.resetCounts else c

/-- After an N1 mode to N1 mode handover, with the UE registered with the same PLMN
over both accesses, a new K_AMF sets the NAS COUNTs of the non-3GPP access to zero
too, otherwise they are not changed. -/
@[req "REQ-24501-4.4.2.3-010" "REQ-24501-4.4.2.3-013"]
def otherAccessCountsAfterHandover (registeredSamePlmnBoth newKamf : Bool) (c : SecCtx) : SecCtx :=
  if registeredSamePlmnBoth then otherAccessCounts newKamf c else c

/-- Horizontal derivation parameter of the SECURITY MODE COMMAND. -/
inductive Horizontal where
  | kamfDerivationRequired
  | kamfDerivationNotRequired
  deriving DecidableEq, Repr

/-- A SECURITY MODE COMMAND sent over the other access: same ngKSI and "KAMF
derivation is not required". -/
@[req "REQ-24501-4.4.2.3-012"]
def otherAccessSmc (c : SecCtx) : Ksi × Horizontal := (c.ksi, .kamfDerivationNotRequired)

/-- The UE derives K'_AMF and sets both NAS COUNTs to zero when the command
indicates "KAMF derivation is required". -/
@[req "REQ-24501-5.4.2.3-014"]
def ueHorizontal (kdf : Bytes → Bytes) (h : Horizontal) (c : SecCtx) : SecCtx :=
  match h with
  | .kamfDerivationRequired => { c with kamf := kdf c.kamf }.resetCounts
  | .kamfDerivationNotRequired => c

/-- A command with the type "mapped security context": the UE checks whether
the ngKSI is that of the current context (a mapped one) not to regenerate
K'_AMF. -/
@[req "REQ-24501-5.4.2.3-024"]
def regenerateMapped (st : Store) (k : Ksi) : Bool :=
  k.tsc == .mapped && st.currentKsi != some k

/-- The UE ignores the replayed S1 UE security capabilities IE. -/
def ignoreReplayedS1 (_ : Option Bytes) : Option Bytes := none

/-- The UE in single-registration mode takes the EPS algorithms of a received
Selected EPS NAS security algorithms IE into the context; after an inter-system
change from S1 mode to N1 mode in 5GMM-CONNECTED mode (`afterIscConnected`, in a
network supporting N26) the algorithms received from the source MME are used.
Otherwise the stored algorithms are maintained. -/
@[req "REQ-24501-5.4.2.3-035" "REQ-24501-5.4.2.3-036"]
def setEpsAlgs (singleReg afterIscConnected : Bool) (c : SecCtx) (received : Option Algs)
    (fromSourceMme : Option Algs) : SecCtx :=
  if !singleReg then c
  else match received with
    | some a => { c with epsAlgs := some a }
    | none =>
      match fromSourceMme with
      | some a => if afterIscConnected then { c with epsAlgs := some a } else c
      | none => c

/-! ## Initial NAS messages (clauses 4.4.2.5, 4.4.6) -/

/-- Protection of an initial NAS message. -/
inductive InitialProtection where
  /-- No integrity protection and no encryption. -/
  | plain
  /-- Integrity protected with the context; carries the ngKSI (and, for a
  message with non-cleartext IEs, ciphered container). -/
  | integrity (ksi : Option Ksi)
  deriving DecidableEq, Repr

/-- The UE's initial NAS message: with a valid native context, integrity
protected with it and carrying its ngKSI; with a mapped context after an
inter-system change, integrity protected with it; with no valid context plain.
For a UE in 5GMM-IDLE mode establishing a connection the current context is
used. -/
@[req "REQ-24501-4.4.2.5-001" "REQ-24501-4.4.2.5-010" "REQ-24501-4.4.2.5-011"]
def initialMessage (st : Store) : InitialProtection :=
  match st.current with
  | some c => if c.isFull then .integrity (some c.ksi) else .plain
  | none => .plain

/-- After an inter-system change from S1 mode to N1 mode in 5GMM-IDLE mode, a UE in
single-registration mode with a valid native context protects the REGISTRATION
REQUEST with it and carries its ngKSI, and without one sends it without integrity
protection and encryption. -/
@[req "REQ-24501-4.4.2.5-002" "REQ-24501-4.4.2.5-003" "REQ-24501-4.4.2.5-005"]
def initialMessageIdleS1ToN1 (singleReg : Bool) (st : Store) : Option InitialProtection :=
  if singleReg then
    some (match (st.current.filter (fun c => c.isNative && c.isFull)).orElse
        (fun _ => st.nonCurrent.filter (fun c => c.isNative && c.isFull)) with
      | some c => .integrity (some c.ksi)
      | none => .plain)
  else none

/-- Result of the AMF's check of an initial message. -/
inductive InitialCheck where
  | ok
  | ksiUnknown
  | macFailed
  deriving DecidableEq, Repr

/-- The AMF checks that the ngKSI belongs to one of its contexts and verifies
the MAC. -/
@[req "REQ-24501-4.4.2.5-004" "REQ-24501-4.4.2.5-012"]
def amfCheckInitial (st : Store) (k : Ksi) (macOk : Bool) : InitialCheck :=
  match st.lookup k with
  | none => .ksiUnknown
  | some _ => if macOk then .ok else .macFailed

/-- The AMF's way to re-establish the secure exchange after a successful
check: reply with a protected message or start a security mode control
procedure (a choice of the AMF; the second takes a non-current context into
use or changes the algorithms). -/
inductive Reestablish where
  | protectedReply
  | smc
  deriving DecidableEq, Repr

/-- The state of the secure exchange after a successful verification. -/
structure Secured where
  choice : Reestablish
  /-- All NAS messages from then on are integrity protected. -/
  integrityProtected : Bool
  /-- All NAS messages from then on are ciphered, except those of clause 4.4.5. -/
  cipheredExceptClause445 : Bool
  /-- The protection uses the current context (reply), or the context the
  security mode control procedure takes into use. -/
  usesCurrentContext : Bool
  /-- The security mode control procedure takes a non-current context into use. -/
  nonCurrentTakenIntoUse : Bool
  /-- The security mode control procedure selects new algorithms. -/
  newAlgorithms : Bool
  deriving DecidableEq, Repr

/-- After a successful verification the secure exchange is established:
integrity protected messages from then on; ciphered except the messages of
clause 4.4.5. A reply is protected with the current context; a security mode
control procedure (the AMF's choice) takes a non-current context into use
(`takeNonCurrent`) or selects new algorithms (`newAlgs`). -/
@[req "REQ-24501-4.4.2.5-013" "REQ-24501-4.4.2.5-014" "REQ-24501-4.4.2.5-015"
  "REQ-24501-4.4.2.5-016" "REQ-24501-4.4.2.5-017"]
def reestablish (check : InitialCheck) (choice : Reestablish) (takeNonCurrent newAlgs : Bool) :
    Option Secured :=
  if check == .ok then
    match choice with
    | .protectedReply => some ⟨.protectedReply, true, true, true, false, false⟩
    | .smc => some ⟨.smc, true, true, !takeNonCurrent, takeNonCurrent, newAlgs⟩
  else none

/-- Continuation after the N1 mode to N1 mode handover: the secure exchange of
NAS messages continues with the same store. -/
def afterHandover (s : Store) : Store := s

/-- Decisions of the AMF after a REGISTRATION REQUEST following an inter-system
change, depending on the EPS security context from the source MME
(`epsNull`: EIA0 and EEA0) and the N26 interface; the choice between the two
alternatives is the AMF's (`preferMapped`). -/
inductive AfterIsc where
  | freshMapped
  | primaryAuthentication
  deriving DecidableEq, Repr

@[req "REQ-24501-4.4.2.5-006" "REQ-24501-4.4.2.5-007" "REQ-24501-4.4.2.5-008"]
def amfAfterIsc (n26 epsNull preferMapped : Bool) : AfterIsc :=
  if !n26 || epsNull then .primaryAuthentication
  else if preferMapped then .freshMapped else .primaryAuthentication

/-- The integrity of the container IEs covers the octets starting from octet 7
of the IE (clauses 4.4.3.3, 9.11.2.6 and 9.11.2.9). Octet 1 is the IEI, octet 2
the length and octets 3 to 6 the message authentication code, so octet 7 (the
algorithm types) is the fifth octet of the value part: the MAC input is the
value part without its first four octets. -/
@[req "REQ-24501-4.4.3.3-004"]
def containerIntegrityInput (value : Bytes) : Bytes := value.drop 4

/-- The initial message with non-cleartext IEs: the whole message is carried
ciphered in the NAS message container, the security header type is
"integrity protected". For a CONTROL PLANE SERVICE REQUEST with only a CIoT
small data container IE as non-cleartext IE, that IE alone is ciphered. -/
structure InitialSplit where
  cleartext : Bytes
  container : Option Bytes
  ciot : Option Bytes
  integrityProtected : Bool
  deriving DecidableEq, Repr

/-- The initial NAS messages that can carry a NAS message container. -/
inductive InitialKind where
  | registration
  | deregistration
  | serviceRequest
  | controlPlaneServiceRequest
  deriving DecidableEq, Repr

/-- The split of the initial NAS message of a UE with a valid 5G NAS security
context (without one, the message carries the cleartext IEs only and is not
integrity protected; with one it is always integrity protected with the
current context, with or without a NAS message container, clause 4.4.2.5; the non-cleartext IEs travel in the SECURITY MODE COMPLETE
container). For a CONTROL PLANE SERVICE REQUEST the container holds the
non-cleartext IEs only (`nonClear`), for the other messages the whole message
(`whole`); a CIoT small data container as only non-cleartext IE is ciphered
alone. -/
@[req "REQ-24501-4.4.2.5-010" "REQ-24501-4.4.6-003" "REQ-24501-4.4.6-004" "REQ-24501-4.4.6-005"
  "REQ-24501-4.4.6-006" "REQ-24501-4.4.6-007" "REQ-24501-4.4.6-008"
  "REQ-24501-4.4.6-009"]
def splitInitial (cipher : Bytes → Bytes) (validCtx : Bool) (kind : InitialKind)
    (cleartext whole nonClear : Bytes) (ciotOnly : Option Bytes) (hasNonClear : Bool) :
    InitialSplit :=
  if !validCtx then ⟨cleartext, none, none, false⟩
  else match kind, ciotOnly with
  | .controlPlaneServiceRequest, some c => ⟨cleartext, none, some (cipher c), true⟩
  | .controlPlaneServiceRequest, none =>
    if hasNonClear then ⟨cleartext, some (cipher nonClear), none, true⟩
    else ⟨cleartext, none, none, true⟩
  | _, _ => if hasNonClear then ⟨cleartext, some (cipher whole), none, true⟩
    else ⟨cleartext, none, none, true⟩

/-- The AMF deciphers the container and takes the message in it as the initial
NAS message that triggered the procedure; a CIoT small data container is
deciphered and handled as in clause 5.6.1.4.2. -/
@[req "REQ-24501-4.4.6-010" "REQ-24501-4.4.6-012"]
def amfOpenInitial (decipher : Bytes → Bytes) (s : InitialSplit) : Option Bytes × Option Bytes :=
  (s.container.map decipher, s.ciot.map decipher)

/-- The effects of the selection of a PLMN. -/
structure PlmnSelection where
  store : Store
  /-- The initial NAS message carries cleartext IEs only and is sent via the
  access type associated with the newly selected PLMN. -/
  cleartextOnlyOverNewAccess : Bool
  deriving Repr

/-- A UE with 5G-EA0 as selected algorithm that selects a PLMN other than the
registered and equivalent ones over one access sends the initial NAS message
with cleartext IEs only via the access of the new PLMN, and deletes the 5G NAS
security context if the registered or equivalent PLMN is not registering or
registered over the other access (`registeredOverOtherAccess`). -/
@[req "REQ-24501-4.4.6-013" "REQ-24501-4.4.6-014"]
def onPlmnSelection (ea0 otherPlmn registeredOverOtherAccess : Bool) (s : Store) : PlmnSelection :=
  ⟨if ea0 && otherPlmn && !registeredOverOtherAccess then s.deleteKsi else s, ea0 && otherPlmn⟩

/-- The AMF starts ciphering and deciphering as described in clause 4.4.2.5. -/
def startCiphering (established : Bool) : Bool := established

/-- Operation without ciphering: the AMF indicates 5G-EA0 for all UEs. -/
@[req "REQ-24501-4.4.5-001"]
def amfCipheringAlg (unciphered : Bool) (selected : Fin 8) : Fin 8 := if unciphered then 0 else selected

/-! ## NAS COUNT wrap-around (clause 4.4.3.5) -/

/-- The NAS COUNT is "close" to wrap around, within `margin` values of 2^24
(`margin` is an implementation value). -/
def closeToWrap (margin : Nat) (c : NasCount) : Bool := 2 ^ 24 ≤ c.toNat + margin

/-- What the AMF does when a count is close to wrap around. -/
inductive WrapAction where
  /-- Take a non-current native context with sufficiently low counts into use
  with a security mode control procedure. -/
  | useNonCurrent
  /-- Initiate a new primary authentication; the counts are reset to zero when
  the new context is activated. -/
  | authenticate
  /-- Nothing: the null integrity algorithm allows wrap-around. -/
  | continueCurrent
  deriving DecidableEq, Repr

/-- The AMF's action when either its downlink NAS COUNT (`dl`) or the UE's uplink
NAS COUNT (`ul`) is close to wrap around. -/
@[req "REQ-24501-4.4.3.5-002" "REQ-24501-4.4.3.5-007" "REQ-24501-4.4.3.5-008"
  "REQ-24501-4.4.3.5-001"]
def amfWrapAction (margin : Nat) (nullIntegrity : Bool) (st : Store) (dl ul : NasCount) :
    WrapAction :=
  if !(closeToWrap margin dl || closeToWrap margin ul) then .continueCurrent
  else if nullIntegrity then .continueCurrent
  else match st.nonCurrent with
    | some n =>
      if n.isNative && n.isFull && !closeToWrap margin n.tx.next && !closeToWrap margin (n.rx.largest.getD NasCount.zero)
      then .useNonCurrent else .authenticate
    | none => .authenticate

/-- The UE's local release of the NAS signalling connection when its NAS COUNT
would wrap around: only when no new K_AMF was established by then and the
integrity algorithm is not 5G-IA0 (with 5G-IA0 the UE continues with the
current context and does not release). -/
@[req "REQ-24501-4.4.3.5-003" "REQ-24501-4.4.3.5-009"]
def ueReleaseOnWrap (nullIntegrity newKamfEstablished wrapsAround : Bool) : Bool :=
  wrapsAround && !nullIntegrity && !newKamfEstablished

/-- The AMF's release of the NAS signalling connection when it needs to send a
NAS message and its downlink NAS COUNT would wrap around: same condition as for
the UE (no new K_AMF established by then, integrity algorithm not 5G-IA0). -/
@[req "REQ-24501-4.4.3.5-003" "REQ-24501-4.4.3.5-008"]
def amfReleaseOnWrap (nullIntegrity newKamfEstablished wrapsAround : Bool) : Bool :=
  wrapsAround && !nullIntegrity && !newKamfEstablished

/-- Prior to sending the next uplink NAS message after the release decision of
`ueReleaseOnWrap`, the UE deletes the ngKSI of the current context. -/
def ueBeforeNextUplinkAfterWrap (s : Store) : Store := s.deleteKsi

/-! ## Integrity check failure at the AMF (clause 4.4.4.3) -/

/-- The initial NAS messages of clause 4.4.4.3. -/
inductive Initial where
  | initialRegistration (emergency : Bool)
  | mobilityRegistration (epsContainerVerified : Bool) (onlyNonEmergencyPdu : Bool)
  | deregistration (switchOff : Bool)
  | serviceRequest (onlyNonEmergencyPdu : Bool)
  deriving DecidableEq, Repr

/-- What the AMF does after the failed integrity check. -/
inductive Failure where
  /-- Authenticate, then a security mode control procedure with RINMR. -/
  | authenticateThenSmc
  /-- Create a mapped context and take it into use by a security mode control
  procedure (RINMR set). -/
  | mappedThenSmc
  /-- Security mode control procedure directly (authentication may be skipped),
  RINMR set. -/
  | smcOnly
  /-- Send SERVICE REJECT with 5GMM cause #9 and keep the contexts. -/
  | serviceReject9
  /-- Ignore the deregistration request and remain in 5GMM-REGISTERED (an
  option of the AMF). -/
  | ignore
  /-- Process the request without authentication. -/
  | proceed
  | emergencyProcedure
  deriving DecidableEq, Repr

/-- The decision, with the AMF's options as parameters: a mapped context for
a verified EPS container (`useMapped`), authenticating a deregistration
(`canAuthenticate`), ignoring a deregistration request that is not
authenticated (`ignoreDereg`, a "may"). -/
@[req "REQ-24501-4.4.4.3-019" "REQ-24501-4.4.4.3-022" "REQ-24501-4.4.4.3-025"
  "REQ-24501-4.4.4.3-026" "REQ-24501-4.4.4.3-027" "REQ-24501-4.4.4.3-028" "REQ-24501-4.4.4.3-029"]
def onIntegrityFailure (useMapped canAuthenticate skipAuthEmergency ignoreDereg : Bool) :
    Initial → Failure
  | .initialRegistration emergency => if emergency then .emergencyProcedure else .authenticateThenSmc
  | .mobilityRegistration verified onlyNonEm =>
    if verified && useMapped then .mappedThenSmc
    else if onlyNonEm then .authenticateThenSmc else .emergencyProcedure
  | .deregistration switchOff =>
    if !switchOff && canAuthenticate then .authenticateThenSmc
    else if ignoreDereg then .ignore else .proceed
  | .serviceRequest onlyNonEm =>
    if onlyNonEm then .serviceReject9 else if skipAuthEmergency then .smcOnly else .authenticateThenSmc

/-- The RINMR bit for an ongoing registration or deregistration procedure: set
when the initial message fails the integrity check or the AMF cannot decipher
the value part of its NAS message container IE. -/
@[req "REQ-24501-5.4.2.2-029" "REQ-24501-5.4.2.2-030"]
def rinmrForContainer (integrityFailed cannotDecipher : Bool) : Bool :=
  integrityFailed || cannotDecipher

/-- The RINMR bit is set in the security mode command after these failures. -/
def rinmrSet : Failure → Bool
  | .authenticateThenSmc => true
  | .mappedThenSmc => true
  | .smcOnly => true
  | _ => false

/-- When the authentication is not successful the 5GMM context and the 5G NAS
security context stay unchanged. -/
def afterFailedAuthentication (st : Store) : Store := st

/-- After a successful service request procedure the network releases all
non-emergency PDU sessions locally; the emergency PDU session is not released.
-/
@[req "REQ-24501-4.4.4.3-032"]
def releaseAfterService {P : Type} (serviceProcedureCompleted : Bool) (isEmergency : P → Bool)
    (sessions : List P) : List P :=
  if serviceProcedureCompleted then sessions.filter isEmergency else sessions

/-- The local release applies to the service request procedure of a UE with an
emergency PDU session whose initial message failed the integrity check: once that
procedure has completed successfully, the network releases all non-emergency PDU
sessions. -/
@[req "REQ-24501-4.4.4.3-031"]
def releaseAfterFailedCheck {P : Type} (integrityFailed serviceProcedureCompleted : Bool)
    (isEmergency : P → Bool) (sessions : List P) : List P :=
  if integrityFailed && sessions.any isEmergency then
    releaseAfterService serviceProcedureCompleted isEmergency sessions
  else sessions

/-! ## Security mode control (clause 5.4.2) -/

/-- The AMF resets the downlink NAS COUNT (only that one) for the initial
SECURITY MODE COMMAND that takes into use a context created by a 5G AKA or EAP
based authentication (case a) or a new mapped context (case b). The command
carries the replayed UE security capabilities (`replayed`, including the
E-UTRAN ones if the UE sent them). -/
@[req "REQ-24501-5.4.2.2-023"]
def amfInitialSmc (m : SecCtx) (algs : Algs) (replayed : Bytes) : Smc.Command × SecCtx :=
  let c := { m with tx := Tx.fresh }
  (⟨c.ksi, algs, replayed, false, false, none⟩, { c with algs := some algs })

/-- Locally generated K_AMF with the null algorithms and ngKSI "000": only in
the emergency cases. The EPS algorithms are then EIA0 and EEA0. -/
inductive EmergencyCase where
  | initialRegistration (emergencyServices : Bool)
  | mobilityUpdate
  | serviceRequest
  /-- After a primary authentication: on the network side only after a failed one, on
  the UE side after any one. -/
  | afterFailedAuth
  deriving DecidableEq, Repr

/-- The AMF creates a local K_AMF with the null algorithms only in these cases:
an initial registration for emergency services without valid context, a
mobility registration or service request of a UE with an emergency PDU session
without valid context, and after a failed primary authentication of a UE that
has or is establishing an emergency PDU session when continued use of a valid
context is not possible. -/
@[req "REQ-24501-5.4.2.2-005" "REQ-24501-5.4.2.2-006" "REQ-24501-5.4.2.2-007"
  "REQ-24501-5.4.2.2-008" "REQ-24501-5.4.2.2-009"]
def nullAllowed (noValidCtx hasEmergencyPdu establishingEmergencyPdu
    continuedUsePossible : Bool) : EmergencyCase → Bool
  | .initialRegistration emergency => emergency && noValidCtx
  | .mobilityUpdate => hasEmergencyPdu && noValidCtx
  | .serviceRequest => hasEmergencyPdu && noValidCtx
  | .afterFailedAuth => (hasEmergencyPdu || establishingEmergencyPdu) && !continuedUsePossible

/-- The UE processes (and, if accepted, creates a local K_AMF for) a command with
ngKSI "000" and the null algorithms during an initial registration for
emergency services, a mobility registration or a service request of a UE that
has an emergency PDU session, and after a primary authentication for a UE that
has or is establishing an emergency PDU session. There is no "no valid
context" condition on the UE side (`emergencyRegistration`: the registration
type of an initial registration). -/
@[req "REQ-24501-5.4.2.2-012" "REQ-24501-5.4.2.2-013" "REQ-24501-5.4.2.2-014"
  "REQ-24501-5.4.2.2-015" "REQ-24501-5.4.2.2-016"]
def ueProcessesNull (hasEmergencyPdu establishingEmergencyPdu : Bool) : EmergencyCase → Bool
  | .initialRegistration emergency => emergency
  | .mobilityUpdate => hasEmergencyPdu
  | .serviceRequest => hasEmergencyPdu
  | .afterFailedAuth => hasEmergencyPdu || establishingEmergencyPdu

/-- The Selected EPS NAS security algorithms IE (EIA0 and EEA0) is added to a
command with the null algorithms when the AMF supports N26, the UE indicated
"S1 mode supported", and the procedure is an initial registration for emergency
services, a mobility registration or a service request of a UE with an
emergency PDU session (not after a failed authentication). -/
@[req "REQ-24501-5.4.2.2-010" "REQ-24501-5.4.2.2-011"]
def nullCommandEps (n26 s1Supported hasEmergencyPdu : Bool) (case : EmergencyCase)
    (c : Smc.Command) : Smc.Command :=
  let inCase := match case with
    | .initialRegistration emergency => emergency
    | .mobilityUpdate => hasEmergencyPdu
    | .serviceRequest => hasEmergencyPdu
    | .afterFailedAuth => false
  if n26 && s1Supported && inCase && Smc.isNullLocal c then
    { c with epsAlgs := some Algs.null }
  else c

/-- A REGISTRATION REQUEST whose ngKSI is not a valid current context of the
AMF: the AMF indicates the new mapped context (type "mapped" and the KSI of the
source system, `sourceKsi`) or, for emergency, ngKSI "000". -/
@[req "REQ-24501-5.4.2.2-018" "REQ-24501-5.4.2.2-019"]
def ngksiForUnknown (sourceKsi : Option (Fin 7)) (emergencyNull : Bool) : Option Ksi :=
  if emergencyNull then some ⟨.native, 0⟩ else sourceKsi.map fun v => ⟨.mapped, v⟩

/-- With a valid current context, N26 and "S1 mode supported" (and no disaster
roaming) the AMF checks whether the Selected EPS NAS security algorithms were
provided; if not, it starts a security mode control procedure. -/
@[req "REQ-24501-5.4.2.2-020" "REQ-24501-5.4.2.2-021"]
def needEpsAlgsSmc (validContext n26 s1Supported disasterRoaming provided : Bool) : Bool :=
  validContext && n26 && s1Supported && !disasterRoaming && !provided

/-- A SECURITY MODE COMPLETE whose NAS message container holds a REGISTRATION
REQUEST with "S1 mode supported", at an AMF supporting N26: the AMF initiates
another security mode control procedure to provide the selected EPS algorithms,
whatever was provided before. -/
@[req "REQ-24501-5.4.2.4-005"]
def secondSmcNeeded (n26 containerHasRegistrationRequest s1Supported : Bool) : Bool :=
  n26 && containerHasRegistrationRequest && s1Supported

/-- With a current mapped context, to take the native context into use the AMF
includes the ngKSI of the native context. -/
def ngksiForNative (nativeCtx : SecCtx) : Ksi := nativeCtx.ksi

/-- The replayed capabilities, the selected algorithms and the ngKSI. -/
def replayedContent (caps : Bytes) (a : Algs) (k : Ksi) : Bytes × Algs × Ksi := (caps, a, k)

/-- UE registered over one access, AMF skipping the primary authentication for
the other access to the same PLMN: the current context of the first access
becomes the current context of the other access (no security mode command is
needed for this case). -/
@[req "REQ-24501-5.4.2.2-024"]
def takeIntoUseOtherAccess (registeredSamePlmnOtherAccess skipAuthentication : Bool)
    (other : Store) (c : SecCtx) : Store :=
  if registeredSamePlmnOtherAccess && skipAuthentication then { other with current := some c }
  else other

/-- The SECURITY MODE COMMAND sent over the non-3GPP or the 3GPP access to take
the new context into use carries the same ngKSI, and the horizontal derivation
parameter when the AMF performs horizontal key derivation. -/
@[req "REQ-24501-5.4.2.2-025" "REQ-24501-5.4.2.2-026" "REQ-24501-5.4.2.2-036"]
def otherAccessContext (c : SecCtx) (horizontal : Bool) : Ksi × Option Horizontal :=
  (c.ksi, if horizontal then some .kamfDerivationRequired else none)

/-- The AMF may change the algorithms of the current context with a command. -/
def changeAlgs (c : SecCtx) (a : Algs) : SecCtx := { c with algs := some a }

/-- The IMEISV may be requested. -/
@[req "REQ-24501-5.4.2.2-034"]
def requestImeisv (cmd : Smc.Command) : Smc.Command := { cmd with imeisvRequested := true }

/-- The EAP message IE of a command that brings into use the partial native
context created by an EAP based authentication: the EAP-success message. -/
@[req "REQ-24501-5.4.2.2-037"]
def smcEapMessage (afterEapAuth bringsPartialIntoUse : Bool) (eapSuccess : Bytes) : Option Bytes :=
  if afterEapAuth && bringsPartialIntoUse then some eapSuccess else none

/-- The AUN3 device security key IE of a command for a 5G-RG acting on behalf of
an AUN3 device when the EAP message IE is an EAP-success: the master session key,
or the K_WAGF if the device supports the 5G key hierarchy. -/
@[req "REQ-24501-5.4.2.2-038" "REQ-24501-5.4.2.2-039" "REQ-24501-5.4.2.2-040"
  "REQ-24501-8.2.25.9-001"]
def aun3Key (rgForAun3 eapSuccessSet keyHierarchy : Bool) (msk kwagf : Bytes) : Option Bytes :=
  if rgForAun3 && eapSuccessSet then some (if keyHierarchy then kwagf else msk) else none

/-- Items of the UE's IMEISV / PEI in the SECURITY MODE COMPLETE. -/
inductive Pei where
  | imeisv (b : Bytes)
  | eui64 (b : Bytes)
  | mac (b : Bytes) (usage : Nat)
  deriving DecidableEq, Repr

/-- The identity in the SECURITY MODE COMPLETE, only if the AMF requested the
IMEISV: IMEISV for a UE supporting a 3GPP access, EUI-64 for a UE without 3GPP
access that supports NAS over non-3GPP access, MAC address and usage restriction
for a 5G-RG without IMEISV and IMEI or acting for an AUN3 device and for a
W-AGF acting for a FN-RG or N5GC device (`macCase`). -/
@[req "REQ-24501-5.4.2.3-028" "REQ-24501-5.4.2.3-029" "REQ-24501-5.4.2.3-030"]
def peiOf (requested supports3gpp : Bool) (imeisv eui64 mac : Bytes) (usage : Nat)
    (macCase : Bool) : Option Pei :=
  if !requested then none
  else if macCase then some (.mac mac usage)
  else if supports3gpp then some (.imeisv imeisv) else some (.eui64 eui64)

/-- The CONTROL PLANE SERVICE REQUEST retransmitted in a SECURITY MODE COMPLETE
carries its cleartext IEs and, of the non-cleartext IEs, only the Uplink data
status IE. -/
def completeContainerIes {I : Type} (isCleartext isUplinkDataStatus : I → Bool) (ies : List I) :
    List I :=
  ies.filter fun i => isCleartext i || isUplinkDataStatus i

/-- Valid K_AUSF, K_SEAF, SOR and UE parameter update counters (clause 5.4.2.1). -/
structure Keys where
  kausf : Option Bytes
  kseaf : Option Bytes
  sorCounter : Nat
  upuCounter : Nat
  deriving DecidableEq, Repr

/-- After a successful 5G AKA based authentication, when the security mode
control procedure brings into use the partial native context it created and the
UE accepts the command (`afterAka`, `bringsPartialIntoUse`, `accepted`), the old
K_AUSF and K_SEAF are deleted and the new ones become the valid ones; the
counters are reset to zero. Otherwise the keys are unchanged. The storage of the
keys (annex C) is not modelled, and the use of the valid K_AUSF to verify SOR and UE
parameters update containers is outside this function (their checks are inputs of
the NAS transport model). -/
@[req "REQ-24501-5.4.2.1-002" "REQ-24501-5.4.2.1-003" "REQ-24501-5.4.2.1-004"]
def adoptNewKeys (afterAka bringsPartialIntoUse accepted : Bool) (old : Keys) (kausf kseaf : Bytes) :
    Keys :=
  if afterAka && bringsPartialIntoUse && accepted then ⟨some kausf, some kseaf, 0, 0⟩ else old

/-- The cases in which the network may initiate a security mode control
procedure besides taking a new context into use (clause 5.4.2.1 a, b and c). -/
inductive NetworkSmcPurpose where
  /-- Change the 5G NAS security algorithms of the current context in use. -/
  | changeAlgorithms
  /-- Change the value of the uplink NAS COUNT used in the latest SECURITY MODE
  COMPLETE. -/
  | changeUplinkCount
  /-- Provide the Selected EPS NAS security algorithms to the UE. -/
  | provideEpsAlgorithms
  deriving DecidableEq, Repr

/-- Abnormal cases of the security mode control procedure at the UE: a
transmission failure indication after the command: abort and re-initiate the
registration (registration), or for a service request depending on the TAI. -/
inductive Trigger where
  | registration
  | serviceRequest (taiInList : Bool)
  deriving DecidableEq, Repr

inductive AfterAbort where
  | reinitiateRegistration
  | ueImplementationReruns
  | registrationProcedure
  deriving DecidableEq, Repr

@[req "REQ-24501-5.4.2.6-001" "REQ-24501-5.4.2.6-002" "REQ-24501-5.4.2.6-003"
  "REQ-24501-5.4.2.6-004"]
def abortSmc : Trigger → AfterAbort
  | .registration => .reinitiateRegistration
  | .serviceRequest false => .registrationProcedure
  | .serviceRequest true => .ueImplementationReruns

/-- Emergency services fallback abort (clauses 5.4.2.6 and 5.4.1.3.7): the UE
aborts the procedure, stops the timer, releases locally the resources of the
procedure (the N1 NAS signalling connection too in the security mode case),
enters 5GMM-REGISTERED, selects an E-UTRA cell and, if it changed to S1 mode in
single-registration mode, disables N1 mode for 3GPP access. -/
structure FallbackOutcome where
  abortProcedure : Bool
  stopTimer : Nat
  releaseResources : Bool
  releaseN1 : Bool
  enterRegistered : Bool
  selectEutra : Bool
  disableN1 : Bool
  deriving DecidableEq, Repr

/-- The security mode command was not accepted during a service request procedure
for emergency services fallback (`serviceRequest`, T3517) or during a
registration for mobility and periodic registration update that performs it
(T3510). -/
@[req "REQ-24501-5.4.2.6-005" "REQ-24501-5.4.2.6-006" "REQ-24501-5.4.2.6-007"
  "REQ-24501-5.4.2.6-008"]
def emergencyFallback (serviceRequest changedToS1 singleReg : Bool) : FallbackOutcome :=
  ⟨true, if serviceRequest then 3517 else 3510, true, true, true, true, changedToS1 && singleReg⟩

/-- Which of two colliding procedures continue. -/
structure Progress where
  first : Bool
  second : Bool
  deriving DecidableEq, Repr

/-- Collision of the security mode control procedure with another procedure
that is not abortive: the network progresses both procedures. -/
def progressBoth : Progress := ⟨true, true⟩

end FiveGLean.TS24501.Security.Gaps
