/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23122.Updating
import FiveGLean.TS23122.SnpnData

/-!
# TS 23.122 annex C: control plane steering of roaming, the UE side

What the UE does with the steering of roaming (SOR) information: detecting that a
visited network removed or altered it, keeping the lists of networks where
registration was aborted, applying the new preferred lists, and deciding whether
and when to leave the current network. Clause references "C.2", "C.3" and so on
are the flows of the annex. The flows for PLMNs and SNPNs have the same shape, so
a `visited` network means a VPLMN or a non-subscribed SNPN.

Status: formalized. Level target: N3 + N4.
-/

namespace FiveGLean.TS23122

open FiveGLean.Spec FiveGLean.TS23003

/-! ## Detecting a removed or altered SOR information (clauses C.0 and C.1) -/

/-- The result of the security check on received SOR information. -/
inductive SorCheck where
  | successful
  | failed
  deriving DecidableEq, Repr

/-- What the UE receives in a REGISTRATION ACCEPT or DL NAS TRANSPORT. -/
structure SorReceived (α : Type) where
  content : α
  check : SorCheck
  deriving Repr

/-- A visited network only relays the SOR information. -/
@[req "REQ-23122-C.0-003" "REQ-23122-C.0-007"]
def relay {α : Type} (info : Option α) : Option α := info

/-- A UE supporting N1 mode supports the control plane solution. -/
@[req "REQ-23122-C.0-001"]
def supportsControlPlaneSor (n1Mode : Bool) : Bool := n1Mode

/-- What the UE concludes. -/
inductive Tamper where
  | ok
  /-- The information was expected and not received: removed. -/
  | removed
  /-- The security check failed: altered. -/
  | altered
  | nothingExpected
  deriving DecidableEq, Repr

@[req "REQ-23122-C.0-004" "REQ-23122-C.0-005" "REQ-23122-C.0-008" "REQ-23122-C.0-009"]
def tamper {α : Type} (expected : Bool) : Option (SorReceived α) → Tamper
  | some r => if r.check == .successful then .ok else .altered
  | none => if expected then .removed else .nothingExpected

/-- A removed or altered information is only detected when something was
expected or received. -/
theorem tamper_removed_iff {α : Type} (e : Bool) (r : Option (SorReceived α)) :
    tamper e r = .removed ↔ e = true ∧ r = none := by
  cases r with
  | none => cases e <;> simp [tamper]
  | some r =>
    simp only [tamper, reduceCtorEq, and_false, iff_false]
    split <;> simp

/-- The facts that decide the reaction to a removed or altered information. -/
structure SorFailure where
  /-- The network is a VPLMN or a non-subscribed SNPN. -/
  visited : Bool := true
  /-- The network is in the list where registration was aborted due to SOR. -/
  aborted : Bool := false
  /-- The network is in the user controlled list. -/
  userListed : Bool := false
  manual : Bool := false
  deriving Repr

/-- Whether the current network becomes the lowest priority one and a selection is
performed. -/
@[req "REQ-23122-C.0-006" "REQ-23122-C.0-010" "REQ-23122-C.1.1-015"
  "REQ-23122-C.1.2-021"]
def deprioritize (f : SorFailure) : Bool :=
  f.visited && !f.aborted && !f.userListed && !f.manual

theorem manual_stays (f : SorFailure) (h : f.manual = true) : deprioritize f = false := by
  simp [deprioritize, h]

theorem userListed_stays (f : SorFailure) (h : f.userListed = true) : deprioritize f = false := by
  simp [deprioritize, h]

theorem home_stays (f : SorFailure) (h : f.visited = false) : deprioritize f = false := by
  simp [deprioritize, h]

/-! ## Networks where registration was aborted due to SOR -/

/-- The list of networks where registration was aborted due to SOR. -/
structure Aborted (α : Type) where
  list : List α := []
  deriving Repr

namespace Aborted

variable {α : Type} [BEq α]

/-- The current network is added after a failure. -/
def add (p : α) (a : Aborted α) : Aborted α :=
  if a.list.contains p then a else { list := p :: a.list }

/-- A successful security check removes the current network. -/
@[req "REQ-23122-C.1.1-012" "REQ-23122-C.1.2-019"]
def received (p : α) (a : Aborted α) : Aborted α := { list := a.list.filter (· != p) }

/-- The list is deleted at switch off or USIM removal (for an SNPN, on update of
the entry or removal of the UICC). -/
@[req "REQ-23122-C.1.1-013" "REQ-23122-C.1.2-020"]
def clear (_ : Aborted α) : Aborted α := {}

/-- The UE may also remove a network after an implementation dependent time. -/
@[req "REQ-23122-C.1.1-014"]
def expire (p : α) (a : Aborted α) : Aborted α := received p a

theorem received_not_mem [LawfulBEq α] (p : α) (a : Aborted α) : p ∉ (a.received p).list := by
  intro h
  have := (List.mem_filter.mp h).2
  simp at this

end Aborted

/-! ## Stored lists -/

/-- The operator controlled list of the ME survives a switch off and is stored
with the SUPI; a new USIM deletes it. -/
@[req "REQ-23122-C.1.1-016" "REQ-23122-C.1.1-017"]
def opListAfterSwitchOff (me : MeStore) : MeStore := me

@[req "REQ-23122-C.1.1-018"]
def opListAfterNewUsim (me : MeStore) : MeStore := { me with opSel := none, opSelFromSor := false }

/-- The SOR-SNPN-SI of an entry is deleted when its identities change or the UICC
is removed. -/
@[req "REQ-23122-C.1.2-022"]
def snpnSiAfterChange (changed : Bool) (s : Subscription) : Subscription :=
  if changed then { s with holderList := [], holderGins := [], localSnpns := [], localGins := [] }
  else s

/-! ## Applying the preferred lists -/

/-- A list of preferred PLMNs received over NAS replaces the highest priority
entries of the ME list, and clears the forbidden lists and restrictions of the
listed PLMNs. -/
@[req "REQ-23122-C.2-027" "REQ-23122-C.2-028" "REQ-23122-C.3-017" "REQ-23122-C.3-018"]
def applyPreferred (r : SorRefresh) (me : MeStore) (s : Lists) : MeStore × Lists :=
  (r.applyMe me, r.applyLists s)

@[req "REQ-23122-C.8-003" "REQ-23122-C.8-004"]
theorem applyPreferred_clears (r : SorRefresh) (me : MeStore) (s : Lists) (e : SelectorEntry)
    (h : e ∈ r.list) : e.plmn ∉ (applyPreferred r me s).2.forbidden ∧
      e.plmn ∉ (applyPreferred r me s).2.forbiddenGprs :=
  ⟨(r.applyLists_clears s e h).1, (r.applyLists_clears s e h).2.2⟩

/-- A secured packet goes to the USIM when data download by SMS is allocated and
activated. -/
@[req "REQ-23122-C.2-014" "REQ-23122-C.3-008" "REQ-23122-C.8-002"]
def uploadSecuredPacket (smsDownload : Bool) : Bool := smsDownload

/-- The credentials holder controlled lists received in a SOR-SNPN-SI replace
those of the selected entry or PLMN subscription. -/
@[req "REQ-23122-C.5-015" "REQ-23122-C.6-005" "REQ-23122-C.7-003"]
def applySnpnSi (holder : Option (List SnpnId)) (gins : Option (List Gin)) (s : Subscription) :
    Subscription :=
  { s with holderList := holder.getD s.holderList, holderGins := gins.getD s.holderGins }

/-- The same for the localized services lists. -/
@[req "REQ-23122-C.5-016" "REQ-23122-C.6-006" "REQ-23122-C.7-004"]
def applySnpnSiLs (snpns : Option (List (SnpnId × Validity)))
    (gins : Option (List (Gin × Validity))) (s : Subscription) : Subscription :=
  { s with localSnpns := snpns.getD s.localSnpns, localGins := gins.getD s.localGins }

/-- The SNPNs of the new lists leave the forbidden lists of their purpose. -/
def unforbid (p : Purpose) (snpns : List SnpnId) (f : SnpnForbidden) : SnpnForbidden :=
  let keep := fun (e : Forbidden) => !(e.purpose == p && snpns.contains e.snpn)
  { temporary := f.temporary.filter keep, permanent := f.permanent.filter keep }

theorem unforbid_clears (p : Purpose) (snpns : List SnpnId) (f : SnpnForbidden) (e : Forbidden)
    (hp : e.purpose = p) (hs : e.snpn ∈ snpns) : (unforbid p snpns f).listed e = false := by
  have h : (!(e.purpose == p && snpns.contains e.snpn)) = false := by
    simp [hp, hs]
  have h' : ∀ l : List Forbidden,
      (l.filter fun e => !(e.purpose == p && snpns.contains e.snpn)).contains e = false := by
    intro l
    rw [List.contains_eq_mem, decide_eq_false_iff_not]
    intro m
    have := (List.mem_filter.mp m).2
    rw [h] at this
    exact Bool.noConfusion this
  simp only [SnpnForbidden.listed, unforbid, h', Bool.or_self]

/-- The tracking areas of the validity information of the listed SNPNs (or of
their GINs) leave the forbidden tracking area lists. -/
@[req "REQ-23122-C.5-017" "REQ-23122-C.5-018" "REQ-23122-C.6-007" "REQ-23122-C.6-008"]
def unforbidTas (areas listed : List Nat) : List Nat := listed.filter (!areas.contains ·)

@[req "REQ-23122-C.7-005" "REQ-23122-C.7-006"]
theorem unforbidTas_clears (areas listed : List Nat) (a : Nat) (h : a ∈ areas) :
    a ∉ unforbidTas areas listed := by
  intro m
  have := (List.mem_filter.mp m).2
  simp [h] at this

/-! ## Reactions -/

/-- What the UE does about the current network after SOR information. -/
inductive Reaction where
  /-- Stay, keeping the NAS signalling connection. -/
  | stay
  /-- Release the N1 NAS signalling connection locally and search, as if timer T
  had expired. -/
  | releaseNow (lowestPriority : Bool)
  /-- Wait for idle mode (or RRC inactive) and then search. -/
  | waitIdle (lowestPriority : Bool)
  /-- Apply the SOR-CMCI (clause C.4). -/
  | applyCmci (lowestPriority : Bool)
  /-- Search after the emergency PDU session is released. -/
  | afterEmergency (lowestPriority : Bool)
  deriving DecidableEq, Repr

/-- The session and configuration situation of the UE. -/
structure SorSituation where
  emergencyPdu : Bool := false
  cmciStored : Bool := false
  sessions : Bool := false
  ngRanCell : Bool := true
  deriving Repr

/-- A higher priority network may exist: found in the list of available ones, or
the UE cannot tell. -/
@[req "REQ-23122-C.2-017" "REQ-23122-C.2-018" "REQ-23122-C.2-029" "REQ-23122-C.2-030"]
def searchWarranted (hasList higherInList : Bool) : Bool := !hasList || higherInList

/-- After a successful security check of information that asks for a new search,
during registration: with a SOR-CMCI it is applied; otherwise the UE releases the
connection, or keeps it (its choice), unless an emergency session is up. -/
@[req "REQ-23122-C.2-019" "REQ-23122-C.2-020" "REQ-23122-C.2-031" "REQ-23122-C.2-032"]
def onNewInformation (automatic warranted keep : Bool) (s : SorSituation) : Reaction :=
  if !automatic || !warranted then .stay
  else if s.cmciStored then .applyCmci false
  else if s.emergencyPdu then
    if s.ngRanCell then .afterEmergency false else .stay
  else if keep then .stay
  else .releaseNow false

/-- The receipt of SOR information never releases the connection of an emergency
session. -/
@[req "REQ-23122-C.2-024" "REQ-23122-C.2-025" "REQ-23122-C.2-037" "REQ-23122-C.2-038"]
theorem onNewInformation_emergency (a w k : Bool) (s : SorSituation) (h : s.emergencyPdu = true)
    (b : Bool) : onNewInformation a w k s ≠ .releaseNow b := by
  simp only [onNewInformation]
  repeat' split
  all_goals simp_all

/-- The UE may choose to keep the connection, for instance with PDU sessions. -/
@[req "REQ-23122-C.2-026" "REQ-23122-C.2-040" "REQ-23122-C.5-029"]
theorem onNewInformation_keep (s : SorSituation) (h : s.cmciStored = false)
    (h' : s.emergencyPdu = false) : onNewInformation true true true s = .stay := by
  simp [onNewInformation, h, h']

@[req "REQ-23122-C.2-033" "REQ-23122-C.2-034" "REQ-23122-C.5-021" "REQ-23122-C.5-022"]
theorem onNewInformation_releases (s : SorSituation) (h : s.cmciStored = false)
    (h' : s.emergencyPdu = false) : onNewInformation true true false s = .releaseNow false := by
  simp [onNewInformation, h, h']

@[req "REQ-23122-C.5-019" "REQ-23122-C.5-020"]
theorem onNewInformation_cmci (s : SorSituation) (h : s.cmciStored = true) (k : Bool) :
    onNewInformation true true k s = .applyCmci false := by simp [onNewInformation, h]

/-- After a successful check of information received after registration (the
connection is not released at once): apply the SOR-CMCI, or wait for idle. -/
@[req "REQ-23122-C.3-013" "REQ-23122-C.3-016" "REQ-23122-C.3-022" "REQ-23122-C.3-023"]
def onLaterInformation (automatic visited : Bool) (s : SorSituation) : Reaction :=
  if !automatic || !visited then .stay
  else if s.emergencyPdu then .afterEmergency false
  else if s.cmciStored then .applyCmci false
  else .waitIdle false

@[req "REQ-23122-C.6-012" "REQ-23122-C.6-013"]
theorem onLaterInformation_cases (s : SorSituation) (h : s.emergencyPdu = false) :
    onLaterInformation true true s =
      if s.cmciStored then .applyCmci false else .waitIdle false := by
  simp [onLaterInformation, h]

@[req "REQ-23122-C.3-025" "REQ-23122-C.6-014"]
theorem onLaterInformation_emergency (a v : Bool) (s : SorSituation) (h : s.emergencyPdu = true)
    (b : Bool) : onLaterInformation a v s ≠ .applyCmci b ∧
      onLaterInformation a v s ≠ .waitIdle b := by
  simp only [onLaterInformation, h, ite_true]
  split <;> simp

/-- Missing or failed check during registration (step 8 of C.2 and C.5). The
SOR-CMCI case of a mobility update exists only in the PLMN flow; for an SNPN
`mobilityUpdate` is false. An emergency PDU session on another access than NG-RAN
leads to no action. -/
@[req "REQ-23122-C.2-041" "REQ-23122-C.2-043" "REQ-23122-C.2-044" "REQ-23122-C.5-030"]
def onFailureAtRegistration (f : SorFailure) (mobilityUpdate : Bool) (s : SorSituation) :
    Reaction :=
  if !deprioritize f then .stay
  else if s.emergencyPdu then
    if s.ngRanCell then .afterEmergency true else .stay
  else if mobilityUpdate && s.cmciStored && s.sessions then .applyCmci true
  else .releaseNow true

@[req "REQ-23122-C.2-042" "REQ-23122-C.2-043"]
theorem onFailureAtRegistration_mobility (f : SorFailure) (s : SorSituation)
    (hf : deprioritize f = true) (he : s.emergencyPdu = false) (hc : s.cmciStored = true)
    (hs : s.sessions = true) : onFailureAtRegistration f true s = .applyCmci true := by
  simp [onFailureAtRegistration, hf, he, hc, hs]

@[req "REQ-23122-C.2-047" "REQ-23122-C.5-032"]
theorem onFailureAtRegistration_emergency (f : SorFailure) (m : Bool) (s : SorSituation)
    (h : s.emergencyPdu = true) (b : Bool) : onFailureAtRegistration f m s ≠ .releaseNow b := by
  simp only [onFailureAtRegistration, h, ite_true]
  repeat' split
  all_goals simp

/-- Whatever the flow does after a missing or failed check, the current network is
of lowest priority. -/
theorem onFailureAtRegistration_lowest (f : SorFailure) (m : Bool) (s : SorSituation)
    (b : Bool) (h : onFailureAtRegistration f m s = .releaseNow b) : b = true := by
  simp only [onFailureAtRegistration] at h
  repeat' split at h
  all_goals first | (injection h with h; exact h.symm) | simp at h

/-- Failed check after registration (C.3, C.6, C.7, C.8): with a stored SOR-CMCI
it is applied to ongoing sessions, without it the UE waits for idle mode; with no
session the UE releases the connection at once. An emergency PDU session defers
the selection until its release, which clause C.4.2 also does when the SOR-CMCI
applies. -/
@[req "REQ-23122-C.3-026" "REQ-23122-C.3-028"]
def onFailureAfterRegistration (f : SorFailure) (s : SorSituation) : Reaction :=
  if !f.visited || f.userListed || f.manual then .stay
  else if s.emergencyPdu then .afterEmergency true
  else if !s.sessions then .releaseNow true
  else if s.cmciStored then .applyCmci true
  else .waitIdle true

@[req "REQ-23122-C.3-027" "REQ-23122-C.6-015" "REQ-23122-C.7-009" "REQ-23122-C.8-006"]
theorem onFailureAfter_cmci (f : SorFailure) (s : SorSituation) (hv : f.visited = true)
    (hu : f.userListed = false) (hm : f.manual = false) (he : s.emergencyPdu = false)
    (hs : s.sessions = true) (hc : s.cmciStored = true) :
    onFailureAfterRegistration f s = .applyCmci true := by
  simp [onFailureAfterRegistration, hv, hu, hm, he, hs, hc]

@[req "REQ-23122-C.3-030" "REQ-23122-C.6-017" "REQ-23122-C.7-011" "REQ-23122-C.8-008"]
theorem onFailureAfter_noCmci (f : SorFailure) (s : SorSituation) (hv : f.visited = true)
    (hu : f.userListed = false) (hm : f.manual = false) (he : s.emergencyPdu = false)
    (hs : s.sessions = true) (hc : s.cmciStored = false) :
    onFailureAfterRegistration f s = .waitIdle true := by
  simp [onFailureAfterRegistration, hv, hu, hm, he, hs, hc]

@[req "REQ-23122-C.3-033" "REQ-23122-C.6-016" "REQ-23122-C.6-019" "REQ-23122-C.7-010"]
theorem onFailureAfter_noSession (f : SorFailure) (s : SorSituation) (hv : f.visited = true)
    (hu : f.userListed = false) (hm : f.manual = false) (he : s.emergencyPdu = false)
    (hs : s.sessions = false) : onFailureAfterRegistration f s = .releaseNow true := by
  simp [onFailureAfterRegistration, hv, hu, hm, he, hs]

/-- Without sessions the release does not depend on a stored SOR-CMCI. -/
@[req "REQ-23122-C.7-013" "REQ-23122-C.8-007" "REQ-23122-C.8-010"]
theorem onFailureAfter_noSession_cmci (f : SorFailure) (s : SorSituation)
    (hs : s.sessions = false) (c : Bool) :
    onFailureAfterRegistration f { s with cmciStored := c } = onFailureAfterRegistration f s := by
  simp [onFailureAfterRegistration, hs]

@[req "REQ-23122-C.3-032" "REQ-23122-C.6-018" "REQ-23122-C.7-012" "REQ-23122-C.8-009"]
theorem onFailureAfter_emergency (f : SorFailure) (s : SorSituation) (hv : f.visited = true)
    (hu : f.userListed = false) (hm : f.manual = false) (he : s.emergencyPdu = true) :
    onFailureAfterRegistration f s = .afterEmergency true := by
  simp [onFailureAfterRegistration, hv, hu, hm, he]

/-- In the home PLMN or the subscribed SNPN no selection is required. -/
theorem onFailureAfter_home (f : SorFailure) (s : SorSituation) (h : f.visited = false) :
    onFailureAfterRegistration f s = .stay := by simp [onFailureAfterRegistration, h]

/-- A failure met in manual mode is remembered: on switching to automatic mode the
UE waits for idle mode and then searches with the current network as lowest
priority. -/
@[req "REQ-23122-C.2-064" "REQ-23122-C.3-041" "REQ-23122-C.5-044" "REQ-23122-C.6-024"]
def onSwitchToAutomatic (stillThere failureRemembered emergencyPdu : Bool) : Reaction :=
  if !(stillThere && failureRemembered) then .stay
  else if emergencyPdu then .afterEmergency true
  else .waitIdle true

@[req "REQ-23122-C.2-066" "REQ-23122-C.3-043" "REQ-23122-C.5-045" "REQ-23122-C.6-025"]
theorem onSwitchToAutomatic_emergency (e : Bool) (h : e = true) :
    onSwitchToAutomatic true true e = .afterEmergency true := by
  subst h; rfl

@[req "REQ-23122-C.7-019" "REQ-23122-C.7-020" "REQ-23122-C.8-013" "REQ-23122-C.8-014"]
theorem onSwitchToAutomatic_remembered :
    onSwitchToAutomatic true true false = .waitIdle true ∧
      onSwitchToAutomatic true true true = .afterEmergency true := ⟨rfl, rfl⟩

/-! ## NAS signalling while leaving -/

/-- What a new N1 NAS signalling connection is for. -/
inductive N1Purpose where
  | ordinary
  | emergencyRegistration
  | emergencyPduSession
  | emergencyServiceFallback
  deriving DecidableEq, Repr

/-- While the attempts to reach a higher priority network are not completed, only
emergency purposes open a new connection. -/
@[req "REQ-23122-C.2-023" "REQ-23122-C.2-036" "REQ-23122-C.2-046" "REQ-23122-C.2-062"]
def mayEstablishN1 (searching : Bool) (p : N1Purpose) : Bool := !searching || p != .ordinary

@[req "REQ-23122-C.2-065" "REQ-23122-C.3-014" "REQ-23122-C.3-024" "REQ-23122-C.3-029"]
theorem ordinary_blocked_while_searching : mayEstablishN1 true .ordinary = false := rfl

@[req "REQ-23122-C.3-031" "REQ-23122-C.3-034" "REQ-23122-C.3-042" "REQ-23122-C.5-025"]
theorem only_emergency_while_searching (p : N1Purpose) :
    mayEstablishN1 true p = true ↔ p ≠ .ordinary := by
  cases p <;> simp [mayEstablishN1]

/-- 5GSM messages are suspended until the N1 connection is released. -/
@[req "REQ-23122-C.2-022" "REQ-23122-C.2-035" "REQ-23122-C.2-045" "REQ-23122-C.5-024"]
def maySend5gsm (releasing : Bool) : Bool := !releasing

@[req "REQ-23122-C.5-031"]
theorem suspended_while_releasing : maySend5gsm true = false := rfl

@[req "REQ-23122-C.5-026" "REQ-23122-C.5-027"]
def releaseAfterSor (emergencyPdu emergencyReleased : Bool) : Bool :=
  !emergencyPdu || emergencyReleased

/-- A UE that must disable N1 mode first tries a higher priority network, and only
disables it when it ends up on the last registered one. -/
@[req "REQ-23122-C.2-039" "REQ-23122-C.2-048" "REQ-23122-C.5-028" "REQ-23122-C.5-033"]
def disableN1Now (needed emergencyPending searched higherSelected : Bool) : Bool :=
  needed && !emergencyPending && searched && !higherSelected

/-- After an acknowledged exchange, a higher priority PLMN in the list leads to a
search once the connection is released (for SNPNs this is optional). -/
@[req "REQ-23122-C.2-060" "REQ-23122-C.5-041"]
def searchAfterAck (automatic hasList higherInList : Bool) : Bool :=
  automatic && hasList && higherInList

/-- If the connection is not released in time, the UE may release it locally,
except with an emergency session or fallback. -/
@[req "REQ-23122-C.2-061" "REQ-23122-C.5-042"]
def mayReleaseLocally (timedOut emergency : Bool) : Bool := timedOut && !emergency

/-- The SOR procedure may also apply at emergency registration, by policy. -/
@[req "REQ-23122-C.2-063" "REQ-23122-C.5-043"]
def sorAtEmergencyRegistration (validUsim authenticated policy : Bool) : Bool :=
  validUsim && authenticated && policy

/-! ## Acknowledgement and support indicators -/

/-- The capabilities the UE reports. -/
structure SorSupport where
  cmci : Bool := true
  snpnHolder : Bool := false
  localized : Bool := false
  equivalents : Bool := false
  deriving Repr

/-- The indicators of the SOR transparent container of the acknowledgement. -/
structure AckContainer where
  cmci : Bool
  snpnSi : Bool
  snpnSiLs : Bool
  deriving DecidableEq, Repr

/-- The acknowledgement, when requested: CMCI support, SOR-SNPN-SI support (an
option, taken here when supported) and SOR-SNPN-SI-LS support. -/
@[req "REQ-23122-C.2-049" "REQ-23122-C.2-050" "REQ-23122-C.2-051" "REQ-23122-C.3-009"]
def ackContainer (requested uiccOk : Bool) (s : SorSupport) : Option AckContainer :=
  if requested && uiccOk then
    some { cmci := true, snpnSi := s.snpnHolder, snpnSiLs := s.localized }
  else none

@[req "REQ-23122-C.3-010" "REQ-23122-C.3-011" "REQ-23122-C.3-019" "REQ-23122-C.3-020"]
theorem ackContainer_indicators (s : SorSupport) (c : AckContainer)
    (h : ackContainer true true s = some c) :
    c.cmci = true ∧ c.snpnSi = s.snpnHolder ∧ c.snpnSiLs = s.localized := by
  simp only [ackContainer, Bool.and_self, ite_true, Option.some.injEq] at h
  subst h
  exact ⟨rfl, rfl, rfl⟩

@[req "REQ-23122-C.5-034" "REQ-23122-C.6-009" "REQ-23122-C.6-010"]
theorem ackContainer_cmci (s : SorSupport) :
    ∃ c, ackContainer true true s = some c ∧ c.cmci = true :=
  ⟨_, rfl, rfl⟩

@[req "REQ-23122-C.3-021" "REQ-23122-C.5-035" "REQ-23122-C.6-011" "REQ-23122-C.7-008"]
theorem ackContainer_localized (s : SorSupport) (h : s.localized = true) :
    ∃ c, ackContainer true true s = some c ∧ c.snpnSiLs = true :=
  ⟨_, rfl, h⟩

@[req "REQ-23122-C.1.2-003" "REQ-23122-C.7-007" "REQ-23122-C.8-005"]
theorem ackContainer_snpnSi (s : SorSupport) (h : s.snpnHolder = true) :
    ∃ c, ackContainer true true s = some c ∧ c.snpnSi = true :=
  ⟨_, rfl, h⟩

/-- Without a request no transparent container is sent. -/
@[req "REQ-23122-C.2-013" "REQ-23122-C.5-014"]
theorem ackContainer_none (u : Bool) (s : SorSupport) : ackContainer false u s = none := by
  simp [ackContainer]

/-- Nothing is acknowledged before the UICC confirms a secured packet. -/
theorem ackContainer_no_uicc (r : Bool) (s : SorSupport) : ackContainer r false s = none := by
  simp [ackContainer]

/-- With a secured packet and no SOR-CMCI, the SIM refresh performs the steering
refresh of clause 4.4.6; with a SOR-CMCI it also applies clause C.4. -/
@[req "REQ-23122-C.2-015" "REQ-23122-C.2-016" "REQ-23122-C.2-052" "REQ-23122-C.2-053"]
def onSorRefresh (automatic cmci : Bool) (r : SorRefresh) : Bool × Bool :=
  (r.expiresTimerT, automatic && cmci)

@[req "REQ-23122-C.3-012" "REQ-23122-C.3-015"]
theorem onSorRefresh_cmci (r : SorRefresh) : (onSorRefresh true true r).2 = true ∧
    (onSorRefresh true false r).2 = false := ⟨rfl, rfl⟩

/-- The security check is performed on the information of a DL NAS TRANSPORT. -/
@[req "REQ-23122-C.3-007" "REQ-23122-C.6-004" "REQ-23122-C.7-002" "REQ-23122-C.8-001"]
def checkDownlink {α : Type} (info : SorReceived α) : Bool := info.check == .successful

/-- The UE's steps skipped after the reaction: steps 8 to 11 (or 9 to 11) are not
executed once the UE leaves. -/
@[req "REQ-23122-C.2-021" "REQ-23122-C.5-023"]
def skipsRemainingSteps : Reaction → Bool
  | .stay => false
  | _ => true

/-! ## Support indications (clause C.1) -/

/-- What the UE tells the HPLMN (or subscribed SNPN) at registration. -/
structure SupportIndication where
  cmci : Bool
  snpnSi : Bool
  snpnSiLs : Bool
  deriving DecidableEq, Repr

/-- Where the UE registers. -/
inductive SorNetwork where
  | homeOrEquivalentHome
  | subscribedSnpn
  | nonSubscribedSnpn
  | visitedPlmn
  deriving DecidableEq, Repr

@[req "REQ-23122-C.1.1-004" "REQ-23122-C.1.1-008" "REQ-23122-C.1.1-009"
  "REQ-23122-C.1.2-001"]
def supportIndication (s : SorSupport) (n : SorNetwork) : SupportIndication :=
  { cmci := true,
    snpnSi := s.snpnHolder && (n != .visitedPlmn) && (n != .nonSubscribedSnpn || s.equivalents),
    snpnSiLs := s.localized }

@[req "REQ-23122-C.1.2-008"]
theorem supportIndication_cmci (s : SorSupport) (n : SorNetwork) :
    (supportIndication s n).cmci = true := rfl

@[req "REQ-23122-C.1.2-002"]
theorem supportIndication_equivalents (s : SorSupport) :
    (supportIndication s .nonSubscribedSnpn).snpnSi = (s.snpnHolder && s.equivalents) := by
  unfold supportIndication
  cases s.snpnHolder <;> cases s.equivalents <;> rfl

@[req "REQ-23122-C.1.2-012"]
theorem supportIndication_localized (s : SorSupport) (n : SorNetwork) :
    (supportIndication s n).snpnSiLs = s.localized := rfl

/-- The UE supports the control plane solution and the SOR-CMCI. -/
@[req "REQ-23122-C.1.1-002" "REQ-23122-C.1.2-006"]
def supportsCmci : Bool := true

end FiveGLean.TS23122
