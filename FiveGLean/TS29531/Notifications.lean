/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29531.Subscriptions

/-!
# TS 29.531 clauses 5.3.2.5 and 6.2.5: notifications

The NSSF builds the `NssfEventNotification`s of the four events, and the NF
service consumer applies them to what it stored.
-/

namespace FiveGLean.TS29531

open FiveGLean.Spec
open FiveGLean.TS29571.Part2.Sub2Deps (Snssai PlmnId Tai)

/-- How Network Slice Replacement ends (clause 5.3.2.5). -/
inductive Termination where
  | stopForNewUes | terminateForAllUes
  deriving DecidableEq, Repr

structure ReplaceEntry where
  snssai : Snssai
  available : Bool
  altSnssai : Option Snssai := none
  termination : Option Termination := none
  plmnId : Option PlmnId := none
  mitigation : Option String := none
  deriving DecidableEq, Repr

structure Notification where
  subscriptionId : String
  authorizedData : Option (List AuthorizedData) := none
  altNssai : List ReplaceEntry := []
  unavailableNsiList : List NsiId := []
  /-- S-NSSAIs of the unavailable instances (clause 5.3.2.5.1); see AMB-2953102. -/
  nsiSnssais : List Snssai := []
  mitigation : Option String := none
  /-- S-NSSAI and its validity periods, start and end. -/
  validity : List (Snssai × List (Nat × Nat)) := []
  deriving DecidableEq, Repr

/-- A POST to the callback URI of a subscription. -/
structure Post where
  uri : Uri
  body : Notification
  deriving DecidableEq, Repr

def postOf (s : Subscription) (b : Notification) : Post := ⟨s.data.nfNssaiAvailabilityUri, b⟩

def emptyBody (s : Subscription) : Notification := { subscriptionId := toString s.id }

def live (st : SubState) (now : Nat) (e : Event) : List Subscription :=
  st.subs.filter fun s => s.active now && s.accepted.contains e

/-- Availability change caused by the Update of `origin`: each status-change
subscriber other than the origin gets the whole authorized availability of its
TAs; with nothing authorized, only an EANAN consumer gets the empty array. -/
def statusNotifications (st : SubState) (now : Nat) (origin : Option NfInstanceId) : List Post :=
  (live st now .statusChange).filterMap fun s =>
    if s.data.amfId.isSome && s.data.amfId == origin then none
    else
      let data := subscribedData st.av s.data
      if data.isEmpty && !(s.data.consumerHas .eanan && st.av.features.contains .eanan) then none
      else some (postOf s { emptyBody s with authorizedData := some data })

/-- Every status notification goes to a callback URI given by a live
status-change subscription, and is not sent back to the originating AMF. -/
@[req "REQ-29531-5.3.2.5.1-001" "REQ-29531-5.3.2.5.1-002" "REQ-29531-5.3.2.5.1-017" "REQ-29531-6.2.5.2.1-001"]
theorem statusNotifications_sound (st : SubState) (now : Nat) (origin : Option NfInstanceId)
    (p : Post) (h : p ∈ statusNotifications st now origin) :
    ∃ s ∈ st.subs, s.active now = true ∧ p.uri = s.data.nfNssaiAvailabilityUri ∧
      (s.data.amfId.isSome = true → s.data.amfId ≠ origin) := by
  simp only [statusNotifications, live, List.mem_filterMap, List.mem_filter,
    Bool.and_eq_true] at h
  obtain ⟨s, ⟨hm, ha, -⟩, hp⟩ := h
  split at hp
  · cases hp
  · rename_i hne
    split at hp
    · cases hp
    · injection hp with hp
      subst hp
      refine ⟨s, hm, ha, rfl, fun hs he => hne ?_⟩
      simp [he ▸ hs, he]

/-- Each notification carries one `NssfEventNotification`; its data lists, per
TA, supported and restricted S-NSSAIs, without unauthorized TAs. -/
@[req "REQ-29531-5.3.2.5.1-003" "REQ-29531-5.3.2.5.1-004" "REQ-29531-6.2.6.2.10-002"]
theorem statusNotifications_data (st : SubState) (now : Nat) (origin : Option NfInstanceId)
    (p : Post) (h : p ∈ statusNotifications st now origin) :
    ∃ l, p.body.authorizedData = some l ∧ ∀ a ∈ l, a.supportedSnssaiList ≠ [] := by
  simp only [statusNotifications, List.mem_filterMap] at h
  obtain ⟨s, -, hp⟩ := h
  repeat' split at hp
  all_goals cases hp
  refine ⟨_, rfl, fun a ha => ?_⟩
  exact authorize_nonempty _ _ _ (List.mem_filter.mp ha).1

/-- An empty array is only sent to a consumer that supports EANAN. -/
@[req "REQ-29531-5.3.2.5.1-005" "REQ-29531-6.2.6.2.10-007" "REQ-29531-6.2.8-007"]
theorem statusNotifications_empty (st : SubState) (now : Nat) (origin : Option NfInstanceId)
    (p : Post) (h : p ∈ statusNotifications st now origin) (he : p.body.authorizedData = some []) :
    ∃ s ∈ st.subs, s.data.consumerHas .eanan = true := by
  simp only [statusNotifications, live, List.mem_filterMap, List.mem_filter] at h
  obtain ⟨s, ⟨hm, -⟩, hp⟩ := h
  split at hp
  · cases hp
  · split at hp
    · cases hp
    · rename_i hc
      injection hp with hp
      subst hp
      simp only [postOf, emptyBody, Option.some.injEq] at he
      simp only [he, List.isEmpty_nil, Bool.true_and, Bool.not_eq_true', Bool.not_eq_false,
        Bool.and_eq_true] at hc
      exact ⟨s, hm, hc.1⟩

/-- A status-change notification carries the data of all followed TAs. -/
@[req "REQ-29531-6.2.6.2.10-003" "REQ-29531-6.2.6.2.10-004" "REQ-29531-6.2.6.2.10-005"]
def statusBody (st : SubState) (s : Subscription) : Notification :=
  { emptyBody s with authorizedData := some (subscribedData st.av s.data) }

/-! ## Network Slice Replacement -/

def replacementSubscribers (st : SubState) (now : Nat) (x : Snssai) : List Subscription :=
  (live st now .replacement).filter fun s =>
    st.av.features.contains .nsrp && s.data.nsrpSubscribeInfo.any (·.snssaiToSubscribe.contains x)

/-- `x` became unavailable: its subscribers get an alternative, and in roaming
the PLMN identifier. -/
def replacementStart (st : SubState) (now : Nat) (x alt : Snssai) (plmn : Option PlmnId)
    (info : Option String) : List Post :=
  (replacementSubscribers st now x).map fun s =>
    postOf s { emptyBody s with altNssai :=
      [{ snssai := x, available := false, altSnssai := some alt, plmnId := plmn,
         mitigation := info }] }

/-- `x` is available again: stop replacing for new UEs, or for all of them and
move their sessions back. -/
def replacementEnd (st : SubState) (now : Nat) (x : Snssai) (t : Termination) : List Post :=
  (replacementSubscribers st now x).map fun s =>
    postOf s { emptyBody s with altNssai :=
      [{ snssai := x, available := true, termination := some t }] }

/-- Only subscribers of `x` are told, and each notification names an alternative. -/
@[req "REQ-29531-5.3.2.5.1-009" "REQ-29531-5.3.2.5.1-010" "REQ-29531-6.2.6.2.10-009"]
theorem replacementStart_alt (st : SubState) (now : Nat) (x alt : Snssai) (plmn : Option PlmnId)
    (info : Option String) (p : Post) (h : p ∈ replacementStart st now x alt plmn info) :
    ∀ e ∈ p.body.altNssai, e.snssai = x ∧ e.altSnssai = some alt ∧ e.available = false := by
  simp only [replacementStart, List.mem_map] at h
  obtain ⟨s, -, rfl⟩ := h
  intro e he
  simp only [postOf, List.mem_singleton] at he
  subst he
  exact ⟨rfl, rfl, rfl⟩

/-- In roaming the notification includes the PLMN and congestion mitigation may
be given. -/
@[req "REQ-29531-5.3.2.5.1-011" "REQ-29531-5.3.2.5.1-016" "REQ-29531-6.2.6.2.10-010" "REQ-29531-6.2.6.2.10-011"]
theorem replacementStart_roaming (st : SubState) (now : Nat) (x alt : Snssai) (p : PlmnId)
    (info : Option String) (q : Post) (h : q ∈ replacementStart st now x alt (some p) info) :
    ∀ e ∈ q.body.altNssai, e.plmnId = some p ∧ e.mitigation = info := by
  simp only [replacementStart, List.mem_map] at h
  obtain ⟨s, -, rfl⟩ := h
  intro e he
  simp only [postOf, List.mem_singleton] at he
  subst he
  exact ⟨rfl, rfl⟩

/-- The end of the replacement says which UEs it applies to. -/
@[req "REQ-29531-5.3.2.5.1-012" "REQ-29531-5.3.2.5.1-013" "REQ-29531-5.3.2.5.1-014" "REQ-29531-5.3.2.5.1-015"]
theorem replacementEnd_termination (st : SubState) (now : Nat) (x : Snssai) (t : Termination)
    (p : Post) (h : p ∈ replacementEnd st now x t) :
    ∀ e ∈ p.body.altNssai, e.available = true ∧ e.termination = some t := by
  simp only [replacementEnd, List.mem_map] at h
  obtain ⟨s, -, rfl⟩ := h
  intro e he
  simp only [postOf, List.mem_singleton] at he
  subst he
  exact ⟨rfl, rfl⟩

/-! ## Network Slice Instance unavailability and validity time -/

def nsiSubscriber (st : SubState) (s : Subscription) (x : Snssai) (ids : List NsiId) : Bool :=
  st.av.features.contains .nsiun && s.data.nsiunSubscribeInfo.any fun i =>
    i.snssaiToSubscribe.contains x || i.nsiToSubscribe.any ids.contains

/-- Instances `ids` of `x` are congested or no longer available. -/
def nsiNotifications (st : SubState) (now : Nat) (x : Snssai) (ids : List NsiId)
    (info : Option String) : List Post :=
  ((live st now .nsiUnavailability).filter (nsiSubscriber st · x ids)).map fun s =>
    postOf s { emptyBody s with unavailableNsiList := ids, nsiSnssais := [x], mitigation := info }

/-- The notification lists the S-NSSAI and its NSI identifiers. -/
@[req "REQ-29531-5.3.2.5.1-006" "REQ-29531-5.3.2.5.1-007" "REQ-29531-5.3.2.5.1-008"]
theorem nsiNotifications_content (st : SubState) (now : Nat) (x : Snssai) (ids : List NsiId)
    (info : Option String) (p : Post) (h : p ∈ nsiNotifications st now x ids info) :
    p.body.unavailableNsiList = ids ∧ p.body.nsiSnssais = [x] ∧ p.body.mitigation = info := by
  simp only [nsiNotifications, List.mem_map] at h
  obtain ⟨s, -, rfl⟩ := h
  exact ⟨rfl, rfl, rfl⟩

/-- Changed validity timers go to the subscribers of those S-NSSAIs. -/
def validityNotifications (st : SubState) (now : Nat)
    (changed : List (Snssai × List (Nat × Nat))) : List Post :=
  (live st now .validityTime).filterMap fun s =>
    let mine := changed.filter fun c => s.data.validityTimeSubList.contains c.1
    if mine.isEmpty then none else some (postOf s { emptyBody s with validity := mine })

@[req "REQ-29531-5.3.2.5.1-018" "REQ-29531-6.2.6.2.10-014" "REQ-29531-6.2.6.2.10-015"]
theorem validityNotifications_content (st : SubState) (now : Nat)
    (changed : List (Snssai × List (Nat × Nat))) (p : Post)
    (h : p ∈ validityNotifications st now changed) :
    p.body.validity ≠ [] ∧ ∀ c ∈ p.body.validity, c ∈ changed := by
  simp only [validityNotifications, List.mem_filterMap] at h
  obtain ⟨s, -, hp⟩ := h
  split at hp
  · cases hp
  · rename_i hne
    injection hp with hp
    subst hp
    refine ⟨fun hc => ?_, fun c hc => (List.mem_filter.mp hc).1⟩
    exact hne (List.isEmpty_iff.mpr hc)

/-- The unavailable instances are those of the notification. -/
@[req "REQ-29531-6.2.6.2.10-012" "REQ-29531-6.2.6.2.10-013"]
def impactedInstances (n : Notification) : List NsiId := n.unavailableNsiList

/-! ## The consumer (clause 6.2.6.2.10) -/

/-- What a consumer stored, the contexts and callback URIs it knows. -/
structure Consumer where
  stored : List AuthorizedData := []
  callbackUris : List Uri := []
  subscriptions : List String := []
  deriving Repr

inductive NotifyReply where
  | noContent
  | problem (status : Nat) (cause : String)
  deriving DecidableEq, Repr

/-- New authorized data replaces the old one; an empty array removes it. -/
def Consumer.receive (c : Consumer) (p : Post) : Consumer × NotifyReply :=
  if !c.callbackUris.contains p.uri then
    (c, .problem 404 "RESOURCE_URI_STRUCTURE_NOT_FOUND")
  else if !c.subscriptions.contains p.body.subscriptionId then
    (c, .problem 400 "RESOURCE_CONTEXT_NOT_FOUND")
  else match p.body.authorizedData with
    | some d => ({ c with stored := d }, .noContent)
    | none => (c, .noContent)

/-- The consumer replaces what it had, also with the empty array. -/
@[req "REQ-29531-6.2.6.2.10-006" "REQ-29531-6.2.6.2.10-008" "REQ-29531-6.2.8-008"]
theorem Consumer.receive_replaces (c : Consumer) (p : Post) (d : List AuthorizedData)
    (hu : p.uri ∈ c.callbackUris) (hs : p.body.subscriptionId ∈ c.subscriptions)
    (hd : p.body.authorizedData = some d) :
    (c.receive p).1.stored = d ∧ (c.receive p).2 = .noContent := by
  simp [Consumer.receive, hu, hs, hd]

/-- A successful notification is answered `204` with no content. -/
@[req "REQ-29531-5.3.2.5.1-019" "REQ-29531-6.2.5.2.3.1-001"]
theorem Consumer.receive_status (c : Consumer) (p : Post) :
    (c.receive p).2 = .noContent ∨
      (c.receive p).2 = .problem 404 "RESOURCE_URI_STRUCTURE_NOT_FOUND" ∨
      (c.receive p).2 = .problem 400 "RESOURCE_CONTEXT_NOT_FOUND" := by
  unfold Consumer.receive
  repeat' split
  all_goals simp

@[req "REQ-29531-6.2.5.2.3.1-004" "REQ-29531-6.2.5.2.3.1-005"]
theorem notification_error_causes :
    availabilityCauseOk 400 "RESOURCE_CONTEXT_NOT_FOUND" = true ∧
      availabilityCauseOk 404 "RESOURCE_URI_STRUCTURE_NOT_FOUND" = true := by decide

@[req "REQ-29531-5.3.2.5.1-020"]
def notifyFailureOk (status : Nat) : Bool :=
  [307, 308, 400, 404].contains status || errorOk .post status

/-- A redirected notification goes to another endpoint of an NF service consumer
named in `Location`. -/
@[req "REQ-29531-6.2.5.2.3.1-002" "REQ-29531-6.2.5.2.3.1-003" "REQ-29531-6.2.5.2.3.1-006" "REQ-29531-6.2.5.2.3.1-007"]
def redirectedPost (p : Post) (r : NssfRedirect) : Option Post :=
  if r.ok && !r.location.isEmpty then some { p with uri := r.location } else none

end FiveGLean.TS29531
