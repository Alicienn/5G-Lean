/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24302.Tft

/-!
# TS 24.302 clauses 7.2.7 and 7.4.6: IKEv2 multiple bearer PDN connectivity

One IKE SA carries one IPsec ESP tunnel per S2b bearer. The UE keeps a bearer context for each,
the ePDG keeps a binding of the two ESP SPIs to each S2b bearer. The invariant `Synced` says
that both sides hold the same SPI pairs, and it is preserved by every exchange, so that a packet
sent on a tunnel by one side is always received on a known bearer by the other.
-/

namespace FiveGLean.TS24302.Bearer

open FiveGLean.Spec FiveGLean.TS24302.Tft

/-! ## Negotiation (7.2.7.1, 7.4.6.1) -/

/-- Outcome of the IKE_AUTH exchange as far as multiple bearers go. -/
structure Negotiated where
  notifySent : Bool
  epsQosSent : Bool
  ueUses : Bool
  epdgUses : Bool
  deriving DecidableEq, Repr

/-- A supporting UE notifies; the ePDG decides by support and local policy and then sends
EPS_QOS; the UE concludes from EPS_QOS. -/
@[req "REQ-24302-7.2.7.1-003" "REQ-24302-7.2.7.1-004" "REQ-24302-7.4.6.1-003"
  "REQ-24302-7.4.6.3.2-001"]
def negotiate (ueSupports epdgSupports policy : Bool) : Negotiated :=
  let epdg := ueSupports && epdgSupports && policy
  ⟨ueSupports, epdg, ueSupports && epdg, epdg⟩

/-- Both ends agree on whether the connection uses multiple bearers. -/
@[req "REQ-24302-7.2.7.1-005" "REQ-24302-7.4.6.1-004"]
theorem ends_agree (u e p : Bool) :
    (negotiate u e p).ueUses = (negotiate u e p).epdgUses := by
  cases u <;> cases e <;> cases p <;> rfl

@[req "REQ-24302-7.2.7.1-001" "REQ-24302-7.2.7.1-002" "REQ-24302-7.4.6.1-001"
  "REQ-24302-7.4.6.1-002"]
theorem needs_both_supports (u e p : Bool) (h : (negotiate u e p).ueUses = true) :
    u = true ∧ e = true := by
  cases u <;> cases e <;> cases p <;> simp_all [negotiate]

/-! ## Bearer contexts and bindings -/

/-- The pair of ESP SPIs of one tunnel: the UE's (downlink) and the ePDG's (uplink). -/
structure Spis where
  ue : Nat
  epdg : Nat
  deriving DecidableEq, Repr

/-- The QoS and filter content of a bearer. -/
structure Params where
  qci : Nat
  extendedQos : Option Nat
  apnAmbr : Option Nat
  extendedApnAmbr : Option Nat
  tft : Option (List Filter)
  deriving DecidableEq, Repr

/-- A bearer context of the UE. -/
@[req "REQ-24302-7.2.7.2-001"]
structure Context where
  spis : Spis
  params : Params
  isDefault : Bool
  deriving DecidableEq, Repr

/-- The information a MODIFIED_BEARER exchange may carry; `none` is an absent payload. -/
structure Modification where
  qci : Option Nat
  extendedQos : Option Nat
  tft : Option (Option (List Filter))
  apnAmbr : Option Nat
  extendedApnAmbr : Option Nat
  deriving DecidableEq, Repr

/-- The ePDG sends EXTENDED_EPS_QOS only with EPS_QOS, EXTENDED_APN_AMBR only with
APN_AMBR. -/
@[req "REQ-24302-7.4.6.3.5-003" "REQ-24302-7.4.6.3.5-004" "REQ-24302-7.4.6.3.5-006"
  "REQ-24302-7.4.6.3.5-007"]
def Modification.wellFormed (m : Modification) : Bool :=
  (m.extendedQos.isNone || m.qci.isSome) &&
    (m.extendedApnAmbr.isNone || m.apnAmbr.isSome)

/-- The UE updates the context with each payload that is present. -/
@[req "REQ-24302-7.2.7.3.5-001" "REQ-24302-7.2.7.3.5-002" "REQ-24302-7.2.7.3.5-003"]
def Params.update (p : Params) (m : Modification) : Params where
  qci := m.qci.getD p.qci
  extendedQos := m.extendedQos.or p.extendedQos
  tft := m.tft.getD p.tft
  apnAmbr := m.apnAmbr.or p.apnAmbr
  extendedApnAmbr := m.extendedApnAmbr.or p.extendedApnAmbr

@[req "REQ-24302-7.2.7.3.5-004" "REQ-24302-7.2.7.3.5-005"]
theorem update_ambr (p : Params) (m : Modification) (a b : Nat) (ha : m.apnAmbr = some a)
    (hb : m.extendedApnAmbr = some b) :
    (p.update m).apnAmbr = some a ∧ (p.update m).extendedApnAmbr = some b := by
  simp [Params.update, ha, hb]

/-- The default context created by the IKE_AUTH exchange. -/
@[req "REQ-24302-7.2.7.3.2-001" "REQ-24302-7.2.7.3.2-002"]
def defaultContext (s : Spis) (p : Params) : Context := ⟨s, { p with tft := none }, true⟩

/-- The exchanges that change the set of tunnels. -/
inductive Step where
  /-- IKE_AUTH response. -/
  | initial (s : Spis) (p : Params)
  /-- CREATE_CHILD_SA for a dedicated bearer; `ok` when the response has no error. -/
  | addDedicated (s : Spis) (p : Params) (ok : Bool)
  /-- INFORMATIONAL with a DELETE payload for the ePDG's SPI. -/
  | release (epdgSpi : Nat)
  /-- INFORMATIONAL with MODIFIED_BEARER for the ePDG's SPI. -/
  | modify (epdgSpi : Nat) (m : Modification) (ok : Bool)
  /-- CREATE_CHILD_SA with REKEY_SA, started by the ePDG (naming its own SPI). -/
  | rekeyByEpdg (old : Nat) (new : Spis) (ok : Bool)
  /-- CREATE_CHILD_SA with REKEY_SA, started by the UE (naming its own SPI). -/
  | rekeyByUe (old : Nat) (new : Spis) (ok : Bool)
  deriving Repr

/-- Replace the contexts matching `test` by `f` of them. -/
def change (l : List Context) (test : Context → Bool) (f : Context → Context) : List Context :=
  l.map fun c => if test c then f c else c

/-- What the UE does on each exchange. -/
@[req "REQ-24302-7.2.7.3.3-001" "REQ-24302-7.2.7.3.3-002" "REQ-24302-7.2.7.3.4-001"]
def ueStep (l : List Context) : Step → List Context
  | .initial s p => l ++ [defaultContext s p]
  | .addDedicated s p ok => if ok then l ++ [⟨s, p, false⟩] else l
  | .release e => l.filter (·.spis.epdg != e)
  | .modify e m ok =>
    if ok then change l (·.spis.epdg == e) (fun c => { c with params := c.params.update m })
    else l
  | .rekeyByEpdg e new ok =>
    if ok then change l (·.spis.epdg == e) (fun c => { c with spis := new }) else l
  | .rekeyByUe u new ok =>
    if ok then change l (·.spis.ue == u) (fun c => { c with spis := new }) else l

/-- What the ePDG keeps for each S2b bearer: the two SPIs bound to it. -/
@[req "REQ-24302-7.4.6.2-001"]
structure Binding where
  spis : Spis
  isDefault : Bool
  deriving DecidableEq, Repr

def Context.binding (c : Context) : Binding := ⟨c.spis, c.isDefault⟩

def rebind (l : List Binding) (test : Binding → Bool) (new : Spis) : List Binding :=
  l.map fun b => if test b then { b with spis := new } else b

/-- What the ePDG does with its bindings. A modification of QoS or TFT leaves them alone. -/
@[req "REQ-24302-7.4.6.3.2-005" "REQ-24302-7.4.6.3.3-005" "REQ-24302-7.4.6.3.3-006"]
def epdgStep (l : List Binding) : Step → List Binding
  | .initial s _ => l ++ [⟨s, true⟩]
  | .addDedicated s _ ok => if ok then l ++ [⟨s, false⟩] else l
  | .release e => l.filter (·.spis.epdg != e)
  | .modify _ _ _ => l
  | .rekeyByEpdg e new ok => if ok then rebind l (·.spis.epdg == e) new else l
  | .rekeyByUe u new ok => if ok then rebind l (·.spis.ue == u) new else l

/-- The optional payloads of the IKE_AUTH response of the default bearer: the extended APN-AMBR
only goes with the APN-AMBR. -/
@[req "REQ-24302-7.4.6.3.2-002" "REQ-24302-7.4.6.3.2-003" "REQ-24302-7.4.6.3.2-004"]
def initialPayloads (extendedQos ambr extendedAmbr : Option Nat) :
    Option Nat × Option Nat × Option Nat :=
  (extendedQos, ambr, if ambr.isSome then extendedAmbr else none)

theorem extended_ambr_needs_ambr (q a e : Option Nat)
    (h : (initialPayloads q a e).2.2.isSome = true) : a.isSome = true := by
  cases a <;> simp_all [initialPayloads]

/-- The messages the ePDG sends for a bearer event. -/
inductive Sent where
  | createChildSa (epsQos tft : Bool) (extendedQos : Bool)
  | informationalDelete (epdgSpi : Nat)
  | informationalModify (epdgSpi : Nat) (m : Modification)
  deriving DecidableEq, Repr

/-- Activation of a dedicated bearer: CREATE_CHILD_SA with EPS_QOS and TFT. -/
@[req "REQ-24302-7.4.6.3.3-001" "REQ-24302-7.4.6.3.3-002" "REQ-24302-7.4.6.3.3-003"
  "REQ-24302-7.4.6.3.3-004"]
def activation (extended : Bool) : Sent := .createChildSa true true extended

/-- Deactivation: an INFORMATIONAL request deleting the ePDG's SPI. -/
@[req "REQ-24302-7.4.6.3.4-001" "REQ-24302-7.4.6.3.4-002" "REQ-24302-7.4.6.3.4-003"]
def deactivation (c : Context) : Sent := .informationalDelete c.spis.epdg

/-- Modification: an INFORMATIONAL request naming the ePDG's SPI. -/
@[req "REQ-24302-7.4.6.3.5-001" "REQ-24302-7.4.6.3.5-002" "REQ-24302-7.4.6.3.5-005"]
def modification (c : Context) (m : Modification) : Sent := .informationalModify c.spis.epdg m

/-- The bearer keeps its new parameters only when the response has no error. -/
@[req "REQ-24302-7.4.6.3.5-008" "REQ-24302-7.4.6.3.5-009"]
def epdgModify (current new : Params) (responseHasError : Bool) : Params :=
  if responseHasError then current else new

/-- A rejected activation changes nothing on either side. -/
theorem rejected_activation_is_void (l : List Context) (m : List Binding) (s : Spis)
    (p : Params) :
    ueStep l (.addDedicated s p false) = l ∧ epdgStep m (.addDedicated s p false) = m := by
  simp [ueStep, epdgStep]

/-! ## Both sides stay synchronized -/

/-- The ePDG's bindings are the SPI pairs of the UE's bearer contexts. -/
def Synced (ue : List Context) (epdg : List Binding) : Prop := ue.map Context.binding = epdg

theorem change_binding (l : List Context) (t : Context → Bool) (t' : Binding → Bool)
    (ht : ∀ c, t c = t' c.binding) (new : Spis) :
    (change l t fun c => { c with spis := new }).map Context.binding =
      rebind (l.map Context.binding) t' new := by
  induction l with
  | nil => rfl
  | cons c r ih =>
    simp only [change, rebind, List.map_cons, ht c] at ih ⊢
    rw [ih]
    split <;> rfl

theorem change_params (l : List Context) (t : Context → Bool) (f : Params → Params) :
    (change l t fun c => { c with params := f c.params }).map Context.binding =
      l.map Context.binding := by
  induction l with
  | nil => rfl
  | cons c r ih =>
    simp only [change, List.map_cons] at ih ⊢
    rw [ih]
    split <;> rfl

theorem step_synced (ue : List Context) (epdg : List Binding) (h : Synced ue epdg) (s : Step) :
    Synced (ueStep ue s) (epdgStep epdg s) := by
  unfold Synced at *
  subst h
  cases s with
  | initial s p => simp [ueStep, epdgStep, defaultContext, Context.binding]
  | addDedicated s p ok => cases ok <;> simp [ueStep, epdgStep, Context.binding]
  | release e =>
    simp only [ueStep, epdgStep, List.filter_map]
    rfl
  | modify e m ok =>
    cases ok
    · rfl
    · simp only [ueStep, epdgStep, ite_true]
      exact change_params _ _ (fun p => p.update m)
  | rekeyByEpdg e new ok =>
    cases ok
    · rfl
    · simp only [ueStep, epdgStep, ite_true]
      exact change_binding ue _ (fun b => b.spis.epdg == e) (fun _ => rfl) new
  | rekeyByUe u new ok =>
    cases ok
    · rfl
    · simp only [ueStep, epdgStep, ite_true]
      exact change_binding ue _ (fun b => b.spis.ue == u) (fun _ => rfl) new

/-- Over any sequence of exchanges, starting from no tunnel. -/
@[req "REQ-24302-7.2.7.3.6-001" "REQ-24302-7.2.7.3.7-001" "REQ-24302-7.4.6.3.6-001"
  "REQ-24302-7.4.6.3.7-001"]
theorem run_synced (steps : List Step) (ue : List Context) (epdg : List Binding)
    (h : Synced ue epdg) :
    Synced (steps.foldl ueStep ue) (steps.foldl epdgStep epdg) := by
  induction steps generalizing ue epdg with
  | nil => exact h
  | cons s t ih => exact ih _ _ (step_synced _ _ h s)

/-- After a rekey both sides use the new pair on the rekeyed bearer. -/
theorem rekey_new_pair (l : List Context) (c : Context) (hc : c ∈ l) (new : Spis) :
    { c with spis := new } ∈ ueStep l (.rekeyByEpdg c.spis.epdg new true) := by
  simp only [ueStep, ite_true, change, List.mem_map]
  exact ⟨c, hc, by simp⟩

/-! ## Packet handling (7.2.7.4.2, 7.4.6.4) -/

/-- Whether an uplink packet, described by the filters it fits, matches a bearer's TFT. -/
def matchesUplink (fits : Filter → Bool) (c : Context) : Bool :=
  c.params.tft.any fun t => t.any fun f => f.uplink && fits f

/-- The tunnel an uplink packet leaves on: a matching TFT, else the bearer without TFT, else
the packet is discarded. -/
@[req "REQ-24302-7.2.7.4.2-001" "REQ-24302-7.2.7.4.2-003" "REQ-24302-7.2.7.4.2-005"
  "REQ-24302-7.2.7.2-001"]
def uplink (l : List Context) (fits : Filter → Bool) : Option Context :=
  (l.find? (matchesUplink fits)).or (l.find? (·.params.tft.isNone))

theorem uplink_mem (l : List Context) (fits : Filter → Bool) (c : Context)
    (h : uplink l fits = some c) : c ∈ l := by
  unfold uplink at h
  cases h1 : l.find? (matchesUplink fits) with
  | some d =>
    rw [h1] at h
    cases h
    exact List.mem_of_find?_eq_some h1
  | none =>
    rw [h1, Option.none_or] at h
    exact List.mem_of_find?_eq_some h

/-- A discarded packet matches no TFT and there is no bearer without TFT. -/
theorem uplink_discard (l : List Context) (fits : Filter → Bool) :
    uplink l fits = none ↔
      (∀ c ∈ l, matchesUplink fits c = false) ∧ ∀ c ∈ l, c.params.tft ≠ none := by
  simp [uplink, List.find?_eq_none]

/-- The ePDG forwards a received uplink packet on the bearer bound to the SPI. -/
@[req "REQ-24302-7.4.6.4.3-001"]
def epdgUplink (l : List Binding) (epdgSpi : Nat) : Option Binding :=
  l.find? (·.spis.epdg == epdgSpi)

/-- What the UE sends is received on a bearer with that SPI, never dropped as unknown. -/
theorem uplink_received (ue : List Context) (epdg : List Binding) (h : Synced ue epdg)
    (fits : Filter → Bool) (c : Context) (hc : uplink ue fits = some c) :
    ∃ b, epdgUplink epdg c.spis.epdg = some b ∧ b.spis.epdg = c.spis.epdg := by
  unfold Synced at h
  subst h
  have hm : c.binding ∈ ue.map Context.binding :=
    List.mem_map_of_mem (uplink_mem _ _ _ hc)
  cases hd : epdgUplink (ue.map Context.binding) c.spis.epdg with
  | none =>
    simp only [epdgUplink, List.find?_eq_none] at hd
    exact absurd (by simp [Context.binding]) (hd _ hm)
  | some b =>
    refine ⟨b, rfl, ?_⟩
    have := List.find?_some hd
    simpa using this

/-- A downlink packet of a bearer goes to the UE's SPI bound to it, which the UE holds. -/
@[req "REQ-24302-7.4.6.4.2-001"]
theorem downlink_known (ue : List Context) (epdg : List Binding) (h : Synced ue epdg)
    (b : Binding) (hb : b ∈ epdg) : ∃ c ∈ ue, c.spis.ue = b.spis.ue := by
  unfold Synced at h
  subst h
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
  exact ⟨c, hc, rfl⟩

/-- The DSCP values the UE may set on an uplink packet: the last one received on the SA when it
has one, or the one mapped from the QCI. -/
@[req "REQ-24302-7.2.7.4.2-002" "REQ-24302-7.2.7.4.2-004"]
def dscpAllowed (received : Option Nat) (mapped : Nat) (d : Nat) : Prop :=
  received = some d ∨ d = mapped

/-- The mapped value is always allowed. -/
theorem dscp_mapped (r : Option Nat) (m : Nat) : dscpAllowed r m m := Or.inr rfl

/-- The ePDG derives the downlink DSCP from the QCI and ARP by operator policy. -/
@[req "REQ-24302-7.4.6.4.2-002"]
def downlinkDscp (policy : Nat → Nat → Nat) (qci arp : Nat) : Nat := policy qci arp

end FiveGLean.TS24302.Bearer
