/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.DeregNet
import FiveGLean.TS24501.MM.Misc
import FiveGLean.TS24501.MM.SvcReject

/-!
# TS 24.501: how long the USIM or the entry is considered invalid

The reject causes of the registration, service request and de-registration procedures
make the UE consider the USIM, or the selected entry of the "list of subscriber data",
invalid "until" one of a few events, "as described in clause 5.3.19A". This module
joins the state of the UE after a reject (`UeMm`) with the behaviour of clause 5.3.19A
(`Misc.plmnT3245Expiry`, `Misc.snpnT3245Expiry`): the state stays invalid while none of
the named events happens, and becomes valid again with each of them. The theorems over
the reject handlers follow from that.
-/

namespace FiveGLean.TS24501.MM.Invalidity

/-- The events that end a period of invalidity. -/
inductive End where
  | switchOff
  | uiccRemoved
  | entryUpdated
  | t3245Expiry
  deriving DecidableEq, Repr

/-- The effect of an event on the validity of the USIM and of the selected entry. The
expiry of T3245 is that of clause 5.3.19A.1 for a PLMN, where it does not set the USIM
valid for a UE registered for disaster roaming services, and that of clause 5.3.19A.2
for an SNPN. -/
def endInvalidity (disasterRoaming : Bool) (u : UeMm) : End → UeMm
  | .switchOff =>
    { u with usimValid3gpp := true, usimValidNon3gpp := true, usimValidNonEps := true,
             entryValid3gpp := true, entryValidNon3gpp := true }
  | .uiccRemoved =>
    { u with usimValid3gpp := true, usimValidNon3gpp := true, usimValidNonEps := true }
  | .entryUpdated => { u with entryValid3gpp := true, entryValidNon3gpp := true }
  | .t3245Expiry =>
    match u.net with
    | .plmn =>
      let p := Misc.plmnT3245Expiry disasterRoaming
        { usimValid3gpp := u.usimValid3gpp, usimValidNon3gpp := u.usimValidNon3gpp }
      { u with usimValid3gpp := p.usimValid3gpp, usimValidNon3gpp := p.usimValidNon3gpp,
               usimValidNonEps := true }
    | .snpn _ _ =>
      let s := Misc.snpnT3245Expiry
        { entryValid3gpp := u.entryValid3gpp, entryValidNon3gpp := u.entryValidNon3gpp }
      { u with entryValid3gpp := s.entryValid3gpp, entryValidNon3gpp := s.entryValidNon3gpp,
               usimValid3gpp := true, usimValidNon3gpp := true, usimValidNonEps := true }

/-- Switching off, removing the UICC, or the expiry of T3245 (for a PLMN, not while
registered for disaster roaming services) ends the invalidity of the USIM. -/
def endsUsim (disasterRoaming : Bool) (snpn : Bool) : End → Bool
  | .switchOff => true
  | .uiccRemoved => true
  | .entryUpdated => false
  | .t3245Expiry => snpn || !disasterRoaming

/-- Switching off, updating the entry, or the expiry of T3245 ends the invalidity of the
selected entry. -/
def endsEntry : End → Bool
  | .switchOff => true
  | .uiccRemoved => false
  | .entryUpdated => true
  | .t3245Expiry => true

/-- Removal of the UICC, switching off, or T3245 ends the invalidity for non-EPS
services. -/
def endsNonEps (disasterRoaming : Bool) (snpn : Bool) : End → Bool :=
  endsUsim disasterRoaming snpn

def isSnpn (u : UeMm) : Bool :=
  match u.net with
  | .plmn => false
  | .snpn _ _ => true

private theorem isSnpn_end (dr : Bool) (u : UeMm) (e : End) :
    isSnpn (endInvalidity dr u e) = isSnpn u := by
  unfold isSnpn
  have h : (endInvalidity dr u e).net = u.net := by
    cases e <;> simp only [endInvalidity]
    split <;> rfl
  rw [h]

/-- A validity flag that every event sets exactly when it ends the period, and never
clears, is set after a sequence of events exactly if it was set or one of them ends the
period. -/
private theorem fold_flag (dr : Bool) (flag : UeMm → Bool) (ends : Bool → End → Bool)
    (step : ∀ u e, flag (endInvalidity dr u e) = (flag u || ends (isSnpn u) e))
    (es : List End) (u : UeMm) :
    flag (es.foldl (endInvalidity dr) u) = (flag u || es.any (ends (isSnpn u))) := by
  induction es generalizing u with
  | nil => simp
  | cons e es ih =>
    rw [List.foldl_cons, ih, step, isSnpn_end, List.any_cons, Bool.or_assoc]

private theorem step_usim3gpp (dr : Bool) (u : UeMm) (e : End) :
    (endInvalidity dr u e).usimValid3gpp = (u.usimValid3gpp || endsUsim dr (isSnpn u) e) := by
  unfold isSnpn
  cases e <;> cases h : u.net <;> cases dr <;>
    simp [endInvalidity, endsUsim, h, Misc.plmnT3245Expiry]

private theorem step_usimNon3gpp (dr : Bool) (u : UeMm) (e : End) :
    (endInvalidity dr u e).usimValidNon3gpp
      = (u.usimValidNon3gpp || endsUsim dr (isSnpn u) e) := by
  unfold isSnpn
  cases e <;> cases h : u.net <;> cases dr <;>
    simp [endInvalidity, endsUsim, h, Misc.plmnT3245Expiry]

private theorem step_nonEps (dr : Bool) (u : UeMm) (e : End) :
    (endInvalidity dr u e).usimValidNonEps
      = (u.usimValidNonEps || (endsUsim dr (isSnpn u) e || e == .t3245Expiry)) := by
  unfold isSnpn
  cases e <;> cases h : u.net <;> cases dr <;>
    simp [endInvalidity, endsUsim, h]

private theorem step_entry3gpp (dr : Bool) (u : UeMm) (e : End) (hs : isSnpn u = true) :
    (endInvalidity dr u e).entryValid3gpp = (u.entryValid3gpp || endsEntry e) := by
  unfold isSnpn at hs
  cases e <;> cases h : u.net <;>
    simp_all [endInvalidity, endsEntry, Misc.snpnT3245Expiry]

private theorem step_entryNon3gpp (dr : Bool) (u : UeMm) (e : End) (hs : isSnpn u = true) :
    (endInvalidity dr u e).entryValidNon3gpp = (u.entryValidNon3gpp || endsEntry e) := by
  unfold isSnpn at hs
  cases e <;> cases h : u.net <;>
    simp_all [endInvalidity, endsEntry, Misc.snpnT3245Expiry]

/-- The USIM is invalid for 3GPP and non-3GPP access until one of the events of
`endsUsim` happens. -/
def UsimInvalidUntilEnd (u : UeMm) : Prop :=
  ∀ (disasterRoaming : Bool) (es : List End),
    (es.foldl (endInvalidity disasterRoaming) u).usimValid3gpp
        = es.any (endsUsim disasterRoaming (isSnpn u))
      ∧ (es.foldl (endInvalidity disasterRoaming) u).usimValidNon3gpp
        = es.any (endsUsim disasterRoaming (isSnpn u))

/-- The selected entry is invalid for 3GPP access until one of the events of
`endsEntry` happens. -/
def Entry3gppInvalidUntilEnd (u : UeMm) : Prop :=
  ∀ (disasterRoaming : Bool) (es : List End),
    (es.foldl (endInvalidity disasterRoaming) u).entryValid3gpp = es.any endsEntry

/-- The selected entry is invalid for both accesses until one of the events of
`endsEntry` happens. -/
def EntryInvalidUntilEnd (u : UeMm) : Prop :=
  ∀ (disasterRoaming : Bool) (es : List End),
    (es.foldl (endInvalidity disasterRoaming) u).entryValid3gpp = es.any endsEntry
      ∧ (es.foldl (endInvalidity disasterRoaming) u).entryValidNon3gpp = es.any endsEntry

/-- The USIM is invalid for non-EPS services until switching off, the removal of the
UICC or the expiry of T3245. -/
def NonEpsInvalidUntilEnd (u : UeMm) : Prop :=
  ∀ (disasterRoaming : Bool) (es : List End),
    (es.foldl (endInvalidity disasterRoaming) u).usimValidNonEps
      = es.any fun e => e == .switchOff || e == .uiccRemoved || e == .t3245Expiry

theorem usim_until {u : UeMm} (h3 : u.usimValid3gpp = false) (hn : u.usimValidNon3gpp = false) :
    UsimInvalidUntilEnd u := by
  intro dr es
  constructor
  · rw [fold_flag dr (·.usimValid3gpp) (endsUsim dr) (step_usim3gpp dr), h3, Bool.false_or]
  · rw [fold_flag dr (·.usimValidNon3gpp) (endsUsim dr) (step_usimNon3gpp dr), hn, Bool.false_or]

private theorem fold_entry (dr : Bool) (flag : UeMm → Bool)
    (step : ∀ u e, isSnpn u = true → flag (endInvalidity dr u e) = (flag u || endsEntry e))
    (es : List End) (u : UeMm) (hs : isSnpn u = true) :
    flag (es.foldl (endInvalidity dr) u) = (flag u || es.any endsEntry) := by
  induction es generalizing u with
  | nil => simp
  | cons e es ih =>
    rw [List.foldl_cons, ih _ (by rw [isSnpn_end]; exact hs), step u e hs, List.any_cons,
      Bool.or_assoc]

theorem entry3gpp_until {u : UeMm} (hs : isSnpn u = true) (h : u.entryValid3gpp = false) :
    Entry3gppInvalidUntilEnd u := by
  intro dr es
  rw [fold_entry dr (·.entryValid3gpp) (step_entry3gpp dr) es u hs, h, Bool.false_or]

theorem entry_until {u : UeMm} (hs : isSnpn u = true) (h3 : u.entryValid3gpp = false)
    (hn : u.entryValidNon3gpp = false) : EntryInvalidUntilEnd u := by
  intro dr es
  refine ⟨entry3gpp_until hs h3 dr es, ?_⟩
  rw [fold_entry dr (·.entryValidNon3gpp) (step_entryNon3gpp dr) es u hs, hn, Bool.false_or]

theorem nonEps_until {u : UeMm} (h : u.usimValidNonEps = false) : NonEpsInvalidUntilEnd u := by
  intro dr es
  rw [fold_flag dr (·.usimValidNonEps) (fun s e => endsUsim dr s e || e == .t3245Expiry)
    (step_nonEps dr), h, Bool.false_or]
  congr 1
  funext e
  cases e <;> cases isSnpn u <;> cases dr <;> rfl

/-! ## Initial registration, causes #3, #6 and #7 -/

section Initial
open FiveGLean.TS24501.MM.Reg.Reject
variable (cfg : Config) (f : RejectFacts) (u : UeMm) (illegal : Bool) (c : Nat)

private theorem onAccess_net (cfg : Config) (u : UeMm) (upd : AccessData → AccessData)
    (s : UeState) (other : Bool) : (onAccess cfg u upd s other).net = u.net := by
  unfold onAccess UeMm.modAcc UeMm.setAcc
  cases other <;> cases cfg.access <;> rfl

private theorem cause367_net : (cause367 cfg f u illegal c).1.net = u.net := by
  unfold cause367
  dsimp only
  repeat' split
  all_goals simp [onAccess_net]

@[req "REQ-24501-5.5.1.2.5-033" "REQ-24501-5.5.1.2.5-048"]
theorem initial_usim_plmn (h : u.net = .plmn) :
    UsimInvalidUntilEnd (cause367 cfg f u illegal c).1 := by
  refine usim_until ?_ ?_ <;>
    simp only [cause367, onboarding, h] <;> repeat' split <;> first | rfl | simp_all

@[req "REQ-24501-5.5.1.2.5-034" "REQ-24501-5.5.1.2.5-049"]
theorem initial_entry (h : u.net = .snpn false false) :
    EntryInvalidUntilEnd (cause367 cfg f u illegal c).1 := by
  have hs : isSnpn (cause367 cfg f u illegal c).1 = true := by
    unfold isSnpn
    rw [cause367_net, h]
  refine entry_until hs ?_ ?_ <;>
    simp only [cause367, onboarding, h] <;> repeat' split <;> first | rfl | simp_all

@[req "REQ-24501-5.5.1.2.5-035" "REQ-24501-5.5.1.2.5-050"]
theorem initial_entry3gpp (h : u.net = .snpn false true) :
    Entry3gppInvalidUntilEnd (cause367 cfg f u illegal c).1 := by
  have hs : isSnpn (cause367 cfg f u illegal c).1 = true := by
    unfold isSnpn
    rw [cause367_net, h]
  refine entry3gpp_until hs ?_
  simp only [cause367, onboarding, h] <;> repeat' split <;> first | rfl | simp_all

@[req "REQ-24501-5.5.1.2.5-036" "REQ-24501-5.5.1.2.5-051"]
theorem initial_usim_snpn (cred : Bool) (h : u.net = .snpn false cred)
    (ha : f.authInCurrentSnpn = true) :
    UsimInvalidUntilEnd (cause367 cfg f u illegal c).1 := by
  cases cred <;> refine usim_until ?_ ?_ <;>
    simp only [cause367, onboarding, h, ha] <;> repeat' split <;> first | rfl | simp_all

@[req "REQ-24501-5.5.1.2.5-042"]
theorem initial_nonEps (hs : cfg.singleRegistration = true) (ha : cfg.access = .threeGpp)
    (ho : ∀ cred, u.net ≠ .snpn true cred) :
    NonEpsInvalidUntilEnd (cause367 cfg f u true c).1 := by
  refine nonEps_until ?_
  have hob : onboarding u = false := by
    unfold onboarding
    split
    · exact absurd ‹_› (ho _)
    · rfl
  simp [cause367, hob, hs, ha]

end Initial

/-! ## Mobility and periodic registration update: the handler is that of the initial
registration -/

section Update
open FiveGLean.TS24501.MM.Upd.Reject
variable (cfg : Config) (f : Facts) (u : UeMm) (illegal : Bool) (c : Nat)

@[req "REQ-24501-5.5.1.3.5-042" "REQ-24501-5.5.1.3.5-058"]
theorem update_usim_plmn (h : u.net = .plmn) :
    UsimInvalidUntilEnd (cause367 cfg f u illegal c).1 :=
  initial_usim_plmn cfg.base f.base u illegal c h

@[req "REQ-24501-5.5.1.3.5-043" "REQ-24501-5.5.1.3.5-059"]
theorem update_entry (h : u.net = .snpn false false) :
    EntryInvalidUntilEnd (cause367 cfg f u illegal c).1 :=
  initial_entry cfg.base f.base u illegal c h

@[req "REQ-24501-5.5.1.3.5-044" "REQ-24501-5.5.1.3.5-060"]
theorem update_entry3gpp (h : u.net = .snpn false true) :
    Entry3gppInvalidUntilEnd (cause367 cfg f u illegal c).1 :=
  initial_entry3gpp cfg.base f.base u illegal c h

@[req "REQ-24501-5.5.1.3.5-045" "REQ-24501-5.5.1.3.5-061"]
theorem update_usim_snpn (cred : Bool) (h : u.net = .snpn false cred)
    (ha : f.base.authInCurrentSnpn = true) :
    UsimInvalidUntilEnd (cause367 cfg f u illegal c).1 :=
  initial_usim_snpn cfg.base f.base u illegal c cred h ha

@[req "REQ-24501-5.5.1.3.5-051"]
theorem update_nonEps (hs : cfg.base.singleRegistration = true)
    (ha : cfg.base.access = .threeGpp) (ho : ∀ cred, u.net ≠ .snpn true cred) :
    NonEpsInvalidUntilEnd (cause367 cfg f u true c).1 :=
  initial_nonEps cfg.base f.base u c hs ha ho

end Update

/-! ## Service request: the handler is that of the registration update -/

section Service
open FiveGLean.TS24501.MM.Svc.Reject
variable (cfg : Cfg) (f : RFacts) (u : UeMm) (illegal : Bool) (c : Nat)

@[req "REQ-24501-5.6.1.5-034" "REQ-24501-5.6.1.5-049"]
theorem service_usim_plmn (h : u.net = .plmn) :
    UsimInvalidUntilEnd (cause367 cfg f u illegal c).1 :=
  update_usim_plmn cfg.upd f.upd u illegal c h

@[req "REQ-24501-5.6.1.5-035" "REQ-24501-5.6.1.5-050"]
theorem service_entry (h : u.net = .snpn false false) :
    EntryInvalidUntilEnd (cause367 cfg f u illegal c).1 :=
  update_entry cfg.upd f.upd u illegal c h

@[req "REQ-24501-5.6.1.5-036" "REQ-24501-5.6.1.5-051"]
theorem service_entry3gpp (h : u.net = .snpn false true) :
    Entry3gppInvalidUntilEnd (cause367 cfg f u illegal c).1 :=
  update_entry3gpp cfg.upd f.upd u illegal c h

@[req "REQ-24501-5.6.1.5-037" "REQ-24501-5.6.1.5-052"]
theorem service_usim_snpn (cred : Bool) (h : u.net = .snpn false cred)
    (ha : f.upd.base.authInCurrentSnpn = true) :
    UsimInvalidUntilEnd (cause367 cfg f u illegal c).1 :=
  update_usim_snpn cfg.upd f.upd u illegal c cred h ha

@[req "REQ-24501-5.6.1.5-043"]
theorem service_nonEps (hs : cfg.upd.base.singleRegistration = true)
    (ha : cfg.upd.base.access = .threeGpp) (ho : ∀ cred, u.net ≠ .snpn true cred) :
    NonEpsInvalidUntilEnd (cause367 cfg f u true c).1 :=
  update_nonEps cfg.upd f.upd u c hs ha ho

end Service

/-! ## Network-initiated de-registration -/

section Deregistration
open FiveGLean.TS24501.MM.Dereg.Net
open FiveGLean.TS24501.MM.Reg.Reject (onboarding)
variable (cfg : DConfig) (f : DFacts) (u : UeMm) (c : Nat)

private theorem onT_net (f : DFacts) (u : UeMm) (upd : AccessData → AccessData) (s : UeState)
    (other : Bool) : (onT f u upd s other).net = u.net := by
  unfold onT
  generalize (if other then [Access.threeGpp, Access.nonThreeGpp] else f.target.accs) = l
  induction l generalizing u with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldl_cons, ih]
    unfold UeMm.modAcc UeMm.setAcc
    cases a <;> rfl

private theorem dereg_net : ∀ r, cause367 cfg f u c = some r → r.1.net = u.net := by
  intro r hr
  unfold cause367 at hr
  dsimp only at hr
  cases hr
  dsimp only
  repeat' split
  all_goals simp [onT_net]

@[req "REQ-24501-5.5.2.3.2-058" "REQ-24501-5.5.2.3.2-068"]
theorem dereg_usim_plmn (h : u.net = .plmn) :
    ∃ r, cause367 cfg f u c = some r ∧ UsimInvalidUntilEnd r.1 := by
  refine ⟨_, rfl, usim_until ?_ ?_⟩ <;>
    simp only [onboarding, h] <;> repeat' split <;> first | rfl | simp_all

@[req "REQ-24501-5.5.2.3.2-059" "REQ-24501-5.5.2.3.2-069"]
theorem dereg_entry (h : u.net = .snpn false false) :
    ∃ r, cause367 cfg f u c = some r ∧ EntryInvalidUntilEnd r.1 := by
  refine ⟨_, rfl, entry_until ?_ ?_ ?_⟩
  · unfold isSnpn
    rw [dereg_net cfg f u c _ rfl, h]
  all_goals
    simp only [onboarding, h] <;> repeat' split <;> first | rfl | simp_all

@[req "REQ-24501-5.5.2.3.2-060" "REQ-24501-5.5.2.3.2-070"]
theorem dereg_entry3gpp (h : u.net = .snpn false true) :
    ∃ r, cause367 cfg f u c = some r ∧ Entry3gppInvalidUntilEnd r.1 := by
  refine ⟨_, rfl, entry3gpp_until ?_ ?_⟩
  · unfold isSnpn
    rw [dereg_net cfg f u c _ rfl, h]
  simp only [onboarding, h] <;> repeat' split <;> first | rfl | simp_all

@[req "REQ-24501-5.5.2.3.2-061" "REQ-24501-5.5.2.3.2-071"]
theorem dereg_usim_snpn (cred : Bool) (h : u.net = .snpn false cred)
    (ha : f.authInCurrentSnpn = true) :
    ∃ r, cause367 cfg f u c = some r ∧ UsimInvalidUntilEnd r.1 := by
  cases cred <;> refine ⟨_, rfl, usim_until ?_ ?_⟩ <;>
    simp only [onboarding, h, ha] <;> repeat' split <;> first | rfl | simp_all

@[req "REQ-24501-5.5.2.3.2-064"]
theorem dereg_nonEps (hs : single cfg f = true) (hc : c ≠ 7)
    (ho : ∀ cred, u.net ≠ .snpn true cred) :
    ∃ r, cause367 cfg f u c = some r ∧ NonEpsInvalidUntilEnd r.1 := by
  refine ⟨_, rfl, nonEps_until ?_⟩
  have hob : onboarding u = false := by
    unfold onboarding
    split
    · exact absurd ‹_› (ho _)
    · rfl
  simp [hob, hs, hc]

end Deregistration

end FiveGLean.TS24501.MM.Invalidity
