/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23122.SelectionProofs
import FiveGLean.TS24501.MM.RegReject
import FiveGLean.TS24301.AttachReject

/-!
# TS 23.122 connected to the NAS rejects of TS 24.501 and TS 24.301

The 5GMM and EMM models return the list updates of a reject as actions
(TS 24.501) or flags (TS 24.301). This module applies them to the lists of
TS 23.122 and closes the loop: after such a reject, automatic selection never
chooses the rejecting PLMN.

The NAS models identify networks by their encoded octets; the decoder from the
octets to a `PlmnId` is a parameter.

Status: verified. Level target: N3.
-/

namespace FiveGLean.TS23122

open FiveGLean.Spec
open FiveGLean.TS23003 (PlmnId)

/-- Decoders of the identities that the NAS models carry as octets. -/
structure NasIdentities where
  plmn : List UInt8 → Option PlmnId
  tai : List UInt8 → Option Area

open FiveGLean.TS24501.MM in
open FiveGLean.TS24501.MM.Reg.Reject in
/-- The list update of one 5GMM action; other actions do not change the lists. -/
def applyAction (ids : NasIdentities) (sim : Sim) (s : Lists) (a : UeAction) : Lists :=
  match a with
  | .storeForbidden .forbiddenPlmn id _ => (ids.plmn id).elim s (Lists.addForbidden sim · s)
  | .storeForbidden .tai5gsRoaming id _ =>
    (ids.tai id).elim s fun t => { s with areas := (.ta5gsRoaming, t) :: s.areas }
  | .storeForbidden .tai5gsRegional id _ =>
    (ids.tai id).elim s fun t => { s with areas := (.ta5gsRegional, t) :: s.areas }
  | _ => s

open FiveGLean.TS24501.MM.Reg.Reject in
def applyActions (ids : NasIdentities) (sim : Sim) (s : Lists) (as : List UeAction) : Lists :=
  as.foldl (applyAction ids sim) s

/-- The list update of an EPS attach reject (TS 24.301) received from `p`. -/
def applyAttachReject (sim : Sim) (p : PlmnId)
    (e : FiveGLean.TS24301.AttachReject.AttachRejectEffect) (s : Lists) : Lists :=
  let s := if e.forbiddenPlmn then Lists.addForbidden sim p s else s
  if e.forbiddenPlmnGprs then Lists.addForbiddenGprs sim p s else s

theorem mem_addForbidden {sim : Sim} {p : PlmnId} {s : Lists} (h : sim.isHome p = false) :
    p ∈ (Lists.addForbidden sim p s).forbidden := by
  simp only [Lists.addForbidden, h, Bool.false_eq_true, ite_false]
  exact mem_pushCapped _ _ _

theorem mem_addForbiddenGprs {sim : Sim} {p : PlmnId} {s : Lists} (h : sim.isHome p = false) :
    p ∈ (Lists.addForbiddenGprs sim p s).forbiddenGprs := by
  simp only [Lists.addForbiddenGprs, h, Bool.false_eq_true, ite_false]
  exact mem_pushCapped _ _ _

open FiveGLean.TS24501.MM in
open FiveGLean.TS24501.MM.Reg.Reject in
/-- Actions that store no forbidden identity leave the lists unchanged. -/
theorem applyActions_other (ids : NasIdentities) (sim : Sim) (s : Lists) (as : List UeAction)
    (h : ∀ a ∈ as, ∀ l id sc, a ≠ .storeForbidden l id sc) : applyActions ids sim s as = s := by
  induction as generalizing s with
  | nil => rfl
  | cons a as ih =>
    have ha : applyAction ids sim s a = s := by
      cases a with
      | storeForbidden l id sc => exact absurd rfl (h _ List.mem_cons_self l id sc)
      | _ => rfl
    unfold applyActions
    rw [List.foldl_cons, ha]
    exact ih s (fun b hb => h b (List.mem_cons_of_mem _ hb))

open FiveGLean.TS24501.MM in
open FiveGLean.TS24501.MM.Reg.Reject in
/-- The lists after the actions of a 5GMM #11 or #73 reject hold the PLMN. -/
private theorem forbidden_after_store (ids : NasIdentities) (sim : Sim) (s : Lists)
    (net : List UInt8) (sc : Scope) (p : PlmnId) (hd : ids.plmn net = some p)
    (hh : sim.isHome p = false) (rest : List UeAction)
    (h : ∀ a ∈ rest, ∀ l id sc', a ≠ .storeForbidden l id sc') :
    p ∈ (applyActions ids sim s (.storeForbidden .forbiddenPlmn net sc :: rest)).forbidden := by
  have : applyActions ids sim s (.storeForbidden .forbiddenPlmn net sc :: rest)
      = applyActions ids sim (Lists.addForbidden sim p s) rest := by
    simp [applyActions, applyAction, hd]
  rw [this, applyActions_other ids sim _ rest h]
  exact mem_addForbidden hh

open FiveGLean.TS24501.MM in
open FiveGLean.TS24501.MM.Reg.Reject in
/-- After a REGISTRATION REJECT with 5GMM cause #11 "PLMN not allowed", automatic
selection never chooses the rejecting PLMN. -/
@[req "REQ-23122-3.1-016"]
theorem never_selected_after_cause11 (ids : NasIdentities) (cfg : Config) (f : RejectFacts)
    (u : UeMm) (hn : (f.cellSnpn && snpnMode u) = false) (X : SelContext) (ch : Choices)
    (p : PlmnId) (hd : ids.plmn u.servingNet = some p) (hh : X.sim.isHome p = false) {c : Combo}
    (h : ({ X with lists := applyActions ids X.sim X.lists (cause11 cfg f u).2.2 } :
      SelContext).select ch = some c) : c.plmn ≠ p := by
  intro hc
  apply (SelContext.select_allowable _ ch h).1
  rw [hc]
  simp only [cause11, hn, Bool.false_eq_true, ite_false, List.append_assoc, List.cons_append,
    List.nil_append]
  refine forbidden_after_store ids X.sim X.lists _ _ p hd hh _ ?_
  intro a ha l id sc e
  subst e
  simp only [List.mem_append, List.mem_cons, emmFor] at ha
  rcases ha with ha | ha | ha | ha <;> revert ha <;> (repeat' split) <;> simp

open FiveGLean.TS24501.MM in
open FiveGLean.TS24501.MM.Reg.Reject in
/-- After a reject with 5GMM cause #73 "Serving network not authorized",
automatic selection never chooses the rejecting PLMN. -/
theorem never_selected_after_cause73 (ids : NasIdentities) (cfg : Config) (f : RejectFacts)
    (u : UeMm) (hn : (f.cellSnpn && snpnMode u) = false) (X : SelContext) (ch : Choices)
    (p : PlmnId) (hd : ids.plmn u.servingNet = some p) (hh : X.sim.isHome p = false) {c : Combo}
    (h : ({ X with lists := applyActions ids X.sim X.lists (cause73 cfg f u).2.2 } :
      SelContext).select ch = some c) : c.plmn ≠ p := by
  intro hc
  apply (SelContext.select_allowable _ ch h).1
  rw [hc]
  simp only [cause73, hn, Bool.false_eq_true, ite_false, List.cons_append,
    List.nil_append]
  refine forbidden_after_store ids X.sim X.lists _ _ p hd hh _ ?_
  intro a ha l id sc e
  subst e
  simp only [List.mem_append, List.mem_cons, emmFor] at ha
  rcases ha with ha | ha | ha <;> revert ha <;> (repeat' split) <;> simp

open FiveGLean.TS24301.AttachReject in
/-- After an EPS attach reject with #11 or #35 in S1 mode, automatic selection
never chooses the rejecting PLMN. -/
theorem never_selected_after_eps_1135 (cause : Nat) (hc11 : cause = 11 ∨ cause = 35)
    (ctx : RejectCtx) (hs : ctx.s101 = false) (X : SelContext)
    (ch : Choices) (p : PlmnId) (hh : X.sim.isHome p = false) {c : Combo}
    (h : ({ X with lists := applyAttachReject X.sim p (c1135Plmn cause ctx) X.lists } :
      SelContext).select ch = some c) : c.plmn ≠ p := by
  intro hc
  apply (SelContext.select_allowable _ ch h).1
  rw [hc]
  have hcause : (cause != 11 && cause != 35) = false := by
    rcases hc11 with rfl | rfl <;> rfl
  simp only [applyAttachReject, c1135Plmn, hcause, hs, Bool.false_eq_true, ite_false, ite_true]
  exact mem_addForbidden hh

end FiveGLean.TS23122
