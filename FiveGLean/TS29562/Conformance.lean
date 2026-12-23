/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29562.Protocol
import FiveGLean.TS29562.Auth
import FiveGLean.TS29562.Gba
import FiveGLean.TS29562.SdmUpdate
import FiveGLean.TS29562.OpsUecm
import FiveGLean.TS29562.OpsUeau
import FiveGLean.TS29562.OpsGbaSdm
import FiveGLean.TS29562.OpsGbaUeau

/-!
# TS 29.562: the failures of the models are the ones the API tables allow

For each operation of the models, every failure answer carries an application
error that the operation table lists for its status code, or that the API (or TS
29.500) defines with that status. The event exposure operations are proved
against their own tables in `Ee`.
-/

namespace FiveGLean.TS29562

open FiveGLean.Spec FiveGLean.TS29518.Api

/-- A failure answer uses a status and application error of the operation or of
the API. -/
def Listed {β : Type} (op : Operation) (api : ApiDef) (r : Reply β) : Prop :=
  400 ≤ r.status → ∃ c, r.cause = some c ∧ (c ∈ op.causesFor r.status ∨ causeOk api r.status c = true)

theorem listed_fail {β : Type} {op : Operation} {api : ApiDef} {s : Nat} {c : String}
    (h : c ∈ op.causesFor s ∨ causeOk api s c = true) : Listed op api (Reply.fail s c : Reply β) :=
  fun _ => ⟨c, rfl, h⟩

theorem listed_below {β : Type} {op : Operation} {api : ApiDef} {r : Reply β} (h : r.status < 400) :
    Listed op api r := fun hf => absurd hf (by omega)

theorem listed_serve {σ β : Type} {op : Operation} {api : ApiDef} {e : Option String} {s : σ}
    {k : σ × Reply β} (h : Listed op api k.2) : Listed op api (serve e s k).2 := by
  cases e
  · exact h
  · exact listed_below (show 307 < 400 by decide)

theorem listed_ok {β : Type} {op : Operation} {api : ApiDef} (b : β) : Listed op api (Reply.ok b) :=
  listed_below (show 200 < 400 by decide)

theorem listed_created {β : Type} {op : Operation} {api : ApiDef} (l : String) (b : β) :
    Listed op api (Reply.created l b) := listed_below (show 201 < 400 by decide)

theorem listed_noContent {β : Type} {op : Operation} {api : ApiDef} :
    Listed op api (Reply.noContent : Reply β) := listed_below (show 204 < 400 by decide)

/-- Close the branches of an operation: each is a success or a listed failure. -/
local macro "listed" : tactic =>
  `(tactic| (refine listed_serve ?_
             try dsimp only
             repeat' split
             all_goals first
               | exact listed_ok _
               | exact listed_created _ _
               | exact listed_noContent
               | exact listed_fail (by decide)))

/-! ## UE context management -/

theorem registerScscf_listed (h : Uecm.Hss) (r : Uecm.ScscfRegRequest) :
    Listed Uecm.c6_1_3_2_3_1 apiUecm (Uecm.registerScscf h r).2 := by
  unfold Uecm.registerScscf; listed

theorem registerAs_listed (h : Uecm.Hss) (r : Uecm.AsRegRequest) :
    Listed Uecm.c6_1_3_4_3_1 apiUecm (Uecm.registerAs h r).2 := by
  unfold Uecm.registerAs; listed

theorem deregisterScscf_listed (h : Uecm.Hss) (r : Uecm.ScscfDeregRequest) :
    Listed Uecm.c6_1_3_2_3_1 apiUecm (Uecm.deregisterScscf h r).2 := by
  unfold Uecm.deregisterScscf; listed

theorem deregisterAs_listed (h : Uecm.Hss) (r : Uecm.AsDeregRequest) :
    Listed Uecm.c6_1_3_4_3_2 apiUecm (Uecm.deregisterAs h r).2 := by
  unfold Uecm.deregisterAs; listed

theorem authorize_listed (h : Uecm.Hss) (r : Uecm.AuthorizationRequest) :
    Listed Uecm.c6_1_4_2_2 apiUecm (Uecm.authorize h r).2 := by
  unfold Uecm.authorize; listed

theorem restorationGet_listed (h : Uecm.Hss) (r : Uecm.RestorationGetRequest) :
    Listed Uecm.c6_1_3_3_3_1 apiUecm (Uecm.restorationGet h r).2 := by
  unfold Uecm.restorationGet; listed

theorem restorationPut_listed (h : Uecm.Hss) (r : Uecm.RestorationPutRequest) :
    Listed Uecm.c6_1_3_3_3_2 apiUecm (Uecm.restorationPut h r).2 := by
  unfold Uecm.restorationPut; listed

theorem restorationDelete_listed (h : Uecm.Hss) (r : Uecm.RestorationDeleteRequest) :
    Listed Uecm.c6_1_3_3_3_3 apiUecm (Uecm.restorationDelete h r).2 := by
  unfold Uecm.restorationDelete; listed

theorem asInfoGet_listed (h : Uecm.Hss) (u : Uecm.ImpuId) :
    Listed Uecm.c6_1_3_5_3_1 apiUecm (Uecm.asInfoGet h u).2 := by
  unfold Uecm.asInfoGet; listed

theorem asInstanceGet_listed (h : Uecm.Hss) (u : Uecm.ImpuId) (i : String) :
    Listed Uecm.c6_1_3_4_3_3 apiUecm (Uecm.asInstanceGet h u i).2 := by
  unfold Uecm.asInstanceGet; listed

/-! ## Subscriber data management -/

theorem subscribe_listed (h : Sdm.SubHss) (u : Impu) (cb : String) (refs : List String) :
    Listed Sdm.c6_2_3_6_3_1 apiSdm (Sdm.subscribe h u cb refs).2 := by
  unfold Sdm.subscribe; listed

theorem unsubscribe_listed (h : Sdm.SubHss) (id : Nat) :
    Listed Sdm.c6_2_3_7_3_1 apiSdm (Sdm.unsubscribe h id).2 := by
  unfold Sdm.unsubscribe; listed

theorem modify_listed (h : Sdm.SubHss) (id : Nat) (m : Option (List String)) :
    Listed Sdm.c6_2_3_7_3_2 apiSdm (Sdm.modify h id m).2 := by
  unfold Sdm.modify; listed

theorem subscribeReach_listed (h : Sdm.ReachHss) (r : Sdm.ReachRequest) :
    Listed Sdm.c6_2_3_24_3_1 apiSdm (Sdm.subscribeReach h r).2 := by
  unfold Sdm.subscribeReach; listed

theorem repositoryPut_listed (h : Sdm.RepoHss) (c : String) (r : Sdm.RepoPut) :
    Listed Sdm.c6_2_3_19_3_2 apiSdm (Sdm.repositoryPut h c r).2 := by
  unfold Sdm.repositoryPut; listed

theorem repositoryDelete_listed (h : Sdm.RepoHss) (c : String) (r : Sdm.RepoDelete) :
    Listed Sdm.c6_2_3_19_3_3 apiSdm (Sdm.repositoryDelete h c r).2 := by
  unfold Sdm.repositoryDelete; listed

theorem smsPut_listed (h : Sdm.SmsHss) (r : Sdm.SmsPut) :
    Listed Sdm.c6_2_3_30_3_2 apiSdm (Sdm.smsPut h r).2 := by
  unfold Sdm.smsPut; listed

theorem smsDelete_listed (h : Sdm.SmsHss) (r : Sdm.SmsDelete) :
    Listed Sdm.c6_2_3_30_3_3 apiSdm (Sdm.smsDelete h r).2 := by
  unfold Sdm.smsDelete; listed

/-! ## Authentication and GBA -/

theorem generateSipAuthData_listed (h : Auth.Hss) (r : Auth.SipAuthRequest) :
    Listed Ueau.c6_3_3_2_4_2_2 apiUeau (Auth.generateSipAuthData h r).2 := by
  unfold Auth.generateSipAuthData; listed

theorem generateGbaAuthData_listed (h : Auth.GbaHss) (r : Auth.GbaAuthRequest) :
    Listed GbaUeau.c6_5_3_2_4_2_2 apiGbaUeau (Auth.generateGbaAuthData h r).2 := by
  unfold Auth.generateGbaAuthData; listed

theorem gbaGet_listed (h : Gba.Hss) (r : Gba.GetRequest) :
    Listed GbaSdm.c6_4_3_2_3_1 apiGbaSdm (Gba.get h r).2 := by
  unfold Gba.get Gba.check; listed

/-! Clauses 5.5.2.3.2 and 5.5.2.4.2 require a 403 that the operation tables of the
two resources and the API errors do not list (AMB-2956203). The other failures
are listed. -/

theorem gba_403_unlisted :
    GbaSdm.c6_4_3_3_3_1.answers 403 = false ∧ GbaSdm.c6_4_3_4_3_1.answers 403 = false ∧
      causeOk apiGbaSdm 403 "OPERATION_NOT_ALLOWED" = false := by decide

theorem gbaSubscribe_listed (h : Gba.Hss) (r : Gba.SubscribeRequest)
    (ha : h.gbaAllowed r.ueId = true) (hr : h.authorized r.requester = true) :
    Listed GbaSdm.c6_4_3_3_3_1 apiGbaSdm (Gba.subscribe h r).2 := by
  unfold Gba.subscribe Gba.check
  simp only [ha, hr, Bool.and_true, ite_true]
  listed

theorem gbaUnsubscribe_listed (h : Gba.Hss) (r : Gba.UnsubscribeRequest)
    (ha : h.gbaAllowed r.ueId = true) (hr : h.authorized r.requester = true) :
    Listed GbaSdm.c6_4_3_4_3_1 apiGbaSdm (Gba.unsubscribe h r).2 := by
  unfold Gba.unsubscribe Gba.check
  simp only [ha, hr, Bool.and_true, ite_true]
  listed

theorem gbaModify_listed (m : Nat) (h : Gba.Hss) (r : Gba.ModifyRequest) :
    Listed GbaSdm.c6_4_3_4_3_2 apiGbaSdm (Gba.modify m h r).2 := by
  unfold Gba.modify; listed

end FiveGLean.TS29562
