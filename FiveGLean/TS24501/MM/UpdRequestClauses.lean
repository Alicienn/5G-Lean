import FiveGLean.TS24501.MM.UpdRequest

/-!
# Sentences of the registration update request with conditions in two places

The condition is tested by one declaration and the effect is produced by another,
so the sentence is stated here over both.
-/

namespace FiveGLean.TS24501.MM.UpdRequestClauses

open FiveGLean.Core FiveGLean.TS24501.MM FiveGLean.TS24501.MM.Upd.Request

/-- A changed UE radio capability, in 5GMM-IDLE mode or after a local release,
starts the update (case n) with the NG-RAN-RCU bit set in the 5GS update type IE. -/
@[req "REQ-24501-5.5.1.3.2-130"]
theorem radio_change_requests_update (cfg : Upd.Request.Config)
    (h1 : cfg.sit.radioCapabilityChanged = true)
    (h2 : cfg.sit.idle = true ∨ cfg.sit.releaseLocallyAfterRadioChange = true) :
    Trigger.n ∈ cfg.sit.triggers ∧ ∃ t, updateTypeIe cfg = some t ∧ t.ngRanRcu = true := by
  have hn : Trigger.n ∈ cfg.sit.triggers := by
    refine List.mem_filterMap.2 ⟨(true, .n), ?_, rfl⟩
    rcases h2 with h2 | h2 <;> simp [h1, h2]
  refine ⟨hn, ?_⟩
  simp [updateTypeIe, hn]

/-- Case n outside NB-N1 mode: a UE supporting RACS includes the applicable UE
radio capability ID of the new radio configuration. -/
@[req "REQ-24501-5.5.1.3.2-128"]
theorem new_radio_capability_id (cfg : Upd.Request.Config) (ts : List Trigger) (x : Bytes)
    (h1 : ts.contains .n = true) (h2 : onlyB ts = false) (h3 : cfg.base.sup.racs = true)
    (h4 : cfg.base.nbN1Mode = false) (h5 : cfg.sit.newRadioCapabilityId = some x) :
    radioCapabilityId cfg ts (capabilityUpd cfg ts) = some x := by
  have hr : (capabilityUpd cfg ts).racs = true := by
    simp [capabilityUpd, h2, Reg.Request.capabilityOf, h3, h4]
  have h1' : Trigger.n ∈ ts := List.contains_iff_mem.1 h1
  simp [radioCapabilityId, hr, h1', h5]

end FiveGLean.TS24501.MM.UpdRequestClauses
