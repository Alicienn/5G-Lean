/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.EsmPdnType
import FiveGLean.TS24301.EsmPolicies
import FiveGLean.TS24301.BearerActivationExtras

/-! Executable checks of the clause 6.1 to 6.4 models. -/

namespace FiveGLean.TS24301

#guard PdnTypes.grant .ipv4v6 .subscriptionV4 = ⟨.ipv4, some 50⟩
#guard PdnTypes.requestPdnType ⟨true, false, false, false, false, false⟩ true = .ipv4
#guard PdnTypes.pdnAddress .ipv6 1 false 2 = ⟨.ipv6, none, some 2⟩
#guard EsmPolicy.localBlocked 29 false true
#guard EsmPolicy.retransmits false .handoverFailure = false
#guard (Activation.onExpiryDefault ⟨.activePending, true, 3, true, none⟩).2 =
  some .activateDefaultRequest
#guard (Activation.onExpiryDefault ⟨.activePending, true, 4, true, none⟩).1.resources = false
#guard (Activation.onExpiryDedicated ⟨.activePending, true, 4, true, none⟩).1.state = .inactive
#guard Activation.onReusedIdentity [⟨5, none⟩, ⟨6, some 5⟩, ⟨7, none⟩] ⟨5, none⟩ =
  [⟨7, none⟩, ⟨5, none⟩]
#guard Activation.checkLinked [⟨5, none⟩] 7 6 = some ⟨7, 43⟩
#guard Activation.tftCause ⟨true, false, false, true, false, false, false⟩ = some 44
#guard Activation.tftCause ⟨false, false, false, false, false, false, false⟩ = some 41

end FiveGLean.TS24301
