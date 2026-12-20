/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.LadnSecAuth

namespace FiveGLean.TS23501

/-! Executable checks for LADN area gating and DN authorization outcomes. -/

example : ladnCanActivate false = false := by decide

example : ladnCanActivate true = true := by decide

example : ladnSmfMayAccept none = false := by decide

example : ladnPresenceAction .outside .release = .release := by decide

example : ladnPresenceAction .outside .retainDeactivated = .deactivateAndDisableNotification := by decide

example : ladnPresenceAction .inside .release = .enableAndTriggerOnDownlink := by decide

example : secAuthEstablishment .failed = .rejected := by decide

example : secAuthProvisioningAllowed true false = false := by decide

end FiveGLean.TS23501
