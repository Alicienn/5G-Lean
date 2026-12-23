/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29505.Authentication
import FiveGLean.TS29505.Subscriptions
import FiveGLean.TS29505.Notifications
import FiveGLean.TS29505.Retrieval
import FiveGLean.TS29505.Groups

/-!
# TS 29.505: executable examples
-/

namespace FiveGLean.TS29505

-- A PATCH of the sequence number is applied; one that also changes the key is refused whole.
#guard (patchAuthSubscription [("/sequenceNumber/sqn", "000000000020")]
    [⟨"/sequenceNumber/sqn", some "000000000040"⟩]).2 == .applied
#guard patchAuthSubscription [("/encPermanentKey", "00")]
    [⟨"/sequenceNumber/sqn", some "000000000040"⟩, ⟨"/encPermanentKey", some "11"⟩] ==
  ([("/encPermanentKey", "00")], .rejected ["/encPermanentKey"])

-- A second unique subscription of the same UE replaces the first.
private def uniqueFor (callback : String) : DataSubscription :=
  { callbackReference := callback, ueId := some "imsi-001010000000001", uniqueSubscription := true }

#guard ((subsPost (uniqueFor "/b") (subsPost (uniqueFor "/a") [])).map (·.callbackReference)) ==
  ["/b"]

-- Deletion with `delete-all-nfs` leaves the other UEs.
#guard subsDelete { ueId := "u1", deleteAllNfs := some true }
    [⟨"u1", "udm-client-1", false⟩, ⟨"u2", "udm-client-1", false⟩] ==
  [⟨"u2", "udm-client-1", false⟩]

-- The S-NSSAI without a slice differentiator matches every differentiator.
#guard (selectDnns (some { sst := 1 }) none
    [⟨{ sst := 1, sd := some "000001" }, "internet"⟩, ⟨{ sst := 2 }, "internet"⟩]).length == 1

-- Group creation refuses a second internal identifier.
#guard (createVnGroup ⟨"extgroupid-b@x", "g1", []⟩
    (createVnGroup ⟨"extgroupid-a@x", "g1", []⟩ []).1).2 == .internalIdNotUnique

end FiveGLean.TS29505
