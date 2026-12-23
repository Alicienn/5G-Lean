/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29505.Authentication
import FiveGLean.TS29505.Subscriptions
import FiveGLean.TS29505.Notifications
import FiveGLean.TS29505.Retrieval
import FiveGLean.TS29505.Groups
import FiveGLean.TS29505.Server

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

/-! ## The server on the tables -/

open FiveGLean.TS29504 (Store)
open FiveGLean.TS29519.Server (serve run)

private def emptyStore : Store := { archetype := fun _ => .store }

private def request (method : FiveGLean.TS29501.Method) (path : List String)
    (content : Option FiveGLean.TS29504.Record := none) (ifMatch : Option Nat := none) :
    FiveGLean.TS29504.Request :=
  { nfType := "UDM", method, target := ⟨.subscription, path⟩, content, ifMatch }

private def amf : List String := ["imsi-001010000000001", "context-data", "amf-3gpp-access"]

private def call (s : Store) (q : FiveGLean.TS29504.Request) :=
  serve allOperations (allowedBy fun _ _ => true) s q

-- The AMF registration is created with 201, read back, then replaced with 204.
private def registered : Store :=
  (call emptyStore (request .put amf (some [("amfInstanceId", "a")]))).store

#guard (call emptyStore (request .put amf (some [("amfInstanceId", "a")]))).response.status == 201
#guard (call registered (request .get amf)).response.content == some [("amfInstanceId", "a")]
#guard (call registered (request .put amf (some [("amfInstanceId", "b")]))).response.status == 204

-- Two AMFs read the tag 1: the second write conditioned on it is refused.
#guard (call (call registered (request .put amf (some [("amfInstanceId", "b")]) (some 1))).store
  (request .put amf (some [("amfInstanceId", "c")]) (some 1))).response.status == 412

-- The permanent key cannot be replaced, patched or deleted; the sequence number can change.
private def auth : List String := (authResource "imsi-001010000000001").path
private def provisioned : Store :=
  emptyStore.write (authResource "imsi-001010000000001") [("/encPermanentKey", "k"),
    ("/sequenceNumber/sqn", "000000000020")]

#guard (call provisioned (request .put auth (some []))).response.status == 405
#guard (call provisioned (request .delete auth)).response.status == 405
#guard (call provisioned (request .patch auth (some [("/encPermanentKey", "x")]))).response.status
  == 403
#guard (call provisioned (request .patch auth
  (some [("/sequenceNumber/sqn", "000000000040")]))).response.status == 204

-- A vn group is created once.
private def group : List String := ["group-data", "5g-vn-groups", "extgroupid-a@x"]

#guard (call (call emptyStore (request .put group (some [("a", "1")]))).store
  (request .put group (some [("a", "2")]))).response.status == 403

#guard !({ ueId := "u" } : DeleteQuery).valid

end FiveGLean.TS29505
