/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS26114.Sdp

/-!
# TS 26.114 clauses 6.2.6 and 6.3: synchronization and adding or removing media
-/

namespace FiveGLean.TS26114

open FiveGLean.Spec

/-! ## Inter-media synchronization (clause 6.2.6) -/

/-- The values of `3gpp_sync_info`. -/
inductive SyncInfo where
  | sync | noSync
  deriving DecidableEq, Repr

/-- A media line with its media-level `3gpp_sync_info` and `mid`. -/
structure SyncMedia where
  mid : Option Nat
  info : Option SyncInfo := none
  deriving DecidableEq, Repr

/-- The session level: an LS group of `mid`s with its `3gpp_sync_info`. -/
structure SyncSession where
  group : List Nat := []
  groupInfo : Option SyncInfo := none
  media : List SyncMedia
  deriving DecidableEq, Repr

/-- The media level value is only "No Sync"; the session level attribute needs the group it
follows; if `mid` is used on any line, it is used on all of them. -/
@[req "REQ-26114-6.2.6-006" "REQ-26114-6.2.6-007" "REQ-26114-6.2.6-008"
  "REQ-26114-6.2.6-009"]
def syncSdpValid (s : SyncSession) : Bool :=
  s.media.all (fun m => m.info != some .sync) &&
    (s.groupInfo.isNone || !s.group.isEmpty) &&
    (!s.media.any (·.mid.isSome) || s.media.all (·.mid.isSome))

/-- The value that applies to a media line: its own, else that of its group, else none. -/
@[req "REQ-26114-6.2.6-010" "REQ-26114-6.2.6-003" "REQ-26114-6.2.6-004"
  "REQ-26114-6.2.6-005"]
def effectiveSync (s : SyncSession) (m : SyncMedia) : Option SyncInfo :=
  m.info.orElse fun _ => if m.mid.any s.group.contains then s.groupInfo else none

theorem effectiveSync_media_overrides (s : SyncSession) (m : SyncMedia) (v : SyncInfo)
    (h : m.info = some v) : effectiveSync s m = some v := by
  simp [effectiveSync, h]

/-- A sender may relax synchronization, for instance when it adds a camera view to a call. -/
@[req "REQ-26114-6.2.6-001" "REQ-26114-6.2.6-002"]
def mayRelaxSync (sharingVideo : Bool) : Bool := sharingVideo

/-- The offerer states its wish in the INVITE and the answerer its own in the 200 OK. Each
party's attribute concerns the streams it receives. -/
@[req "REQ-26114-6.2.6-011" "REQ-26114-6.2.6-012" "REQ-26114-6.2.6-013"]
def receiveSyncWish (offererWish answererWish : SyncInfo) (isOfferer : Bool) : SyncInfo :=
  if isOfferer then offererWish else answererWish

/-! ## Adding and removing media (clause 6.3) -/

/-- A media component of a session, one `m=` line; port 0 means removed. -/
structure Line where
  kind : MediaKind
  port : Nat
  /-- The `a=content` value, to tell apart lines of one media type. -/
  content : Option String := none
  deriving DecidableEq, Repr

/-- Renegotiation keeps the existing lines in place: untouched ones are unchanged, removed
ones keep their position with port 0, added ones come at the end. -/
@[req "REQ-26114-6.3-001" "REQ-26114-6.3-002"]
def renegotiate (old : List Line) (removed : Nat → Bool) (added : List Line) : List Line :=
  (old.mapIdx fun i l => if removed i then { l with port := 0 } else l) ++ added

theorem renegotiate_length (o : List Line) (r : Nat → Bool) (a : List Line) :
    (renegotiate o r a).length = o.length + a.length := by
  simp [renegotiate]

theorem renegotiate_keeps (o : List Line) (r : Nat → Bool) (a : List Line) (i : Nat)
    (hi : i < o.length) (hr : r i = false) : (renegotiate o r a)[i]? = o[i]? := by
  simp [renegotiate, List.getElem?_append_left, hi, hr]

/-- Several components of one media type are supported and may be added to a session. -/
@[req "REQ-26114-6.3-003" "REQ-26114-6.3-004"]
def addSameKind (session : List Line) (l : Line) : List Line := session ++ [l]

/-- Lines of one media type are told apart by `a=content`. -/
@[req "REQ-26114-6.3-005"]
def sameKindDistinguished (s : List Line) : Bool :=
  s.all fun l => (s.filter (·.kind == l.kind)).length ≤ 1 || l.content.isSome

end FiveGLean.TS26114
