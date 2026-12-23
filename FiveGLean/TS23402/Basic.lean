/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.402: common types of the non-3GPP access architecture

Access types, mobility protocols and identities shared by the modules of this
specification.
-/

namespace FiveGLean.TS23402

/-- The 3GPP radio access technologies. -/
inductive Rat where
  | geran | utran | eutran
  deriving DecidableEq, Repr

/-- The access system a UE uses to reach the Evolved Packet Core. -/
inductive Access where
  /-- A 3GPP access. -/
  | threeGpp (rat : Rat)
  /-- A trusted non-3GPP access. -/
  | trusted
  /-- An untrusted non-3GPP access, reached through an ePDG. -/
  | untrusted
  deriving DecidableEq, Repr

/-- Whether an access is a 3GPP access. -/
def Access.is3gpp : Access → Bool
  | .threeGpp _ => true
  | _ => false

/-- Mobility management protocols used on the S2 and S5/S8 reference points. -/
inductive MobilityProtocol where
  | pmipv6 | mipv4Fa | gtp | dsmipv6
  deriving DecidableEq, Repr

/-- PDN type of a PDN connection. -/
inductive PdnType where
  | ipv4 | ipv6 | ipv4v6
  deriving DecidableEq, Repr

/-- The request type (attach indication) of an attach or PDN connectivity request. -/
inductive RequestType where
  | initial | handover | emergency | unknown
  deriving DecidableEq, Repr

/-- A PDN Gateway identity: an FQDN or an IP address. -/
inductive PgwId where
  | fqdn (name : String)
  | ipAddr (address : String)
  deriving DecidableEq, Repr

/-- Access Point Name. -/
abbrev Apn := String

end FiveGLean.TS23402
