/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29549.Framework
import FiveGLean.TS29522.Procedure

/-!
# TS 29.122: vocabulary of the T8 northbound APIs

TS 29.122 describes the APIs of the SCEF (also used by the NEF) with the same kinds of tables as
the SEAL APIs of TS 29.549, so the vocabulary (`Attr`, `Cond`, `Rule`, `Operation`, `Resource`,
`Enumeration`) is the one of `FiveGLean.TS29549`. This module adds what is specific to T8: query
parameters are given without a presence column, features may be restricted to 5G, and a
response may be one of several data types with the same status code.
-/

namespace FiveGLean.TS29122

open FiveGLean.TS29549

/-- The API URI `{apiRoot}/<apiName>/<apiVersion>` (clause 5.2.4). -/
def apiUri (apiRoot apiName apiVersion : String) : String :=
  FiveGLean.TS29549.apiUri apiRoot apiName apiVersion

/-- Whether a feature table entry can be used in the deployment: some features are limited to 5G
(the NEF), the others are also available on the SCEF of the EPS. -/
def usable (is5G : Bool) (only5G : List Nat) (f : Nat × String) : Bool :=
  is5G || !only5G.contains f.1

/-- Features negotiated between the SCS/AS (`offered`) and the SCEF or NEF (`supported`)
(clause 5.2.7). -/
def negotiateT8 (is5G : Bool) (only5G : List Nat) (offered supported : Features) : Features :=
  (negotiate offered supported).filter (usable is5G only5G)

/-- A negotiated feature was offered and is supported. -/
theorem negotiateT8_sub (is5G : Bool) (only5G : List Nat) (a b : Features) (f : Nat × String)
    (h : f ∈ negotiateT8 is5G only5G a b) : f ∈ a ∧ f ∈ b := by
  have := (List.mem_filter.mp h).1
  exact (mem_negotiate a b f).mp this

/-- Outside 5G no 5G-only feature is negotiated. -/
theorem negotiateT8_eps (only5G : List Nat) (a b : Features) (f : Nat × String)
    (h : f ∈ negotiateT8 false only5G a b) : f.1 ∉ only5G := by
  have := (List.mem_filter.mp h).2
  simpa [usable] using this

end FiveGLean.TS29122
