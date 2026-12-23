/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29549.Framework

/-!
# TS 29.558 annex 8A: the `Ecas_SelectedEES` API of the CAS

One custom operation, `Declare`, with which a consumer tells the CAS the EES selected during an
ACR from an EAS to a CAS. The tables give its request type, its responses and redirect headers;
the converter keeps this annex inside clause 8.12.7, hence the clause of these requirements.
-/

namespace FiveGLean.TS29558.Ecas

open FiveGLean.TS29549
open FiveGLean.Spec

/-- The service and its API name. -/
@[req "REQ-29558-8.12.7-002" "REQ-29558-8.12.7-006"]
def apiName : String := "ecas-selected-ees"

@[req "REQ-29558-8.12.7-007"]
def apiVersion : String := "v1"

/-- The API URI `{apiRoot}/<apiName>/<apiVersion>` of TS 29.122 clause 5.2.4. -/
@[req "REQ-29558-8.12.7-003" "REQ-29558-8.12.7-004" "REQ-29558-8.12.7-005"
  "REQ-29558-8.12.7-008"]
def apiUri (apiRoot : String) : String :=
  FiveGLean.TS29549.apiUri apiRoot apiName apiVersion

/-- The `Declare` operation: a `POST` with a `SelEESDecInfo`, answered `204`, `307` or `308`,
the redirections with a `Location` header. -/
@[req "REQ-29558-8.12.7-001" "REQ-29558-8.12.7-009" "REQ-29558-8.12.7-010"]
def declare : Operation :=
  { method := .post, request := [("SelEESDecInfo", .m)],
    responses := [⟨"n/a", 204⟩, ⟨"n/a", 307⟩, ⟨"n/a", 308⟩],
    headers := [(307, "Location", .m), (308, "Location", .m)] }

@[req "REQ-29558-8.12.7-011" "REQ-29558-8.12.7-012"]
theorem declare_redirects_located :
    ∀ r ∈ declare.responses, r.status = 307 ∨ r.status = 308 → r.status ∈ declare.located := by
  decide

/-- `SelEESDecInfo`; the supported features only when negotiation is needed. -/
@[req "REQ-29558-8.12.7-013"]
def selEesDecInfo : DataType :=
  { name := "SelEESDecInfo", attrs :=
    [{ name := "ueId", dtype := "Gpsi", presence := .m, cardinality := "1" },
     { name := "seleEesId", dtype := "string", presence := .m, cardinality := "1" },
     { name := "seleEndpoint", dtype := "EndPoint", presence := .m, cardinality := "1" },
     { name := "easId", dtype := "string", presence := .m, cardinality := "1" },
     { name := "acId", dtype := "string", presence := .o, cardinality := "0..1" },
     { name := "suppFeat", dtype := "SupportedFeatures", presence := .c, cardinality := "0..1",
       rules := [.onlyIf (.context "negotiating")] }] }

/-- The API defines no simple data type: the table of clause 8A.1.6.3.2 is empty. -/
@[req "REQ-29558-8.12.7-014"]
def simpleDataTypes : List (String × String) := []

/-- HTTP error responses, protocol and application errors are those of TS 29.122 clause 5.2.6;
the API adds no application error. -/
@[req "REQ-29558-8.12.7-015" "REQ-29558-8.12.7-016"]
def applicationErrors : List AppError := []

/-- The optional features, negotiated with the extensibility mechanism of TS 29.122 clause
5.2.7; none is defined yet. -/
@[req "REQ-29558-8.12.7-017"]
def features : Features := []

/-- A declaration is accepted with the four mandatory attributes. -/
theorem selEesDecInfo_mandatory (x : Ctx) (h : selEesDecInfo.accepts x = true) :
    ∀ n ∈ ["ueId", "seleEesId", "seleEndpoint", "easId"], x.attrs.any (·.1 == n) := by
  intro n hn
  have h' := List.all_eq_true.mp h
  have key : ∀ a ∈ selEesDecInfo.attrs, a.presence = .m → a.present x = true :=
    fun a ha hm => DataType.accepts_mandatory selEesDecInfo x a h ha hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl
  · exact key _ (.head _) rfl
  · exact key _ (.tail _ (.head _)) rfl
  · exact key _ (.tail _ (.tail _ (.head _))) rfl
  · exact key _ (.tail _ (.tail _ (.tail _ (.head _)))) rfl

end FiveGLean.TS29558.Ecas
