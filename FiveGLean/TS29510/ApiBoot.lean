/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29510.ApiAuth

/-!
# TS 29.510 clause 6.4: the Nnrf_Bootstrapping API

The bootstrapping procedure of clause 5.5 is in `AccessToken.lean`.
-/

namespace FiveGLean.TS29510.ApiBoot

open FiveGLean.Spec FiveGLean.TS29502.Data FiveGLean.TS29510.Data FiveGLean.TS29510.NfmApi

@[req "REQ-29510-6.4.1-001"]
def rootUri (nrfApiRoot : String) : String := nrfApiRoot ++ "/bootstrapping"

@[req "REQ-29510-6.4.2.1-001" "REQ-29510-6.4.2.1-002" "REQ-29510-6.4.2.1-003"]
def protocol : Protocol := {}
@[req "REQ-29510-6.4.2.2.1-001"]
def mandatoryHeadersSupported := NfmApi.mandatoryHeadersSupported

@[req "REQ-29510-6.4.2.2.2-001" "REQ-29510-6.4.2.2.2-002"
  "REQ-29510-6.4.2.2.2-003" "REQ-29510-6.4.2.2.2-004"]
def jsonContentType : String := "application/json"
@[req "REQ-29510-6.4.2.2.2-005" "REQ-29510-6.4.2.2.2-006"]
def problemContentType : String := "application/problem+json"
@[req "REQ-29510-6.4.2.2.2-007" "REQ-29510-6.4.2.2.2-008"]
def halContentType : String := "application/3gppHal+json"

@[req "REQ-29510-6.4.2.2.3-001" "REQ-29510-6.4.2.2.3-002"]
def cacheControl (maxAge : Nat) : String := ApiDisc.cacheControl maxAge
@[req "REQ-29510-6.4.2.2.4-001" "REQ-29510-6.4.2.2.4-002"]
def eTag := ETagStore.modify
@[req "REQ-29510-6.4.2.2.5-001"]
def conditionalGet := ApiDisc.conditionalGet

@[req "REQ-29510-6.4.3.2.2-001"]
def resourcePath : String := "/bootstrapping"

@[req "REQ-29510-6.4.3.2.3.1-001" "REQ-29510-6.4.3.2.3.1-002"]
def getBootstrapping : Endpoint :=
  { method := .get, path := "/bootstrapping", success := [⟨200, some "BootstrappingInfo"⟩] }

/-- What a bootstrapping answer may tell about the NRF. -/
@[req "REQ-29510-6.4.3.2.3.1-003"]
structure BootstrappingInfo where
  /-- Status of the NRF. -/
  status : Option String := none
  /-- Features of each service of the NRF. -/
  nrfFeatures : Option (List (String × List Nat)) := none
  /-- Whether each service requires OAuth2. -/
  oauth2Required : Option (List (String × Bool)) := none

def answer (info : BootstrappingInfo) : BootstrappingInfo := info

@[req "REQ-29510-6.4.3.2.3.1-004"]
def temporaryRedirect (target : String) : Redirect := redirect 307 target
@[req "REQ-29510-6.4.3.2.3.1-006"]
def permanentRedirect (target : String) : Redirect := redirect 308 target
@[req "REQ-29510-6.4.3.2.3.1-005" "REQ-29510-6.4.3.2.3.1-007"]
def bootstrappingLocation := scpLocation

@[req "REQ-29510-6.4.6.1-001"]
def uuidMatch (received stored : String) : Bool := Data.Enums.uuidMatch received stored

/-- An absent status means the NRF is operative. -/
@[req "REQ-29510-6.4.6.2.2-001"]
def operative (info : BootstrappingInfo) : Bool :=
  info.status.all (· == "OPERATIVE")

theorem operative_absent : operative {} = true := rfl

/-- When present the features of all services are listed. -/
@[req "REQ-29510-6.4.6.2.2-002"]
def allFeaturesListed (services : List String) (info : BootstrappingInfo) : Bool :=
  info.nrfFeatures.all fun m => services.all fun s => (m.lookup s).isSome

/-- The OAuth2 requirement of a service: unknown when absent. -/
@[req "REQ-29510-6.4.6.2.2-003" "REQ-29510-6.4.6.2.2-004" "REQ-29510-6.4.6.2.2-005"]
def oauth2For (info : BootstrappingInfo) (service : String) : Option Bool :=
  info.oauth2Required.bind (·.lookup service)

theorem oauth2For_absent (s : String) : oauth2For {} s = none := rfl

end FiveGLean.TS29510.ApiBoot
