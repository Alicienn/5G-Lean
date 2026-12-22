/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29510.Management
import FiveGLean.TS29510.Tests
import FiveGLean.TS29510.Discovery
import FiveGLean.TS29510.DiscoveryTests
import FiveGLean.TS29510.Subscription
import FiveGLean.TS29510.SubscriptionTests
import FiveGLean.TS29510.AccessToken
import FiveGLean.TS29510.AccessTokenTests
import FiveGLean.TS29510.ApiNfm
import FiveGLean.TS29510.DataCommon
import FiveGLean.TS29510.DataProfile
import FiveGLean.TS29510.DataSubscription
import FiveGLean.TS29510.DataInfos
import FiveGLean.TS29510.DataInfosMore
import FiveGLean.TS29510.DataEnums
import FiveGLean.TS29510.ApiDisc
import FiveGLean.TS29510.DiscQuery
import FiveGLean.TS29510.DataDisc
import FiveGLean.TS29510.ApiAuth
import FiveGLean.TS29510.ApiBoot
import FiveGLean.TS29510.General

/-!
# TS 29.510: NRF services

* Procedures (clause 5): NF management (`Management.lean`), subscriptions and notifications
  (`Subscription.lean`), discovery (`Discovery.lean`), access tokens and bootstrapping
  (`AccessToken.lean`).
* The Nnrf_NFManagement API (clause 6.1): resources and methods (`ApiNfm.lean`), data model
  (`DataProfile.lean`, `DataSubscription.lean`, `DataInfos.lean`, `DataInfosMore.lean`,
  `DataEnums.lean`, on the formats of `DataCommon.lean`).
* The Nnrf_NFDiscovery API (clause 6.2): `ApiDisc.lean`, the query parameters in
  `DiscQuery.lean` and the data model in `DataDisc.lean`.
* The OAuth 2.0 and Bootstrapping APIs (clauses 6.3 and 6.4): `ApiAuth.lean`, `ApiBoot.lean`.
* General statements and annexes A to D: `General.lean`.

Every requirement of TS 29.510 is linked with `@[req]` or listed in a waiver file.

Waivers: `Waivers.md`, `WaiversSubscription.md`, `WaiversDiscovery.md`, `WaiversAccessToken.md`.
-/
