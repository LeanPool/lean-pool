/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanDiracDerivation at commit 4235b8fa94d3e362d08a57a2dd18d89496fd3a2f.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
-/

module

public import LeanPool.LatticeDiracDerivation.CenteredStepTransport

/-! # finite positive-frequency packet contract -/

@[expose] public section


namespace LeanDirac

noncomputable section

/-- Certificate collecting exact packet-level phase and transport benchmark identities. -/
structure FreeFermionPacketBenchmarkCertificate : Prop where
  centeredStep : CenteredStepTransportCertificate
  freeChainWithIntegratedPackets : CompleteFreeDiracCertificate
  pointwiseOverclaimRejected :
    cubicalCell4Density packetScopeDiracAtOrigin ≠
      -uniformNativePhaseDensity packetScopeNativeAtOrigin.1
        packetScopeNativeAtOrigin.2

theorem free_fermion_packet_benchmarks : FreeFermionPacketBenchmarkCertificate where
  centeredStep := free_fermion_centered_step_transport
  freeChainWithIntegratedPackets := complete_first_principles_free_dirac
  pointwiseOverclaimRejected := positive_packet_pointwise_bridge_is_false

end
end LeanDirac
