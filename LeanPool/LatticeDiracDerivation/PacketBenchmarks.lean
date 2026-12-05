/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.LatticeDiracDerivation.CenteredStepTransport

/-! # finite positive-frequency packet contract -/

@[expose] public section


namespace LeanDirac

noncomputable section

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
