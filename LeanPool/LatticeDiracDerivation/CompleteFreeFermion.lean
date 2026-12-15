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

public import LeanPool.LatticeDiracDerivation.DiscreteSymmetries
public import LeanPool.LatticeDiracDerivation.PacketBenchmarks

/-!
# Complete free-fermion certificate

This certificate assembles the free-fermion modules. Compilation does not
widen the explicit claim boundary.
-/

@[expose] public section


namespace LeanDirac

noncomputable section

/--
Certificate combining the finite-lattice spectrum, artifact bounds, symmetries, and
transport readouts.
-/
structure CompleteFreeFermionCertificate : Prop where
  framework : FreeFermionFrameworkCertificate
  spectrum : GlobalSpectrumCertificate
  projectors : FreeFermionSpectralProjectorCertificate
  brillouin : FreeFermionBrillouinZoneCertificate
  copies : CopyClassificationCertificate
  particleSector : IrreducibleParticleCertificate
  finiteLorentz : FiniteLorentzCertificate
  discreteSymmetries : FreeFermionDiscreteSymmetryCertificate
  nonrelativistic : NonrelativisticLimitCertificate
  continuum : ContinuumOperatorConvergenceCertificate
  artifacts : FreeFermionLatticeArtifactCertificate
  restMass : NativeRestMassCertificate
  robustness : RobustnessCertificate
  transport : FreeFermionTransportObservableCertificate
  centeredStep : CenteredStepTransportCertificate
  packets : FreeFermionPacketBenchmarkCertificate

theorem complete_free_fermion : CompleteFreeFermionCertificate where
  framework := free_fermion_framework_lock
  spectrum := free_fermion_global_spectrum
  projectors := free_fermion_spectral_projectors
  brillouin := free_fermion_brillouin_zone_audit
  copies := free_fermion_copy_classification
  particleSector := free_fermion_irreducible_particle_sector
  finiteLorentz := free_fermion_finite_lorentz
  discreteSymmetries := free_fermion_discrete_symmetries
  nonrelativistic := free_fermion_nonrelativistic_limit
  continuum := free_fermion_continuum_operator_convergence
  artifacts := free_fermion_lattice_artifacts
  restMass := free_fermion_native_rest_mass
  robustness := free_fermion_robustness
  transport := free_fermion_transport_observables
  centeredStep := free_fermion_centered_step_transport
  packets := free_fermion_packet_benchmarks

end
end LeanDirac
