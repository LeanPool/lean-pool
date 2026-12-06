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

public import LeanPool.LatticeDiracDerivation.CovariantObservableFramework
public import LeanPool.LatticeDiracDerivation.AntiparticleResidueClosure
public import LeanPool.LatticeDiracDerivation.GeneratedLorentzTransformations
public import LeanPool.LatticeDiracDerivation.CovariantSolutionTransport
public import LeanPool.LatticeDiracDerivation.CompleteBilinears
public import LeanPool.LatticeDiracDerivation.BilinearCliffordClosure
public import LeanPool.LatticeDiracDerivation.MovingSpinInvariant

/-!
# complete covariant-observable closure

The certificate packages the theorem-only covariant-observable extension. The
transport field is algebraic covariance of free solutions under the derived finite
boost; it is not a claim about finite packets or nonlinear evolution.
-/

@[expose] public section


namespace LeanDirac

/--
Certificate combining finite Lorentz transport, covariant bilinears, and moving-spin
invariants.
-/
structure CompleteCovariantObservablesCertificate : Prop where
  framework : CovariantObservableFrameworkCertificate
  prior : CompleteCovariantFreeSpinorCertificate
  antiparticleResidue : AntiparticleResidueClosureCertificate
  generatedTransformations : GeneratedLorentzTransformationCertificate
  covariantSolutions : CovariantSolutionTransportCertificate
  completeBilinears : CompleteBilinearCertificate
  bilinearClosure : BilinearCliffordClosureCertificate
  movingSpin : MovingSpinInvariantCertificate

theorem complete_covariant_observables :
    CompleteCovariantObservablesCertificate where
  framework := covariant_observable_framework_and_gap_lock
  prior := complete_covariant_free_spinor
  antiparticleResidue := covariant_observable_antiparticle_residue_closure
  generatedTransformations := covariant_observable_generated_lorentz_transformations
  covariantSolutions := covariant_observable_covariant_solution_transport
  completeBilinears := complete_bilinears
  bilinearClosure := covariant_observable_bilinear_clifford_closure
  movingSpin := covariant_observable_moving_spin_invariant

end LeanDirac
