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

public import LeanPool.LatticeDiracDerivation.BilinearCliffordClosure
public import LeanPool.LatticeDiracDerivation.MomentumHelicity

/-!
# moving spin invariant and helicity agreement

The free-fermion result proved the Pauli--Lubanski value at rest. This module
evaluates the same cube-derived operator at arbitrary energy and momentum and
identifies the covariant-spinor helicity operator with its normalized time component.
-/

@[expose] public section


namespace LeanDirac

noncomputable section

/-- Package Cartesian momentum components as inherited complex momentum data. -/
def covariantObservableMomentum3 (px py pz : ℝ) : Fin 3 → ℂ
  | 0 => px
  | 1 => py
  | _ => pz

theorem covariant_observable_pauli_lubanski_square_at_momentum
    (energy px py pz : ℝ) (z : CubicalCell4) :
    cubicalPauliLubanskiSquare (energy : ℂ) (covariantObservableMomentum3 px py pz) z =
      fun component =>
        -(3 / 4 : ℂ) *
          ((energy : ℂ) ^ 2 - (px : ℂ) ^ 2 - (py : ℂ) ^ 2 - (pz : ℂ) ^ 2) *
            z component := by
  funext component
  fin_cases component <;>
    simp [cubicalPauliLubanskiSquare, cubicalPauliLubanskiTime,
      cubicalPauliLubanskiSpace, cubicalMomentumCrossBoost,
      covariantObservableMomentum3, standardCubicalSpin, standardCubicalBoost,
      standardCubicalPlaneBivector, standardCubicalGamma,
      cubicalStandardAlphaX, cubicalStandardAlphaY,
      cubicalStandardAlphaZ] <;>
    ring_nf <;> norm_num [Complex.I_sq] <;> ring

theorem covariant_observable_on_shell_pauli_lubanski_spin_half
    (mass energy px py pz : ℝ)
    (hshell : energy ^ 2 = mass ^ 2 + px ^ 2 + py ^ 2 + pz ^ 2)
    (z : CubicalCell4) :
    cubicalPauliLubanskiSquare (energy : ℂ) (covariantObservableMomentum3 px py pz) z =
      fun component => -(3 / 4 : ℂ) * (mass : ℂ) ^ 2 * z component := by
  rw [covariant_observable_pauli_lubanski_square_at_momentum]
  have hshellC : (energy : ℂ) ^ 2 =
      (mass : ℂ) ^ 2 + (px : ℂ) ^ 2 + (py : ℂ) ^ 2 + (pz : ℂ) ^ 2 := by
    exact_mod_cast hshell
  funext component
  rw [hshellC]
  ring

/-- The covariant-spinor Pauli readout uses the cube-generator ordering. For standard
`(px,py,pz)` labels that ordering is `(-pz,-py,px)`; the signs and permutation
are therefore derived from the existing cubical generators, not selected to
change the spectrum. -/
theorem covariant_observable_helicity_is_normalized_pauli_lubanski_time
    (radius px py pz : ℝ) (hpositive : 0 < radius)
    (_hradius : radius ^ 2 = px ^ 2 + py ^ 2 + pz ^ 2)
    (z : CubicalCell4) :
    cubicalPauliLubanskiTime (covariantObservableMomentum3 px py pz) z =
      fun component =>
        (radius : ℂ) *
          covariantSpinorMomentumHelicity radius (-pz) (-py) px z component := by
  have hne : radius ≠ 0 := ne_of_gt hpositive
  funext component
  fin_cases component <;>
    simp [cubicalPauliLubanskiTime, covariantObservableMomentum3,
      standardCubicalSpin, standardCubicalPlaneBivector,
      standardCubicalGamma, covariantSpinorMomentumHelicity,
      covariantSpinorTwoChannelHelicity, covariantSpinorUpperChannels, covariantSpinorLowerChannels,
      positivePauliSpatial, cubicalStandardAlphaX,
      cubicalStandardAlphaY, cubicalStandardAlphaZ] <;>
    field_simp [hne]
  all_goals ring_nf
  all_goals norm_num [Complex.I_sq]
  all_goals ring

/-- Certificate for the arbitrary-momentum Pauli--Lubanski square, its on-shell
value, and the helicity bridge. -/
structure MovingSpinInvariantCertificate : Prop where
  arbitraryMomentum : ∀ (energy px py pz : ℝ) (z : CubicalCell4),
    cubicalPauliLubanskiSquare (energy : ℂ) (covariantObservableMomentum3 px py pz) z =
      fun component =>
        -(3 / 4 : ℂ) *
          ((energy : ℂ) ^ 2 - (px : ℂ) ^ 2 - (py : ℂ) ^ 2 - (pz : ℂ) ^ 2) *
            z component
  onShellSpinHalf : ∀ (mass energy px py pz : ℝ),
    energy ^ 2 = mass ^ 2 + px ^ 2 + py ^ 2 + pz ^ 2 → ∀ z,
      cubicalPauliLubanskiSquare (energy : ℂ) (covariantObservableMomentum3 px py pz) z =
        fun component => -(3 / 4 : ℂ) * (mass : ℂ) ^ 2 * z component
  helicityAgreement : ∀ (radius px py pz : ℝ),
    0 < radius →
    radius ^ 2 = px ^ 2 + py ^ 2 + pz ^ 2 → ∀ z : CubicalCell4,
      cubicalPauliLubanskiTime (covariantObservableMomentum3 px py pz) z =
        fun component =>
          (radius : ℂ) *
            covariantSpinorMomentumHelicity radius (-pz) (-py) px z component

theorem covariant_observable_moving_spin_invariant : MovingSpinInvariantCertificate where
  arbitraryMomentum := covariant_observable_pauli_lubanski_square_at_momentum
  onShellSpinHalf := covariant_observable_on_shell_pauli_lubanski_spin_half
  helicityAgreement := covariant_observable_helicity_is_normalized_pauli_lubanski_time

end
end LeanDirac
