/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.LatticeDiracDerivation.CovariantSpinors

/-!
# arbitrary-momentum helicity

This stage replaces the free-spinor result's axis-only check by the helicity operator obtained
from the same cube-derived Pauli response in an arbitrary nonzero momentum
direction.  The radius is constrained to be the momentum norm; it is not an
independent fitted scale.
-/

@[expose] public section


namespace LeanDirac

noncomputable section

def covariantSpinorTwoChannelHelicity
    (radius px py pz : ℝ) (q : UniformCell2) : UniformCell2 :=
  fun component =>
    (-1 / (2 * radius) : ℂ) *
      positivePauliSpatial px py pz q component

def covariantSpinorUpperChannels (z : CubicalCell4) : UniformCell2
  | 0 => z 0
  | _ => z 1

def covariantSpinorLowerChannels (z : CubicalCell4) : UniformCell2
  | 0 => z 2
  | _ => z 3

def covariantSpinorMomentumHelicity
    (radius px py pz : ℝ) (z : CubicalCell4) : CubicalCell4
  | 0 => covariantSpinorTwoChannelHelicity radius px py pz (covariantSpinorUpperChannels z) 0
  | 1 => covariantSpinorTwoChannelHelicity radius px py pz (covariantSpinorUpperChannels z) 1
  | 2 => covariantSpinorTwoChannelHelicity radius px py pz (covariantSpinorLowerChannels z) 0
  | _ => covariantSpinorTwoChannelHelicity radius px py pz (covariantSpinorLowerChannels z) 1

def covariantSpinorHelicityProjector
    (sign radius px py pz : ℝ) (z : CubicalCell4) : CubicalCell4 :=
  fun component =>
    (1 / 2 : ℂ) * z component +
      (sign : ℂ) * covariantSpinorMomentumHelicity radius px py pz z component

theorem covariant_spinor_two_channel_helicity_square
    (radius px py pz : ℝ)
    (hradius : radius ^ 2 = px ^ 2 + py ^ 2 + pz ^ 2)
    (hne : radius ≠ 0) (q : UniformCell2) :
    covariantSpinorTwoChannelHelicity radius px py pz
        (covariantSpinorTwoChannelHelicity radius px py pz q) =
      fun component => (1 / 4 : ℂ) * q component := by
  rw [show covariantSpinorTwoChannelHelicity radius px py pz
      (covariantSpinorTwoChannelHelicity radius px py pz q) =
      fun component =>
        ((-1 / (2 * radius) : ℂ) ^ 2) *
          positivePauliSpatial px py pz
            (positivePauliSpatial px py pz q) component by
    funext component
    fin_cases component <;>
      simp [covariantSpinorTwoChannelHelicity, positivePauliSpatial] <;> ring]
  rw [positive_pauli_spatial_square]
  funext component
  have hradiusC : (((px ^ 2 + py ^ 2 + pz ^ 2 : ℝ)) : ℂ) =
      (radius : ℂ) ^ 2 := by exact_mod_cast hradius.symm
  simp only
  rw [hradiusC]
  field_simp [hne]
  ring

theorem covariant_spinor_momentum_helicity_square
    (radius px py pz : ℝ)
    (hradius : radius ^ 2 = px ^ 2 + py ^ 2 + pz ^ 2)
    (hpositive : 0 < radius) (z : CubicalCell4) :
    covariantSpinorMomentumHelicity radius px py pz
        (covariantSpinorMomentumHelicity radius px py pz z) =
      fun component => (1 / 4 : ℂ) * z component := by
  have hu := covariant_spinor_two_channel_helicity_square
    radius px py pz hradius (ne_of_gt hpositive) (covariantSpinorUpperChannels z)
  have hl := covariant_spinor_two_channel_helicity_square
    radius px py pz hradius (ne_of_gt hpositive) (covariantSpinorLowerChannels z)
  funext component
  fin_cases component
  · exact congrFun hu 0
  · exact congrFun hu 1
  · exact congrFun hl 0
  · exact congrFun hl 1

theorem covariant_spinor_helicity_projectors_complete
    (radius px py pz : ℝ) (z : CubicalCell4) :
    (fun component =>
      covariantSpinorHelicityProjector 1 radius px py pz z component +
        covariantSpinorHelicityProjector (-1) radius px py pz z component) = z := by
  funext component
  simp [covariantSpinorHelicityProjector]
  ring

theorem covariant_spinor_momentum_helicity_linear
    (radius px py pz : ℝ) (a b : ℂ) (z w : CubicalCell4) :
    covariantSpinorMomentumHelicity radius px py pz
        (fun component => a * z component + b * w component) =
      fun component =>
        a * covariantSpinorMomentumHelicity radius px py pz z component +
          b * covariantSpinorMomentumHelicity radius px py pz w component := by
  funext component
  fin_cases component <;>
    simp [covariantSpinorMomentumHelicity, covariantSpinorTwoChannelHelicity,
      covariantSpinorUpperChannels, covariantSpinorLowerChannels, positivePauliSpatial] <;> ring

theorem covariant_spinor_helicity_projector_idempotent
    (sign radius px py pz : ℝ)
    (hsign : sign ^ 2 = 1)
    (hradius : radius ^ 2 = px ^ 2 + py ^ 2 + pz ^ 2)
    (hpositive : 0 < radius) (z : CubicalCell4) :
    covariantSpinorHelicityProjector sign radius px py pz
        (covariantSpinorHelicityProjector sign radius px py pz z) =
      covariantSpinorHelicityProjector sign radius px py pz z := by
  have hsq := covariant_spinor_momentum_helicity_square
    radius px py pz hradius hpositive z
  have hsignC : (sign : ℂ) ^ 2 = 1 := by exact_mod_cast hsign
  have hlinear := covariant_spinor_momentum_helicity_linear radius px py pz
    (1 / 2 : ℂ) (sign : ℂ) z
      (covariantSpinorMomentumHelicity radius px py pz z)
  rw [show covariantSpinorHelicityProjector sign radius px py pz
      (covariantSpinorHelicityProjector sign radius px py pz z) =
      fun component =>
        (1 / 2 : ℂ) * covariantSpinorHelicityProjector sign radius px py pz z component +
          (sign : ℂ) * covariantSpinorMomentumHelicity radius px py pz
            (covariantSpinorHelicityProjector sign radius px py pz z) component by rfl]
  rw [show covariantSpinorMomentumHelicity radius px py pz
      (covariantSpinorHelicityProjector sign radius px py pz z) =
      fun component =>
        (1 / 2 : ℂ) * covariantSpinorMomentumHelicity radius px py pz z component +
          (sign : ℂ) * covariantSpinorMomentumHelicity radius px py pz
            (covariantSpinorMomentumHelicity radius px py pz z) component by
      exact hlinear]
  funext component
  have hsqc := congrFun hsq component
  simp only [covariantSpinorHelicityProjector]
  rw [hsqc]
  ring_nf
  rw [hsignC]
  ring

theorem covariant_spinor_helicity_projector_is_eigenbranch
    (sign radius px py pz : ℝ)
    (hsign : sign ^ 2 = 1)
    (hradius : radius ^ 2 = px ^ 2 + py ^ 2 + pz ^ 2)
    (hpositive : 0 < radius) (z : CubicalCell4) :
    covariantSpinorMomentumHelicity radius px py pz
        (covariantSpinorHelicityProjector sign radius px py pz z) =
      fun component =>
        (sign / 2 : ℂ) *
          covariantSpinorHelicityProjector sign radius px py pz z component := by
  have hsq := covariant_spinor_momentum_helicity_square
    radius px py pz hradius hpositive z
  have hsignC : (sign : ℂ) ^ 2 = 1 := by exact_mod_cast hsign
  rw [show covariantSpinorMomentumHelicity radius px py pz
      (covariantSpinorHelicityProjector sign radius px py pz z) =
      fun component =>
        (1 / 2 : ℂ) * covariantSpinorMomentumHelicity radius px py pz z component +
          (sign : ℂ) * covariantSpinorMomentumHelicity radius px py pz
            (covariantSpinorMomentumHelicity radius px py pz z) component by
      exact covariant_spinor_momentum_helicity_linear radius px py pz
        (1 / 2 : ℂ) (sign : ℂ) z
          (covariantSpinorMomentumHelicity radius px py pz z)]
  funext component
  rw [congrFun hsq component]
  simp only [covariantSpinorHelicityProjector]
  ring_nf
  rw [hsignC]
  ring

structure MomentumHelicityCertificate : Prop where
  square : ∀ radius px py pz,
    radius ^ 2 = px ^ 2 + py ^ 2 + pz ^ 2 → 0 < radius → ∀ z,
      covariantSpinorMomentumHelicity radius px py pz
          (covariantSpinorMomentumHelicity radius px py pz z) =
        fun component => (1 / 4 : ℂ) * z component
  complete : ∀ radius px py pz z,
    (fun component =>
      covariantSpinorHelicityProjector 1 radius px py pz z component +
        covariantSpinorHelicityProjector (-1) radius px py pz z component) = z
  idempotent : ∀ sign radius px py pz,
    sign ^ 2 = 1 → radius ^ 2 = px ^ 2 + py ^ 2 + pz ^ 2 → 0 < radius → ∀ z,
      covariantSpinorHelicityProjector sign radius px py pz
          (covariantSpinorHelicityProjector sign radius px py pz z) =
        covariantSpinorHelicityProjector sign radius px py pz z
  eigenbranch : ∀ sign radius px py pz,
    sign ^ 2 = 1 → radius ^ 2 = px ^ 2 + py ^ 2 + pz ^ 2 → 0 < radius → ∀ z,
      covariantSpinorMomentumHelicity radius px py pz
          (covariantSpinorHelicityProjector sign radius px py pz z) =
        fun component =>
          (sign / 2 : ℂ) *
            covariantSpinorHelicityProjector sign radius px py pz z component

theorem covariant_spinor_momentum_helicity : MomentumHelicityCertificate where
  square := covariant_spinor_momentum_helicity_square
  complete := covariant_spinor_helicity_projectors_complete
  idempotent := covariant_spinor_helicity_projector_idempotent
  eigenbranch := covariant_spinor_helicity_projector_is_eigenbranch

end
end LeanDirac
