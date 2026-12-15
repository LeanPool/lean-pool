/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanDiracDerivation at commit 6d625e07be36489b870455d68f3496227b8eb442.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
-/

module

public import LeanPool.LatticeDiracDerivation.QuaternionSpinorEquivalence
public import LeanPool.LatticeDiracDerivation.RealToComplexSpinor

/-!
# Transport of the free Dirac equation across the entire sphere
-/

@[expose] public section

namespace LeanDirac

noncomputable section

/-- The sum of two imaginary units intertwines them. At the antipode use A. -/
theorem cube_nonzero_transport {J : CubeEnd} (h : CubeComplex J) :
    ∃ F : CubeEnd, CubeCommutes F ∧ F ≠ 0 ∧ F * J = realCubeK * F := by
  by_cases ha : J = -realCubeK
  · refine ⟨cubeA, cubeA_commutes, ?_, ?_⟩
    · intro he
      have e := cubeA_complex.square
      rw [he, zero_mul] at e
      exact neg_ne_zero.mpr one_ne_zero e.symm
    · rw [ha]
      apply LinearMap.ext
      intro f
      change cubeA (-(realCubeK f)) = realCubeK (cubeA f)
      rw [map_neg, cubeA_anticommutes_K]
  · refine ⟨J + realCubeK, ?_, fun he => ha (eq_neg_of_add_eq_zero_left he), ?_⟩
    · constructor
      · intro a f
        funext c
        simp only [LinearMap.add_apply, h.gamma, realCubeK_gamma]
        simp [realCubeGamma, mul_add]
      · intro f
        funext c
        simp only [LinearMap.add_apply, h.beta, realCubeK_beta]
        simp only [realCubeBeta, Pi.add_apply]
        split <;> ring
    · rw [add_mul, mul_add, h.square, cubeK_complex.square, add_comm]

/-- Normalize the intertwiner without changing either frame. -/
theorem cube_unit_transport {J : CubeEnd} (h : CubeComplex J) :
    ∃ q : CubeQuat, q.lengthSq = 1 ∧ q.act * J = realCubeK * q.act := by
  obtain ⟨F, hf, hn, he⟩ := cube_nonzero_transport h
  obtain ⟨p, rfl, _⟩ := (cube_commutant_classification F).mp hf
  have hp : p.lengthSq ≠ 0 := mt p.lengthSq_zero.mp (mt p.act_zero.mpr hn)
  have hpos : 0 ≤ p.lengthSq := by unfold CubeQuat.lengthSq; positivity
  let t := (Real.sqrt p.lengthSq)⁻¹
  refine ⟨(CubeQuat.scalar t).prod p, ?_, ?_⟩
  · rw [CubeQuat.lengthSq_prod]
    have et : (CubeQuat.scalar t).lengthSq = p.lengthSq⁻¹ := by
      change t^2 + (0 : ℝ)^2 + 0^2 + 0^2 = _
      simp [t, inv_pow, Real.sq_sqrt hpos]
    rw [et, inv_mul_cancel₀ hp]
  · rw [CubeQuat.act_prod, CubeQuat.act_scalar, smul_mul_assoc, one_mul,
      smul_mul_assoc, mul_smul_comm, he]

/-- One fixed orthogonal map works for every mass and momentum. -/
theorem cube_orientation_covariance {J : CubeEnd} (h : CubeComplex J) :
    ∃ U : RealCube ≃ₗ[ℝ] RealCube, CubeCommutes U.toLinearMap ∧
      (∀ f, cubeWeight (U f) = cubeWeight f) ∧ ∀ f, U (J f) = realCubeK (U f) := by
  obtain ⟨q, hu, he⟩ := cube_unit_transport h
  have hn : q ≠ CubeQuat.scalar 0 := mt q.lengthSq_zero.mpr (by rw [hu]; norm_num)
  let U : RealCube ≃ₗ[ℝ] RealCube :=
    { q.act with
      invFun := q.inverse.act
      left_inv := fun f => LinearMap.congr_fun (q.inverse_left hn) f
      right_inv := fun f => LinearMap.congr_fun (q.inverse_right hn) f }
  exact ⟨U, q.commutes, (cube_isometry_iff q).mpr hu, fun f => LinearMap.congr_fun he f⟩

/-- A single coordinate choice carries the complete family of free trajectories.
Both sides include the derivative at t. The chosen J is constant along the path. -/
theorem cube_sphere_trajectory {J : CubeEnd} (h : CubeComplex J) :
    ∃ U : RealCube ≃ₗ[ℝ] RealCube, (∀ f, cubeWeight (U f) = cubeWeight f) ∧
      ∀ (m x y z : ℝ) (f : ℝ → RealCube) (t : ℝ),
        (∃ v, HasDerivAt f v t ∧ J v = realCubeH m x y z (f t)) ↔
          ∃ w : CubicalCell4, HasDerivAt (realCubeSpinor ∘ (U ∘ f)) w t ∧
            (fun j => Complex.I * w j) =
              cubicalStandardHamiltonian m x y z (realCubeSpinor (U (f t))) := by
  obtain ⟨U, hc, hw, hj⟩ := cube_orientation_covariance h
  refine ⟨U, hw, ?_⟩
  intro m x y z f t
  have mode (g : RealCube) : U (realCubeH m x y z g) = realCubeH m x y z (U g) :=
    hc.mode m x y z g
  refine Iff.trans ?_ (realCube_dirac_trajectory_iff m x y z (U ∘ f) t)
  constructor
  · rintro ⟨v, hv, he⟩
    refine ⟨U v, ?_, ?_⟩
    · exact U.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hv
    · rw [← hj, he, mode]
      rfl
  · rintro ⟨w, hw', he⟩
    refine ⟨U.symm w, ?_, U.injective ?_⟩
    · let back := U.symm.toContinuousLinearEquiv.toContinuousLinearMap
      have d : HasDerivAt (U.symm ∘ (U ∘ f)) (U.symm w) t :=
        back.hasFDerivAt.comp_hasDerivAt t hw'
      simpa [Function.comp_def] using d
    · rw [hj, U.apply_symm_apply, mode]
      exact he

end

end LeanDirac
