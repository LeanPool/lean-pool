/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
/- Copied from PaperLib, https://github.com/google-deepmind/formal-papers, tag v4.36.0,
commit 73c76b4ba5589d4214cc55baeacc7d3984d29c86:
  `PaperLib/Geometry/Euclidean/Tetrahedron.lean`.
Modified for Lean Pool: module paths; only the declarations used by `SteffenPolyhedron`
are kept. -/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Affine.Isometry

import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Euclidean rigidity

Matching Gram matrices or pairwise distances determines a corresponding linear or affine isometry
of a finite-dimensional real inner product space.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace EuclideanGeometry

section Rigidity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Gram-matrix rigidity**: in a finite-dimensional real inner product space $E$, any two indexed
families $u, v : \iota \to E$ with identical pairwise inner products are related by a global linear
isometry equivalence $L : E \simeq_{\mathrm{li}} E$ with $L(u_i) = v_i$ for all $i$. -/
theorem exists_linearIsometryEquiv_of_inner_eq {ι : Type*} (u v : ι → E)
    (h : ∀ i j, ⟪u i, u j⟫ = ⟪v i, v j⟫) :
    ∃ L : E ≃ₗᵢ[ℝ] E, ∀ i, L (u i) = v i := by
  classical
  have hnorm_sum : ∀ f : ι →₀ ℝ,
      ‖Finsupp.linearCombination ℝ v f‖ = ‖Finsupp.linearCombination ℝ u f‖ := by
    intro f
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp_rw [← real_inner_self_eq_norm_sq, Finsupp.linearCombination_apply, Finsupp.sum,
      sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, h]
  let S : Submodule ℝ E := Submodule.span ℝ (Set.range u)
  let Φ : (ι →₀ ℝ) →ₗ[ℝ] S :=
    (Finsupp.linearCombination ℝ u).codRestrict S fun f ↦ by
      rw [Finsupp.linearCombination_apply]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hΦ_surj : Function.Surjective Φ := by
    intro ⟨x, hx⟩
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hx
    rcases hx with ⟨f, hf⟩
    exact ⟨f, Subtype.ext (by simpa [Φ, Finsupp.linearCombination_apply] using hf)⟩
  let Ψ : (ι →₀ ℝ) →ₗ[ℝ] E := Finsupp.linearCombination ℝ v
  have hker : LinearMap.ker Φ ≤ LinearMap.ker Ψ := by
    intro f hf
    rw [LinearMap.mem_ker] at hf ⊢
    have hfu : Finsupp.linearCombination ℝ u f = 0 := congrArg Subtype.val hf
    have hnv : ‖Finsupp.linearCombination ℝ v f‖ = 0 := by rw [hnorm_sum f, hfu, norm_zero]
    exact norm_eq_zero.mp hnv
  let L₀_lin : S →ₗ[ℝ] E :=
    (Submodule.liftQ (LinearMap.ker Φ) Ψ hker).comp
      (LinearMap.quotKerEquivOfSurjective Φ hΦ_surj).symm.toLinearMap
  have hL₀_apply : ∀ f : ι →₀ ℝ, L₀_lin (Φ f) = Ψ f := fun f ↦ by
    change Submodule.liftQ (LinearMap.ker Φ) Ψ hker
      ((LinearMap.quotKerEquivOfSurjective Φ hΦ_surj).symm (Φ f)) = Ψ f
    have hq : (LinearMap.quotKerEquivOfSurjective Φ hΦ_surj).symm (Φ f) =
        Submodule.Quotient.mk f := by
      apply (LinearMap.quotKerEquivOfSurjective Φ hΦ_surj).injective
      simp [LinearMap.quotKerEquivOfSurjective_apply_mk]
    rw [hq, Submodule.liftQ_apply]
  have hL₀_norm : ∀ x : S, ‖L₀_lin x‖ = ‖x‖ := by
    intro x
    rcases hΦ_surj x with ⟨f, rfl⟩
    rw [hL₀_apply]
    exact hnorm_sum f
  let L₀ : S →ₗᵢ[ℝ] E := ⟨L₀_lin, hL₀_norm⟩
  let L : E ≃ₗᵢ[ℝ] E := L₀.extend.toLinearIsometryEquiv rfl
  refine ⟨L, fun i ↦ ?_⟩
  have hmem : u i ∈ S := Submodule.subset_span ⟨i, rfl⟩
  have hΦs : Φ (Finsupp.single i (1 : ℝ)) = ⟨u i, hmem⟩ := by
    ext
    simp [Φ]
  calc
    L (u i) = L₀.extend (⟨u i, hmem⟩ : S) := rfl
    _ = L₀ ⟨u i, hmem⟩ := L₀.extend_apply ⟨u i, hmem⟩
    _ = L₀_lin (Φ (Finsupp.single i 1)) := by rw [hΦs]; rfl
    _ = Ψ (Finsupp.single i 1) := hL₀_apply (Finsupp.single i 1)
    _ = v i := by simp [Ψ]

/-- **Pairwise-distance rigidity**: in a finite-dimensional real inner product space $E$, any two
nonempty indexed point families $p, q : \iota \to E$ with identical pairwise distances are related
by a global affine isometry equivalence $f : E \simeq_{\mathrm{ai}} E$ with $f(p_i) = q_i$ for all
$i$. -/
theorem exists_affineIsometryEquiv_of_dist_eq {ι : Type*} [Nonempty ι] (p q : ι → E)
    (h : ∀ i j, dist (p i) (p j) = dist (q i) (q j)) :
    ∃ f : E ≃ᵃⁱ[ℝ] E, ∀ i, f (p i) = q i := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hinner : ∀ i j, ⟪p i - p i₀, p j - p i₀⟫ = ⟪q i - q i₀, q j - q i₀⟫ := by
    intro i j
    rw [real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
      real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
      sub_sub_sub_cancel_right, sub_sub_sub_cancel_right, ← dist_eq_norm, ← dist_eq_norm,
      ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm,
      h i i₀, h j i₀, h i j]
  obtain ⟨L, hL⟩ := exists_linearIsometryEquiv_of_inner_eq (fun i ↦ p i - p i₀)
    (fun i ↦ q i - q i₀) hinner
  let f : E ≃ᵃⁱ[ℝ] E :=
    ((AffineIsometryEquiv.vaddConst ℝ (p i₀)).symm.trans L.toAffineIsometryEquiv).trans
      (AffineIsometryEquiv.vaddConst ℝ (q i₀))
  refine ⟨f, fun i ↦ ?_⟩
  have hi := hL i
  simp [f, vsub_eq_sub, vadd_eq_add, hi]

end Rigidity

end EuclideanGeometry
