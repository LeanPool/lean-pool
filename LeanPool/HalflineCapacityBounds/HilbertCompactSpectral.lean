/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.HalflineCapacityBounds.HilbertFiniteParticleCompact
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! Compact positive density spectral closure. Standard compact selfadjoint
spectral theory is prior mathematics; no finite-dimensional density model is
substituted for the infinite Hilbert operator. -/

@[expose] public section

noncomputable section
open InnerProductSpace Module Module.End
open scoped ComplexOrder ENNReal
namespace C112.Hilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*}

theorem eigenspaces_dense_of_positiveParticleTrace_ne_top
    (b : HilbertBasis ι ℂ H) {G : H →L[ℂ] H} (hG : G.IsPositive)
    (hfinite : positiveParticleTrace b G ≠ ∞) :
    (⨆ μ : ℂ, eigenspace G.toLinearMap μ).topologicalClosure = ⊤ := by
  apply Submodule.topologicalClosure_eq_top_iff.mpr
  exact ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot
    (isCompactOperator_of_positiveParticleTrace_ne_top b hG hfinite) hG.isSymmetric

theorem eq_of_eq_on_compact_eigenspaces {G A B : H →L[ℂ] H}
    (hcompact : IsCompactOperator G) (hG : G.IsSymmetric)
    (hagree : ∀ (μ : ℂ) (x : H), G x = μ • x → A x = B x) : A = B := by
  let K : Submodule ℂ H := LinearMap.ker (A - B).toLinearMap
  have hle : (⨆ μ : ℂ, eigenspace G.toLinearMap μ) ≤ K := by
    apply iSup_le
    intro μ x hx
    change (A - B) x = 0
    have heig := mem_eigenspace_iff.mp hx
    simpa only [_root_.sub_apply, sub_eq_zero] using hagree μ x heig
  have hc : (⨆ μ : ℂ, eigenspace G.toLinearMap μ).topologicalClosure = ⊤ := by
    exact Submodule.topologicalClosure_eq_top_iff.mpr
      (ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hcompact hG)
  have ht : (⊤ : Submodule ℂ H) ≤ K := by
    rw [← hc]
    exact Submodule.topologicalClosure_minimal _ hle (A - B).isClosed_ker
  ext x
  have hx := ht (Submodule.mem_top : x ∈ (⊤ : Submodule ℂ H))
  change (A - B) x = 0 at hx
  simpa only [_root_.sub_apply, sub_eq_zero] using hx

theorem compact_idempotent_of_binary_eigenvalues {G : H →L[ℂ] H}
    (hcompact : IsCompactOperator G) (hG : G.IsSymmetric)
    (hbinary : ∀ μ : ℂ, HasEigenvalue G.toLinearMap μ → μ = 0 ∨ μ = 1) :
    G * G = G := by
  apply eq_of_eq_on_compact_eigenspaces hcompact hG
  intro μ x hx
  by_cases hzero : x = 0
  · simp [hzero]
  have he : HasEigenvalue G.toLinearMap μ :=
    hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.mpr hx, hzero⟩
  rcases hbinary μ he with hμ | hμ
  · simp only [hμ, zero_smul] at hx
    simp [mul_apply_eq_comp, hx]
  · simp only [hμ, one_smul] at hx
    simp [mul_apply_eq_comp, hx]

omit [CompleteSpace H] in
theorem positive_contraction_eigenvalue_bounds {G : H →L[ℂ] H}
    (hG : G.IsPositive) (hc : (1 - G).IsPositive) {μ : ℂ}
    (hμ : HasEigenvalue G.toLinearMap μ) :
    (μ.re : ℂ) = μ ∧ 0 ≤ μ.re ∧ μ.re ≤ 1 := by
  have hre : (μ.re : ℂ) = μ :=
    RCLike.conj_eq_iff_re.mp (hG.isSymmetric.conj_eigenvalue_eq_self hμ)
  obtain ⟨v,hv,hne⟩ := hμ.exists_hasEigenvector
  have heig : G v = μ • v := mem_eigenspace_iff.mp hv
  have hlo := hG.re_inner_nonneg_right v
  have hhi := hc.re_inner_nonneg_right v
  simp only [heig, inner_smul_right, inner_self_eq_norm_sq_to_K] at hlo
  simp only [_root_.sub_apply, one_apply_eq_self, inner_sub_right, heig,
    inner_smul_right, inner_self_eq_norm_sq_to_K] at hhi
  change 0 ≤ (μ * (‖v‖ : ℂ) ^ 2).re at hlo
  change 0 ≤ ((‖v‖ : ℂ) ^ 2 - μ * (‖v‖ : ℂ) ^ 2).re at hhi
  simp only [← Complex.ofReal_pow, Complex.sub_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hlo hhi
  have hn : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  exact ⟨hre, by nlinarith, by nlinarith⟩

/-- A genuine finite-trace Pauli density which is not a projection has an
interior real eigenvalue. Compactness and spectral density are derived. This
does not yet assert two fractional eigenvectors or rank-N classification. -/
theorem exists_fractional_eigenvalue_of_not_idempotent
    (b : HilbertBasis ι ℂ H) {G : H →L[ℂ] H} (hG : G.IsPositive)
    (hc : (1 - G).IsPositive) (hfinite : positiveParticleTrace b G ≠ ∞)
    (hnot : G * G ≠ G) :
    ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧ HasEigenvalue G.toLinearMap (lam : ℂ) := by
  by_contra hnone
  apply hnot
  apply compact_idempotent_of_binary_eigenvalues
    (isCompactOperator_of_positiveParticleTrace_ne_top b hG hfinite) hG.isSymmetric
  intro μ hμ
  obtain ⟨hre,hlo,hhi⟩ := positive_contraction_eigenvalue_bounds hG hc hμ
  by_cases hzero : μ.re = 0
  · left
    rw [← hre, hzero]
    simp
  by_cases hone : μ.re = 1
  · right
    rw [← hre, hone]
    simp
  exfalso
  apply hnone
  refine ⟨μ.re, lt_of_le_of_ne hlo (Ne.symm hzero), lt_of_le_of_ne hhi hone, ?_⟩
  rwa [hre]

theorem exists_unit_fractional_eigenvector_of_not_idempotent
    (b : HilbertBasis ι ℂ H) {G : H →L[ℂ] H} (hG : G.IsPositive)
    (hc : (1 - G).IsPositive) (hfinite : positiveParticleTrace b G ≠ ∞)
    (hnot : G * G ≠ G) :
    ∃ (lam : ℝ) (f : H), 0 < lam ∧ lam < 1 ∧ ‖f‖ = 1 ∧
      G f = (lam : ℂ) • f := by
  obtain ⟨lam,hlo,hhi,he⟩ :=
    exists_fractional_eigenvalue_of_not_idempotent b hG hc hfinite hnot
  obtain ⟨v,hv,hne⟩ := he.exists_hasEigenvector
  have heig : G v = (lam : ℂ) • v := mem_eigenspace_iff.mp hv
  refine ⟨lam, (‖v‖ : ℂ)⁻¹ • v, hlo, hhi, ?_, ?_⟩
  · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)
  · rw [map_smul, heig]
    exact smul_comm _ _ _

end C112.Hilbert

end
