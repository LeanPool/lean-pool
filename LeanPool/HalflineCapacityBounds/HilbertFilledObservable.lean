/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.HalflineCapacityBounds.HilbertPositiveObservableTrace
public import LeanPool.HalflineCapacityBounds.C112VenueModel

/-! Genuine finite occupation projections and their exact signed expectation. -/

@[expose] public section


noncomputable section
open InnerProductSpace ContinuousLinearMap
open scoped ComplexOrder ENNReal
namespace C112.Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι κ : Type*}
local notation "⟪" x ", " y "⟫" => inner ℂ x y


omit [CompleteSpace H] in
theorem filledDensity_apply_of_mem {v : κ → H} (hv : Orthonormal ℂ v)
    {s : Finset κ} {i : κ} (hi : i ∈ s) :
    filledDensity v s (v i) = v i := by
  classical
  simp [filledDensity, sum_apply, rankOne_apply, orthonormal_iff_ite.mp hv, hi]

omit [CompleteSpace H] in
theorem filledDensity_positive (v : κ → H) (s : Finset κ) :
    (filledDensity v s).IsPositive :=
  isPositive_sum _ (fun _ _ => isPositive_rankOne_self _)

omit [CompleteSpace H] in
theorem filledDensity_mul_self {v : κ → H} (hv : Orthonormal ℂ v) (s : Finset κ) :
    filledDensity v s * filledDensity v s = filledDensity v s := by
  ext x
  change filledDensity v s ((∑ i ∈ s, rankOne ℂ (v i) (v i)) x) = _
  simp only [sum_apply, rankOne_apply, map_sum, map_smul]
  have hx : filledDensity v s x = ∑ i ∈ s, ⟪v i, x⟫ • v i := by
    simp only [filledDensity, sum_apply, rankOne_apply]
  rw [hx]
  exact Finset.sum_congr rfl (fun _ hi => by rw [filledDensity_apply_of_mem hv hi])

theorem filledDensity_pauli {v : κ → H} (hv : Orthonormal ℂ v) (s : Finset κ) :
    (1 - filledDensity v s).IsPositive := by
  have h : IsStarProjection (filledDensity v s) :=
    ⟨filledDensity_mul_self hv s, (filledDensity_positive v s).isSelfAdjoint⟩
  exact IsPositive.of_isStarProjection h.one_sub

omit [CompleteSpace H] in
private theorem rankOne_diagonal_eq_norm_sq (x v : H) :
    ⟪x, rankOne ℂ v v x⟫.re = ‖⟪v, x⟫‖ ^ 2 := by
  rw [rankOne_apply, inner_smul_right, ← inner_conj_symm x v, RCLike.mul_conj]
  norm_cast

omit [CompleteSpace H] in
theorem hasSum_filledDensity_diagonal (b : HilbertBasis ι ℂ H)
    (v : κ → H) (s : Finset κ) :
    HasSum (particleDiagonal b (filledDensity v s)) (∑ i ∈ s, ‖v i‖ ^ 2) := by
  have h := hasSum_sum (s := s) (fun i _ => hasSum_norm_sq_inner b (v i))
  convert h using 1
  ext k
  simp only [particleDiagonal, filledDensity, sum_apply, inner_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [rankOne_diagonal_eq_norm_sq, norm_inner_symm]

omit [CompleteSpace H] in
/-- Filling a finite orthonormal family gives exactly its particle count. -/
theorem positiveParticleTrace_filledDensity (b : HilbertBasis ι ℂ H)
    {v : κ → H} (hv : Orthonormal ℂ v) (s : Finset κ) :
    positiveParticleTrace b (filledDensity v s) = (s.card : ℝ≥0∞) := by
  have hs := hasSum_filledDensity_diagonal b v s
  rw [positiveParticleTrace_eq_ofReal_tsum b (filledDensity_positive v s) hs.summable,
    hs.tsum_eq]
  simp [hv.norm_eq_one]

/-- A finite filling of genuine eigenvectors realizes the exact sum of their
signed eigenvalues as the actual bounded-observable expectation. -/
theorem signedObservableTrace_filledDensity (b : HilbertBasis ι ℂ H) (D : H →L[ℂ] H)
    {v : κ → H} (hv : Orthonormal ℂ v) (s : Finset κ) (r : κ → ℝ)
    (heig : ∀ i ∈ s, D (v i) = (r i : ℂ) • v i) :
    signedObservableTrace b D (filledDensity v s) = ∑ i ∈ s, r i := by
  let G := filledDensity v s
  have hG := filledDensity_positive v s
  have hsqrt : CFC.sqrt G = G :=
    CFC.sqrt_unique (filledDensity_mul_self hv s) (nonneg_iff_isPositive.mpr hG)
  have hsym (x y : H) : ⟪G x, y⟫ = ⟪x, G y⟫ := hG.isSymmetric x y
  have hact (x : H) :
      G (D (G x)) = ∑ i ∈ s, (r i : ℂ) • (rankOne ℂ (v i) (v i) x) := by
    change G (D ((∑ i ∈ s, rankOne ℂ (v i) (v i)) x)) = _
    simp only [sum_apply, map_sum, rankOne_apply, map_smul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [heig i hi, map_smul, show G (v i) = v i from filledDensity_apply_of_mem hv hi, smul_comm]
  have hdiag (x : H) :
      ⟪G x, D (G x)⟫.re = ∑ i ∈ s, r i * ‖⟪v i, x⟫‖ ^ 2 := by
    rw [hsym, hact]
    simp only [inner_sum, Complex.re_sum, inner_smul_right, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    apply Finset.sum_congr rfl
    intro i _
    rw [rankOne_diagonal_eq_norm_sq]
  have h := hasSum_sum (s := s) (fun i _ =>
    (hasSum_norm_sq_inner b (v i)).mul_left (r i))
  have hn : ∀ i, ‖v i‖ ^ 2 = 1 := fun i => by simp [hv.norm_eq_one i]
  change (∑' k, ⟪CFC.sqrt G (b k), D (CFC.sqrt G (b k))⟫.re) = _
  simp_rw [hsqrt, hdiag]
  calc
    _ = ∑' k, ∑ i ∈ s, r i * ‖⟪b k, v i⟫‖ ^ 2 := by
      apply tsum_congr
      intro k
      apply Finset.sum_congr rfl
      intro i _
      rw [norm_inner_symm (𝕜 := ℂ) (v i) (b k)]
    _ = _ := by rw [h.tsum_eq]; simp [hn]


end C112.Hilbert
