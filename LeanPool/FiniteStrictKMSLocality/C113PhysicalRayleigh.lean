/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113PhysicalCompletion

/-! C113 Physical Rayleigh for the selected C113 scope. -/

@[expose] public section


open Matrix
open scoped BigOperators ComplexConjugate Matrix.Norms.L2Operator
noncomputable section
namespace C113Physical

/-- The all-ones vector on domain-wall positions, embedded into the spin basis. -/
def selectedOnes (N : ℕ) : Basis N → ℂ := wallEmbedding N *ᵥ (fun _ => 1)
/-- The embedded domain-wall all-ones vector in Euclidean space. -/
def selectedVector (N : ℕ) : EuclideanSpace ℂ (Basis N) := WithLp.toLp 2 (selectedOnes N)

lemma inner_toLp {n : Type*} [Fintype n] (v w : n → ℂ) :
    inner ℂ (WithLp.toLp 2 v) (WithLp.toLp 2 w) = star v ⬝ᵥ w := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, dotProduct, Pi.star_apply,
    starRingEnd_apply]
  apply Finset.sum_congr rfl
  intro i hi
  ring

lemma embedding_form {a b : Type*} [Fintype a] [Fintype b]
    (U : Matrix a b ℂ) (A : Matrix a a ℂ) (v : b → ℂ) :
    star (U *ᵥ v) ⬝ᵥ (A *ᵥ (U *ᵥ v)) =
      star v ⬝ᵥ ((Uᴴ * A * U) *ᵥ v) := by
  simp only [star_mulVec, dotProduct_mulVec, vecMul_vecMul]

lemma selectedVector_norm_sq (N : ℕ) : ‖selectedVector N‖ ^ 2 = N + 1 := by
  rw [@norm_sq_eq_re_inner ℂ, selectedVector, inner_toLp]
  have hf := embedding_form (wallEmbedding N) (1 : Op N) (fun _ => 1)
  simp only [Matrix.one_mulVec, Matrix.mul_one, wallEmbedding_isometry] at hf
  rw [selectedOnes, hf]
  simp [dotProduct]

lemma selectedVector_norm (N : ℕ) : ‖selectedVector N‖ = Real.sqrt (N + 1) := by
  have h := congrArg Real.sqrt (selectedVector_norm_sq N)
  rw [Real.sqrt_sq (norm_nonneg _)] at h
  exact h

/-- The actual normalized uniform vector on the domain-wall subspace. -/
def uniformVector (N : ℕ) : EuclideanSpace ℂ (Basis N) :=
  ((Real.sqrt (N + 1))⁻¹ : ℂ) • selectedVector N

lemma uniformVector_norm (N : ℕ) : ‖uniformVector N‖ = 1 := by
  have hs : Real.sqrt (N + 1 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [uniformVector, norm_smul, selectedVector_norm]
  simp only [norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  exact inv_mul_cancel₀ hs

lemma selectedVector_wall (N : ℕ) (p : Fin (N + 1)) : selectedVector N (wall N p) = 1 := by
  simp [selectedVector, selectedOnes, Matrix.mulVec, dotProduct, wallEmbedding_wall]

lemma selectedVector_off_wall (N : ℕ) (x : Basis N) (hx : ∀ p, x ≠ wall N p) :
    selectedVector N x = 0 := by
  simp [selectedVector, selectedOnes, Matrix.mulVec, dotProduct, wallEmbedding, hx]

lemma uniformVector_wall (N : ℕ) (p : Fin (N + 1)) :
    uniformVector N (wall N p) = ((Real.sqrt (N + 1))⁻¹ : ℂ) := by
  simp [uniformVector, selectedVector_wall]

lemma uniformVector_off_wall (N : ℕ) (x : Basis N) (hx : ∀ p, x ≠ wall N p) :
    uniformVector N x = 0 := by simp [uniformVector, selectedVector_off_wall N x hx]

lemma compression_entry (N : ℕ) (A : Op N) (p q : Fin (N + 1)) :
    ((wallEmbedding N)ᴴ * A * wallEmbedding N) p q = A (wall N p) (wall N q) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, wallEmbedding, apply_ite star,
    star_one, star_zero]
  rw [Finset.sum_eq_single (wall N q)]
  · rw [Finset.sum_eq_single (wall N p)]
    · simp
    · intro x hx hxp; simp [hxp]
    · simp
  · intro x hx hxq
    simp [hxq]
  · simp

lemma selected_completion_form (N : ℕ) :
    inner ℂ (selectedVector N)
      (Matrix.toEuclideanCLM (n := Basis N) (𝕜 := ℂ) (completion N) (selectedVector N)) =
        ∑ p : Fin (N + 1), ∑ q : Fin (N + 1),
          completion N (wall N p) (wall N q) := by
  rw [selectedVector, Matrix.toEuclideanCLM_toLp, inner_toLp, selectedOnes, embedding_form]
  simp only [dotProduct, Pi.star_apply, star_one, one_mul, Matrix.mulVec]
  simp_rw [compression_entry]
  simp

lemma selected_completion_re_bound (N : ℕ) :
    lowerBound N * (N + 1) ≤
      -(inner ℂ (selectedVector N)
        (Matrix.toEuclideanCLM (n := Basis N) (𝕜 := ℂ) (completion N) (selectedVector N))).re := by
  rw [selected_completion_form]
  simp only [Complex.re_sum, ← Finset.sum_neg_distrib]
  calc
    _ = (Real.tanh 1 / 8) *
        (∑ p : Fin (N + 1), ∑ q : Fin (N + 1), reciprocalKernel p q) := by
      rw [reciprocalKernel_sum, lowerBound]
      have hn : (N : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    _ = ∑ p : Fin (N + 1), ∑ q : Fin (N + 1),
        (Real.tanh 1 / 8) * reciprocalKernel p q := by
      simp only [Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ =>
      completion_entry_bound N p q

/-- Source (30), for the actual full-space unit uniform vector. -/
theorem uniformVector_rayleigh_lower (N : ℕ) :
    lowerBound N ≤ -(inner ℂ (uniformVector N)
      (Matrix.toEuclideanCLM (n := Basis N) (𝕜 := ℂ) (completion N) (uniformVector N))).re := by
  have hs : (Real.sqrt (N + 1 : ℝ)) ^ 2 = N + 1 := Real.sq_sqrt (by positivity)
  have hc : star (((Real.sqrt (N + 1))⁻¹ : ℝ) : ℂ) *
      (((Real.sqrt (N + 1))⁻¹ : ℝ) : ℂ) = ((1 / (N + 1) : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
    norm_cast
    push_cast
    rw [← pow_two, inv_pow, hs, one_div]
  have hf : inner ℂ (uniformVector N)
      (Matrix.toEuclideanCLM (n := Basis N) (𝕜 := ℂ) (completion N) (uniformVector N)) =
        ((1 / (N + 1) : ℝ) : ℂ) * inner ℂ (selectedVector N)
          (Matrix.toEuclideanCLM (n := Basis N) (𝕜 := ℂ) (completion N) (selectedVector N)) := by
    rw [uniformVector, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc]
    simp only [starRingEnd_apply, ← Complex.ofReal_inv]
    rw [hc]
  rw [hf]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [mul_comm, ← div_eq_mul_one_div, ← neg_div]
  exact (le_div_iff₀ (by positivity : (0 : ℝ) < N + 1)).mpr (selected_completion_re_bound N)

lemma completion_norm_lower (N : ℕ) : lowerBound N ≤ ‖completion N‖ := by
  let T := Matrix.toEuclideanCLM (n := Basis N) (𝕜 := ℂ) (completion N)
  have hnorm :
      ‖inner ℂ (selectedVector N) (T (selectedVector N))‖ ≤
        ‖completion N‖ * (N + 1) := by
    calc
      _ ≤ ‖selectedVector N‖ * ‖T (selectedVector N)‖ := norm_inner_le_norm _ _
      _ ≤ ‖selectedVector N‖ * (‖T‖ * ‖selectedVector N‖) := by
        gcongr
        exact T.le_opNorm _
      _ = ‖completion N‖ * (N + 1) := by
        rw [mul_left_comm, ← pow_two, selectedVector_norm_sq]
        rfl
  have hre : -(inner ℂ (selectedVector N) (T (selectedVector N))).re ≤
      ‖inner ℂ (selectedVector N) (T (selectedVector N))‖ :=
    (neg_le_abs _).trans (Complex.abs_re_le_norm _)
  have hb := (selected_completion_re_bound N).trans (hre.trans hnorm)
  exact (mul_le_mul_iff_of_pos_right (by positivity : (0 : ℝ) < N + 1)).mp hb

end C113Physical
