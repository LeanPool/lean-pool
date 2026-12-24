/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryCloseGapDeterminant
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianFredholmControls
public import Mathlib.Analysis.Calculus.MeanValue

/-! # Airy close gap mean value -/

@[expose] public section

namespace PathLaws

open Matrix

/-- The two successive one-variable mean-value estimates in Dauvergne–Virág,
Proposition 5.4, bound a rectangular difference by the mixed derivative. -/
theorem close_gap_mixed_difference_bound {a c C : ℝ} {K K₁ K₁₂ : ℝ → ℝ → ℝ}
    (h₁ : ∀ u ∈ Set.Icc a c, ∀ v ∈ Set.Icc a c,
      HasDerivWithinAt (fun t => K t v) (K₁ u v) (Set.Icc a c) u)
    (h₁₂ : ∀ u ∈ Set.Icc a c, ∀ v ∈ Set.Icc a c,
      HasDerivWithinAt (fun t => K₁ u t) (K₁₂ u v) (Set.Icc a c) v)
    (hbound : ∀ u ∈ Set.Icc a c, ∀ v ∈ Set.Icc a c, |K₁₂ u v| ≤ C)
    {x y z w : ℝ} (hx : x ∈ Set.Icc a c) (hy : y ∈ Set.Icc a c)
    (hz : z ∈ Set.Icc a c) (hw : w ∈ Set.Icc a c) :
    |K x z - K x w - K y z + K y w| ≤ C * |x - y| * |z - w| := by
  -- Bound the difference of first partials in the second variable.
  have hpartial (u : ℝ) (hu : u ∈ Set.Icc a c) :
      |K₁ u z - K₁ u w| ≤ C * |z - w| := by
    simpa only [Real.norm_eq_abs] using
      (Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun v hv => h₁₂ u hu v hv) (fun v hv => by
          simpa only [Real.norm_eq_abs] using hbound u hu v hv)
        (convex_Icc a c) hw hz)
  -- Apply the first-variable estimate to the difference of the two sections.
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => K t z - K t w) (f' := fun t => K₁ t z - K₁ t w)
    (fun u hu => (h₁ u hu z hz).sub (h₁ u hu w hw))
    (fun u hu => by simpa only [Real.norm_eq_abs] using hpartial u hu)
    (convex_Icc a c) hy hx
  simp only [Real.norm_eq_abs] at h
  have he : K x z - K x w - (K y z - K y w) = K x z - K x w - K y z + K y w := by ring
  rw [he] at h
  calc
    _ ≤ C * |z - w| * |x - y| := h
    _ = _ := by ring

/-- The entries of the averaging and difference transform are bounded by `b`,
as in Dauvergne–Virág, Proposition 5.4. -/
theorem paired_close_gap_transformed_entries {n : ℕ} {a c b δ : ℝ}
    {K K₁ K₂ K₁₂ : ℝ → ℝ → ℝ} {x y : Fin n → ℝ}
    (hb : 0 < b) (hδ : 0 < δ)
    (hx : ∀ i, x i ∈ Set.Icc a c) (hy : ∀ i, y i ∈ Set.Icc a c)
    (hclose : ∀ i, |x i - y i| ≤ δ)
    (hK : ∀ u ∈ Set.Icc a c, ∀ v ∈ Set.Icc a c, |K u v| ≤ b)
    (h₁ : ∀ u ∈ Set.Icc a c, ∀ v ∈ Set.Icc a c,
      HasDerivWithinAt (fun t => K t v) (K₁ u v) (Set.Icc a c) u)
    (h₂ : ∀ u ∈ Set.Icc a c, ∀ v ∈ Set.Icc a c,
      HasDerivWithinAt (fun t => K u t) (K₂ u v) (Set.Icc a c) v)
    (h₁₂ : ∀ u ∈ Set.Icc a c, ∀ v ∈ Set.Icc a c,
      HasDerivWithinAt (fun t => K₁ u t) (K₁₂ u v) (Set.Icc a c) v)
    (hb₁ : ∀ u ∈ Set.Icc a c, ∀ v ∈ Set.Icc a c, |K₁ u v| ≤ b ^ 2)
    (hb₂ : ∀ u ∈ Set.Icc a c, ∀ v ∈ Set.Icc a c, |K₂ u v| ≤ b ^ 2)
    (hb₁₂ : ∀ u ∈ Set.Icc a c, ∀ v ∈ Set.Icc a c, |K₁₂ u v| ≤ b ^ 3) :
    ∀ p q, |(Matrix.blockDiagonal (fun _ : Fin n => closeGapTransform b δ) *
      pairedKernelMatrix x y K *
      (Matrix.blockDiagonal (fun _ : Fin n => closeGapTransform b δ))ᵀ) p q| ≤ b := by
  intro ⟨r, i⟩ ⟨s, j⟩
  -- Apply the one-variable mean-value estimate to each section.
  have hfirst (v : ℝ) (hv : v ∈ Set.Icc a c) :
      |K (x i) v - K (y i) v| ≤ b ^ 2 * δ := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u hu => h₁ u hu v hv)
      (fun u hu => by simpa only [Real.norm_eq_abs] using hb₁ u hu v hv)
      (convex_Icc a c) (hy i) (hx i)
    have h' : |K (x i) v - K (y i) v| ≤ b ^ 2 * |x i - y i| := by
      simpa only [Real.norm_eq_abs] using h
    exact h'.trans (mul_le_mul_of_nonneg_left (hclose i) (sq_nonneg b))
  have hsecond (u : ℝ) (hu : u ∈ Set.Icc a c) :
      |K u (x j) - K u (y j)| ≤ b ^ 2 * δ := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun v hv => h₂ u hu v hv)
      (fun v hv => by simpa only [Real.norm_eq_abs] using hb₂ u hu v hv)
      (convex_Icc a c) (hy j) (hx j)
    have h' : |K u (x j) - K u (y j)| ≤ b ^ 2 * |x j - y j| := by
      simpa only [Real.norm_eq_abs] using h
    exact h'.trans (mul_le_mul_of_nonneg_left (hclose j) (sq_nonneg b))
  -- Apply the mean-value estimate twice to the mixed difference.
  have hm := close_gap_mixed_difference_bound h₁ h₁₂ hb₁₂ (hx i) (hy i) (hx j) (hy j)
  have hm' : |K (x i) (x j) - K (x i) (y j) - K (y i) (x j) + K (y i) (y j)| ≤
      b^3 * δ^2 := by
    have hprod : |x i - y i| * |x j - y j| ≤ δ * δ :=
      mul_le_mul (hclose i) (hclose j) (abs_nonneg _) hδ.le
    calc
      _ ≤ b^3 * |x i - y i| * |x j - y j| := hm
      _ = b^3 * (|x i - y i| * |x j - y j|) := by ring
      _ ≤ b^3 * (δ * δ) := mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = _ := by ring
  -- Read the four transformed entries and use their respective scales.
  have hform := pairedKernelMatrix_entry_formulas x y K b δ i j
  dsimp only at hform
  have hv₁ := abs_le.mp (hK (x i) (hx i) (x j) (hx j))
  have hv₂ := abs_le.mp (hK (x i) (hx i) (y j) (hy j))
  have hv₃ := abs_le.mp (hK (y i) (hy i) (x j) (hx j))
  have hv₄ := abs_le.mp (hK (y i) (hy i) (y j) (hy j))
  have hh := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A r s) hform
  fin_cases r <;> fin_cases s <;>
    simp only [Matrix.submatrix_apply] at hh <;>
    rw [hh]
  · change |(K (x i) (x j) + K (x i) (y j) + K (y i) (x j) + K (y i) (y j)) / 4| ≤ b
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
    apply abs_le.mpr
    constructor <;> linarith
  · change |(K (x i) (x j) - K (x i) (y j) + K (y i) (x j) - K (y i) (y j)) / (2*b*δ)| ≤ b
    rw [abs_div, abs_of_pos (by positivity : 0 < 2*b*δ), div_le_iff₀ (by positivity : 0 < 2*b*δ)]
    apply abs_le.mpr
    have hA := abs_le.mp (hsecond (x i) (hx i))
    have hB := abs_le.mp (hsecond (y i) (hy i))
    constructor <;> nlinarith
  · change |(K (x i) (x j) + K (x i) (y j) - K (y i) (x j) - K (y i) (y j)) / (2*b*δ)| ≤ b
    rw [abs_div, abs_of_pos (by positivity : 0 < 2*b*δ), div_le_iff₀ (by positivity : 0 < 2*b*δ)]
    apply abs_le.mpr
    have hA := abs_le.mp (hfirst (x j) (hx j))
    have hB := abs_le.mp (hfirst (y j) (hy j))
    constructor <;> nlinarith
  · change |(K (x i) (x j) - K (x i) (y j) - K (y i) (x j) + K (y i) (y j)) / (b*δ)^2| ≤ b
    rw [abs_div, abs_of_pos (by positivity : 0 < (b*δ)^2), div_le_iff₀ (by positivity : 0 <
      (b*δ)^2)]
    apply abs_le.mpr
    have hA := abs_le.mp hm'
    constructor <;> nlinarith

/-- The determinant rescaling and the entrywise Hadamard inequality used in
Dauvergne–Virág, Proposition 5.4, via `paired_close_gap_det` and
`sq_det_le_pow_of_abs_entries_le`. -/
theorem paired_close_gap_det_bound_of_transformed_entries {n : ℕ} {b δ : ℝ}
    (hb : 0 < b) (hδ : 0 < δ)
    (M : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℝ)
    (hentry : ∀ i j, |(Matrix.blockDiagonal (fun _ : Fin n => closeGapTransform b δ) * M *
      (Matrix.blockDiagonal (fun _ : Fin n => closeGapTransform b δ))ᵀ) i j| ≤ b) :
    |M.det| ≤ (b * δ) ^ (2 * n) * (Real.sqrt (2 * n) * b) ^ (2 * n) := by
  let B := Matrix.blockDiagonal (fun _ : Fin n => closeGapTransform b δ)
  let T := B * M * Bᵀ
  let e : Fin (2 * n) ≃ Fin 2 × Fin n := finProdFinEquiv.symm
  -- Reindex the transformed matrix by the literal 2n-element index type.
  have ht : |T.det| ≤ (Real.sqrt (2 * n) * b) ^ (2 * n) := by
    have h := abs_det_le_of_separable_entries (T.submatrix e e) (fun _ => 1)
      (fun _ => zero_lt_one) hb.le (by intro i j; simpa [T, B] using hentry (e i) (e j))
    simpa [Matrix.det_submatrix_equiv_self] using h
  -- Restore the determinant scale of the averaging and difference transform.
  have hd := paired_close_gap_det hb hδ M
  change M.det = (b * δ) ^ (2 * n) * T.det at hd
  rw [hd, abs_mul, abs_of_nonneg (pow_nonneg (mul_pos hb hδ).le _)]
  exact mul_le_mul_of_nonneg_left ht (pow_nonneg (mul_pos hb hδ).le _)

/-- The pointwise determinant estimate in Dauvergne–Virág, Proposition 5.4. -/
theorem paired_close_gap_kernel_det_bound {n : ℕ} {a c b δ : ℝ}
    {K K₁ K₂ K₁₂ : ℝ → ℝ → ℝ} {x y : Fin n → ℝ}
    (hb : 0 < b) (hδ : 0 < δ)
    (hx : ∀ i, x i ∈ Set.Icc a c) (hy : ∀ i, y i ∈ Set.Icc a c)
    (hclose : ∀ i, |x i - y i| ≤ δ)
    (hK : ∀ u ∈ Set.Icc a c, ∀ v ∈ Set.Icc a c, |K u v| ≤ b)
    (h₁ : ∀ u ∈ Set.Icc a c, ∀ v ∈ Set.Icc a c,
      HasDerivWithinAt (fun t => K t v) (K₁ u v) (Set.Icc a c) u)
    (h₂ : ∀ u ∈ Set.Icc a c, ∀ v ∈ Set.Icc a c,
      HasDerivWithinAt (fun t => K u t) (K₂ u v) (Set.Icc a c) v)
    (h₁₂ : ∀ u ∈ Set.Icc a c, ∀ v ∈ Set.Icc a c,
      HasDerivWithinAt (fun t => K₁ u t) (K₁₂ u v) (Set.Icc a c) v)
    (hb₁ : ∀ u ∈ Set.Icc a c, ∀ v ∈ Set.Icc a c, |K₁ u v| ≤ b ^ 2)
    (hb₂ : ∀ u ∈ Set.Icc a c, ∀ v ∈ Set.Icc a c, |K₂ u v| ≤ b ^ 2)
    (hb₁₂ : ∀ u ∈ Set.Icc a c, ∀ v ∈ Set.Icc a c, |K₁₂ u v| ≤ b ^ 3) :
    |(pairedKernelMatrix x y K).det| ≤
      (b * δ) ^ (2 * n) * (Real.sqrt (2 * n) * b) ^ (2 * n) := by
  -- The mean-value bounds control every entry of the transformed kernel matrix.
  have hentry := paired_close_gap_transformed_entries hb hδ hx hy hclose hK h₁ h₂ h₁₂
    hb₁ hb₂ hb₁₂
  -- Reindex the matrix and restore the determinant scale.
  exact paired_close_gap_det_bound_of_transformed_entries hb hδ _ hentry
end PathLaws
