/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.DiscreteSeries.Haar.CompactDualMeasure

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Haar measure of U(J) in Cayley coordinates, volume of U(n), polynomial volume growth
(known result; see Lib.DiscreteSeries.Haar.RegularRepL2).

This file: Splitting a skew matrix into one column and block; Jacobian of column chart. -/

@[expose] public section

namespace GRH

open Haar Matrix MeasureTheory Complex Fintype Module LinearMap Norms.L2Operator MatMul
variable {n} [Fintype n] (k₀ : n)


omit [Fintype n] in
@[scoped simp] lemma Haar.val_ne_and_ne_val (i : Subtype (· ≠ k₀)) : i ≠ k₀ ∧ k₀ ≠ i := by lia

/-- A volume-preserving real linear homeomorphism onto real n×n matrices, inverse to y ↦
((y_{k₀k₀}, column k₀ of `skewOfReal` y without its diagonal entry), block of y off k₀). -/
noncomputable def skewColumnEquiv :
    ((ℝ × (Subtype (· ≠ k₀) → ℂ)) × Matrix (Subtype (· ≠ k₀)) (Subtype (· ≠ k₀)) ℝ) ≃L[ℝ]
      Matrix n n ℝ := by
  classical
  let splitColumn : Matrix n n ℝ →ₗ[ℝ]
      (ℝ × (Subtype (· ≠ k₀) → ℂ)) × Matrix (Subtype (· ≠ k₀)) (Subtype (· ≠ k₀)) ℝ :=
    ⟨⟨fun y ↦ ((y k₀ k₀, (fun i : Subtype (· ≠ k₀) ↦ skewOfReal y i.val k₀)),
      y.toBlock (· ≠ k₀) (· ≠ k₀)), by aesop⟩, by aesop⟩
  letI : (volume : Measure (ℝ × (Subtype (· ≠ k₀) → ℂ))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  letI : BorelSpace (ℝ × (Subtype (· ≠ k₀) → ℂ)) := Prod.borelSpace
  letI :
      HasGaussianIntegral (V := Subtype (· ≠ k₀) → ℂ) (1 * card (Subtype (· ≠ k₀)))
        (fun x ↦ ∑ i, ‖x i‖ ^ 2) :=
    HasGaussianIntegral.pi (V := ℂ) (q := (‖·‖ ^ 2)) (a := 1) (ι := Subtype (· ≠ k₀))
  letI :
      HasGaussianIntegral (V := Matrix (Subtype (· ≠ k₀)) (Subtype (· ≠ k₀)) ℝ)
        (1 / 2 * card (Subtype (· ≠ k₀)) * card (Subtype (· ≠ k₀)))
        (fun x ↦ ∑ i, ∑ j, x i j ^ 2) := inferInstance
  let count := card (Subtype (· ≠ k₀))
  let columnForm (x : ℝ × (Subtype (· ≠ k₀) → ℂ)) : ℝ := x.1 ^ 2 + ∑ i, ‖x.2 i‖ ^ 2
  let blockForm (x : Matrix (Subtype (· ≠ k₀)) (Subtype (· ≠ k₀)) ℝ) : ℝ :=
    ∑ i, ∑ j, x i j ^ 2
  letI : HasGaussianIntegral (1 / 2 + 1 * count) columnForm :=
    GRH.instHasGaussianIntegralProdHAddRealFstSnd (q := fun x : ℝ ↦ x ^ 2)
      (q' := fun x : Subtype (· ≠ k₀) → ℂ ↦ ∑ i, ‖x i‖ ^ 2)
  letI : HasGaussianIntegral ((1 / 2 + 1 * count) + 1 / 2 * count * count)
      (fun x : (ℝ × (Subtype (· ≠ k₀) → ℂ)) ×
          Matrix (Subtype (· ≠ k₀)) (Subtype (· ≠ k₀)) ℝ ↦ columnForm x.1 + blockForm x.2) :=
    GRH.instHasGaussianIntegralProdHAddRealFstSnd (q := columnForm) (q' := blockForm)
  exact (HasGaussianIntegral.exists_measurePreserving_equiv
    splitColumn
    (by
      simp [splitColumn, columnForm, blockForm, add_assoc, skewOfReal,
        sum_eq_add_sum_subtype_ne _ k₀, ← Finset.sum_add_distrib, RCLike.norm_sq_eq_def]
      grind)
    (by
      simp only [finrank_matrix, ne_eq, finrank_prod, finrank_self, finrank_pi_fintype,
        finrank_real_of_complex, mul_one, Finset.sum_const, Finset.card_univ, card_subtype_compl,
        card_unique, smul_eq_mul]
      zify [@card_pos _ _ ⟨k₀⟩]
      lia)).choose.toContinuousLinearEquiv

@[simp] lemma skewColumnEquiv_spec : MeasurePreserving (skewColumnEquiv k₀) ∧ ∀ y, (skewColumnEquiv
  k₀).symm y = ((y k₀ k₀, (skewOfReal y ·.val k₀)), y.toBlock _ _) := by
  simp [skewColumnEquiv]; grind

@[simp] lemma skewOfReal_skewColumnEquiv : ∀ p, letI S := skewOfReal (skewColumnEquiv k₀ p)
  S k₀ k₀ = p.1.1 * I ∧ ∀ i, S i.val k₀ = p.1.2 i ∧ S k₀ i = -star (p.1.2 i) ∧ ∀ j, S i j.val =
    skewOfReal p.2 i j := by simp [↓reindex_equiv
  (skewColumnEquiv _).symm, -skewColumnEquiv_spec]; simp [skewOfReal]; grind

/-- For J = 1, the map sending θ to the k₀-th column of the Cayley chart at the point
`skewColumnEquiv` k₀ (θ, 0), whose coordinate submatrix off k₀ vanishes, is injective. -/
lemma cayleyChart_col_injective :
  (fun θ ↦ (cayleyChart 1 (skewColumnEquiv k₀ (θ, 0))).val.val.col k₀).Injective := by
  classical
  let S (θ : ℝ × (Subtype (· ≠ k₀) → ℂ)) := skewOfReal (skewColumnEquiv k₀ (θ, 0))
  let D (θ : ℝ × (Subtype (· ≠ k₀) → ℂ)) := cayleyDenom 1 (skewColumnEquiv k₀ (θ, 0))
  let column θ := (D θ)⁻¹.col k₀
  have equation θ i : column θ i - 2⁻¹ * (S θ * (D θ)⁻¹) i k₀ = (1 : Matrix n n ℂ) i k₀ := by
    have entries := congrFun₂
      (mul_nonsing_inv (D θ) (det_cayleyDenom_one_ne_zero (skewColumnEquiv k₀ (θ, 0))).isUnit) i k₀
    simpa [D, column, S, cayleyDenom, sub_mul, smul_mul_assoc] using entries
  have offDiagonal θ (i : Subtype (· ≠ k₀)) : column θ i = 2⁻¹ * (θ.2 i * column θ k₀) := by
    have entries := (skewOfReal_skewColumnEquiv k₀ (θ, 0)).2 i
    have product : (S θ * (D θ)⁻¹) i k₀ = θ.2 i * column θ k₀ := by
      rw [Matrix.mul_apply, sum_eq_add_sum_subtype_ne _ k₀]
      simp [S, column, entries.1, entries.2.2]
    simpa [product, i.property, sub_eq_zero] using equation θ i
  have nonzero θ : column θ k₀ ≠ 0 := by
    intro zero
    have allZero i : column θ i = 0 := by
      by_cases equal : i = k₀
      · simpa [equal] using zero
      · simpa [zero] using offDiagonal θ ⟨i, equal⟩
    have product : (S θ * (D θ)⁻¹) k₀ k₀ = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      change S θ k₀ i * column θ i = 0
      rw [allZero, mul_zero]
    simpa [product, zero] using equation θ k₀
  intro θ φ equal
  have same i : column θ i = column φ i := by
    have entry := congrFun equal i
    simp only [val_cayleyChart_coe, Matrix.col_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul] at entry
    change 2 * column θ i - (1 : Matrix n n ℂ) i k₀ =
      2 * column φ i - (1 : Matrix n n ℂ) i k₀ at entry
    exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) (sub_left_injective entry)
  have offSame (i : Subtype (· ≠ k₀)) : θ.2 i = φ.2 i := by
    have equality := (offDiagonal θ i).symm.trans ((same i).trans (offDiagonal φ i))
    rw [← same k₀] at equality
    exact mul_right_cancel₀ (nonzero θ)
      (mul_left_cancel₀ (inv_ne_zero (by norm_num : (2 : ℂ) ≠ 0)) equality)
  apply Prod.ext
  · have entry θ : (S θ * (D θ)⁻¹) k₀ k₀ =
        θ.1 * I * column θ k₀ + ∑ i : Subtype (· ≠ k₀), -star (θ.2 i) * column θ i := by
      rw [Matrix.mul_apply, sum_eq_add_sum_subtype_ne _ k₀]
      have entries := skewOfReal_skewColumnEquiv k₀ (θ, 0)
      simp [S, column, entries.1, fun i ↦ (entries.2 i).2.1]
    have equality : (S θ * (D θ)⁻¹) k₀ k₀ = (S φ * (D φ)⁻¹) k₀ k₀ := by
      apply mul_left_cancel₀ (inv_ne_zero (by norm_num : (2 : ℂ) ≠ 0))
      have θEquation := equation θ k₀
      rw [same k₀] at θEquation
      exact sub_right_injective (θEquation.trans (equation φ k₀).symm)
    rw [entry, entry, ← same k₀] at equality
    simp only [← offSame, ← same] at equality
    exact ofReal_injective (mul_right_cancel₀ I_ne_zero
      (mul_right_cancel₀ (nonzero θ) (add_right_cancel equality)))
  · exact funext offSame

/-- For the family θ ↦ Cayley chart of U(n) at `skewColumnEquiv` k₀ (θ,0), the form g⁻¹dg read in
the column coordinates has absolute determinant the Cayley weight `cayleyDensity` (J = 1) at that
point. -/
lemma abs_det_logDerivU_col_eq_cayleyDensity θ :
    |(fst .. ∘ₗ (skewColumnEquiv _).symm.toLinearEquiv.toLinearMap ∘ₗ
  skewCoords ∘ₗ logDerivU (cayleyChart 1) (skewColumnEquiv k₀ (θ, 0)) ∘ₗ
  (skewColumnEquiv k₀).toLinearEquiv.toLinearMap ∘ₗ inl ..).det| =
  cayleyDensity 1 (skewColumnEquiv _ (θ, 0)) := by
  have h := abs_det_skew_congruence (skewColumnEquiv k₀).toLinearEquiv.symm ?D
    (coprod ?L ((skewColumnEquiv _).toLinearEquiv.toLinearMap ∘ₗ inr ..))
  · rw [← LinearMap.det_conj _ (.prodComm ..), det_eq_mul_of_block_triangular id _ (id.ext _),
      det_eq_mul_of_block_triangular
        (fst .. ∘ₗ (skewColumnEquiv _).symm.toLinearEquiv.toLinearMap ∘ₗ ?L) _ (id.ext _)] at h
    all_goals first
      | simpa [cayleyDensity, pow_mul] using eq_inv_of_mul_eq_one_right (h.symm.trans (by simp))
      | repeat simp [conjTranspose_nonsing_inv, Prod.mk_zero_zero, logDerivU_cayleyChart,
            -skewColumnEquiv_spec]
    simp [entrywise, skewCoords, cayleyDenom, sum_eq_add_sum_subtype_ne _ k₀]
    simp [skewOfReal]
    grind

end GRH
