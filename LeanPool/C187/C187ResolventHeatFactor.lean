/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187CompactResolventHeat

/-! At positive time the exact compact-resolvent heat takes values in the form graph. -/

@[expose] public section

open Module.End
open scoped ENNReal InnerProductSpace NNReal lp

namespace C187.PassB

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem norm_heat_div_eigenvalue_le (s : ℝ) {t : ℝ≥0} (ht : 0 < (t : ℝ)) (r : ℝ) :
    ‖r⁻¹ * resolventHeatWeight s t r‖ ≤ Real.exp ((t : ℝ) * s) / (t : ℝ) := by
  by_cases hr : 0 < r
  · rw [Real.norm_eq_abs, abs_of_nonneg]
    · rw [resolventHeatWeight, ite_eq_left hr]
      have hSplit : -((t : ℝ) * (r⁻¹ - s)) = (t : ℝ) * s + -((t : ℝ) * r⁻¹) := by ring
      rw [hSplit, Real.exp_add, le_div_iff₀ ht]
      have h := Real.mul_exp_neg_le_exp_neg_one ((t : ℝ) * r⁻¹)
      have hOne : Real.exp (-1 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      calc
        _ = Real.exp ((t : ℝ) * s) * (((t : ℝ) * r⁻¹) * Real.exp (-((t : ℝ) * r⁻¹))) := by ring
        _ ≤ Real.exp ((t : ℝ) * s) * 1 := mul_le_mul_of_nonneg_left (h.trans hOne)
            (Real.exp_pos _).le
        _ = _ := mul_one _
    · exact mul_nonneg (inv_nonneg.mpr hr.le) (by
        rw [resolventHeatWeight, ite_eq_left hr]
        positivity)
  · rw [resolventHeatWeight, ite_eq_right hr, mul_zero, norm_zero]
    positivity

/-- Positive-time heat factors through the actual compact resolvent. The second factor
has multiplier `r⁻¹ exp(-t (r⁻¹ - s))` on positive resolvent eigenspaces. -/
theorem exists_compactResolventHeat_factor (R : H →L[ℝ] H)
    (hc : IsCompactOperator R) (hs : R.IsSymmetric) (s : ℝ) (t : ℝ≥0) (ht : 0 < (t : ℝ)) :
    ∃ D : H →L[ℝ] H, R.comp D = compactResolventHeat R hc hs s t := by
  let hsum := compactResolvent_isHilbertSum R hc hs
  let e := hsum.linearIsometryEquiv
  let a (r : ℝ) := r⁻¹ * resolventHeatWeight s t r
  let C := Real.exp ((t : ℝ) * s) / (t : ℝ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have ha (r : ℝ) := norm_heat_div_eigenvalue_le s ht r
  let L := lp (fun r : ℝ => resolventEigenspace R r) 2
  let diag : L →ₗ[ℝ] L := {
    toFun x := ⟨fun r => a r • x r, by
      refine ((lp.memℓp x).norm.const_smul C).mono fun r => ?_
      exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_right (ha r) (norm_nonneg _))⟩
    map_add' x y := lp.ext (funext fun r => smul_add _ _ _)
    map_smul' c x := lp.ext (funext fun r => by
      change a r • (c • x r) = c • (a r • x r)
      exact smul_comm _ _ _) }
  let d := diag.mkContinuous C (fun x => by
    have hScaled : ‖diag x‖ ≤ ‖C • x‖ := by
      refine lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0) (fun r => ?_)
      change ‖a r • x r‖ ≤ ‖C • x r‖
      rw [norm_smul, norm_smul]
      simpa only [Real.norm_eq_abs, abs_of_nonneg hC] using
        mul_le_mul_of_nonneg_right (ha r) (norm_nonneg (x r))
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hC] using hScaled)
  let D := e.symm.toLinearIsometry.toContinuousLinearMap.comp
    (d.comp e.toLinearIsometry.toContinuousLinearMap)
  refine ⟨D, ContinuousLinearMap.ext fun x => ?_⟩
  have hSum := hsum.hasSum_linearIsometryEquiv_symm (d (e x))
  change HasSum (fun r : ℝ => ((d (e x) r : resolventEigenspace R r) : H)) (D x) at hSum
  have hMapped := hSum.map R.toLinearMap.toAddMonoidHom R.continuous
  let heat := compactResolventHeat R hc hs s t
  have hSumX := hsum.hasSum_linearIsometryEquiv_symm (e x)
  rw [show hsum.linearIsometryEquiv.symm (e x) = x from e.symm_apply_apply x] at hSumX
  have hHeat := hSumX.map heat.toLinearMap.toAddMonoidHom heat.continuous
  refine (hMapped.congr_fun (fun r => ?_)).unique hHeat
  have hEig : R (d (e x) r : H) = r • (d (e x) r : H) := mem_eigenspace_iff.mp (d (e x) r).property
  have hEigX : R (e x r : H) = r • (e x r : H) := mem_eigenspace_iff.mp (e x r).property
  symm
  change R (d (e x) r : H) = heat (e x r : H)
  rw [hEig, compactResolventHeat_apply_eigenvector R hc hs s t hEigX]
  change r • (a r • (e x r : H)) = resolventHeatWeight s t r • (e x r : H)
  rw [smul_smul]
  suffices h : r * a r = resolventHeatWeight s t r by rw [h]
  change r * (r⁻¹ * resolventHeatWeight s t r) = resolventHeatWeight s t r
  by_cases hr : 0 < r
  · rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  · simp [resolventHeatWeight, hr]

/-- If the resolvent comes from the inclusion of a form graph, so does every
positive-time heat map. This permits bounded transposition to the form dual. -/
theorem exists_compactResolventHeat_graph_lift {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (J : F →L[ℝ] H) (L : H →L[ℝ] F)
    (hc : IsCompactOperator (J.comp L)) (hs : (J.comp L).IsSymmetric)
    (s : ℝ) (t : ℝ≥0) (ht : 0 < (t : ℝ)) :
    ∃ lift : H →L[ℝ] F, J.comp lift = compactResolventHeat (J.comp L) hc hs s t := by
  obtain ⟨D, hD⟩ := exists_compactResolventHeat_factor (J.comp L) hc hs s t ht
  exact ⟨L.comp D, hD⟩

end C187.PassB
