/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

/- Modified by Lean Pool contributors when importing this project. -/

/- Ported from PaperLib, release v4.36.0.
https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Probability/Malliavin/ClarkOconeStein/ClarkOcone.lean
-/

public import LeanPool.GaussianFourthMoment.ClarkOconeSteinBasic

import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Prefix projections along one coordinate

This file studies the conditional expectation `coordPrefixProj` as a function of its last coordinate
and writes a function minus its mean as the sum of the increments `coordMartingaleInc`.

## Main declarations

* `ProbabilityTheory.integral_coordPrefixProj_succ_update`: integrating `coordPrefixProj (k + 1) H`
  over the `k`-th coordinate gives `coordPrefixProj k H`.
* `ProbabilityTheory.hasDerivAt_coordPrefixProj_succ_update`,
  `ProbabilityTheory.contDiff_one_coordPrefixProj_succ_update`: derivative and `C¹` regularity in
  the `k`-th coordinate.
* `ProbabilityTheory.hasPolynomialGrowth_comp_update`,
  `ProbabilityTheory.memLp_two_gaussianReal_of_cont_poly`,
  `ProbabilityTheory.integrable_gaussianReal_of_cont_poly`: growth of the restriction to one
  coordinate, and integrability on `ℝ`.
* `ProbabilityTheory.sum_coordMartingaleInc_eq_sub_integral`: the sum of the increments.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Polynomial Set
open scoped ContDiff ENNReal NNReal Topology

namespace ProbabilityTheory

local notation "γ^[" ι "]" => (Measure.pi fun _ : ι ↦ gaussianReal (0 : ℝ) (1 : ℝ≥0))

section ClarkOcone

private lemma coordPrefixSplice_succ_update {d : ℕ} (k : Fin d) (x w : Fin d → ℝ) (z : ℝ) :
    coordPrefixSplice ((k : ℕ) + 1) (Function.update x k z) w =
      Function.update (coordPrefixSplice k x w) k z := by
  ext j
  by_cases hjk : j = k
  · subst hjk; simp
  · by_cases hlt : (j : ℕ) < (k : ℕ)
    · have hlt1 : (j : ℕ) < (k : ℕ) + 1 := Nat.lt_succ_of_lt hlt
      simp [hlt, hlt1, hjk]
    · have hnlt1 : ¬ (j : ℕ) < (k : ℕ) + 1 := by
        have hne : (j : ℕ) ≠ (k : ℕ) := Fin.val_ne_of_ne hjk
        omega
      simp [hlt, hnlt1, hjk]

/-- Integrating `coordPrefixProj (k + 1) H` over the `k`-th coordinate against `N(0, 1)`
recovers `coordPrefixProj k H`. -/
lemma integral_coordPrefixProj_succ_update {d : ℕ} (k : Fin d) {H : (Fin d → ℝ) → ℝ}
    (hH : ∀ x, Integrable (fun w ↦ H (coordPrefixSplice k x w)) γ^[Fin d]) (x : Fin d → ℝ) :
    ∫ z, coordPrefixProj ((k : ℕ) + 1) H (Function.update x k z) ∂(gaussianReal 0 1) =
      coordPrefixProj k H x := by
  let g : (Fin d → ℝ) → ℝ := fun w ↦ H (coordPrefixSplice k x w)
  have hg : Integrable g γ^[Fin d] := hH x
  have hup_eq : ∀ w z, H (coordPrefixSplice ((k : ℕ) + 1) (Function.update x k z) w) =
      g (Function.update w k z) := fun w z ↦ by
    rw [coordPrefixSplice_succ_update]; congr 1; ext j
    by_cases hjk : j = k
    · subst hjk; simp
    · by_cases hlt : (j : ℕ) < (k : ℕ) <;> simp [hjk, hlt]
  have hmp := TauCeti.measurePreserving_update_prod_pi
    (fun _ : Fin d ↦ gaussianReal (0 : ℝ) (1 : ℝ≥0)) k
  have hprod_int : Integrable (fun q : (Fin d → ℝ) × ℝ ↦ g (Function.update q.1 k q.2))
      (γ^[Fin d].prod (gaussianReal 0 1)) := hmp.integrable_comp_of_integrable hg
  simp_rw [coordPrefixProj_apply, hup_eq]
  rw [← integral_prod_symm _ hprod_int, integral_prod _ hprod_int]
  exact TauCeti.integral_integral_update_pi (fun _ : Fin d ↦ gaussianReal 0 1) k hg

/-- Differentiation under the integral sign for `z ↦ coordPrefixProj (k + 1) H (update x k z)`. -/
lemma hasDerivAt_coordPrefixProj_succ_update {d : ℕ} (k : Fin d) {H : (Fin d → ℝ) → ℝ}
    (hH_diff : ContDiff ℝ 1 H) (hH_poly : HasPolynomialGrowth H)
    (hdH_poly : HasPolynomialGrowth (coordPartial k H)) (x : Fin d → ℝ) (z₀ : ℝ) :
    HasDerivAt (fun z ↦ coordPrefixProj ((k : ℕ) + 1) H (Function.update x k z))
      (coordPrefixProj ((k : ℕ) + 1) (coordPartial k H) (Function.update x k z₀)) z₀ := by
  rcases (hasPolynomialGrowth_real_iff (coordPartial k H)).mp hdH_poly with ⟨C, m, hC, hb⟩
  let A : ℝ := ‖x‖ + |z₀| + 1
  have hA0 : 0 ≤ A := by dsimp [A]; positivity
  let bound : (Fin d → ℝ) → ℝ := fun w ↦ C * (1 + 2 ^ (m - 1) * (A ^ m + ‖w‖ ^ m))
  have hint_w : Integrable (fun w : Fin d → ℝ ↦ ‖w‖ ^ m) γ^[Fin d] :=
    integrable_pi_gaussianReal_of_hasPolynomialGrowth (continuous_norm.pow m)
      ⟨1, m, zero_le_one, fun w ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg w) m)]; linarith⟩
  have hbound_int : Integrable bound γ^[Fin d] :=
    ((integrable_const _).add
      (((integrable_const (A ^ m)).add hint_w).const_mul (2 ^ (m - 1)))).const_mul C
  have hd_eq : ∀ z w, coordPartial k H (coordPrefixSplice ((k : ℕ) + 1) (Function.update x k z) w) =
      coordPartial k H (Function.update (coordPrefixSplice k x w) k z) := fun z w ↦ by
    rw [coordPrefixSplice_succ_update]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z w ↦ H (Function.update (coordPrefixSplice k x w) k z))
    (F' := fun z w ↦ coordPartial k H (Function.update (coordPrefixSplice k x w) k z))
    (s := Metric.ball z₀ 1) (Metric.ball_mem_nhds z₀ zero_lt_one) ?_ ?_ ?_ ?_ hbound_int ?_).2
    |>.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
      simp_rw [coordPrefixProj_apply, coordPrefixSplice_succ_update])
    |>.congr_deriv (by simp_rw [coordPrefixProj_apply, hd_eq])
  · exact Eventually.of_forall fun z ↦
      (integrable_coordPrefixSplice_of_cont_poly ((k : ℕ) + 1) hH_diff.continuous hH_poly
        (Function.update x k z)).congr (Eventually.of_forall fun w ↦
          congrArg H (coordPrefixSplice_succ_update k x w z)) |>.aestronglyMeasurable
  · exact (integrable_coordPrefixSplice_of_cont_poly ((k : ℕ) + 1) hH_diff.continuous hH_poly
      (Function.update x k z₀)).congr (Eventually.of_forall fun w ↦
        congrArg H (coordPrefixSplice_succ_update k x w z₀))
  · exact (integrable_coordPrefixSplice_of_cont_poly ((k : ℕ) + 1)
      (by
        have hcp : coordPartial k H = fun y ↦ fderiv ℝ H y (Pi.single k 1) :=
          funext fun _ ↦ (hH_diff.differentiable one_ne_zero).differentiableAt.lineDeriv_eq_fderiv
        rw [hcp]; exact (hH_diff.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      hdH_poly (Function.update x k z₀)).congr (Eventually.of_forall fun w ↦
        congrArg (coordPartial k H) (coordPrefixSplice_succ_update k x w z₀))
      |>.aestronglyMeasurable
  · refine ae_of_all _ fun w z hz ↦ ?_
    have hz_lt : |z - z₀| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hz
    have hnorm_v : ‖Function.update (coordPrefixSplice k x w) k z‖ ≤ A + ‖w‖ := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro j
      by_cases hjk : j = k
      · subst hjk; simp only [Function.update_self, Real.norm_eq_abs]
        have : |z| ≤ |z₀| + 1 := by linarith [abs_sub_abs_le_abs_sub z z₀]
        dsimp [A]; linarith [norm_nonneg x, norm_nonneg w]
      · simp only [Function.update_of_ne hjk]
        by_cases hlt : (j : ℕ) < (k : ℕ)
        · simpa [hlt] using (norm_le_pi_norm x j).trans
            (by dsimp [A]; linarith [abs_nonneg z₀, norm_nonneg w])
        · simpa [hlt] using (norm_le_pi_norm w j).trans
            (by dsimp [A]; linarith [norm_nonneg x, abs_nonneg z₀])
    have hpow := (pow_le_pow_left₀ (norm_nonneg _) hnorm_v m).trans
      (add_pow_le hA0 (norm_nonneg w) m)
    rw [Real.norm_eq_abs]
    exact (hb _).trans (mul_le_mul_of_nonneg_left (by linarith) hC)
  · refine ae_of_all _ fun w z _ ↦ ?_
    have hd := (hH_diff.differentiable one_ne_zero).comp
      (differentiable_update_coord (coordPrefixSplice k x w) k) z
    refine hd.hasDerivAt.congr_deriv ?_
    have hcp := coordPartial_eq_deriv_update k H (Function.update (coordPrefixSplice k x w) k z)
    simp only [Function.update_self, Function.update_idem] at hcp
    exact hcp.symm

/-- Restricting a polynomial-growth function on `Fin d → ℝ` to a single coordinate slice
`z ↦ G (Function.update x k z)` preserves polynomial growth. -/
lemma hasPolynomialGrowth_comp_update {d : ℕ} (k : Fin d) {G : (Fin d → ℝ) → ℝ}
    (hG : HasPolynomialGrowth G) (x : Fin d → ℝ) :
    HasPolynomialGrowth (fun z : ℝ ↦ G (Function.update x k z)) := by
  rcases (hasPolynomialGrowth_real_iff G).mp hG with ⟨C, m, hC, hb⟩
  rw [hasPolynomialGrowth_real_iff]
  refine ⟨C * (1 + 2 ^ (m - 1) * (‖x‖ ^ m + 1)), m, by positivity, fun z ↦ ?_⟩
  have hnv : ‖Function.update x k z‖ ≤ ‖x‖ + |z| := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro j
    by_cases hjk : j = k
    · subst hjk; simp [norm_nonneg x]
    · simpa [hjk] using (norm_le_pi_norm x j).trans (by linarith [abs_nonneg z])
  have hpow := (pow_le_pow_left₀ (norm_nonneg _) hnv m).trans
    (add_pow_le (norm_nonneg x) (abs_nonneg z) m)
  rw [Real.norm_eq_abs]
  calc |G (Function.update x k z)|
      ≤ C * (1 + ‖Function.update x k z‖ ^ m) := hb _
    _ ≤ C * (1 + 2 ^ (m - 1) * (‖x‖ ^ m + |z| ^ m)) := mul_le_mul_of_nonneg_left (by linarith) hC
    _ ≤ C * (1 + 2 ^ (m - 1) * (‖x‖ ^ m + 1)) * (1 + |z| ^ m) := by
        have : 0 ≤ (2 : ℝ) ^ (m - 1) * ‖x‖ ^ m * |z| ^ m := by positivity
        have : 0 ≤ |z| ^ m := pow_nonneg (abs_nonneg z) m
        have : 0 ≤ (2 : ℝ) ^ (m - 1) := by positivity
        nlinarith

/-- Every continuous real function of polynomial growth belongs to `L²(N(0, 1))`. -/
lemma memLp_two_gaussianReal_of_cont_poly {q : ℝ → ℝ}
    (hqc : Continuous q) (hqp : HasPolynomialGrowth q) :
    MemLp q 2 (gaussianReal 0 1) := by
  have hmp := measurePreserving_eval (fun _ : Fin 1 ↦ gaussianReal (0 : ℝ) (1 : ℝ≥0)) (0 : Fin 1)
  have hcomp : MemLp (fun v : Fin 1 → ℝ ↦ q (v 0)) 2 γ^[Fin 1] := by
    rcases (hasPolynomialGrowth_real_iff q).mp hqp with ⟨C, m, hC, hb⟩
    refine memLp_two_pi_gaussianReal_of_hasPolynomialGrowth (hqc.comp (continuous_apply 0))
      ⟨C, m, hC, fun v ↦ ?_⟩
    rw [Real.norm_eq_abs]
    exact (hb (v 0)).trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm v 0) m) 1) hC)
  have hmap : MemLp q 2 (γ^[Fin 1].map (Function.eval (0 : Fin 1))) :=
    (memLp_map_measure_iff hqc.aestronglyMeasurable
      (measurable_pi_apply (0 : Fin 1)).aemeasurable).mpr hcomp
  rwa [hmp.map_eq] at hmap

/-- Every continuous real function of polynomial growth is integrable under `N(0, 1)`. -/
lemma integrable_gaussianReal_of_cont_poly {q : ℝ → ℝ}
    (hqc : Continuous q) (hqp : HasPolynomialGrowth q) :
    Integrable q (gaussianReal 0 1) :=
  (memLp_two_gaussianReal_of_cont_poly hqc hqp).integrable one_le_two

/-- For an admissible observable `F`, the single-coordinate slice
`z ↦ coordPrefixProj (k + 1) F (Function.update x k z)` is `C¹`. -/
lemma contDiff_one_coordPrefixProj_succ_update {d : ℕ} (k : Fin d) {F : (Fin d → ℝ) → ℝ}
    (hF : IsAdmissibleObservable F) (x : Fin d → ℝ) :
    ContDiff ℝ 1 (fun z ↦ coordPrefixProj ((k : ℕ) + 1) F (Function.update x k z)) := by
  have hd1 := fun z ↦ hasDerivAt_coordPrefixProj_succ_update k
    (hF.contDiff.of_le (by simp)) hF.hasPolynomialGrowth
    (hF.coordPartial_contDiff_and_poly k).2.1 x z
  have hd2 : Differentiable ℝ (fun z ↦
      coordPrefixProj ((k : ℕ) + 1) (coordPartial k F) (Function.update x k z)) := fun z ↦
    (hasDerivAt_coordPrefixProj_succ_update k
      ((hF.coordPartial_contDiff_and_poly k).1.of_le (by simp))
      (hF.coordPartial_contDiff_and_poly k).2.1
      (hF.coordPartial_contDiff_and_poly k).2.2.2 x z).differentiableAt
  rw [contDiff_one_iff_deriv]
  refine ⟨fun z ↦ (hd1 z).differentiableAt, ?_⟩
  rw [show deriv (fun z ↦ coordPrefixProj ((k : ℕ) + 1) F (Function.update x k z)) =
      fun z ↦ coordPrefixProj ((k : ℕ) + 1) (coordPartial k F) (Function.update x k z) from
    funext fun z ↦ (hd1 z).deriv]
  exact hd2.continuous

/-- Telescoping martingale decomposition `F(x) - ∫ F dγ^d = ∑ k : Fin d, (Δ_k F)(x)`. -/
theorem sum_coordMartingaleInc_eq_sub_integral {d : ℕ} (F : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    F x - ∫ y, F y ∂γ^[Fin d] = ∑ k : Fin d, coordMartingaleInc k F x := by
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ coordMartingaleInc k F x) d]
  simp_rw [coordMartingaleInc_apply]
  rw [Finset.sum_range_sub (fun k ↦ coordPrefixProj k F x) d, coordPrefixProj_self,
    coordPrefixProj_zero]

end ClarkOcone

end ProbabilityTheory
