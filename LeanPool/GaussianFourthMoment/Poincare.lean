/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

/- Modified by Lean Pool contributors when importing this project. -/

/- Ported from PaperLib, release v4.36.0.
https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Probability/Malliavin/ClarkOconeStein/Poincare.lean
-/

public import LeanPool.GaussianFourthMoment.ClarkOconeSteinBasic

import LeanPool.GaussianFourthMoment.ClarkOcone
import LeanPool.GaussianFourthMoment.HermiteSobolev
import LeanPool.GaussianFourthMoment.SkorokhodChainRule
import LeanPool.GaussianFourthMoment.SpectralOU
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# The Poincaré inequality for a product of standard Gaussian measures

On `Fin d → ℝ` with the product of standard Gaussian measures, this file proves that the increments
`coordMartingaleInc` are orthogonal, that the variance is the sum of their second moments, and that
it is at most the sum of the second moments of the partial derivatives.

## Main declarations

* `ProbabilityTheory.integral_coordMartingaleInc_mul_eq_zero`: orthogonality of the increments.
* `ProbabilityTheory.variance_eq_sum_integral_coordMartingaleInc_sq`: the variance formula.
* `ProbabilityTheory.variance_le_sum_integral_coordPartial_sq`: the Poincaré inequality.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace ProbabilityTheory

local notation "γ^[" ι "]" => (Measure.pi fun _ : ι ↦ gaussianReal (0 : ℝ) (1 : ℝ≥0))

section Poincare

/-- Pairwise `L²(γ^d)` orthogonality of coordinate martingale increments `Δ_j F` and `Δ_k F` for
`j ≠ k`. -/
theorem integral_coordMartingaleInc_mul_eq_zero {d : ℕ} {j k : Fin d} (hjk : j ≠ k)
    {F : (Fin d → ℝ) → ℝ} (hF : IsAdmissibleObservable F) :
    ∫ x, coordMartingaleInc j F x * coordMartingaleInc k F x ∂γ^[Fin d] = 0 := by
  have hwlog : ∀ {a b : Fin d}, (a : ℕ) < (b : ℕ) →
      ∫ x, coordMartingaleInc a F x * coordMartingaleInc b F x ∂γ^[Fin d] = 0 := by
    intro a b hab
    have ha_lp := memLp_two_coordMartingaleInc a hF.memLp_two_pi_gaussianReal
    have hb_lp := memLp_two_coordMartingaleInc b hF.memLp_two_pi_gaussianReal
    have ha_proj : coordPrefixProj ((a : ℕ) + 1) (coordMartingaleInc a F) =
        coordMartingaleInc a F := by
      ext x; rw [coordPrefixProj_apply]
      have hsub : ∀ y, coordMartingaleInc a F (coordPrefixSplice ((a : ℕ) + 1) x y) =
          coordPrefixProj ((a : ℕ) + 1) F (coordPrefixSplice ((a : ℕ) + 1) x y) -
            coordPrefixProj a F (coordPrefixSplice ((a : ℕ) + 1) x y) := fun _ ↦ rfl
      simp_rw [hsub]
      have hi1 : Integrable (fun y ↦
          coordPrefixProj ((a : ℕ) + 1) F (coordPrefixSplice ((a : ℕ) + 1) x y)) γ^[Fin d] := by
        have hc : ∀ y, coordPrefixProj ((a : ℕ) + 1) F (coordPrefixSplice ((a : ℕ) + 1) x y) =
            coordPrefixProj ((a : ℕ) + 1) F x := fun y ↦
          coordPrefixProj_congr_prefix (fun m hm ↦ by simp [hm]) F
        simp_rw [hc]; exact integrable_const _
      have hi2 : Integrable (fun y ↦
          coordPrefixProj a F (coordPrefixSplice ((a : ℕ) + 1) x y)) γ^[Fin d] := by
        have hc : ∀ y, coordPrefixProj a F (coordPrefixSplice ((a : ℕ) + 1) x y) =
            coordPrefixProj a F x := fun y ↦
          coordPrefixProj_congr_prefix
            (fun m hm ↦ by simp [Nat.lt_succ_of_lt hm]) F
        simp_rw [hc]; exact integrable_const _
      rw [integral_sub hi1 hi2, ← coordPrefixProj_apply, ← coordPrefixProj_apply,
        congrFun (coordPrefixProj_coordPrefixProj ((a : ℕ) + 1) ((a : ℕ) + 1) hF) x,
        congrFun (coordPrefixProj_coordPrefixProj ((a : ℕ) + 1) a hF) x,
        min_self, min_eq_right (Nat.le_succ a), coordMartingaleInc_apply]
    have hb_proj : ∀ x, coordPrefixProj ((a : ℕ) + 1) (coordMartingaleInc b F) x = 0 := fun x ↦ by
      rw [coordPrefixProj_apply]
      have hsub : ∀ y, coordMartingaleInc b F (coordPrefixSplice ((a : ℕ) + 1) x y) =
          coordPrefixProj ((b : ℕ) + 1) F (coordPrefixSplice ((a : ℕ) + 1) x y) -
            coordPrefixProj b F (coordPrefixSplice ((a : ℕ) + 1) x y) := fun _ ↦ rfl
      simp_rw [hsub]
      have hi1 : Integrable (fun y ↦
          coordPrefixProj ((b : ℕ) + 1) F (coordPrefixSplice ((a : ℕ) + 1) x y)) γ^[Fin d] :=
        integrable_coordPrefixSplice_of_cont_poly ((a : ℕ) + 1)
          (continuous_coordPrefixProj_of_cont_poly ((b : ℕ) + 1) hF.contDiff.continuous
            hF.hasPolynomialGrowth)
          (hasPolynomialGrowth_coordPrefixProj ((b : ℕ) + 1) hF.contDiff.continuous
            hF.hasPolynomialGrowth) x
      have hi2 : Integrable (fun y ↦
          coordPrefixProj b F (coordPrefixSplice ((a : ℕ) + 1) x y)) γ^[Fin d] :=
        integrable_coordPrefixSplice_of_cont_poly ((a : ℕ) + 1)
          (continuous_coordPrefixProj_of_cont_poly b hF.contDiff.continuous
            hF.hasPolynomialGrowth)
          (hasPolynomialGrowth_coordPrefixProj b hF.contDiff.continuous
            hF.hasPolynomialGrowth) x
      rw [integral_sub hi1 hi2, ← coordPrefixProj_apply, ← coordPrefixProj_apply,
        congrFun (coordPrefixProj_coordPrefixProj ((a : ℕ) + 1) ((b : ℕ) + 1) hF) x,
        congrFun (coordPrefixProj_coordPrefixProj ((a : ℕ) + 1) b hF) x,
        min_eq_left (Nat.succ_le_of_lt (Nat.lt_succ_of_lt hab)),
        min_eq_left (Nat.succ_le_of_lt hab), sub_self]
    rw [← ha_proj, integral_coordPrefixProj_mul_eq ((a : ℕ) + 1) ha_lp hb_lp, ha_proj]
    simp_rw [hb_proj, mul_zero, integral_zero]
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with hlt | hgt
  · exact hwlog hlt
  · simp_rw [mul_comm (coordMartingaleInc j F _) (coordMartingaleInc k F _)]
    exact hwlog hgt

/-- Telescoping martingale variance identity `Var[F; γ^d] = ∑ k : Fin d, ∫ (Δ_k F)² dγ^d`. -/
theorem variance_eq_sum_integral_coordMartingaleInc_sq {d : ℕ} {F : (Fin d → ℝ) → ℝ}
    (hF : IsAdmissibleObservable F) :
    Var[F; γ^[Fin d]] = ∑ k : Fin d, ∫ x, (coordMartingaleInc k F x) ^ 2 ∂γ^[Fin d] := by
  rw [variance_eq_integral hF.contDiff.continuous.aemeasurable]
  simp_rw [sum_coordMartingaleInc_eq_sub_integral F]
  have hexp : ∀ x, (∑ k : Fin d, coordMartingaleInc k F x) ^ 2 =
      ∑ j : Fin d, ∑ k : Fin d, coordMartingaleInc j F x * coordMartingaleInc k F x := fun x ↦ by
    rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
  simp_rw [hexp]
  have hint_jk : ∀ j k : Fin d,
      Integrable (fun x ↦ coordMartingaleInc j F x * coordMartingaleInc k F x) γ^[Fin d] :=
    fun j k ↦ (memLp_two_coordMartingaleInc j hF.memLp_two_pi_gaussianReal).integrable_mul
      (memLp_two_coordMartingaleInc k hF.memLp_two_pi_gaussianReal)
  rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hint_jk j k]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_finsetSum _ fun k _ ↦ hint_jk j k, Finset.sum_eq_single j]
  · exact integral_congr_ae (Eventually.of_forall fun x ↦ (sq _).symm)
  · intro k _ hkj; exact integral_coordMartingaleInc_mul_eq_zero hkj.symm hF
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

private lemma integrable_integral_update_pi {d : ℕ} (k : Fin d) {h : (Fin d → ℝ) → ℝ}
    (hh : Integrable h γ^[Fin d]) :
    Integrable (fun x ↦ ∫ z, h (Function.update x k z) ∂(gaussianReal 0 1)) γ^[Fin d] :=
  ((TauCeti.measurePreserving_update_prod_pi
    (fun _ : Fin d ↦ gaussianReal (0 : ℝ) (1 : ℝ≥0)) k).integrable_comp_of_integrable
    hh).integral_prod_left

private lemma variance_le_integral_deriv_sq_of_contDiff_poly {g : ℝ → ℝ}
    (hg : ContDiff ℝ 1 g) (hg_poly : HasPolynomialGrowth g)
    (hdg_poly : HasPolynomialGrowth (deriv g)) :
    Var[g; gaussianReal 0 1] ≤ ∫ z, (deriv g z) ^ 2 ∂(gaussianReal 0 1) := by
  let G : (Fin 1 → ℝ) → ℝ := fun v ↦ g (v 0)
  have hG_c1 : ContDiff ℝ 1 G := hg.comp (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0)
  have hcpG : coordPartial 0 G = fun v ↦ deriv g (v 0) := by
    ext v; rw [coordPartial_eq_deriv_update]
    have heq : (fun t : ℝ ↦ G (Function.update v 0 t)) = g := by ext t; simp [G]
    rw [heq]
  have hG_lp : MemLp G 2 γ^[Fin 1] := by
    rcases (hasPolynomialGrowth_real_iff g).mp hg_poly with ⟨C, m, hC, hb⟩
    refine memLp_two_pi_gaussianReal_of_hasPolynomialGrowth hG_c1.continuous ⟨C, m, hC, fun v ↦ ?_⟩
    rw [Real.norm_eq_abs]
    exact (hb (v 0)).trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm v 0) m) 1) hC)
  have hdG_lp : ∀ i : Fin 1, MemLp (coordPartial i G) 2 γ^[Fin 1] := fun i ↦ by
    rw [Fin.eq_zero i, hcpG]
    rcases (hasPolynomialGrowth_real_iff (deriv g)).mp hdg_poly with ⟨C, m, hC, hb⟩
    refine memLp_two_pi_gaussianReal_of_hasPolynomialGrowth
      ((hg.continuous_deriv le_rfl).comp (continuous_apply 0)) ⟨C, m, hC, fun v ↦ ?_⟩
    rw [Real.norm_eq_abs]
    exact (hb (v 0)).trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm v 0) m) 1) hC)
  have hid_c1 : ContDiff ℝ 1 (fun y : ℝ ↦ y) := contDiff_id
  have hid_bd : ∃ B : ℝ, ∀ y, |deriv (fun y : ℝ ↦ y) y| ≤ B := ⟨1, fun _ ↦ by simp⟩
  let GLp : Lp ℝ 2 γ^[Fin 1] :=
    (memLp_comp_of_contDiff_bounded_deriv hid_c1 hid_bd hG_lp).toLp (fun x ↦ G x)
  have hmal : HasMalliavinDerivative GLp
      (fun i ↦ (memLp_deriv_comp_mul_of_contDiff_bounded_deriv hid_c1 hid_bd
        hG_c1.continuous.aestronglyMeasurable (hdG_lp i)).toLp
        (fun x ↦ deriv (fun y : ℝ ↦ y) (G x) * coordPartial i G x)) :=
    hasMalliavinDerivative_comp_contDiff_of_contDiff hG_c1 hG_lp hdG_lp hid_c1 hid_bd
  have hsum : Summable (fun a : Fin 1 → ℕ ↦
      (multiIndexDeg a : ℝ) *
        ‖(TauCeti.gaussianHermitePiBasis ℝ (Fin 1)).repr GLp a‖ ^ 2) := by
    refine hmal.summable_degree_mul_norm_sq.congr fun a ↦ ?_
    rw [multiIndexDeg_apply, Nat.cast_sum]
  have htsum_eq : (∑' a : Fin 1 → ℕ,
      (multiIndexDeg a : ℝ) *
        ‖(TauCeti.gaussianHermitePiBasis ℝ (Fin 1)).repr GLp a‖ ^ 2) =
      ∑ i : Fin 1,
        ‖(memLp_deriv_comp_mul_of_contDiff_bounded_deriv hid_c1 hid_bd
          hG_c1.continuous.aestronglyMeasurable (hdG_lp i)).toLp
          (fun x ↦ deriv (fun y : ℝ ↦ y) (G x) * coordPartial i G x)‖ ^ 2 := by
    rw [hmal.sum_norm_sq_eq_tsum]
    refine tsum_congr fun a ↦ ?_
    rw [multiIndexDeg_apply, Nat.cast_sum]
  have hpoinc := (variance_le_tsum_multiIndexDeg_mul_norm_repr_sq hsum).trans_eq htsum_eq
  have hmp := measurePreserving_eval (fun _ : Fin 1 ↦ gaussianReal (0 : ℝ) (1 : ℝ≥0)) (0 : Fin 1)
  have hvar_eq : Var[GLp; γ^[Fin 1]] = Var[g; gaussianReal 0 1] := by
    rw [variance_congr ((memLp_comp_of_contDiff_bounded_deriv hid_c1 hid_bd hG_lp).coeFn_toLp),
      variance_eq_integral hG_c1.continuous.aemeasurable,
      variance_eq_integral hg.continuous.aemeasurable]
    have hm1 : ∫ v : Fin 1 → ℝ, G v ∂γ^[Fin 1] = ∫ z, g z ∂(gaussianReal 0 1) :=
      hmp.hasLaw.integral_comp hg.continuous.aestronglyMeasurable
    rw [hm1]
    exact hmp.hasLaw.integral_comp ((hg.continuous.sub continuous_const).pow 2).aestronglyMeasurable
  have hrhs_eq : (∑ i : Fin 1,
      ‖(memLp_deriv_comp_mul_of_contDiff_bounded_deriv hid_c1 hid_bd
        hG_c1.continuous.aestronglyMeasurable (hdG_lp i)).toLp
        (fun x ↦ deriv (fun y : ℝ ↦ y) (G x) * coordPartial i G x)‖ ^ 2) =
      ∫ z, (deriv g z) ^ 2 ∂(gaussianReal 0 1) := by
    rw [Fin.sum_univ_one, ← Lp.integral_norm_sq_eq_norm_sq]
    have hcongr : ∫ v, ‖((memLp_deriv_comp_mul_of_contDiff_bounded_deriv hid_c1 hid_bd
        hG_c1.continuous.aestronglyMeasurable (hdG_lp 0)).toLp
        (fun x ↦ deriv (fun y : ℝ ↦ y) (G x) * coordPartial 0 G x)) v‖ ^ 2 ∂γ^[Fin 1] =
        ∫ v, (deriv g (v 0)) ^ 2 ∂γ^[Fin 1] := by
      refine integral_congr_ae ?_
      filter_upwards [(memLp_deriv_comp_mul_of_contDiff_bounded_deriv hid_c1 hid_bd
        hG_c1.continuous.aestronglyMeasurable (hdG_lp 0)).coeFn_toLp] with v hv
      rw [hv, deriv_id'', one_mul, hcpG, Real.norm_eq_abs, sq_abs]
    rw [hcongr]
    exact hmp.hasLaw.integral_comp ((hg.continuous_deriv le_rfl).pow 2).aestronglyMeasurable
  linarith

/-- **Conditional Poincaré upper variance bound**:
`Var[F; γ^d] ≤ ∑ k : Fin d, ∫ (∂_k F)² dγ^d`. -/
theorem variance_le_sum_integral_coordPartial_sq {d : ℕ} {F : (Fin d → ℝ) → ℝ}
    (hF : IsAdmissibleObservable F) :
    Var[F; γ^[Fin d]] ≤ ∑ k : Fin d, ∫ x, (coordPartial k F x) ^ 2 ∂γ^[Fin d] := by
  rw [variance_eq_sum_integral_coordMartingaleInc_sq hF]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hint_inc : Integrable (fun x ↦ (coordMartingaleInc k F x) ^ 2) γ^[Fin d] :=
    (memLp_two_coordMartingaleInc k hF.memLp_two_pi_gaussianReal).integrable_sq
  have hint_cp : Integrable (fun x ↦ (coordPartial k F x) ^ 2) γ^[Fin d] :=
    (hF.memLp_coordPartial_two_pi_gaussianReal k).integrable_sq
  have hproj_cp_int : Integrable
      (coordPrefixProj ((k : ℕ) + 1) (fun y ↦ (coordPartial k F y) ^ 2)) γ^[Fin d] :=
    integrable_coordPrefixProj ((k : ℕ) + 1) hint_cp
  rw [← TauCeti.integral_integral_update_pi (fun _ : Fin d ↦ gaussianReal 0 1) k hint_inc,
    ← integral_coordPrefixProj ((k : ℕ) + 1) hint_cp,
    ← TauCeti.integral_integral_update_pi (fun _ : Fin d ↦ gaussianReal 0 1) k hproj_cp_int]
  refine integral_mono (integrable_integral_update_pi k hint_inc)
    (integrable_integral_update_pi k hproj_cp_int) fun x ↦ ?_
  let g : ℝ → ℝ := fun z ↦ coordPrefixProj ((k : ℕ) + 1) F (Function.update x k z)
  have hg_c1 : ContDiff ℝ 1 g := contDiff_one_coordPrefixProj_succ_update k hF x
  have hdg : deriv g = fun z ↦
      coordPrefixProj ((k : ℕ) + 1) (coordPartial k F) (Function.update x k z) :=
    funext fun z ↦ (hasDerivAt_coordPrefixProj_succ_update k (hF.contDiff.of_le (by simp))
      hF.hasPolynomialGrowth (hF.coordPartial_contDiff_and_poly k).2.1 x z).deriv
  have hg_poly : HasPolynomialGrowth g :=
    hasPolynomialGrowth_comp_update k
      (hasPolynomialGrowth_coordPrefixProj ((k : ℕ) + 1) hF.contDiff.continuous
        hF.hasPolynomialGrowth) x
  have hdg_poly : HasPolynomialGrowth (deriv g) := by
    rw [hdg]
    exact hasPolynomialGrowth_comp_update k
      (hasPolynomialGrowth_coordPrefixProj ((k : ℕ) + 1)
        (hF.coordPartial_contDiff_and_poly k).1.continuous
        (hF.coordPartial_contDiff_and_poly k).2.1) x
  have hmean : ∫ z, g z ∂(gaussianReal 0 1) = coordPrefixProj k F x :=
    integral_coordPrefixProj_succ_update k (fun y ↦
      integrable_coordPrefixSplice_of_cont_poly k hF.contDiff.continuous
        hF.hasPolynomialGrowth y) x
  have hvar_g : ∫ z, (coordMartingaleInc k F (Function.update x k z)) ^ 2 ∂(gaussianReal 0 1) =
      Var[g; gaussianReal 0 1] := by
    rw [variance_eq_integral hg_c1.continuous.aemeasurable, hmean]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only [g]
    rw [coordMartingaleInc_apply, coordPrefixProj_congr_prefix
      (fun j hj ↦ Function.update_of_ne (Fin.ne_of_lt hj) z x) F]
  rw [hvar_g]
  refine (variance_le_integral_deriv_sq_of_contDiff_poly hg_c1 hg_poly hdg_poly).trans ?_
  rw [hdg]
  have hint_lhs : Integrable (fun z ↦
      (coordPrefixProj ((k : ℕ) + 1) (coordPartial k F) (Function.update x k z)) ^ 2)
      (gaussianReal 0 1) := by
    have hdg_sq : (fun z ↦ (deriv g z) ^ 2) = fun z ↦
        (coordPrefixProj ((k : ℕ) + 1) (coordPartial k F) (Function.update x k z)) ^ 2 := by
      ext z; rw [hdg]
    rw [← hdg_sq]
    exact (memLp_two_gaussianReal_of_cont_poly (hg_c1.continuous_deriv le_rfl)
      hdg_poly).integrable_sq
  have hc_sq : Continuous (fun y ↦ (coordPartial k F y) ^ 2) :=
    ((hF.coordPartial_contDiff_and_poly k).1.continuous).pow 2
  have hp_sq : HasPolynomialGrowth (fun y ↦ (coordPartial k F y) ^ 2) :=
    (hF.coordPartial_contDiff_and_poly k).2.1.sq
  have hint_rhs : Integrable (fun z ↦
      coordPrefixProj ((k : ℕ) + 1) (fun y ↦ (coordPartial k F y) ^ 2) (Function.update x k z))
      (gaussianReal 0 1) :=
    integrable_gaussianReal_of_cont_poly
      ((continuous_coordPrefixProj_of_cont_poly ((k : ℕ) + 1) hc_sq hp_sq).comp
        (differentiable_update_coord x k).continuous)
      (hasPolynomialGrowth_comp_update k
        (hasPolynomialGrowth_coordPrefixProj ((k : ℕ) + 1) hc_sq hp_sq) x)
  refine integral_mono hint_lhs hint_rhs fun z ↦ ?_
  dsimp only
  rw [coordPrefixProj_apply, coordPrefixProj_apply]
  have hmem_slice : MemLp (fun w ↦
      coordPartial k F (coordPrefixSplice ((k : ℕ) + 1) (Function.update x k z) w))
      2 γ^[Fin d] :=
    memLp_two_pi_gaussianReal_of_hasPolynomialGrowth
      ((hF.coordPartial_contDiff_and_poly k).1.continuous.comp
        (continuous_coordPrefixSplice_right ((k : ℕ) + 1) (Function.update x k z)))
      (hasPolynomialGrowth_splice_right ((k : ℕ) + 1)
        (hF.coordPartial_contDiff_and_poly k).2.1 (Function.update x k z))
  simpa only [Pi.pow_apply] using sub_nonneg.mp (variance_eq_sub hmem_slice ▸ variance_nonneg _ _)

end Poincare

end ProbabilityTheory
