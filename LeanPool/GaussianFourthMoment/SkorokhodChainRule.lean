/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

/- Modified by Lean Pool contributors when importing this project. -/

/- Ported from PaperLib, release v4.36.0.
https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Probability/Malliavin/DerivativeSkorokhod/ChainRule.lean
-/

public import LeanPool.GaussianFourthMoment.DerivativeSkorokhod

/-!
# A chain rule for the weak Malliavin derivative

On a finite product `γ^ι` of standard Gaussian measures, this file proves the chain rule for the
weak Malliavin derivative of `ψ ∘ F`, where `F` is `C¹`, `F` and its partial derivatives are
square-integrable, and `ψ : ℝ → ℝ` is `C¹` with bounded derivative.

## Main declarations

* `ProbabilityTheory.memLp_comp_of_contDiff_bounded_deriv`,
  `ProbabilityTheory.memLp_deriv_comp_mul_of_contDiff_bounded_deriv`: square-integrability of
  `ψ ∘ F` and of the product of `deriv ψ ∘ F` with a square-integrable function.
* `ProbabilityTheory.hasMalliavinDerivative_comp_contDiff_of_contDiff`: the chain rule.
-/

@[expose] public section

open MeasureTheory Filter
open scoped NNReal Topology

namespace ProbabilityTheory

local notation "γ^[" ι "]" => (Measure.pi fun _ : ι ↦ gaussianReal (0 : ℝ) (1 : ℝ≥0))

section ChainRuleAndIntegrability

/-- Composition of a bounded-derivative $C^1(\mathbb{R})$ map with an $L^2(\gamma^\iota)$
observable remains in $L^2(\gamma^\iota)$. -/
theorem memLp_comp_of_contDiff_bounded_deriv {ι : Type*} [Fintype ι]
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hB : ∃ B : ℝ, ∀ y, |deriv ψ y| ≤ B)
    {F : (ι → ℝ) → ℝ} (hF : MemLp F 2 γ^[ι]) : MemLp (fun x ↦ ψ (F x)) 2 γ^[ι] := by
  obtain ⟨B, hB⟩ := hB
  have hlip : LipschitzWith (Real.toNNReal (max B 0)) (fun y ↦ ψ y - ψ 0) :=
    lipschitzWith_of_nnNorm_deriv_le ((hψ.sub contDiff_const).differentiable one_ne_zero)
      fun y ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right B 0),
          Real.norm_eq_abs, deriv_sub_const]
        exact (hB y).trans (le_max_left B 0)
  exact ((hlip.comp_memLp (sub_self (ψ 0)) hF).add (memLp_const (ψ 0))).ae_eq
    (ae_of_all _ fun _ ↦ by
      dsimp only [Pi.add_apply, Function.comp_apply]; exact sub_add_cancel _ _)

/-- Pointwise product $(\psi' \circ F) G$ belongs to $L^2(\gamma^\iota)$ when $|\psi'| \le B$. -/
theorem memLp_deriv_comp_mul_of_contDiff_bounded_deriv {ι : Type*} [Fintype ι]
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hB : ∃ B : ℝ, ∀ y, |deriv ψ y| ≤ B) {F G : (ι → ℝ) → ℝ}
    (hF_meas : AEStronglyMeasurable F γ^[ι]) (hG : MemLp G 2 γ^[ι]) :
    MemLp (fun x ↦ deriv ψ (F x) * G x) 2 γ^[ι] := by
  obtain ⟨B, hB⟩ := hB
  refine hG.of_le_mul (c := max B 0)
    (((hψ.continuous_deriv le_rfl).comp_aestronglyMeasurable hF_meas).mul hG.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((hB (F x)).trans (le_max_left B 0)) (abs_nonneg _)

private lemma integral_toLp_mul {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ} (hf : MemLp f 2 γ^[ι])
    (g : (ι → ℝ) → ℝ) :
    ∫ x, (hf.toLp f) x * g x ∂γ^[ι] = ∫ x, f x * g x ∂γ^[ι] :=
  integral_congr_ae <| hf.coeFn_toLp.mono fun _ hx ↦ by dsimp only; rw [hx]

section ChainRule
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Smooth $C^1$ chain rule for weak Malliavin derivatives when $F, \partial_i F \in
L^2(\gamma^\iota)$. -/
theorem hasMalliavinDerivative_comp_contDiff_of_contDiff {F : (ι → ℝ) → ℝ}
    (hF_diff : ContDiff ℝ 1 F) (hF_lp : MemLp F 2 γ^[ι])
    (hdF_lp : ∀ i, MemLp (coordPartial i F) 2 γ^[ι])
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hB : ∃ B : ℝ, ∀ y, |deriv ψ y| ≤ B) :
    HasMalliavinDerivative
      ((memLp_comp_of_contDiff_bounded_deriv hψ hB hF_lp).toLp (fun x ↦ ψ (F x)))
      (fun i ↦ (memLp_deriv_comp_mul_of_contDiff_bounded_deriv hψ hB
        hF_diff.continuous.aestronglyMeasurable (hdF_lp i)).toLp
        (fun x ↦ deriv ψ (F x) * coordPartial i F x)) := by
  have hψF_lp := memLp_comp_of_contDiff_bounded_deriv hψ hB hF_lp
  have hdψF_lp := fun i ↦ memLp_deriv_comp_mul_of_contDiff_bounded_deriv hψ hB
    hF_diff.continuous.aestronglyMeasurable (hdF_lp i)
  intro u hu
  have hdF := hF_diff.differentiable one_ne_zero; have hdψ := hψ.differentiable one_ne_zero
  have hchain : ∀ i, coordPartial i (fun y ↦ ψ (F y)) =
      fun x ↦ deriv ψ (F x) * coordPartial i F x := fun i ↦ funext fun x ↦
    coordPartial_comp_of_differentiableAt i (hdψ (F x)) (hdF x)
  rw [integral_toLp_mul hψF_lp]
  refine sum_eq_integral_mul_classicalSkorokhodDiv hψF_lp hu fun i ↦ ?_
  rw [integral_toLp_mul (hdψF_lp i), show (fun x ↦ (deriv ψ (F x) * coordPartial i F x) * u i x) =
      fun x ↦ coordPartial i (fun y ↦ ψ (F y)) x * u i x from funext fun x ↦ by rw [hchain i]]
  exact integral_coordPartial_mul_eq_integral_mul_sub_coordPartial i
    (hdψ.comp hdF) ((hu i).contDiff.differentiable (by simp))
    hψF_lp (hu i).memLp_two_pi_gaussianReal (by rw [hchain i]; exact hdψF_lp i)
    ((hu i).memLp_coordPartial_two_pi_gaussianReal i) ((hu i).memLp_eval_mul_two_pi_gaussianReal i)

end ChainRule

end ChainRuleAndIntegrability

end ProbabilityTheory
