/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.CYIterate

/-! # The excess over the dyadic bound vanishes in small-ball averages -/

@[expose] public section

open Set Filter Topology MeasureTheory Real Metric
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)
variable {M N R C A δ c : ℝ} {p : ℝ → X → X → ℝ}
variable {r s t : ℝ} {a : F} {o : X}


/-- The squared positive excess of the form gradient norm above the threshold. -/
def gradExcess (a : F) (L : ℝ) (x : X) := max (√(h.formGamma d a x) - L) 0 ^ 2

theorem gradExcess_integrable (a : F) {L : ℝ} (p : 0 ≤ L) :
    Integrable (h.gradExcess d a L) μ := by
  have i := h.formGamma_integrable d a
  apply i.mono'
  · unfold gradExcess
    have := i.aemeasurable
    apply AEMeasurable.aestronglyMeasurable
    fun_prop
  filter_upwards with x
  rw [Real.norm_eq_abs,gradExcess,abs_of_nonneg (sq_nonneg _)]
  exact (pow_le_pow_left₀ (le_max_right _ _) (max_le (sub_le_self _ p)
    (sqrt_nonneg _)) 2).trans_eq (sq_sqrt (h.formGamma_nonneg d a x))

theorem gradExcess_bound {w : F} {L : ℝ} (p : 0 ≤ L) (hs : 0 < s)
    (i : ∀ᵐ x ∂μ.restrict (ball o (s / 4)), √(h.formGamma d (a - w) x) ≤ L) :
    (∫ x in closedBall o (s/8), h.gradExcess d a L x ∂μ) ≤ D.energy w w := by
  have g := h.formGamma_integrable d w
  rw [← h.formGamma_mass d]
  refine le_trans ?_ (setIntegral_le_integral (s:=closedBall o (s/8)) g
    (Eventually.of_forall (h.formGamma_nonneg d w)))
  apply integral_mono_ae (h.gradExcess_integrable d a p).integrableOn g.integrableOn
  filter_upwards [ae_restrict_of_ae_restrict_of_subset
    (closedBall_subset_ball (by linarith : s/8 < s/4)) i,
    ae_restrict_of_ae (h.formGamma_add d (a-w) w)] with x hx hy
  rw [sub_add_cancel] at hy
  exact (pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith :
    √(h.formGamma d a x) - L ≤ √(h.formGamma d w x)) (sqrt_nonneg _)) 2).trans_eq
      (sq_sqrt (h.formGamma_nonneg d w x))

end
end LiYau.FormData.IsDirichlet
