/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187DysonLaplaceSeries
public import LeanPool.C187.C187TerminalDysonSeries

/-! The path-space Laplace transform satisfies the exact free-kernel equation. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace C187.PassB

/-- The Laplace transform of the positive exponent and terminal factor
on the labeled configuration Brownian path. -/
noncomputable def configTerminalOccupationLaplace {L : ℕ}
    (D F : KatoConfiguration L → ℝ≥0∞) (q : ℝ) (a : KatoConfiguration L) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-q * t)) *
    ∫⁻ ω, ENNReal.ofReal (Real.exp
      ((∫⁻ s in Icc 0 t, D (configBrownian a s.toNNReal ω)).toReal)) *
      F (configBrownian a t.toNNReal ω) ∂configBrownianMeasure L

private theorem occupation_ne_top_of_bounded {L : ℕ} {D : KatoConfiguration L → ℝ≥0∞}
    {M : ℝ≥0∞} (hM : M ≠ ∞) (hD : ∀ x, D x ≤ M) (t : ℝ)
    (a : KatoConfiguration L) (ω : BrownianConfigurationPaths L) :
    (∫⁻ s in Icc 0 t, D (configBrownian a s.toNNReal ω)) ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top hM ENNReal.ofReal_ne_top) (by
    calc
      _ ≤ ∫⁻ _ in Icc (0 : ℝ) t, M := lintegral_mono fun s => hD (configBrownian a s.toNNReal ω)
      _ = M * ENNReal.ofReal (t - 0) := by
        rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc])

attribute [local irreducible] configBrownian configDysonMoment in
/-- For bounded nonnegative weight, the exact path transform is the sum of the
Laplace transforms of its configuration Dyson coefficients. -/
theorem configTerminalOccupationLaplace_eq_tsum {L : ℕ}
    {D F : KatoConfiguration L → ℝ≥0∞} (hD : Measurable D) (hF : Measurable F)
    {M : ℝ≥0∞} (hM : M ≠ ∞) (hbound : ∀ x, D x ≤ M) (q : ℝ)
    (a : KatoConfiguration L) :
    configTerminalOccupationLaplace D F q a = ∑' n : ℕ, configDysonLaplace D F q n a := by
  let d (t : ℝ) := ENNReal.ofReal (Real.exp (-q * t))
  have hd : Measurable d := by dsimp [d]; fun_prop
  have hm (n : ℕ) : Measurable (fun t => d t * configDysonMoment D F n t a) := by
    have h := (measurable_configDysonMoment hD hF n).comp
      (measurable_id.prodMk (measurable_const (a := a)))
    exact hd.mul h
  unfold configTerminalOccupationLaplace
  calc
    _ = ∫⁻ t in Ioi (0 : ℝ), ∑' n : ℕ, d t * configDysonMoment D F n t a := by
      apply lintegral_congr fun t => ?_
      have hf : ∀ᵐ ω ∂configBrownianMeasure L,
          (∫⁻ s in Icc 0 t, D (configBrownian a s.toNNReal ω)) ≠ ∞ :=
        ae_of_all _ (occupation_ne_top_of_bounded hM hbound t a)
      rw [lintegral_nativeTerminalExponential_eq_tsum_dyson D F hD hF t a hf,
        ENNReal.tsum_mul_left]
    _ = _ := lintegral_tsum fun n => (hm n).aemeasurable

/-- The bounded-weight terminal path Laplace transform satisfies the
physical free resolvent integral equation. -/
theorem configTerminalOccupationLaplace_fixedPoint {L : ℕ}
    {D F : KatoConfiguration L → ℝ≥0∞} (hD : Measurable D) (hF : Measurable F)
    {M : ℝ≥0∞} (hM : M ≠ ∞) (hbound : ∀ x, D x ≤ M) (q : ℝ)
    (a : KatoConfiguration L) :
    configTerminalOccupationLaplace D F q a = ∫⁻ y,
      (F y + D y * configTerminalOccupationLaplace D F q y) *
        configFreeResolventKernel q (a, y) := by
  simp_rw [configTerminalOccupationLaplace_eq_tsum hD hF hM hbound]
  exact configDysonLaplace_tsum_fixedPoint hD hF q a

end C187.PassB
