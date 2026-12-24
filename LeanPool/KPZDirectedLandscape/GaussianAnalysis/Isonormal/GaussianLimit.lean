/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-!
# Gaussian limits in L²

Limits in L² of real Gaussian random variables remain Gaussian. The proof passes
to the limit in characteristic functions and their first two moments, supporting
the white-noise construction in [BI-2.1].
-/

@[expose] public section
namespace GaussianAnalysis
open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace

/-- An L² limit of real Gaussian random variables has Gaussian law, as used in [BI-2.1]. -/
theorem hasGaussianLaw_of_tendsto_L2 {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℕ → Lp ℝ 2 P) (V : Lp ℝ 2 P)
    (hX : ∀ n, HasGaussianLaw (X n : Ω → ℝ) P)
    (hlim : Tendsto X atTop (𝓝 V)) : HasGaussianLaw (V : Ω → ℝ) P := by
  have hP : IsProbabilityMeasure P := (hX 0).isProbabilityMeasure
  -- the constant functions one in `L²(P; ℝ)` and `L²(P; ℂ)`
  let one : Lp ℝ 2 P := indicatorConstLp 2 MeasurableSet.univ (measure_ne_top P Set.univ) (1 : ℝ)
  let oneC : Lp ℂ 2 P :=
    indicatorConstLp 2 MeasurableSet.univ (measure_ne_top P Set.univ) (1 : ℂ)
  have hmean : ∀ Y : Lp ℝ 2 P, ∫ ω, (Y : Ω → ℝ) ω ∂P = ⟪one, Y⟫_ℝ := by
    intro Y
    rw [L2.inner_indicatorConstLp_one, Measure.restrict_univ]
  have hsq : ∀ Y : Lp ℝ 2 P, ∫ ω, ((Y : Ω → ℝ) ^ 2) ω ∂P = ⟪Y, Y⟫_ℝ := by
    intro Y
    rw [L2.inner_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp [sq]
  -- the characteristic function of a class in `L²`, as a continuous function of the class
  have hcf : ∀ t : ℝ, ∃ F : Lp ℝ 2 P → ℂ, Continuous F ∧
      ∀ Y : Lp ℝ 2 P, charFun (P.map (Y : Ω → ℝ)) t = F Y := by
    intro t
    let g : ℝ → ℂ := fun r => Complex.exp (t * r * Complex.I) - 1
    have g0 : g 0 = 0 := by simp [g]
    have hg : LipschitzWith ‖t‖₊ g := by
      refine lipschitzWith_iff_dist_le_mul.mpr fun a b => ?_
      have hsplit : g a - g b = Complex.exp (↑(t * b) * Complex.I) *
          (Complex.exp (Complex.I * ↑(t * (a - b))) - 1) := by
        simp only [g]
        rw [mul_sub, ← Complex.exp_add]
        push_cast
        ring_nf
      rw [dist_eq_norm, hsplit, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
        Real.dist_eq, coe_nnNorm, Real.norm_eq_abs, ← abs_mul]
      calc ‖Complex.exp (Complex.I * ↑(t * (a - b))) - 1‖ ≤ ‖t * (a - b)‖ :=
            Real.norm_exp_I_mul_ofReal_sub_one_le
        _ = |t * (a - b)| := Real.norm_eq_abs _
    have hcont : Continuous (fun r : ℝ => Complex.exp (t * r * Complex.I)) := by fun_prop
    refine ⟨fun Y => 1 + ⟪oneC, hg.compLp g0 Y⟫_ℂ,
      continuous_const.add (continuous_const.inner (LipschitzWith.continuous_compLp hg g0)),
      fun Y => ?_⟩
    have hYm : AEStronglyMeasurable (Y : Ω → ℝ) P := Lp.aestronglyMeasurable Y
    have hint : Integrable (fun ω => Complex.exp (t * (Y : Ω → ℝ) ω * Complex.I)) P := by
      refine Integrable.of_bound (hcont.comp_aestronglyMeasurable hYm) 1
        (Filter.Eventually.of_forall fun ω => ?_)
      have : (t : ℂ) * ((Y : Ω → ℝ) ω : ℂ) * Complex.I = ↑(t * (Y : Ω → ℝ) ω) * Complex.I := by
        push_cast
        ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    beta_reduce
    rw [charFun_apply_real, integral_map hYm.aemeasurable hcont.aestronglyMeasurable,
      L2.inner_indicatorConstLp_one, Measure.restrict_univ,
      integral_congr_ae (LipschitzWith.coeFn_compLp hg g0 Y)]
    simp only [Function.comp_def, g]
    rw [integral_sub hint (integrable_const 1)]
    simp
  -- the Gaussian characteristic function, as a continuous function of the class
  have hgauss : ∀ (t : ℝ) (Y : Lp ℝ 2 P),
      Complex.exp ((P[fun ω => ⟪t, (Y : Ω → ℝ) ω⟫_ℝ] : ℝ) * Complex.I -
        Var[fun ω => ⟪t, (Y : Ω → ℝ) ω⟫_ℝ; P] / 2) =
      Complex.exp (((⟪one, Y⟫_ℝ * t : ℝ) : ℂ) * Complex.I -
        ((t ^ 2 * (⟪Y, Y⟫_ℝ - ⟪one, Y⟫_ℝ ^ 2) : ℝ) : ℂ) / 2) := by
    intro t Y
    have hfun : (fun ω => ⟪t, (Y : Ω → ℝ) ω⟫_ℝ) = fun ω => (Y : Ω → ℝ) ω * t := by
      funext ω
      simp [RCLike.inner_apply]
    rw [hfun, integral_mul_const, variance_mul_const, variance_eq_sub (Lp.memLp Y), hsq, hmean]
    congr 2
    push_cast
    ring
  have hgcont : ∀ t : ℝ, Continuous (fun Y : Lp ℝ 2 P =>
      Complex.exp (((⟪one, Y⟫_ℝ * t : ℝ) : ℂ) * Complex.I -
        ((t ^ 2 * (⟪Y, Y⟫_ℝ - ⟪one, Y⟫_ℝ ^ 2) : ℝ) : ℂ) / 2)) := by
    intro t
    have h1 : Continuous fun Y : Lp ℝ 2 P => ⟪one, Y⟫_ℝ := continuous_const.inner continuous_id
    have h2 : Continuous fun Y : Lp ℝ 2 P => ⟪Y, Y⟫_ℝ := continuous_id.inner continuous_id
    fun_prop
  refine (hasGaussianLaw_iff_charFun_map_eq (Lp.aestronglyMeasurable V).aemeasurable).mpr
    fun t => ?_
  obtain ⟨F, hFc, hF⟩ := hcf t
  rw [hF V, hgauss t V]
  have h1 : Tendsto (fun n => F (X n)) atTop (𝓝 (F V)) := (hFc.tendsto V).comp hlim
  have h2 := ((hgcont t).tendsto V).comp hlim
  have h3 : (fun n => F (X n)) = fun n =>
      Complex.exp (((⟪one, X n⟫_ℝ * t : ℝ) : ℂ) * Complex.I -
        ((t ^ 2 * (⟪X n, X n⟫_ℝ - ⟪one, X n⟫_ℝ ^ 2) : ℝ) : ℂ) / 2) := by
    funext n
    rw [← hF (X n), ← hgauss t (X n)]
    exact (hX n).charFun_map_eq t
  rw [h3] at h1
  exact tendsto_nhds_unique h1 h2

end GaussianAnalysis
end
