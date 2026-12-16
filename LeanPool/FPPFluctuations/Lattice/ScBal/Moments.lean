/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.MeanValue

/-! Bounded tests and moment estimates for the deterministic weak limit. -/

public section

namespace FPPLattice

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

theorem sc_bal_abs_arctan_le (x : ℝ) : |Real.arctan x| ≤ 2 := by
  have hp := Real.pi_lt_four
  have hl := Real.neg_pi_div_two_lt_arctan x
  have hr := Real.arctan_lt_pi_div_two x
  exact abs_le.mpr ⟨by linarith only [hp, hl], by linarith only [hp, hr]⟩

theorem sc_bal_arctan_lipschitz : LipschitzWith 1 Real.arctan := by
  apply lipschitzWith_of_nnNorm_deriv_le Real.differentiable_arctan
  intro x
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.deriv_arctan, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  exact div_le_one_of_le₀ (by linarith only [sq_nonneg x]) (by positivity)

private theorem sc_bal_integrable_of_abs_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ} (hX : Measurable X)
    {C : ℝ} (hC : ∀ ω, |X ω| ≤ C) : Integrable X P :=
  (integrable_const C).mono' hX.aestronglyMeasurable (.of_forall hC)

private theorem sc_bal_integral_abs_sub_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y)
    (hXB : ∀ ω, |X ω| ≤ 2) (hYB : ∀ ω, |Y ω| ≤ 2)
    {ε : ℝ} (hε : 0 ≤ ε) (hprob : P {ω | ε < |X ω - Y ω|} ≤ ENNReal.ofReal ε) :
    (∫ ω, |X ω - Y ω| ∂P) ≤ 5 * ε := by
  let E := {ω | ε < |X ω - Y ω|}
  have hE : MeasurableSet E := measurableSet_lt measurable_const (continuous_abs.measurable.comp
    (hX.sub hY))
  have hb (ω : Ω) : |X ω - Y ω| ≤ 4 := (abs_sub _ _).trans (by linarith only [hXB ω, hYB ω])
  have hi : Integrable (fun ω => |X ω - Y ω|) P :=
    sc_bal_integrable_of_abs_le (C := 4) (continuous_abs.measurable.comp (hX.sub hY))
      (fun ω => by rw [abs_abs]; exact hb ω)
  have he : P.real E ≤ ε := by
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hprob).trans_eq (ENNReal.toReal_ofReal hε)
  calc
    _ ≤ ∫ ω, ε + E.indicator (fun _ => (4 : ℝ)) ω ∂P := by
      apply integral_mono hi ((integrable_const ε).add ((integrable_const (4 : ℝ)).indicator hE))
      intro ω
      change |X ω - Y ω| ≤ ε + E.indicator (fun _ => (4 : ℝ)) ω
      by_cases h : ω ∈ E
      · rw [indicator_of_mem h]; linarith only [hb ω, hε]
      · rw [indicator_of_notMem h, add_zero]
        exact le_of_not_gt h
    _ = ε + P.real E * 4 := by
      rw [integral_add (integrable_const ε) ((integrable_const (4 : ℝ)).indicator hE),
        integral_indicator_const _ hE]
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    _ ≤ _ := by linarith only [he]

private theorem sc_bal_integral_sub_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : Ω → ℝ} (hX : Integrable X P) (hY : Integrable Y P) :
    |(∫ ω, X ω ∂P) - ∫ ω, Y ω ∂P| ≤ ∫ ω, |X ω - Y ω| ∂P := by
  rw [← integral_sub hX hY]
  exact norm_integral_le_integral_norm (fun ω => X ω - Y ω)

/-- Two independent bounded approximations with small error probabilities bound the covariance. -/
theorem sc_bal_covariance_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {X Y A B : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) (hA : Measurable A) (hB : Measurable B)
    (hXB : ∀ ω, |X ω| ≤ 2) (hYB : ∀ ω, |Y ω| ≤ 2)
    (hAB : ∀ ω, |A ω| ≤ 2) (hBB : ∀ ω, |B ω| ≤ 2)
    (hind : IndepFun A B P) {ε : ℝ} (hε : 0 ≤ ε)
    (hXA : P {ω | ε < |X ω - A ω|} ≤ ENNReal.ofReal ε)
    (hYB' : P {ω | ε < |Y ω - B ω|} ≤ ENNReal.ofReal ε) :
    |(∫ ω, X ω * Y ω ∂P) - (∫ ω, X ω ∂P) * (∫ ω, Y ω ∂P)| ≤ 40 * ε := by
  have hiX := sc_bal_integrable_of_abs_le (P := P) hX hXB
  have hiY := sc_bal_integrable_of_abs_le (P := P) hY hYB
  have hiA := sc_bal_integrable_of_abs_le (P := P) hA hAB
  have hiB := sc_bal_integrable_of_abs_le (P := P) hB hBB
  have hprod {u v u' v' : ℝ} (hv : |v| ≤ 2) (hu' : |u'| ≤ 2) :
      |u * v - u' * v'| ≤ 2 * |u - u'| + 2 * |v - v'| := by
    rw [show u * v - u' * v' = (u - u') * v + u' * (v - v') by ring]
    exact (abs_add_le _ _).trans (by
      simp only [abs_mul]
      exact add_le_add (by simpa only [mul_comm] using
        mul_le_mul_of_nonneg_left hv (abs_nonneg (u - u')))
        (mul_le_mul_of_nonneg_right hu' (abs_nonneg _)))
  have hbprod {Z W : Ω → ℝ} (hZ : ∀ ω, |Z ω| ≤ 2) (hW : ∀ ω, |W ω| ≤ 2) (ω : Ω) :
      |Z ω * W ω| ≤ 4 := by
    rw [abs_mul]
    exact (mul_le_mul (hZ ω) (hW ω) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hiXY := sc_bal_integrable_of_abs_le (P := P) (hX.mul hY) (hbprod hXB hYB)
  have hiAB := sc_bal_integrable_of_abs_le (P := P) (hA.mul hB) (hbprod hAB hBB)
  have hxa := sc_bal_integral_abs_sub_le P hX hA hXB hAB hε hXA
  have hyb := sc_bal_integral_abs_sub_le P hY hB hYB hBB hε hYB'
  have hin (Z : Ω → ℝ) (hZ : Integrable Z P) (hZb : ∀ ω, |Z ω| ≤ 2) :
      |∫ ω, Z ω ∂P| ≤ 2 := by
    refine (norm_integral_le_integral_norm Z).trans ?_
    have h := integral_mono hZ.norm (integrable_const (2 : ℝ)) hZb
    simpa only [integral_const, probReal_univ, one_smul] using h
  have h₁ := sc_bal_integral_sub_bound hiXY hiAB
  have h₂ := hprod (u := ∫ ω, X ω ∂P) (v' := ∫ ω, B ω ∂P) (hin Y hiY hYB) (hin A hiA hAB)
  have h₃ : (∫ ω, |X ω * Y ω - A ω * B ω| ∂P) ≤
      2 * (∫ ω, |X ω - A ω| ∂P) + 2 * (∫ ω, |Y ω - B ω| ∂P) := by
    calc
      _ ≤ ∫ ω, 2 * |X ω - A ω| + 2 * |Y ω - B ω| ∂P :=
        integral_mono (hiXY.sub hiAB).norm
          (((hiX.sub hiA).norm.const_mul 2).add ((hiY.sub hiB).norm.const_mul 2))
          (fun ω => hprod (hYB ω) (hAB ω))
      _ = _ := by
        have hI : Integrable (fun ω => 2 * |X ω - A ω|) P := (hiX.sub hiA).norm.const_mul 2
        have hJ : Integrable (fun ω => 2 * |Y ω - B ω|) P := (hiY.sub hiB).norm.const_mul 2
        rw [integral_add hI hJ, integral_const_mul, integral_const_mul]
  have hfactor := hind.integral_fun_mul_eq_mul_integral
    hA.aestronglyMeasurable hB.aestronglyMeasurable
  calc
    _ ≤ |(∫ ω, X ω * Y ω ∂P) - ∫ ω, A ω * B ω ∂P| +
        |(∫ ω, A ω * B ω ∂P) - (∫ ω, X ω ∂P) * (∫ ω, Y ω ∂P)| := abs_sub_le _ _ _
    _ ≤ _ := by
      rw [hfactor, abs_sub_comm ((∫ ω, A ω ∂P) * (∫ ω, B ω ∂P)) _]
      change |(∫ ω, X ω * Y ω ∂P) - ∫ ω, A ω * B ω ∂P| ≤
        ∫ ω, |(X * Y) ω - (A * B) ω| ∂P at h₁
      rw [hfactor] at h₁
      have h₄ : (∫ ω, |(X * Y) ω - (A * B) ω| ∂P) ≤
          2 * (∫ ω, |X ω - A ω| ∂P) + 2 * (∫ ω, |Y ω - B ω| ∂P) := h₃
      linarith only [h₁, h₂, h₄, hxa, hyb,
        sc_bal_integral_sub_bound hiX hiA, sc_bal_integral_sub_bound hiY hiB]

theorem sc_bal_tendsto_integral_test {Ω E : Type*} [MeasurableSpace Ω]
    [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (U : ℕ → Ω → E) (hU : ∀ j, Measurable (U j))
    (Λ : ProbabilityMeasure E)
    (hlim : Tendsto (fun j => ProbabilityMeasure.map (⟨P, inferInstance⟩ : ProbabilityMeasure Ω) (U
      j))
      atTop (𝓝 Λ))
    (g : E → ℝ) (hg : Continuous g) (M : ℝ) (hM : ∀ f, |g f| ≤ M) :
    Tendsto (fun j => ∫ ω, g (U j ω) ∂P) atTop (𝓝 (∫ f, g f ∂(Λ : Measure E))) := by
  let G : BoundedContinuousFunction E ℝ := BoundedContinuousFunction.mkOfBound ⟨g, hg⟩ (2 * M) (fun
    x y => by
    change dist (g x) (g y) ≤ _
    rw [Real.dist_eq]
    exact (abs_sub _ _).trans (by linarith only [hM x, hM y]))
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim G
  refine h.congr' (.of_forall fun j => ?_)
  change (∫ x, g x ∂Measure.map (U j) P) = _
  exact integral_map (hU j).aemeasurable hg.measurable.aestronglyMeasurable

theorem sc_bal_ae_arctan_eq_const {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) (hX : Measurable X)
    (hmoment : (∫ ω, Real.arctan (X ω) * Real.arctan (X ω) ∂P) =
      (∫ ω, Real.arctan (X ω) ∂P) * (∫ ω, Real.arctan (X ω) ∂P)) :
    ∃ x : ℝ, ∀ᵐ ω ∂P, X ω = x := by
  let f := Real.arctan ∘ X
  have hf : Measurable f := Real.continuous_arctan.measurable.comp hX
  have hlp : MemLp f 2 P := MemLp.of_bound hf.aestronglyMeasurable 2
    (.of_forall fun ω => sc_bal_abs_arctan_le (X ω))
  have hz : variance f P = 0 := by
    rw [variance_eq_sub hlp]
    change (∫ ω, f ω ^ 2 ∂P) - (∫ ω, f ω ∂P) ^ 2 = 0
    simpa only [f, Function.comp_apply, pow_two, sub_eq_zero] using hmoment
  have hae := ae_eq_integral_of_variance_eq_zero hlp hz
  obtain ⟨ω₀, hω₀⟩ := hae.exists
  exact ⟨X ω₀, hae.mono fun ω hω => Real.arctan_injective (hω.trans hω₀.symm)⟩

end FPPLattice
