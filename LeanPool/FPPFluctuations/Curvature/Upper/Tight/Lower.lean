/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Upper.Frame.Defs
public import LeanPool.FPPFluctuations.Curvature.Upper.Record.Defs
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
import LeanPool.FPPFluctuations.Curvature.Upper.Tight.Regime
import LeanPool.FPPFluctuations.Curvature.Upper.Tight.Kernel
import LeanPool.FPPFluctuations.Curvature.Upper.Tight.Minimum
import LeanPool.FPPFluctuations.Curvature.Upper.Local.Tail
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! Uniform lower tails for all pairs of endpoints and all compact center windows
(pl:1092, 1100). -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology

theorem upper_tight_penalized_pair_lower (μ : PtNorm 1) (σ : ℤ)
    (t p Q w : ℝ) (N : ℕ) (ω : Config 1) (φ ψ : ℝ → ℝ)
    (a b J m : ℝ) (hm : 0 ≤ m) (hφ : ∀ s, m * |s| ≤ φ s) (hψ : ∀ s, m * |s| ≤ ψ s)
    (i k : ℤ)
    (hfree : let W := w / (1 + (σ : ℝ) * t)
      ((-J - (|(i : ℝ) / W| + |((k : ℝ) - t * N / (1 + σ * t)) / W|) / 4 : ℝ) : EReal) ≤
        upperStripKernel μ σ t p Q 0 N ω i k) :
    let W := w / (1 + (σ : ℝ) * t)
    let X := (i : ℝ) / W
    let Y := ((k : ℝ) - t * N / (1 + σ * t)) / W
    (((m - 1 / 4) * (|X| + |Y|) - J - m * (|a| + |b|) : ℝ) : EReal) ≤
      upperStripKernel μ σ t p Q 0 N ω i k + ((φ (X - a) + ψ (Y - b) : ℝ) : EReal) := by
  intro W X Y
  have hh := upper_tight_pair_lower (a := a) (b := b) φ ψ hm (show -J - (|X| + |Y|) / 4 ≤
    -J - (|X| + |Y|) / 4 from le_rfl) hφ hψ
  refine (EReal.coe_le_coe_iff.mpr hh).trans ?_
  rw [EReal.coe_add]
  exact add_le_add_left hfree _

theorem upper_tight_lower_bound (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ) (hρ' : ρ < 1 / 2)
    (X₀ : ℝ) (n : ℕ → ℕ) (A x : ℕ → ℝ) (y : ℕ → ℤ) (σ : ℤ) (d : ℝ)
    (hA : Tendsto A atTop atTop) (hn : ∀ j, 1 ≤ n j) (hx : ∀ j, 1 ≤ x j ∧ x j ≤ X₀)
    (hy : ∀ j, |(y j : ℝ)| ≤ n j) (hreg : ∀ j, UpperRecordTail P μ ρ (n j) (A j))
    (hfail : ∀ j, ENNReal.ofReal (Real.exp (-x j)) <
      P {ω | envelopeB μ ρ (A j * x j) (n j) ((y j : ℝ) / n j) / 4 <
        |(passageTime ω 0 (vtx (n j) (y j)) : ℝ) - n j * slopeCost μ ((y j : ℝ) / n j)|})
    (hd : Tendsto (fun j => envelopeB μ ρ (A j * x j) (n j) ((y j : ℝ) / n j) /
      upperWidth μ ρ (A j * x j) (n j) ((y j : ℝ) / n j)) atTop (𝓝 d))
    (hσ : (σ = 0 ∧ (0 < d ∨ ∀ j, |upperSecant μ ρ (A j * x j) (n j) ((y j : ℝ) / n j)| ≤
        7 / 8 * μ.val (pt2 0 1))) ∨
      (d = 0 ∧ ∀ j, 7 / 8 * μ.val (pt2 0 1) <
        |upperSecant μ ρ (A j * x j) (n j) ((y j : ℝ) / n j)| ∧
        (σ : ℝ) = SignType.sign ((y j : ℝ) / n j)))
    (N : ℕ → ℕ) (h : ℝ) (hh : 0 < h)
    (hN : Tendsto (fun j => (N j : ℝ) / ((1 + σ * ((y j : ℝ) / n j)) * n j)) atTop (𝓝 h)) :
    let t (j : ℕ) := (y j : ℝ) / n j
    let Z (j : ℕ) := A j * x j
    let Q (j : ℕ) := envelopeB μ ρ (Z j) (n j) (t j)
    let w (j : ℕ) := upperWidth μ ρ (Z j) (n j) (t j)
    let p (j : ℕ) := upperSecant μ ρ (Z j) (n j) (t j)
    let Λ (j : ℕ) := 1 + (σ : ℝ) * t j
    let W (j : ℕ) := w j / Λ j
    let _H := h + 1
    ∀ ε : ℝ, 0 < ε → ∃ J : ℝ, 0 < J ∧ ∀ᶠ j in atTop,
      P {ω | ¬ ∀ i k : ℤ,
        ((-J - (|(i : ℝ) / W j| + |((k : ℝ) - t j * N j / Λ j) / W j|) / 4 : ℝ) : EReal) ≤
          upperStripKernel μ σ (t j) (p j) (Q j) 0 (N j) ω i k} ≤ ENNReal.ofReal ε := by
  intro t Z Q w p Λ W H ε hε
  obtain ⟨c, B, _, _, hc, _, _, hσ₁, _, _, _, hregime⟩ :=
    upper_tight_regime F hF P hP μ hμ ρ hρ hρ' X₀ n A x y σ d hA hn hx hy hreg hfail hd hσ N h hh hN
  let J := max B 0 / ε + 1
  have hJ : 0 < J := by dsimp [J]; positivity
  have hJε : max B 0 ≤ ε * J := by
    dsimp only [J]
    rw [mul_add, mul_one, mul_comm ε (_ / _), div_mul_cancel₀ _ hε.ne']
    exact le_add_of_nonneg_right hε.le
  refine ⟨J, hJ, ?_⟩
  filter_upwards [hregime] with j hj
  obtain ⟨_, _, hΛ, _, hQ, _, hNj, hNH, _, _, _, _, _, hmoment⟩ := hj
  let S := upperLocalShortfall μ σ (n j) (t j) (Q j) (w j) (p j) c (1 / 4) H 0
  have hS := measurable_upperLocalShortfall μ σ (n j) (t j) (Q j) (w j) (p j) c (1 / 4) H 0
  have hm := meas_ge_le_lintegral_div (μ := P) hS.aemeasurable
    (ENNReal.ofReal_pos.mpr hJ).ne' ENNReal.ofReal_ne_top
  have hdiv : ENNReal.ofReal B / ENNReal.ofReal J ≤ ENNReal.ofReal ε := by
    rw [ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr hJ).ne')
      (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul hε.le]
    exact ENNReal.ofReal_le_ofReal ((le_max_left B 0).trans hJε)
  refine (measure_mono ?_).trans (hm.trans ((ENNReal.div_le_div_right hmoment _).trans hdiv))
  intro ω hω
  change ENNReal.ofReal J ≤ S ω
  by_contra! hsmall
  have hJ' : (S ω).toReal ≤ J := by
    simpa only [ENNReal.toReal_ofReal hJ.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top
      hsmall.le
  apply hω
  intro i k
  have hn' : 0 < (n j : ℝ) := by exact_mod_cast zero_lt_one.trans_le (hn j)
  refine le_trans (EReal.coe_le_coe_iff.mpr ?_) (upper_tight_kernel_lower μ σ hσ₁
    (n j) (t j) (Q j) (w j) (p j) c H hn' hQ hc.le (by dsimp [H]; positivity)
    (zero_lt_one.trans_le hΛ) (N j) hNj hNH ω (hsmall.trans ENNReal.ofReal_lt_top) i k)
  change -J - _ ≤ -(S ω).toReal - _
  exact sub_le_sub_right (neg_le_neg hJ') _

end FPPCurvature
