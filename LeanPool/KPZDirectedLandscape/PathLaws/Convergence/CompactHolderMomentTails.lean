/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.KolmogorovChentsov.Metric.CountableBound
public import LeanPool.KPZDirectedLandscape.PathLaws.KolmogorovChentsov.Metric.Transfer
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic

/-! Uniform Hölder tails from the countable Kolmogorov–Chentsov moment bound. -/

@[expose] public section

namespace PathLaws

open MeasureTheory
open scoped ENNReal NNReal

/-- The countable Kolmogorov–Chentsov bound `kc_metric_countable_bound` gives
uniform Hölder tails for continuous-path laws. -/
theorem uniform_holder_tails_of_increment_moments
    {K : Type*} [MetricSpace K] [CompactSpace K]
    (C₀ Q ν q A : ℝ) (hC₀ : 0 < C₀) (hQ : 0 < Q) (hν : 0 < ν)
    (hQq : Q < q) (hA : 0 < A)
    (hcov : ∀ η : ℝ≥0, 0 < η → (η : ℝ) ≤ Metric.diam (Set.univ : Set K) →
      (Metric.coveringNumber η (Set.univ : Set K) : ℝ≥0∞) ≤
        ENNReal.ofReal (C₀ * (η : ℝ) ^ (-Q)))
    {ι : Type*} (μ : ι → Measure C(K, ℝ))
    (hmom : ∀ i x y, ∫⁻ f, ENNReal.ofReal (dist (f x) (f y) ^ ν) ∂(μ i) ≤
      ENNReal.ofReal (A * dist x y ^ q))
    (θ : ℝ) (hθ : θ ∈ Set.Ioo 0 ((q - Q) / ν)) (ε : ℝ) (hε : 0 < ε) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ i, μ i {f | ∃ x y, L * dist x y ^ θ < dist (f x) (f y)} ≤
      ENNReal.ofReal ε := by
  classical
  -- Apply the countable bound to evaluation on one dense set.
  have htb : TotallyBounded (Set.univ : Set K) := isCompact_univ.totallyBounded
  have : TopologicalSpace.SeparableSpace K :=
    TopologicalSpace.isSeparable_univ_iff.mp htb.isSeparable
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense K
  have : Countable ↥D := hDc.to_subtype
  obtain ⟨B, hB⟩ := kc_metric_countable_bound C₀ Q ν q hC₀ hQ hν hQq
  let Z : C(K, ℝ) → ℝ≥0∞ := fun f =>
    ⨆ (u : ↥D) (v : ↥D) (_ : u ≠ v),
      ENNReal.ofReal (dist (f u) (f v) ^ ν / dist (u : K) v ^ (θ * ν))
  have hZ : Measurable Z := by
    apply Measurable.iSup; intro u
    apply Measurable.iSup; intro v
    apply Measurable.iSup; intro _
    exact ((((ContinuousMap.measurable_eval (u : K)).dist
      (ContinuousMap.measurable_eval (v : K))).pow_const ν).div_const _).ennreal_ofReal
  have hbound : ∀ i, ∫⁻ f, Z f ∂(μ i) ≤
      ENNReal.ofReal (A * B θ (Metric.diam (Set.univ : Set K))) := by
    intro i
    exact hB K htb hcov ℝ C(K, ℝ) (μ i) (fun x f => f x)
      (fun x => ContinuousMap.measurable_eval x) A hA (hmom i) θ hθ D hDc
  -- Choose a common positive cutoff whose Markov bound is at most ε.
  let M := max (A * B θ (Metric.diam (Set.univ : Set K))) 0
  let R := M / ε + 1
  have hM : 0 ≤ M := le_max_right _ _
  have hR : 0 < R := by dsimp [R]; positivity
  have hMR : M ≤ ε * R := by dsimp [R]; field_simp; nlinarith
  refine ⟨R ^ (1 / ν), Real.rpow_nonneg hR.le _, fun i => ?_⟩
  have htail : μ i {f | ENNReal.ofReal R ≤ Z f} ≤ ENNReal.ofReal ε := by
    calc
      _ ≤ (∫⁻ f, Z f ∂(μ i)) / ENNReal.ofReal R :=
        meas_ge_le_lintegral_div hZ.aemeasurable ((ENNReal.ofReal_pos.mpr hR).ne')
          ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal M / ENNReal.ofReal R := by
        gcongr
        exact (hbound i).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
      _ ≤ ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_div_of_pos hR]
        exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hR).2 (by nlinarith))
  -- Transfer the dense-set bound to all pairs and undo the positive power.
  apply (measure_mono ?_).trans htail
  intro f hf
  by_contra hn
  have hsmall : Z f ≤ ENNReal.ofReal R := le_of_not_ge hn
  obtain ⟨x, y, hxy⟩ := hf
  by_cases hne : x = y
  · subst y
    simp only [dist_self, Real.zero_rpow hθ.1.ne', mul_zero, lt_self_iff_false] at hxy
  have hd : 0 < dist x y := dist_pos.mpr hne
  have hratio : dist (f x) (f y) ^ ν / dist x y ^ (θ * ν) ≤ R := by
    apply (ENNReal.ofReal_le_ofReal_iff hR.le).mp
    have hterm : ENNReal.ofReal (dist (f x) (f y) ^ ν / dist x y ^ (θ * ν)) ≤
        (⨆ (u : K) (v : K) (_ : u ≠ v), ENNReal.ofReal (dist (f u) (f v) ^ ν / dist u v ^ (θ * ν)))
          :=
      le_iSup_of_le x (le_iSup_of_le y (le_iSup_of_le hne le_rfl))
    exact hterm.trans
      ((iSup_dist_rpow_div_le_of_dense hD f.continuous hν).trans hsmall)
  have hpow : dist (f x) (f y) ^ ν ≤ (R ^ (1 / ν) * dist x y ^ θ) ^ ν := by
    rw [Real.mul_rpow (Real.rpow_nonneg hR.le _) (Real.rpow_nonneg hd.le _),
      ← Real.rpow_mul hR.le, one_div_mul_cancel hν.ne', Real.rpow_one,
      ← Real.rpow_mul hd.le]
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hd _)).mp hratio
  exact (not_lt_of_ge ((Real.rpow_le_rpow_iff dist_nonneg
    (mul_nonneg (Real.rpow_nonneg hR.le _) (Real.rpow_nonneg hd.le _)) hν).mp hpow)) hxy

end PathLaws
