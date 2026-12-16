/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ProxySurgeryMeanAuxBasic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Excess costs and convergence for `proxy_surgery_mean` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.ProxySurgeryMean

theorem finite_mean (F : Measure ℝ≥0) [IsProbabilityMeasure F] {p : ℝ} (hp : 1 < p)
    (hm : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞) : ∫⁻ t, (t : ℝ≥0∞) ∂F < ∞ := by
  have h : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ 1 + (t : ℝ≥0∞) ^ p := by
    intro t
    rcases le_total (t : ℝ≥0∞) 1 with ht | ht
    · exact ht.trans le_self_add
    · calc
        (t : ℝ≥0∞) = (t : ℝ≥0∞) ^ (1 : ℝ) := (ENNReal.rpow_one _).symm
        _ ≤ (t : ℝ≥0∞) ^ p := ENNReal.rpow_le_rpow_of_exponent_le ht hp.le
        _ ≤ 1 + (t : ℝ≥0∞) ^ p := le_add_self
  calc
    ∫⁻ t, (t : ℝ≥0∞) ∂F ≤ ∫⁻ t, (1 + (t : ℝ≥0∞) ^ p) ∂F := lintegral_mono h
    _ = 1 + ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F := by simp
    _ < ⊤ := ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, hm⟩

theorem measurable_minPerimeter (u : ℤ × ℤ) :
    Measurable fun ω : Config => minPerimeterCost ω u := by
  have heq : (fun ω : Config => minPerimeterCost ω u) =
      perimeterRadii.inf' ⟨2, by simp [perimeterRadii]⟩
        (fun r => fun ω : Config => perimeterCost ω u r) := by
    funext ω
    exact (Finset.apply_inf'_eq_inf'_comp
      (f := fun r => fun ω : Config => perimeterCost ω u r)
      ⟨2, by simp [perimeterRadii]⟩ (fun f => f ω) (fun _ _ => rfl)).symm
  rw [heq]
  exact Finset.inf'_induction (p := fun f : Config → ℝ≥0 => Measurable f) _ _
    (fun _ h₁ _ h₂ => h₁.inf h₂) (fun r _ => measurable_perimeterCost u r)

theorem excess_mul_pow (s M : ℝ≥0) : (s - M) * M ^ 63 ≤ s ^ 64 := by
  by_cases h : M ≤ s
  · calc
      (s - M) * M ^ 63 ≤ s * s ^ 63 := mul_le_mul' tsub_le_self (pow_le_pow_left' h 63)
      _ = s ^ 64 := (pow_succ' s 63).symm
  · rw [tsub_eq_zero_of_le (le_of_not_ge h), zero_mul]
    exact zero_le

theorem integral_excess_perimeter (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) (hPF : IsIIDWeights P F) (u : ℤ × ℤ) (M : ℝ≥0) (hM : M ≠ 0) :
    ∫⁻ ω, ((minPerimeterCost ω u - M : ℝ≥0) : ℝ≥0∞) ∂P ≤
      (520 * ∫⁻ t, (t : ℝ≥0∞) ∂F) ^ 64 / (M : ℝ≥0∞) ^ 63 := by
  apply (ENNReal.le_div_iff_mul_le (Or.inl (pow_ne_zero _ (by exact_mod_cast hM)))
    (Or.inl (ENNReal.pow_ne_top (by finiteness)))).2
  rw [← lintegral_mul_const' _ _ (ENNReal.pow_ne_top (by finiteness))]
  exact (lintegral_mono (fun ω => by
    simpa only [ENNReal.coe_mul, ENNReal.coe_pow] using
      (ENNReal.coe_le_coe.mpr (excess_mul_pow (minPerimeterCost ω u) M)))).trans
    (moment_minPerimeter P F hPF u)

/-- Quarter-power length scale of the proxy surgery. -/
noncomputable def scale (R : ℕ) : ℝ≥0 := (R : ℝ≥0) ^ (1 / 4 : ℝ)

theorem scale_atTop : Tendsto scale atTop atTop :=
  (NNReal.tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop

theorem scale_fourth (R : ℕ) : scale R ^ 4 = (R : ℝ≥0) := by
  simpa only [scale, Nat.cast_ofNat, one_div] using
    NNReal.rpow_inv_natCast_pow (R : ℝ≥0) (by decide : (4 : ℕ) ≠ 0)

theorem scale_pos {R : ℕ} (hR : 1 ≤ R) : 0 < scale R := by
  exact NNReal.rpow_pos (show (0 : ℝ≥0) < R by exact_mod_cast (show 0 < R by omega))

theorem tail_tendsto (F : Measure ℝ≥0) (hfin : ∫⁻ t, (t : ℝ≥0∞) ∂F < ∞) :
    Tendsto (fun R => ∫⁻ t, ((t - scale R : ℝ≥0) : ℝ≥0∞) ∂F) atTop (𝓝 0) := by
  have h := tendsto_lintegral_of_dominated_convergence (μ := F)
    (F := fun R t => ((t - scale R : ℝ≥0) : ℝ≥0∞))
    (f := fun _ => 0) (fun t : ℝ≥0 => (t : ℝ≥0∞))
    (fun R => (measurable_id.sub (measurable_const (a := scale R))).coe_nnreal_ennreal)
    (fun R => Filter.Eventually.of_forall fun t => ENNReal.coe_le_coe.mpr tsub_le_self)
    hfin.ne ?_
  · simpa only [lintegral_zero] using h
  · apply Filter.Eventually.of_forall
    intro t
    apply tendsto_const_nhds.congr'
    filter_upwards [scale_atTop.eventually (eventually_ge_atTop t)] with R hR
    simp only [tsub_eq_zero_of_le hR, ENNReal.coe_zero]

theorem bulk_tendsto (D : ℝ≥0∞) (hD : D ≠ ⊤) :
    Tendsto (fun R => D / (scale R : ℝ≥0∞) ^ 55) atTop (𝓝 0) := by
  have htop : Tendsto (fun R => (scale R : ℝ≥0∞) ^ 55) atTop (𝓝 ⊤) := by
    apply ENNReal.tendsto_coe_nhds_top.mpr
    exact (tendsto_pow_atTop (by decide : (55 : ℕ) ≠ 0)).comp scale_atTop
  simpa only [ENNReal.div_top] using
    (ENNReal.Tendsto.div tendsto_const_nhds (Or.inr ENNReal.top_ne_zero) htop (Or.inr hD))

end AhlbergHoffman.Strict.Improvement.ProxySurgeryMean
