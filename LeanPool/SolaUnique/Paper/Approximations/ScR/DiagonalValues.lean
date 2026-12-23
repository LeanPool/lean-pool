/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Sobolev.SobolevSpaceValue
public import LeanPool.SolaUnique.Frozen.Basic.Trunc
import LeanPool.SolaUnique.Library.Common.Sobolev.Truncation
import LeanPool.SolaUnique.Library.Sobolev.DomainEmbedding.MeanPoincare
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Sc R: Diagonal Values -/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace PLaplace.Paper

/-- `eq:sc-R#diagonal-values`. The truncations chosen on the diagonal
converge in `L¹(Ω)` to the trace-removed cluster point. Natural index `l` represents the positive
manuscript index `l + 1`, and the heights are encoded by successors as in the strict diagonal. -/
theorem eq_sc_R.diagonal_values {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)]
    (hp : 2 < p)
    (w : ℕ → (Fin n → ℝ) → ℝ) (v₀ : (Fin n → ℝ) → ℝ)
    (k : ℕ → ℕ)
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0)) (c : ℝ)
    (d : ℕ → SobolevSpace Ω p) :
    let μ := volume.restrict (Ω : Set (Fin n → ℝ))
    let wt := fun l x => trunc ((k l : ℝ) + 1) (by positivity) (w l x)
    Integrable v₀ μ →
    (∀ l, Integrable (w l) μ) →
    (∀ l, (d l).value =ᵐ[μ] fun x => w l x - v₀ x) →
    (∀ l, ‖d l‖ ^ (p - 1) ≤ c * ε l) →
    (∀ l, ∫ x, |wt l x - w l x| ∂μ ≤ 1 / ((l : ℝ) + 1)) →
    (∀ l, Integrable (wt l) μ) ∧ Tendsto (fun l => eLpNorm (wt l - v₀) 1 μ) atTop (𝓝 0) := by
  dsimp only
  intro hv₀ hw hd hclose htrunc
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  let wt := fun l x => trunc ((k l : ℝ) + 1) (by positivity) (w l x)
  have hwt (l : ℕ) : Integrable (wt l) μ :=
    (hw l).abs.mono' ((continuous_trunc _ _).comp_aestronglyMeasurable (hw l).aestronglyMeasurable)
      (ae_of_all _ fun x => abs_trunc_le _ _ _)
  have hdPow : Tendsto (fun l => ‖d l‖ ^ (p - 1)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => by positivity) hclose (by simpa only [mul_zero] using hε.const_mul c)
  have hdp : Tendsto (fun l => ‖d l‖) atTop (𝓝 0) := by
    have hr : 0 < p - 1 := by linarith
    have ht := (Real.continuous_rpow_const (by positivity : 0 ≤ (p -
        1)⁻¹)).continuousAt.tendsto.comp hdPow
    rw [Real.zero_rpow (inv_ne_zero hr.ne')] at ht
    refine ht.congr (fun l => ?_)
    rw [Function.comp_apply, ← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hr.ne', Real.rpow_one]
  have hev (l : ℕ) :
      eLpNorm (fun x => (d l).value x) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal ‖d l‖ := by
    rw [← Lp.eNorm_def, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (WithLp.norm_fst_le (x := (d l).1))
  have hof : Tendsto ENNReal.ofReal (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.tendsto (0 : ℝ)
  have hdp' : Tendsto (fun l => eLpNorm (fun x => (d l).value x) (ENNReal.ofReal p) μ)
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hof.comp hdp)
      (fun _ => zero_le) hev
  have hd1 := DC3_tendsto_one Fact.out (fun l => Lp.aestronglyMeasurable (d l).value) hdp'
  have hdiff : Tendsto (fun l => eLpNorm (w l - v₀) 1 μ) atTop (𝓝 0) :=
    hd1.congr fun l => eLpNorm_congr_ae (hd l)
  have ht1 : Tendsto (fun l => eLpNorm (wt l - w l) 1 μ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hof.comp tendsto_one_div_add_atTop_nhds_zero_nat) (fun _ => zero_le) fun l => ?_
    have hI := (hwt l).sub (hw l)
    rw [eLpNorm_one_eq_lintegral_eNorm hI.aestronglyMeasurable, ←
        ofReal_integral_norm_eq_lintegral_eNorm hI]
    exact ENNReal.ofReal_le_ofReal (htrunc l)
  refine ⟨hwt, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using ht1.add hdiff) (fun _ => zero_le) fun l => ?_⟩
  rw [← sub_add_sub_cancel (wt l) (w l) v₀]
  exact eLpNorm_add_le le_rfl

end PLaplace.Paper

end
