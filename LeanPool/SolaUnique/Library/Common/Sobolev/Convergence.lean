/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Definitions
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import LeanPool.SolaUnique.Library.Common.CoordinateGeometry

/-!
# Convergence of Sobolev graph elements
-/

public section

namespace PLaplace

section

open MeasureTheory Filter Topology
variable {n : ℕ}

/-- Dominated convergence in `Lʳ`: a.e. convergence under a common `Lʳ` majorant gives
convergence in `Lʳ`. -/
theorem tendsto_Lp_of_dominated {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {r : ℝ} [Fact (1 ≤ r)]
    (f : ℕ → Lp E (ENNReal.ofReal r) μ) (g : Lp E (ENNReal.ofReal r) μ)
    (H : Lp ℝ (ENNReal.ofReal r) μ)
    (hb : ∀ᵐ x ∂μ, (∀ m, ‖f m x‖ ≤ H x) ∧ ‖g x‖ ≤ H x)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun m => f m x) atTop (𝓝 (g x))) :
    Tendsto f atTop (𝓝 g) := by
  have hr : 1 ≤ r := Fact.out
  have hr0 : 0 < r := by linarith
  have hp0 : ENNReal.ofReal r ≠ 0 := by simpa using hr0
  have hptop : ENNReal.ofReal r ≠ ⊤ := ENNReal.ofReal_ne_top
  have hpr : (ENNReal.ofReal r).toReal = r := ENNReal.toReal_ofReal hr0.le
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  have heq : ∀ m, eLpNorm (⇑(f m) - ⇑g) (ENNReal.ofReal r) μ =
      (∫⁻ x, ‖(⇑(f m) - ⇑g) x‖ₑ ^ r ∂μ) ^ (1 / r) := fun m => by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop
      ((Lp.aestronglyMeasurable (f m)).sub (Lp.aestronglyMeasurable g)), hpr]
  simp_rw [heq]
  have hfin : ∫⁻ x, ‖H x‖ₑ ^ r ∂μ ≠ ⊤ := by
    have := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp0 hptop (Lp.eLpNorm_lt_top H)
    rw [hpr] at this
    exact this.ne
  have hlim : Tendsto (fun m => ∫⁻ x, ‖(⇑(f m) - ⇑g) x‖ₑ ^ r ∂μ) atTop
      (𝓝 (∫⁻ _, (0 : ENNReal) ∂μ)) := by
    refine tendsto_lintegral_of_dominated_convergence' (fun x => (2 * ‖H x‖ₑ) ^ r)
      (fun m => ((Lp.aestronglyMeasurable (f m)).sub
        (Lp.aestronglyMeasurable g)).eNorm.pow_const r) (fun m => ?_) ?_ ?_
    · filter_upwards [hb] with x hx
      refine ENNReal.rpow_le_rpow ?_ hr0.le
      rw [Pi.sub_apply, ← ofReal_norm, ← ofReal_norm,
        show (2 : ENNReal) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 := hx.1 m
      have h2 := hx.2
      have h3 : H x ≤ ‖H x‖ := Real.le_norm_self _
      linarith [norm_sub_le (f m x) (g x)]
    · simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le]
      rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hr0.le (by simp))]
      exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hr0.le (by simp)) hfin
    · filter_upwards [hl] with x hx
      have h0 : Tendsto (fun m => f m x - g x) atTop (𝓝 0) := by
        simpa using hx.sub_const (g x)
      have h1 := (continuous_eNorm.tendsto (0 : E)).comp h0
      have h2 := (ENNReal.continuous_rpow_const (y := r)).tendsto _ |>.comp h1
      simp only [eNorm_zero, ENNReal.zero_rpow_of_pos hr0] at h2
      exact h2
  rw [lintegral_zero] at hlim
  have := (ENNReal.continuous_rpow_const (y := 1 / r)).tendsto _ |>.comp hlim
  rwa [ENNReal.zero_rpow_of_pos (by positivity)] at this

/-- Convergence in the graph follows from convergence of values and of gradients. -/
theorem tendsto_of_sobolev_components {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ} [Fact (1
    ≤ r)]
    {z : ℕ → SobolevSpace Ω r} {z₀ : SobolevSpace Ω r}
    (hv : Tendsto (fun m => (z m).value) atTop (𝓝 z₀.value))
    (hg : Tendsto (fun m => (z m).grad) atTop (𝓝 z₀.grad)) :
    Tendsto z atTop (𝓝 z₀) := by
  rw [Topology.IsInducing.subtypeVal.tendsto_nhds_iff,
    (WithLp.homeomorphProd _ _ _).isInducing.tendsto_nhds_iff]
  exact hv.prodMk_nhds hg

/-- The gradient map of the graph is continuous. -/
theorem continuous_sobolev_grad {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ} [Fact (1 ≤ r)] :
    Continuous fun w : SobolevSpace Ω r => w.grad :=
  continuous_snd.comp ((WithLp.prod_continuous_ofLp _ _ _).comp continuous_subtype_val)

/-- The value map of the graph is continuous. -/
theorem continuous_sobolev_value {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ} [Fact (1 ≤ r)] :
    Continuous fun w : SobolevSpace Ω r => w.value :=
  continuous_fst.comp ((WithLp.prod_continuous_ofLp _ _ _).comp continuous_subtype_val)

end


open MeasureTheory Filter Topology in
open scoped ENNReal in
/-- Coordinate fields converging to zero in Lᵖ have Euclidean lengths converging to zero. -/
theorem len_tendsto {n : ℕ} {μ : Measure (Fin n → ℝ)}
    {s : ℝ≥0∞} {F : ℕ → (Fin n → ℝ) → (Fin n → ℝ)}
    (hFm : ∀ j, AEStronglyMeasurable (F j) μ)
    (hF : Tendsto (fun j => eLpNorm (F j) s μ) atTop (𝓝 0)) :
    Tendsto (fun j => eLpNorm (fun x => len (F j x)) s μ) atTop (𝓝 0) := by
  let e := (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap
  have hbound (j : ℕ) :
      eLpNorm (fun x => len (F j x)) s μ ≤ ENNReal.ofReal ‖e‖ * eLpNorm (F j) s μ := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (continuous_len.comp_aestronglyMeasurable (hFm j))
      (Eventually.of_forall fun x => ?_) s
    rw [Real.norm_eq_abs, abs_of_nonneg (len_nonneg _), ← norm_symm_eq_len]
    exact e.le_opNorm (F j x)
  have hc : Tendsto (fun j => ENNReal.ofReal ‖e‖ * eLpNorm (F j) s μ) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ‖e‖) hF (Or.inr ENNReal.ofReal_ne_top)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc (fun _ => bot_le) hbound
end PLaplace

end
