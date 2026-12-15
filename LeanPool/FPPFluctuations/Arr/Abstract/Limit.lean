/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Arr.Abstract.Limit.Composition
public import LeanPool.FPPFluctuations.Arr.Abstract.Limit.Independence
public import LeanPool.FPPFluctuations.Arr.Defs
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import LeanPool.FPPFluctuations.Arr.Abstract.Compact
import LeanPool.FPPFluctuations.Arr.Abstract.Integral
import LeanPool.FPPFluctuations.Arr.Abstract.Tight.Portmanteau
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! # Limit assemblies for the field-array laws

Continuity of pushforward gives stationarity, and the open-set transfer gives time continuity.
Uniform
square moments give convergence of each pressure term, and summable domination
passes the pressure inequality to the limit. The supporting modules give
composition and independence on consecutive intervals.
-/

public section

open Filter MeasureTheory Topology
open scoped ENNReal

namespace FPPFluctuations.Arr

/-- Time stationarity passes to the limit. -/
theorem map_timeShift_of_tendsto {ν : ℕ → ProbabilityMeasure FieldArray}
    {μ : ProbabilityMeasure FieldArray} (hν : Tendsto ν atTop (𝓝 μ)) (r : ℚ)
    (h : ∀ᶠ k in atTop, (ν k : Measure FieldArray).map (timeShift r) = ν k) :
    (μ : Measure FieldArray).map (timeShift r) = μ := by
  have hm := μ.tendsto_map_of_tendsto_of_continuous ν hν (continuous_timeShift r)
  have he : (fun k => (ν k).map (timeShift r)) =ᶠ[atTop] ν :=
    h.mono fun _ hk => Subtype.ext hk
  have heq : μ.map (timeShift r) = μ := tendsto_nhds_unique hm (hν.congr' he.symm)
  exact congrArg (fun m : ProbabilityMeasure FieldArray => (m : Measure FieldArray)) heq

/-- Time continuity in probability passes to the limit (R2-2, the limit side). -/
theorem tendstoInMeasure_eval_of_tendsto {ν : ℕ → ProbabilityMeasure FieldArray}
    {μ : ProbabilityMeasure FieldArray} (hν : Tendsto ν atTop (𝓝 μ))
    (hmod : ∀ (p : TimePair) (x y η ε : ℝ), 0 < η → 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ q : TimePair, |(q.u : ℝ) - p.u| ≤ δ → |(q.v : ℝ) - p.v| ≤ δ → ∀ᶠ k in atTop,
        (ν k : Measure FieldArray) {ζ | η < |ζ p (x, y) - ζ q (x, y)|} ≤ ENNReal.ofReal ε)
    (p : TimePair) (x y : ℝ) (q : ℕ → TimePair)
    (hu : Tendsto (fun k => ((q k).u : ℝ)) atTop (𝓝 (p.u : ℝ)))
    (hv : Tendsto (fun k => ((q k).v : ℝ)) atTop (𝓝 (p.v : ℝ))) :
    TendstoInMeasure (μ : Measure FieldArray) (fun k (ζ : FieldArray) => ζ (q k) (x, y)) atTop
      (fun ζ => ζ p (x, y)) := by
  rw [tendstoInMeasure_iff_dist]
  intro η hη
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  obtain ⟨e, he, heε⟩ : ∃ e : ℝ, 0 < e ∧ ENNReal.ofReal e < ε := by
    by_cases ht : ε = ∞
    · exact ⟨1, one_pos, ht ▸ ENNReal.ofReal_lt_top⟩
    · have hpos := ENNReal.toReal_pos hε.ne' ht
      refine ⟨ε.toReal / 2, half_pos hpos, ?_⟩
      conv_rhs => rw [← ENNReal.ofReal_toReal ht]
      exact ENNReal.ofReal_lt_ofReal_iff'.mpr ⟨half_lt_self hpos, hpos⟩
  obtain ⟨δ, hδ, hmodδ⟩ := hmod p x y (η / 2) e (half_pos hη) he
  filter_upwards [Metric.tendsto_nhds.mp hu δ hδ, Metric.tendsto_nhds.mp hv δ hδ] with k huk hvk
  rw [Real.dist_eq] at huk hvk
  have hc (p' : TimePair) : Continuous fun ζ : FieldArray => ζ p' (x, y) :=
    (continuous_eval_const (x, y)).comp (continuous_apply p')
  have hopen : IsOpen {ζ : FieldArray | η / 2 < |ζ p (x, y) - ζ (q k) (x, y)|} :=
    isOpen_lt continuous_const ((hc p).sub (hc (q k))).abs
  calc
    _ ≤ (μ : Measure FieldArray) {ζ | η / 2 < |ζ p (x, y) - ζ (q k) (x, y)|} := by
      apply measure_mono
      intro ζ hζ
      change η ≤ dist (ζ (q k) (x, y)) (ζ p (x, y)) at hζ
      rw [dist_comm, Real.dist_eq] at hζ
      exact (half_lt_self hη).trans_le hζ
    _ ≤ ENNReal.ofReal e :=
      measure_le_of_tendsto_of_isOpen hν hopen (hmodδ (q k) huk.le hvk.le)
    _ ≤ ε := heε.le

private theorem arr_integrable_of_square_moment {m : Measure FieldArray} [IsProbabilityMeasure m]
    {f : FieldArray → ℝ} (hf : Measurable f) (hn : ∀ a, 0 ≤ f a)
    (hs : (∫⁻ a, ENNReal.ofReal (f a ^ 2) ∂m) < ∞) : Integrable f m := by
  refine ⟨hf.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hn)).mpr ?_⟩
  calc
    _ ≤ ∫⁻ a, ENNReal.ofReal (f a ^ 2) + 1 ∂m := by
      apply lintegral_mono
      intro a
      change ENNReal.ofReal (f a) ≤ ENNReal.ofReal (f a ^ 2) + 1
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (sq_nonneg _) zero_le_one]
      exact ENNReal.ofReal_le_ofReal (by nlinarith only [sq_nonneg (f a - 1)])
    _ < ∞ := by
      rw [lintegral_add_left ((hf.pow_const 2).ennreal_ofReal), lintegral_const, measure_univ,
        mul_one]
      exact ENNReal.add_lt_top.mpr ⟨hs, ENNReal.one_lt_top⟩

private theorem arr_tendsto_lintegral_of_square_moment {ν : ℕ → ProbabilityMeasure FieldArray}
    {μ : ProbabilityMeasure FieldArray} (hν : Tendsto ν atTop (𝓝 μ))
    {f : FieldArray → ℝ} (hf : Continuous f) (hn : ∀ a, 0 ≤ f a)
    {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hs : ∀ᶠ k in atTop, ∫⁻ a, ENNReal.ofReal (f a ^ 2) ∂(ν k : Measure FieldArray) ≤ C) :
    Tendsto (fun k => ∫⁻ a, ENNReal.ofReal (f a) ∂(ν k : Measure FieldArray)) atTop
      (𝓝 (∫⁻ a, ENNReal.ofReal (f a) ∂(μ : Measure FieldArray))) := by
  have hμ := lintegral_le_of_tendsto hν (hf.pow 2) (fun a => sq_nonneg (f a)) hs
  have hμi := arr_integrable_of_square_moment hf.measurable hn (hμ.trans_lt hC.lt_top)
  rw [← ofReal_integral_eq_lintegral_ofReal hμi (ae_of_all _ hn)]
  apply (ENNReal.tendsto_ofReal (tendsto_integral_of_tendsto_of_sq hν hf hC hs)).congr'
  filter_upwards [hs] with k hk
  exact ofReal_integral_eq_lintegral_ofReal
    (arr_integrable_of_square_moment hf.measurable hn (hk.trans_lt hC.lt_top)) (ae_of_all _ hn)

/-- (pressure) in the limit (l.293): the prelimit inequality for the truncated cell minima `Y k j`,
which eventually equal the field functional `cellMin` at each fixed `j`, with a summable
domination and second moments at each fixed `j`. -/
theorem pressure_of_tendsto {ν : ℕ → ProbabilityMeasure FieldArray}
    {μ : ProbabilityMeasure FieldArray} (hν : Tendsto ν atTop (𝓝 μ)) (p : TimePair) {h lam : ℝ}
    (hh : 0 < h) (_hlam : 0 < lam) (b₀ : ℕ) (_hb₀ : 0 < b₀) (Y : ℕ → ℤ → FieldArray → ℝ)
    (hpre : ∀ᶠ k in atTop, 1 ≤ ∑' j : ℤ,
      (∫⁻ ζ, ENNReal.ofReal (Real.exp (-lam * Y k j ζ)) ∂(ν k : Measure FieldArray)) ^ ((b₀ : ℝ)⁻¹))
    (heq : ∀ j : ℤ, ∀ᶠ k in atTop, Y k j = fun ζ => cellMin ζ p h j)
    (g : ℤ → ℝ≥0∞) (hg : ∑' j, g j ≠ ∞)
    (hdom : ∀ᶠ k in atTop, ∀ j : ℤ,
      (∫⁻ ζ, ENNReal.ofReal (Real.exp (-lam * Y k j ζ)) ∂(ν k : Measure FieldArray)) ^ ((b₀ : ℝ)⁻¹)
      ≤ g j)
    (hui : ∀ j : ℤ, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ᶠ k in atTop,
      ∫⁻ ζ, ENNReal.ofReal (Real.exp (-2 * lam * cellMin ζ p h j)) ∂(ν k : Measure FieldArray) ≤ C)
      :
    1 ≤ ∑' j : ℤ,
      (∫⁻ ζ, ENNReal.ofReal (Real.exp (-lam * cellMin ζ p h j)) ∂(μ : Measure FieldArray)) ^ ((b₀ :
      ℝ)⁻¹) := by
  let a (k : ℕ) (j : ℤ) := (∫⁻ ζ, ENNReal.ofReal (Real.exp (-lam * Y k j ζ))
    ∂(ν k : Measure FieldArray)) ^ ((b₀ : ℝ)⁻¹)
  let A (j : ℤ) := (∫⁻ ζ, ENNReal.ofReal (Real.exp (-lam * cellMin ζ p h j))
    ∂(μ : Measure FieldArray)) ^ ((b₀ : ℝ)⁻¹)
  have hlim (j : ℤ) : Tendsto (fun k => a k j) atTop (𝓝 (A j)) := by
    let f (ζ : FieldArray) := Real.exp (-lam * cellMin ζ p h j)
    obtain ⟨C, hC, hsq⟩ := hui j
    have hf : Continuous f := ((continuous_cellMin p hh.le j).const_mul (-lam)).rexp
    have hs : ∀ᶠ k in atTop, ∫⁻ ζ, ENNReal.ofReal (f ζ ^ 2) ∂(ν k : Measure FieldArray) ≤ C := by
      have he (ζ : FieldArray) : f ζ ^ 2 = Real.exp (-2 * lam * cellMin ζ p h j) := by
        dsimp only [f]
        rw [pow_two, ← Real.exp_add]
        congr 1
        ring
      simpa only [he] using hsq
    have hF := arr_tendsto_lintegral_of_square_moment hν hf (fun ζ => (Real.exp_pos _).le) hC hs
    apply ((ENNReal.continuous_rpow_const.tendsto _).comp hF).congr'
    exact (heq j).mono fun k hk => by simp only [Function.comp_apply, a, hk, f]
  have hgfin (j : ℤ) : g j ≠ ∞ := ((le_tsum g j).trans_lt hg.lt_top).ne
  have hA (j : ℤ) : A j ≤ g j := le_of_tendsto (hlim j) (hdom.mono fun _ hk => hk j)
  have hAfin (j : ℤ) : A j ≠ ∞ := ((hA j).trans_lt (hgfin j).lt_top).ne
  have hlimR (j : ℤ) : Tendsto (fun k => (a k j).toReal) atTop (𝓝 (A j).toReal) :=
    (ENNReal.continuousAt_toReal (hAfin j)).tendsto.comp (hlim j)
  have hbound : ∀ᶠ k in atTop, ∀ j, ‖(a k j).toReal‖ ≤ (g j).toReal :=
    hdom.mono fun k hk j => by
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_mono (hgfin j) (hk j)
  have hsum := tendsto_tsum_of_dominated_convergence (ENNReal.summable_toReal hg) hlimR hbound
  have hsum_ge : (1 : ℝ) ≤ ∑' j, (A j).toReal := by
    apply ge_of_tendsto hsum
    filter_upwards [hpre, hdom] with k hk hdk
    change 1 ≤ ∑' j, a k j at hk
    rw [← ENNReal.tsum_toReal_eq (fun j => ((hdk j).trans_lt (hgfin j).lt_top).ne)]
    have hfin : (∑' j, a k j) ≠ ∞ :=
      ((tsum_le_tsum hdk).trans_lt hg.lt_top).ne
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hfin hk
  change 1 ≤ ∑' j, A j
  rw [← ENNReal.tsum_toReal_eq hAfin] at hsum_ge
  calc
    1 ≤ ENNReal.ofReal (∑' j, A j).toReal := by
      simpa only [ENNReal.ofReal_one] using
        ENNReal.ofReal_le_ofReal hsum_ge
    _ ≤ ∑' j, A j := ENNReal.ofReal_toReal_le

end FPPFluctuations.Arr
