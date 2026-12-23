/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Sobolev.ACL.Defs
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Defs
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Truncation
public import LeanPool.SolaUnique.Frozen.Basic.Trunc
public import LeanPool.SolaUnique.Frozen.Sobolev.MemSobolev
public import LeanPool.SolaUnique.Frozen.Sobolev.ZeroTraceSubspace
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Truncation tends to the identity in the Sobolev graph

For `w ∈ W^{1,r}(Ω)` and `z k` the truncation `T_k w` at each height `k > 0`, `z k → w` in the
graph norm as `k → +∞` (`tendsto_truncW`), including `r = 1`.

The topology of the graph is the subspace topology of the `r`-product `WithLp`, whose topology is
the product topology, so it suffices that the value and the gradient components converge in `Lʳ`.
Since the truncation relation holds only almost everywhere for each height, the limit along
`atTop` on `ℝ` is checked along sequences of heights (`tendsto_iff_seq_tendsto`), where the
countably many null sets can be discarded at once. Along a sequence, each component converges by
dominated convergence for `eLpNorm` (`T6_tendsto_Lp_of_dominated`): the differences
`T_k(w) - w` and `1_{|w| ≥ k} grad w` are dominated by `|w|` and `|grad w|`
(`T6_abs_trunc_sub_le`, `T6_norm_ite_sub_le`) and vanish once `k > |w(x)|`
`T6_trunc_eq_self`.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace

section T6Helpers

/-- `T_k t = t` when `|t| ≤ k`. -/
theorem T6_trunc_eq_self (k : ℝ) (hk : 0 < k) {t : ℝ} (ht : |t| ≤ k) : trunc k hk t = t := by
  unfold trunc
  rw [min_eq_left (abs_le.1 ht).2, max_eq_right (abs_le.1 ht).1]

/-- `|T_k t - t| ≤ |t|`. -/
theorem T6_abs_trunc_sub_le (k : ℝ) (hk : 0 < k) (t : ℝ) : |trunc k hk t - t| ≤ |t| := by
  unfold trunc
  rcases le_total t k with h1 | h1
  · rw [min_eq_left h1]
    rcases le_total (-k) t with h2 | h2
    · rw [max_eq_right h2, sub_self, abs_zero]
      exact abs_nonneg t
    · rw [max_eq_left h2, abs_of_nonneg (by linarith), abs_of_neg (by linarith)]
      linarith
  · rw [min_eq_right h1, max_eq_right (by linarith : -k ≤ k), abs_of_nonpos (by linarith),
      abs_of_pos (by linarith)]
    linarith

/-- `‖(if P then g else 0) - g‖ ≤ ‖g‖`. -/
theorem T6_norm_ite_sub_le {E : Type*} [NormedAddCommGroup E] (P : Prop) [Decidable P] (g : E) :
    ‖(if P then g else 0) - g‖ ≤ ‖g‖ := by
  split_ifs
  · rw [sub_self, norm_zero]
    exact norm_nonneg g
  · rw [zero_sub, norm_neg]

/-- Dominated convergence in `Lᵖ`, `p < ∞`: if `‖F i - f‖ ≤ ‖f‖` a.e. eventually and
`F i → f` a.e. along a countably generated filter, then `F i → f` in `Lᵖ`. -/
theorem T6_tendsto_Lp_of_dominated {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {p : ENNReal} [Fact (1 ≤ p)] (hp : p ≠ ⊤) {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] (F : ι → Lp E p μ) (f : Lp E p μ)
    (h_bound : ∀ᶠ i in l, ∀ᵐ x ∂μ, ‖F i x - f x‖ ≤ ‖f x‖)
    (h_lim : ∀ᵐ x ∂μ, Tendsto (fun i => F i x) l (𝓝 (f x))) :
    Tendsto F l (𝓝 f) := by
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hmeas : ∀ i, AEStronglyMeasurable (⇑(F i) - ⇑f) μ := fun i =>
    (Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _)
  have heq : (fun i => eLpNorm (⇑(F i) - ⇑f) p μ) =
      fun i => (∫⁻ x, ‖(⇑(F i) - ⇑f) x‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal) :=
    funext fun i => eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp (hmeas i)
  rw [heq]
  have hlim : Tendsto (fun i => ∫⁻ x, ‖(⇑(F i) - ⇑f) x‖ₑ ^ p.toReal ∂μ) l (𝓝 0) := by
    have key := tendsto_lintegral_filter_of_dominated_convergence' (μ := μ) (l := l)
      (F := fun i x => ‖(⇑(F i) - ⇑f) x‖ₑ ^ p.toReal) (f := fun _ => 0)
      (fun x => ‖f x‖ₑ ^ p.toReal)
      (Eventually.of_forall fun i => (hmeas i).eNorm.pow_const _)
      (by
        filter_upwards [h_bound] with i hi
        filter_upwards [hi] with x hx
        exact ENNReal.rpow_le_rpow (eNorm_le_iff_norm_le.2 hx) hpr.le)
      (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp0 hp (Lp.eLpNorm_lt_top f)).ne
      (by
        filter_upwards [h_lim] with x hx
        have h1 : Tendsto (fun i => F i x - f x) l (𝓝 0) := by
          simpa using hx.sub_const (f x)
        have h2 : Tendsto (fun i => ‖F i x - f x‖ₑ) l (𝓝 0) := by
          simpa [Function.comp_def] using (continuous_eNorm.tendsto (0 : E)).comp h1
        have h3 := ((ENNReal.continuous_rpow_const (y := p.toReal)).tendsto 0).comp h2
        simpa [Function.comp_def, ENNReal.zero_rpow_of_pos hpr] using h3)
    simpa using key
  have h3 := ((ENNReal.continuous_rpow_const (y := 1 / p.toReal)).tendsto 0).comp hlim
  rwa [ENNReal.zero_rpow_of_pos (by positivity)] at h3

end T6Helpers

/-- As the positive real height tends to `+∞`, `T_k w → w` in the full graph norm, for every
`w ∈ W^{1,r}(Ω)`, including `r = 1`. -/
theorem tendsto_truncW {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ}
    [Fact (1 ≤ r)] (w : SobolevSpace Ω r) (z : ℝ → SobolevSpace Ω r)
    (hz : ∀ (k : ℝ) (hk : 0 < k), IsTruncationOf k hk w (z k)) :
    Tendsto z atTop (𝓝 w) := by
  rw [tendsto_iff_seq_tendsto]
  intro k hk
  have hp : ENNReal.ofReal r ≠ ⊤ := ENNReal.ofReal_ne_top
  have hall : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), ∀ m, ∀ hm : 0 < k m,
      (z (k m)).value x = trunc (k m) hm (w.value x) ∧
        (z (k m)).grad x = if |w.value x| < k m then w.grad x else 0 := by
    rw [ae_all_iff]
    intro m
    by_cases hm : 0 < k m
    · filter_upwards [(hz _ hm).1, (hz _ hm).2] with x h1 h2
      exact fun _ => ⟨h1, h2⟩
    · exact Eventually.of_forall fun x h => absurd h hm
  have hpos : ∀ᶠ m in atTop, 0 < k m := hk.eventually (eventually_gt_atTop 0)
  have hval : Tendsto (fun m => (z (k m)).value) atTop (𝓝 w.value) := by
    refine T6_tendsto_Lp_of_dominated hp _ _ ?_ ?_
    · filter_upwards [hpos] with m hm
      filter_upwards [hall] with x hx
      rw [(hx m hm).1]
      exact T6_abs_trunc_sub_le (k m) hm _
    · filter_upwards [hall] with x hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hk.eventually (eventually_gt_atTop |w.value x|)] with m hm
      have hm0 : 0 < k m := lt_of_le_of_lt (abs_nonneg _) hm
      rw [(hx m hm0).1, T6_trunc_eq_self (k m) hm0 hm.le]
  have hgrad : Tendsto (fun m => (z (k m)).grad) atTop (𝓝 w.grad) := by
    refine T6_tendsto_Lp_of_dominated hp _ _ ?_ ?_
    · filter_upwards [hpos] with m hm
      filter_upwards [hall] with x hx
      rw [(hx m hm).2]
      exact T6_norm_ite_sub_le _ _
    · filter_upwards [hall] with x hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hk.eventually (eventually_gt_atTop |w.value x|)] with m hm
      have hm0 : 0 < k m := lt_of_le_of_lt (abs_nonneg _) hm
      rw [(hx m hm0).2]
      simp [hm]
  rw [tendsto_subtype_rng]
  exact ((WithLp.prod_continuous_toLp ..).tendsto _).comp (hval.prodMk_nhds hgrad)

end PLaplace

end
