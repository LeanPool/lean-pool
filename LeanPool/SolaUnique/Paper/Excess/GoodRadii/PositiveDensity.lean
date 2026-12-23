/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Basic.Len
public import LeanPool.SolaUnique.Frozen.Capacity.IsPolar
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Order.LiminfLimsup
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Positive upper `n`-density (`lem:good-radii#positive-density`)

For a finite measure `Ξ` on `ℝⁿ`, `lem_good_radii.positive_density` shows
`limsup_{r → 0+} r⁻ⁿ Ξ(B̄_r(x)) > 0` for `Ξ`-a.e. `x`, with `B̄_r(x) = {y | len (y - x) ≤ r}` the
closed Euclidean ball.

Differentiation route: apply the Besicovitch differentiation theorem with `Ξ` as the reference
measure and Lebesgue measure as the differentiated one. For `Ξ`-a.e. `x`,
`|B^∞_δ(x)| / Ξ(B^∞_δ(x)) → D(x) := (dvolume/dΞ)(x) < ∞` as `δ → 0+`, with `B^∞_δ(x)` the closed
ball of the sup metric, so `(2δ)ⁿ = |B^∞_δ(x)| ≤ (D(x) + 1) Ξ(B^∞_δ(x))` for small `δ`. Since
`B^∞_{r/(n+1)}(x) ⊆ B̄_r(x)`, this gives `r⁻ⁿ Ξ(B̄_r(x)) ≥ (2/(n+1))ⁿ / (D(x) + 1) > 0` for all
small `r > 0`. The compact support hypothesis is not used.

* `A3_closedBall_subset`: `B^∞_{r/(n+1)}(x) ⊆ B̄_r(x)`;
* `A3_tendsto_div`: `r ↦ r/(n+1)` maps `𝓝[>] 0` to itself.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace.Paper

section A3Helpers

/-- The closed sup-metric ball of radius `r/(n+1)` lies in the closed Euclidean ball of radius
`r`. -/
theorem A3_closedBall_subset {n : ℕ} (x : Fin n → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    Metric.closedBall x (r / ((n : ℝ) + 1)) ⊆ {y | len (y - x) ≤ r} := by
  intro y hy
  have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hδ : 0 ≤ r / ((n : ℝ) + 1) := div_nonneg hr hN.le
  rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hδ] at hy
  have hsum : dot (y - x) (y - x) ≤ (n : ℝ) * (r / ((n : ℝ) + 1) * (r / ((n : ℝ) + 1))) := by
    have h : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        (y - x) i * (y - x) i ≤ r / ((n : ℝ) + 1) * (r / ((n : ℝ) + 1)) := by
      intro i _
      have hi := hy i
      rw [Real.norm_eq_abs] at hi
      rw [← abs_mul_abs_self ((y - x) i)]
      exact mul_self_le_mul_self (abs_nonneg _) hi
    have := Finset.sum_le_sum h
    simpa [dot, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using this
  have hle : (n : ℝ) * (r / ((n : ℝ) + 1) * (r / ((n : ℝ) + 1))) ≤ r ^ 2 := by
    rw [div_mul_div_comm, mul_div_assoc', div_le_iff₀ (by positivity)]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith [mul_nonneg (sq_nonneg r) hn, mul_nonneg (mul_nonneg (sq_nonneg r) hn) hn,
      sq_nonneg r]
  change Real.sqrt (dot (y - x) (y - x)) ≤ r
  calc Real.sqrt (dot (y - x) (y - x)) ≤ Real.sqrt (r ^ 2) :=
        Real.sqrt_le_sqrt (hsum.trans hle)
    _ = r := Real.sqrt_sq hr

/-- The map `r ↦ r/(n+1)` sends `𝓝[>] 0` to itself. -/
theorem A3_tendsto_div (n : ℕ) :
    Tendsto (fun r : ℝ => r / ((n : ℝ) + 1)) (𝓝[>] 0) (𝓝[>] 0) := by
  have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have h := ((continuous_id.div_const ((n : ℝ) + 1)).tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using h
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact div_pos hr hN

end A3Helpers

/-- `lem:good-radii#positive-density`: positive upper `n`-density
`Ξ`-almost everywhere. -/
theorem lem_good_radii.positive_density {n : ℕ} (Ξ : Measure (Fin n → ℝ)) [IsFiniteMeasure Ξ]
    (hΞ : ∃ K : Set (Fin n → ℝ), IsCompact K ∧ Ξ Kᶜ = 0) :
    ∀ᵐ x ∂Ξ, 0 < limsup (fun r : ℝ =>
      ENNReal.ofReal (r ^ (-(n : ℝ))) * Ξ {y | len (y - x) ≤ r}) (𝓝[>] 0) := by
  -- the compact support is not needed: finiteness makes `Ξ` locally finite
  obtain ⟨-, -, -⟩ := hΞ
  have hfin := Measure.rnDeriv_lt_top (volume : Measure (Fin n → ℝ)) Ξ
  have hlim := Besicovitch.ae_tendsto_rnDeriv (volume : Measure (Fin n → ℝ)) Ξ
  filter_upwards [hfin, hlim] with x hx hxl
  set c := (volume : Measure (Fin n → ℝ)).rnDeriv Ξ x with hc
  set N : ℝ := (n : ℝ) + 1 with hN
  have hN0 : 0 < N := by positivity
  have hc1 : c + 1 ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hx.ne, ENNReal.one_ne_top⟩
  -- for small `δ`, the ratio `|B^∞_δ| / Ξ(B^∞_δ)` is below `c + 1`
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      volume (Metric.closedBall x δ) / Ξ (Metric.closedBall x δ) < c + 1 :=
    hxl.eventually (gt_mem_nhds (ENNReal.lt_add_right hx.ne one_ne_zero))
  have hev' := (A3_tendsto_div n).eventually hev
  set κ : ENNReal := ENNReal.ofReal ((2 / N) ^ n) / (c + 1) with hκ
  have hκ0 : 0 < κ := ENNReal.div_pos (by
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    positivity) hc1
  refine hκ0.trans_le (le_limsup_of_frequently_le (Eventually.frequently ?_))
  filter_upwards [hev', self_mem_nhdsWithin] with r hr (hr0 : 0 < r)
  have hδ : 0 ≤ r / N := div_nonneg hr0.le hN0.le
  rw [Real.volume_pi_closedBall x hδ, Fintype.card_fin,
    ENNReal.div_lt_iff (Or.inr (ENNReal.ofReal_pos.2 (by positivity)).ne')
      (Or.inl (measure_ne_top _ _))] at hr
  have hsub : Ξ (Metric.closedBall x (r / N)) ≤ Ξ {y | len (y - x) ≤ r} :=
    measure_mono (A3_closedBall_subset x hr0.le)
  have heq : ENNReal.ofReal ((2 / N) ^ n) =
      ENNReal.ofReal (r ^ (-(n : ℝ))) * ENNReal.ofReal ((2 * (r / N)) ^ n) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.rpow_neg hr0.le, Real.rpow_natCast, mul_pow, div_pow, div_pow]
    field_simp
  calc κ = ENNReal.ofReal (r ^ (-(n : ℝ))) * ENNReal.ofReal ((2 * (r / N)) ^ n) / (c + 1) := by
        rw [hκ, heq]
    _ ≤ ENNReal.ofReal (r ^ (-(n : ℝ))) * Ξ (Metric.closedBall x (r / N)) := by
        refine ENNReal.div_le_of_le_mul ?_
        rw [mul_assoc]
        gcongr
        exact hr.le.trans_eq (mul_comm _ _)
    _ ≤ ENNReal.ofReal (r ^ (-(n : ℝ))) * Ξ {y | len (y - x) ≤ r} := by
        gcongr

end PLaplace.Paper

end
