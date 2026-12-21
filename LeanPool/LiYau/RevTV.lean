/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.GLipschitz

/-!
# (rev-TV): the total variation bound dual to (wBE) (paper, Section 6.4, `sec:rev-iii`)

`∫ |p_t(x,z) - p_t(y,z)| dμ(z) ≤ C_w d(x,y)/√t`, from (G-Lipschitz) applied to
`g = sign(p_t(x,·) - p_t(y,·)) 1_{B(x,n)}` and monotone convergence in `n`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal

namespace LiYau


namespace VKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] (G : VKernel X)

omit [SecondCountableTopology X] in
/-- **(rev-TV)**: under (wBE) at time `t`, `∫ |p_t(x,·) - p_t(y,·)| ≤ C_w d(x,y)/√t`. -/
theorem rev_TV {Cw : ℝ} (hCw : 0 ≤ Cw) {t : ℝ} (ht : 0 < t)
    (hwBE : ∀ g : X → ℝ, Measurable g → ∀ M : ℝ, (∀ y, |g y| ≤ M) → HasCompactSupport g →
      ∀ᵐ z ∂G.μ, Real.sqrt (G.Γ (fun z => ∫ y, G.p t z y * g y ∂G.μ) z) ≤
        Cw / Real.sqrt t * M)
    (x y : X) :
    ∫⁻ z, ENNReal.ofReal |G.p t x z - G.p t y z| ∂G.μ ≤
      ENNReal.ofReal (Cw / Real.sqrt t * dist x y) := by
  have hx := G.integrable t ht x
  have hy := G.integrable t ht y
  have hdiff : Integrable (fun z => |G.p t x z - G.p t y z|) G.μ := (hx.sub hy).abs
  have hball : ∀ n : ℕ, ∫⁻ z in ball x (n : ℝ), ENNReal.ofReal |G.p t x z - G.p t y z| ∂G.μ ≤
      ENNReal.ofReal (Cw / Real.sqrt t * dist x y) := by
    intro n
    set g : X → ℝ := (ball x (n : ℝ)).indicator
      (fun z => if G.p t y z ≤ G.p t x z then 1 else -1) with hg
    have hgm : Measurable g := by
      refine Measurable.indicator ?_ measurableSet_ball
      exact Measurable.ite (measurableSet_le (G.p_cont ht y).measurable (G.p_cont ht x).measurable)
        measurable_const measurable_const
    have hgb : ∀ z, |g z| ≤ 1 := fun z => by
      rw [hg]
      by_cases hz : z ∈ ball x (n : ℝ)
      · rw [indicator_of_mem hz]; split_ifs <;> simp
      · rw [indicator_of_notMem hz]; simp
    have hgc : HasCompactSupport g := by
      refine HasCompactSupport.intro (isCompact_closedBall x (n : ℝ)) fun z hz => ?_
      exact indicator_of_notMem (fun h => hz (ball_subset_closedBall h)) _
    have hL := G.wBE_lipschitz hCw ht hwBE hgm hgb hgc x y
    rw [mul_one] at hL
    have hpt : (fun z => G.p t x z * g z - G.p t y z * g z) =
        (ball x (n : ℝ)).indicator (fun z => |G.p t x z - G.p t y z|) := by
      funext z
      rw [hg]
      by_cases hz : z ∈ ball x (n : ℝ)
      · rw [indicator_of_mem hz, indicator_of_mem hz]
        split_ifs with h
        · rw [abs_of_nonneg (sub_nonneg.2 h)]; ring
        · rw [abs_of_neg (sub_neg.2 (lt_of_not_ge h))]; ring
      · rw [indicator_of_notMem hz, indicator_of_notMem hz]; ring
    have hint : ∫ z in ball x (n : ℝ), |G.p t x z - G.p t y z| ∂G.μ =
        (∫ z, G.p t x z * g z ∂G.μ) - ∫ z, G.p t y z * g z ∂G.μ := by
      rw [← integral_sub (G.int_pf ht hgm hgb x) (G.int_pf ht hgm hgb y), hpt,
        integral_indicator measurableSet_ball]
    rw [← ofReal_integral_eq_lintegral_ofReal hdiff.integrableOn
      (ae_of_all _ fun z => abs_nonneg _), hint]
    exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans hL)
  have hmono : Monotone fun n : ℕ => ball x (n : ℝ) := fun a b hab =>
    ball_subset_ball (by exact_mod_cast hab)
  calc ∫⁻ z, ENNReal.ofReal |G.p t x z - G.p t y z| ∂G.μ
      = ∫⁻ z in ⋃ n : ℕ, ball x (n : ℝ), ENNReal.ofReal |G.p t x z - G.p t y z| ∂G.μ := by
        rw [iUnion_ball_nat x, Measure.restrict_univ]
    _ = ⨆ n : ℕ, ∫⁻ z in ball x (n : ℝ), ENNReal.ofReal |G.p t x z - G.p t y z| ∂G.μ :=
        setLIntegral_iUnion_of_directed _ hmono.directed_le
    _ ≤ _ := iSup_le hball

end VKernel

end LiYau
