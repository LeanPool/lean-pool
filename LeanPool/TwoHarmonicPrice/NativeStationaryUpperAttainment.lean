/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeSelectorPhysicalWitness

/-! Exact two-moment upper construction on the physical sample, before generator identification. -/
@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped NNReal BoundedContinuousFunction Topology ContDiff

namespace C201.AppendixB.Selector.Common
open SpeedChange.OneSided Cells

open Chart

private theorem mode_estimate {ι : Type} [Finite ι] {v : ι → ℝ} {f : ℕ → ι → ℝ}
    (h : ∀ i, Tendsto (fun k => f k i) atTop (𝓝 (v i))) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k in atTop, ∀ i, |f k i - v i| ≤ ε := by
  let := Fintype.ofFinite ι
  rw [eventually_all]
  intro i
  simpa only [Real.dist_eq] using
    (h i).eventually (closedBall_mem_nhds _ he : closedBall (v i) ε ∈ 𝓝 (v i)) |>.mono
      (fun k hk => mem_closedBall.mp hk)

private theorem cost_bound {ι : Type} [Fintype ι] (g : ι → FrontierGenerator) (w : ι → ℝ≥0)
    (hw : ∑ i, (w i : ℝ) = 1) {m H E : ℝ} (hm : 0 < m) (cost : ι → ℝ)
    (ideal : energy g (fun i => w i) < H + E / 2)
    (err : ∀ i, |cost i / m - (frontierVector (g i)).2.2| ≤ E / 2) :
    ∑ i, (w i : ℝ) * cost i ≤ m * (H + E) := by
  rw [mul_comm, ← div_le_iff₀ hm, Finset.sum_div]
  calc
    _ ≤ ∑ i, (w i : ℝ) * ((frontierVector (g i)).2.2 + E / 2) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (err i)).2]) (w i).coe_nonneg
    _ = energy g (fun i => w i) + E / 2 := by
      simp only [energy, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw, one_mul]
    _ ≤ _ := by linarith

private theorem small_error {R : ℝ} (hR : 0 < R) :
    ∃ ε : ℝ, 0 < ε ∧ distortion * (3 * ε) < R := by
  have h : Continuous (fun x : ℝ => distortion * (3 * x)) := by fun_prop
  have he : ∀ᶠ x in 𝓝 (0 : ℝ), distortion * (3 * x) < R :=
    h.continuousAt.eventually (gt_mem_nhds (by simpa using hR))
  have hp : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
  exact (hp.and (he.filter_mono nhdsWithin_le_nhds)).exists

theorem stationary_upper_sequence {r E : ℝ} (hr : 0 < r) (hr4 : r < 4) (hE : 0 < E)
    {m : ℕ → ℝ} (hm : ∀ k, 0 < m k) (hm0 : Tendsto m atTop (𝓝 0)) (T : ℕ → Plane)
    (ht : Tendsto (fun k => normalized (m k) (T k)) atTop (𝓝 (1, r))) :
    ∀ᶠ k in atTop, PhysicalWitness (m k) (m k * ((lowerFrontier r).toReal + E)) (T k) := by
  obtain ⟨I, fi, ni, g, w, c, R, hc, hR, hw, mw, hwlo, hval, hcost⟩ :=
    near_optimal_chart hr hr4 (half_pos hE)
  let : Fintype I := fi
  let : Nonempty I := ni
  obtain ⟨D, J, σ, weights, data, cost, obs⟩ :=
    common_frontier_family g hm hm0 w hw mw hc hwlo
  let v : I → Plane := fun i => ((frontierVector (g i)).1, (frontierVector (g i)).2.1)
  let z := fun k => normalized (m k) (T k)
  have ht' : ∀ᶠ k in atTop, dist (z k) (1, r) ≤ R / 2 :=
    ht.eventually
      (closedBall_mem_nhds _ (half_pos hR) : closedBall ((1 : ℝ), r) (R / 2) ∈ 𝓝 (1, r))
  obtain ⟨ε, he, hbudget⟩ := small_error (half_pos hR)
  have est (n : ℕ) (hn : n = 1 ∨ n = 2) :=
    mode_estimate (v := fun i =>
      if n = 1 then (frontierVector (g i)).1 else (frontierVector (g i)).2.1) (f := fun k i =>
      (1 - (D k).separate (J k) (σ k) quotient continuous_quotient haar 0 n i) / m k)
      (fun i => obs i n hn) he
  have hcst :=
    mode_estimate (v := fun i => (frontierVector (g i)).2.2) (f := fun k i =>
      fluxCost (blockA (σ k) i) (J k i) / m k) cost (half_pos hE)
  filter_upwards [ht', est 1 (Or.inl rfl), est 2 (Or.inr rfl), hcst] with k hk h₁ h₂ h₃
  refine
    witness_of_cells (D k) (J k) (σ k) (hm k) (half_pos hR) he (data k) v (T k) h₁ h₂ ?_ ?_
      hbudget
  · intro p hp
    have hdist : dist p (1, r) ≤ R := by
      have hpk : dist p (z k) ≤ R / 2 := mem_closedBall.mp hp
      linarith [dist_triangle p (z k) (1, r)]
    change value g (fun i => (D k).w p i) = p
    rw [weights]
    exact hval p (mem_closedBall.mpr hdist)
  · intro p
    rw [weights]
    exact cost_bound g (w p) (mw p) (hm k) _ (hcost p) h₃

end C201.AppendixB.Selector.Common
