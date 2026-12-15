/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173PhysicalStoppedLog

/-! # Stopped Riemann errors on deterministic path grids -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace C173

/-- A left-sampled factor can be moved inside an exact interval integral
when its oscillation on that cell is controlled. -/
theorem left_interval_product_error {f g : ℝ → ℝ} {a b e M : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hosc : ∀ x ∈ Icc a b, ‖f a - f x‖ ≤ e)
    (hbound : ∀ x ∈ Icc a b, ‖g x‖ ≤ M) :
    ‖f a * (∫ x in a..b, g x) - ∫ x in a..b, f x * g x‖ ≤ e * M * (b-a) := by
  have hg' : IntervalIntegrable g volume a b := hg.intervalIntegrable_of_Icc hab
  have hfg' : IntervalIntegrable (fun x ↦ f x * g x) volume a b :=
    (hf.mul hg).intervalIntegrable_of_Icc hab
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
    (hg'.const_mul _) hfg']
  simp_rw [← sub_mul]
  rw [← abs_of_nonneg (sub_nonneg.mpr hab)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  have hx' : x ∈ Icc a b := Ioc_subset_Icc_self (by simpa only [uIoc_of_le hab] using hx)
  rw [norm_mul]
  exact mul_le_mul (hosc x hx') (hbound x hx') (norm_nonneg _) ((norm_nonneg _).trans (hosc x hx'))

/-- On a compact physical window, exact integrated cells with left-sampled
weights converge to the integral up to the limiting stopped endpoint. -/
theorem stopped_left_integral_tendsto {A : Type*} {l : Filter A}
    {f g : ℝ → ℝ} {τ ρ : ℝ} (hρ : ρ ∈ Icc 0 τ)
    (hf : ContinuousOn f (Icc 0 τ)) (hg : ContinuousOn g (Icc 0 τ))
    (p : A → ℕ → ℝ) (k : A → ℕ) (δ : A → ℝ)
    (hp : ∀ a, Monotone (p a)) (h0 : ∀ a, p a 0 = 0)
    (hend : ∀ a, p a (k a) ∈ Icc ρ τ)
    (hmesh : ∀ a j, j < k a → p a (j + 1) - p a j ≤ δ a)
    (hclose : ∀ a, p a (k a) - ρ ≤ δ a)
    (hδ : Tendsto δ l (𝓝 0)) :
    Tendsto (fun a ↦ ∑ j ∈ Finset.range (k a), f (p a j) *
        ∫ x in p a j..p a (j+1), g x) l (𝓝 (∫ x in 0..ρ, f x * g x)) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hg.norm
  obtain ⟨N, hN⟩ := isCompact_Icc.bddAbove_image (hf.mul hg).norm
  have hMg (x : ℝ) (hx : x ∈ Icc 0 τ) : ‖g x‖ ≤ max M 1 := (hM ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  have hNfg (x : ℝ) (hx : x ∈ Icc 0 τ) : ‖f x * g x‖ ≤ max N 1 :=
    (hN ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  have hMpos : 0 < max M 1 := zero_lt_one.trans_le (le_max_right _ _)
  have hNpos : 0 < max N 1 := zero_lt_one.trans_le (le_max_right _ _)
  have hτ : 0 ≤ τ := hρ.1.trans hρ.2
  let F : ℝ → ℝ := fun x ↦ f x * g x
  have hF : ContinuousOn F (Icc 0 τ) := hf.mul hg
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  let η := ε / (2 * (max M 1) * (τ + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨d, hd, hmod⟩ :=
    Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous hf) η hη
  have hsmall : ∀ᶠ a in l, δ a < min d (ε / (2 * max N 1)) :=
    (tendsto_order.1 hδ).2 _ (lt_min hd (by positivity))
  filter_upwards [hsmall] with a ha
  have hp0 (j : ℕ) : 0 ≤ p a j := by simpa only [h0] using hp a (Nat.zero_le j)
  have hpk (j : ℕ) (hj : j ≤ k a) : p a j ≤ τ := (hp a hj).trans (hend a).2
  have hint (j : ℕ) (hj : j < k a) :
      IntervalIntegrable F volume (p a j) (p a (j+1)) :=
    (hF.mono (Icc_subset_Icc (hp0 j) (hpk _ hj))).intervalIntegrable_of_Icc (hp a (Nat.le_succ j))
  have hcell (j : ℕ) (hj : j < k a) :
      ‖f (p a j) * (∫ x in p a j..p a (j+1), g x) - ∫ x in p a j..p a (j+1), F x‖ ≤
        η * max M 1 * (p a (j+1) - p a j) := by
    have hs := Icc_subset_Icc (hp0 j) (hpk (j+1) hj)
    apply left_interval_product_error (hp a (Nat.le_succ j)) (hf.mono hs) (hg.mono hs) _
      (fun x hx ↦ hMg x (hs hx))
    intro x hx
    have hdx : dist (p a j) x < d := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx.1)]
      linarith only [hx.2, hmesh a j hj, lt_of_lt_of_le ha (min_le_left _ _)]
    exact le_of_lt (by simpa only [dist_eq_norm] using hmod _ ⟨hp0 j, hpk _ hj.le⟩ _ (hs hx) hdx)
  have hsum :
      ‖(∑ j ∈ Finset.range (k a), f (p a j) * ∫ x in p a j..p a (j+1), g x) -
        ∫ x in 0..p a (k a), F x‖ ≤ η * max M 1 * p a (k a) := by
    rw [← h0 a, ← intervalIntegral.sum_integral_adjacent_intervals hint, ← Finset.sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ j ∈ Finset.range (k a), η * max M 1 * (p a (j+1) - p a j) :=
        Finset.sum_le_sum fun j hj ↦ hcell j (Finset.mem_range.mp hj)
      _ = _ := by rw [← Finset.mul_sum, Finset.sum_range_sub, h0 a, sub_zero]
  have hEnd :
      ‖(∫ x in 0..p a (k a), F x) - ∫ x in 0..ρ, F x‖ ≤ max N 1 * (p a (k a) - ρ) := by
    rw [intervalIntegral.integral_interval_sub_left
      ((hF.mono (Icc_subset_Icc_right (hend a).2)).intervalIntegrable_of_Icc (hp0 _))
      ((hF.mono (Icc_subset_Icc_right hρ.2)).intervalIntegrable_of_Icc hρ.1)]
    rw [← abs_of_nonneg (sub_nonneg.mpr (hend a).1)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    have hx' : x ∈ Ioc ρ (p a (k a)) := by simpa only [uIoc_of_le (hend a).1] using hx
    exact hNfg x ⟨hρ.1.trans hx'.1.le, hx'.2.trans (hend a).2⟩
  have hsum' : η * max M 1 * p a (k a) ≤ ε / 2 := by
    have hs : η * max M 1 * (τ + 1) = ε / 2 := by
      dsimp [η]
      field_simp [hMpos.ne', show τ + 1 ≠ 0 by linarith only [hρ.1, hρ.2]]
    rw [← hs]
    exact mul_le_mul_of_nonneg_left (by linarith only [(hend a).2]) (by positivity)
  have hEnd' : max N 1 * (p a (k a) - ρ) < ε / 2 := by
    have hlt := (hclose a).trans_lt (ha.trans_le (min_le_right _ _))
    linarith only [(lt_div_iff₀ (by positivity : 0 < 2 * max N 1)).mp hlt]
  exact (dist_triangle _ (∫ x in 0..p a (k a), F x) _).trans_lt
    (by simp only [dist_eq_norm]; linarith only [hsum, hEnd, hsum', hEnd'])

end C173
