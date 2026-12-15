/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173UniformHarmonicMesh

/-! # Exact right-endpoint Riemann limits for common-grid covariance -/

@[expose] public section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace C173

noncomputable section

/-- The right-sampled Riemann sum on the exact common mesh converges up to
the selected terminal date. The same prefix may include one overshoot cell. -/
theorem uniform_harmonic_right_riemann {H : ℝ≥0} (hH : 0 < H)
    {t : ℝ} (ht : t ∈ Icc 0 (H : ℝ)) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 (H : ℝ))) :
    Tendsto (fun m ↦ ∑ j ∈ Finset.range (uniformHarmonicPrefix hH m ht),
      f (uniformStopGrid H m (j + 1)) * uniformStopMesh H m) atTop
      (𝓝 (∫ u in 0..t, f u)) := by
  let p (m j : ℕ) := (uniformStopGrid H m j : ℝ)
  let k := fun m ↦ uniformHarmonicPrefix hH m ht
  let δ := uniformStopMesh H
  let L (m : ℕ) := ∑ j ∈ Finset.range (k m), f (p m j) * δ m
  let R (m : ℕ) := ∑ j ∈ Finset.range (k m), f (p m (j + 1)) * δ m
  have hp (m : ℕ) : Monotone (p m) := fun _ _ hij ↦
    NNReal.coe_le_coe.2 ((uniformStopGrid_strictMono hH m).monotone hij)
  have hd (m j : ℕ) : p m (j + 1) - p m j = δ m := uniformStopGrid_step H m j
  have hL : Tendsto L atTop (𝓝 (∫ u in 0..t, f u)) := by
    have h := stopped_left_integral_tendsto ht hf
      (continuous_const.continuousOn : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc 0 (H : ℝ)))
      p k δ hp (fun m ↦ by simp [p]) (fun m ↦ (uniformHarmonicPrefix_end hH m ht).1)
      (fun m j _ ↦ (hd m j).le) (fun m ↦ (uniformHarmonicPrefix_end hH m ht).2)
      (uniformStopMesh_tendsto H)
    simpa only [L, intervalIntegral.integral_const, smul_eq_mul, mul_one, hd] using h
  have hE : Tendsto (fun m ↦ R m - L m) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    have hH' : 0 < (H : ℝ) := NNReal.coe_pos.mpr hH
    let η := ε / (2 * (H : ℝ))
    have hη : 0 < η := by dsimp only [η]; positivity
    obtain ⟨d, hdpos, hmod⟩ :=
      Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous hf)
        η hη
    have hmesh : ∀ᶠ m in atTop, δ m < d := (tendsto_order.1 (uniformStopMesh_tendsto H)).2 _ hdpos
    filter_upwards [hmesh] with m hm
    have hpH (j : ℕ) (hj : j ≤ k m) : p m j ∈ Icc 0 (H : ℝ) :=
      ⟨(uniformStopGrid H m j).coe_nonneg,
        (hp m hj).trans (uniformHarmonicPrefix_end hH m ht).1.2⟩
    have hdiff (j : ℕ) (hj : j < k m) : ‖f (p m (j + 1)) - f (p m j)‖ ≤ η := by
      apply le_of_lt
      have hdist : dist (p m (j + 1)) (p m j) < d := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hp m (Nat.le_succ j))), hd]
        exact hm
      simpa only [dist_eq_norm] using hmod _ (hpH _ hj) _ (hpH _ hj.le) hdist
    have hspan : ∑ j ∈ Finset.range (k m), δ m = p m (k m) := by
      calc
        _ = ∑ j ∈ Finset.range (k m), (p m (j + 1) - p m j) :=
          Finset.sum_congr rfl fun j _ ↦ (hd m j).symm
        _ = _ := by rw [Finset.sum_range_sub, show p m 0 = 0 by simp [p], sub_zero]
    rw [dist_zero_right]
    calc
      ‖R m - L m‖ ≤ ∑ j ∈ Finset.range (k m), η * δ m := by
        simp only [R, L, ← Finset.sum_sub_distrib, ← sub_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
        rw [norm_mul, Real.norm_eq_abs (δ m), abs_of_nonneg (uniformStopMesh_nonneg H m)]
        exact mul_le_mul_of_nonneg_right (hdiff j (Finset.mem_range.mp hj))
          (uniformStopMesh_nonneg H m)
      _ = η * p m (k m) := by rw [← Finset.mul_sum, hspan]
      _ ≤ η * (H : ℝ) := mul_le_mul_of_nonneg_left (hpH _ le_rfl).2 hη.le
      _ < ε := by
        dsimp only [η]
        have he : ε / (2 * (H : ℝ)) * (H : ℝ) = ε / 2 := by
          field_simp [hH'.ne']
        rw [he]
        linarith
  have h := hL.add hE
  simpa only [add_zero, add_sub_cancel] using h

end
end C173
