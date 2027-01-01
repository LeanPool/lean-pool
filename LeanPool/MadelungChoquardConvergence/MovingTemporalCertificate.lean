/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanMadelungDerivation. -/
module
public import LeanPool.MadelungChoquardConvergence.MovingTemporalNorms

/-! # Temporal input to live continuation for the moving samples -/

@[expose] public section

namespace C19Madelung

open Complex Finset LeanDirac C19SchrodingerPoisson C19Core.CoarseGraining Stage1Native.SharedAction
noncomputable section

private theorem aligned_mean_pointwise (z : ℂ) (hz : ‖z‖ = 1)
    (p : ℕ → Profile CubicSite) (n : ℕ) (i : CubicSite) {M : ℝ}
    (h₀ : ‖p n i‖ ≤ M) (h₂ : ‖p (n + 2) i‖ ≤ M) :
    ‖centeredAlignedMean z p n i‖ ≤ M := by
  unfold centeredAlignedMean
  rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  have h := norm_add_le (star z * p (n + 2) i) (z * p n i)
  rw [norm_mul, norm_mul, norm_star, hz, one_mul, one_mul] at h
  linarith only [h, h₀, h₂]

private theorem aligned_mean_third (z : ℂ) (hz : ‖z‖ = 1)
    (p : ℕ → Profile CubicSite) (n : ℕ) {M : ℝ}
    (h₀ : SpatialBound 3 (p n) M) (h₂ : SpatialBound 3 (p (n + 2)) M) :
    SpatialBound 3 (centeredAlignedMean z p n) M := by
  refine ⟨h₀.1, fun s => ?_⟩
  have hconv {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
      ((a + b) / 2) ^ 3 ≤ (a ^ 3 + b ^ 3) / 2 := by
    have h := mul_nonneg (sq_nonneg (a - b)) (add_nonneg ha hb)
    nlinarith only [h]
  calc
    _ ≤ ∑ i ∈ s, (‖p (n + 2) i‖ ^ 3 + ‖p n i‖ ^ 3) / 2 := by
      apply sum_le_sum
      intro i _
      refine (pow_le_pow_left₀ (norm_nonneg _)
        (show ‖centeredAlignedMean z p n i‖ ≤ (‖p (n + 2) i‖ + ‖p n i‖) / 2 by
          unfold centeredAlignedMean
          rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
          apply div_le_div_of_nonneg_right _ (by norm_num)
          have h := norm_add_le (star z * p (n + 2) i) (z * p n i)
          simpa only [norm_mul, norm_star, hz, one_mul] using h) 3).trans
          (hconv (norm_nonneg _) (norm_nonneg _))
    _ ≤ M ^ 3 := by
      rw [← sum_div, sum_add_distrib, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
      linarith only [h₀.2 s, h₂.2 s]

private theorem boost_axis_is_positive_face : offsetVector (0 : C19Neighbor) = boostAxis := by
  funext j
  fin_cases j <;> norm_num [offsetVector, c19Coord, boostAxis, Pi.single_apply]

/-- Match all temporal work inputs on the exact sampled moving comparison.
The refinement condition is on the tick alone. -/
theorem moving_samples_temporal_budget {A V : MacroPoint → ℝ} {freq C : ℝ}
    (profile : StandingWeightedProfile A V freq C) (k T : ℝ) (hT : 0 ≤ T) :
    ∃ L > 0, ∀ {h δ t : ℝ}, 0 < h → 0 < δ → δ ≤ t → t ≤ 1 →
      h ≤ δ ^ 2 → h ≤ t ^ 3 → 0 ≤ centeredPhaseRateSq h 361 →
      ∀ n, slowSampleTime h (δ ^ 2) (n + 1) ≤ T →
      let z := carrierStep h
      let ref := movingChoquardSamples A V freq k h (δ ^ 2) z
      (SpatialBound 3 (ref n).1 (t ^ 2) ∧ SpatialBound 3 (ref (n + 2)).1 (t ^ 2)) →
      (∀ j ∈ ({n, n + 2} : Finset ℕ), ∀ i, ‖(ref j).1 i‖ ≤ t ^ 4 ∧ ‖(ref j).2 i - 19‖ ≤ t ^ 4) →
      ∀ K ≥ L * t ^ 5, MovingTemporalBudget h (t ^ 2) z ref n K L L := by
  obtain ⟨D, hD, hNorms⟩ := moving_sample_matter_temporal_norms profile k T hT
  have hC : 0 ≤ C := by
    have g := profile.matterDecay 0
    simpa [macroTaxicab] using (abs_nonneg _).trans g
  let a := 2 * kinetic * k
  let B := C*|a|
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  let L := 1 + D + B
  have hL : 0 < L := by dsimp only [L]; linarith
  have hDL : D ≤ L := by dsimp only [L]; linarith
  have hBL : B ≤ L := by dsimp only [L]; linarith
  refine ⟨L, hL, ?_⟩
  intro h δ t hh hδ hδt ht₁ hhδ hht hstable n hwindow z ref hAmp hpoint K hK
  have ht : 0 < t := hδ.trans_le hδt
  have hδ₁ : δ ≤ 1 := hδt.trans ht₁
  have hh₁ : h ≤ 1 := hhδ.trans (pow_le_one₀ hδ.le hδ₁)
  have hiz : ‖z‖ = 1 := (carrier_exact h hstable).unit
  obtain ⟨hInc, hMean⟩ := hNorms hh hδ hδ₁ hhδ hstable n hwindow
  change SpatialBound 3 (centeredAlignedIncrement z (fun j => (ref j).1) n) _ at hInc
  change SpatialBound 2 (fun i => centeredAlignedMean z (fun j => (ref j).1) n i - (ref (n + 1)).1
    i)
    _ at hMean
  have h₀ : n ∈ ({n, n + 2} : Finset ℕ) := by simp
  have h₂ : n + 2 ∈ ({n, n + 2} : Finset ℕ) := by simp
  have hRegK : B * h * δ ^ 2 ≤ K := by
    have hprod : h * δ ^ 2 ≤ t ^ 5 := by
      exact (mul_le_mul hht (pow_le_pow_left₀ hδ.le hδt 2) (sq_nonneg δ) (pow_nonneg ht.le
        _)).trans_eq (by ring)
    have hb := mul_le_mul hBL hprod (mul_nonneg hh.le (sq_nonneg δ)) hL.le
    exact (show B * h * δ ^ 2 ≤ L * t ^ 5 by linarith only [hb]).trans hK
  have hc (i : CubicSite) :
      let b := fun j l => (ref j).2 l - 19
      ‖centeredAlignedIncrement 1 b n i‖ ≤ h * (δ ^ 2) ^ 4 * B ∧
      ‖centeredAlignedMean 1 b n i - b (n + 1) i‖ ≤ (δ ^ 2) ^ 3 * K := by
    have hv : a • offsetVector 0 = boostVelocity k := by
      rw [boost_axis_is_positive_face]
      rfl
    have h := traveling_regulator_temporal_parts profile 0 a hC hh.le (sq_pos_of_pos hδ)
      hRegK n i
    rw [hv] at h
    exact h
  have hK0 : 0 ≤ K := (mul_nonneg hL.le (pow_nonneg ht.le _)).trans hK
  have hKmid : h ^ 2 * δ ^ 9 * D ≤ (t ^ 2) ^ 2 * K := by
    have hh2 : h ^ 2 ≤ 1 := pow_le_one₀ hh.le hh₁
    have hp : δ ^ 9 ≤ t ^ 9 := pow_le_pow_left₀ hδ.le hδt _
    have hm := mul_le_mul (mul_le_mul hh2 hp (pow_nonneg hδ.le _) zero_le_one) hDL hD (by
      positivity)
    have hm2 := mul_le_mul_of_nonneg_left hK (pow_nonneg ht.le 4)
    nlinarith only [hm, hm2]
  have hKinc : h * δ ^ 6 * D ≤ h * (t ^ 2) ^ 3 * L := by
    have hp : δ ^ 6 ≤ t ^ 6 := pow_le_pow_left₀ hδ.le hδt _
    have hm := mul_le_mul (mul_le_mul_of_nonneg_left hp hh.le) hDL hD (by positivity)
    nlinarith only [hm]
  refine ⟨aligned_mean_third z hiz _ n hAmp.1 hAmp.2, ?_, ?_, hMean.mono hKmid, ?_,
    hInc.mono hKinc, ?_⟩
  · intro i
    rw [show (t ^ 2) ^ 2 = t ^ 4 by ring]
    exact aligned_mean_pointwise z hiz (fun j => (ref j).1) n i (hpoint n h₀ i).1 (hpoint (n + 2) h₂
      i).1
  · intro i
    rw [show (t ^ 2) ^ 2 = t ^ 4 by ring]
    exact aligned_mean_pointwise 1 (by simp) (fun j l => (ref j).2 l - 19) n i (hpoint n h₀ i).2
      (hpoint (n + 2) h₂ i).2
  · intro i
    exact (hc i).2.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (sq_nonneg δ) (pow_le_pow_left₀ hδ.le hδt 2) 3) hK0)
  · intro i
    exact (hc i).1.trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg δ) (pow_le_pow_left₀ hδ.le hδt 2) 4)
        hh.le)
      hBL hB (by positivity))

end
end C19Madelung
