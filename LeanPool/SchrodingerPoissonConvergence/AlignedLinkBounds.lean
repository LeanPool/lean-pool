/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.IncomingEnergy

/-! # Centered work directions from the actual incoming and outgoing links -/

@[expose] public section

namespace C19SchrodingerPoisson

open Complex Finset Stage1Native.SharedAction
noncomputable section

theorem aligned_link_bounds (z : ℂ) (hz : ‖z‖ = 1) (P : ℕ → Profile CubicSite) (n : ℕ)
    {Jb Jf : ℝ}
    (hb : SpatialBound 2 (fun i => P (n + 1) i - z * P n i) Jb)
    (hf : SpatialBound 2 (fun i => P (n + 2) i - z * P (n + 1) i) Jf) :
    SpatialBound 2 (rotatingTest z (P n) (P (n + 1)) (P (n + 2))) (Jf + Jb) ∧
    SpatialBound 2 (centeredAlignedIncrement z P n) ((Jf + Jb) / 2) ∧
    SpatialBound 2 (fun i => centeredAlignedMean z P n i - P (n + 1) i) ((Jf + Jb) / 2) := by
  let F i := P (n + 2) i - z * P (n + 1) i
  let B i := P (n + 1) i - z * P n i
  have hUnit : star z * z = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, normSq_eq_norm_sq, hz, one_pow, ofReal_one]
  have hB : SpatialBound 2 (fun i => star z * B i) Jb := by
    simpa only [norm_star, hz, one_mul] using hb.mul_const (star z)
  have hF : SpatialBound 2 (fun i => star z * F i) Jf := by
    simpa only [norm_star, hz, one_mul] using hf.mul_const (star z)
  have hw : rotatingTest z (P n) (P (n + 1)) (P (n + 2)) = fun i => F i + star z * B i := by
    funext i
    dsimp only [rotatingTest, F, B]
    linear_combination P n i * hUnit
  have ha : centeredAlignedIncrement z P n = fun i => (star z * F i + B i) / 2 := by
    funext i
    dsimp only [centeredAlignedIncrement, F, B]
    linear_combination (P (n + 1) i / 2) * hUnit
  have hm : (fun i => centeredAlignedMean z P n i - P (n + 1) i) = fun i => (star z * F i - B i) /
    2 := by
    funext i
    dsimp only [centeredAlignedMean, F, B]
    linear_combination (P (n + 1) i / 2) * hUnit
  rw [hw, ha, hm]
  have hp := (hF.add_sq hb).div_real (show 0 < (2 : ℝ) by norm_num)
  have hc := (hF.sub_sq hb).div_real (show 0 < (2 : ℝ) by norm_num)
  exact ⟨hf.add_sq hB, by simpa only [ofReal_ofNat, Pi.add_apply] using hp,
    by simpa only [ofReal_ofNat] using hc⟩

theorem SpatialBound.six_of_norm_add {f g v : Profile CubicSite} {A B : ℝ}
    (hf : SpatialBound 6 f A) (hg : SpatialBound 6 g B)
    (h : ∀ i, ‖v i‖ ≤ ‖f i‖ + ‖g i‖) : SpatialBound 6 v (3 * (A + B)) := by
  refine ⟨mul_nonneg (by norm_num) (add_nonneg hf.1 hg.1), fun s => ?_⟩
  have hadd (i : CubicSite) : ‖v i‖ ^ 6 ≤ 64 * (‖f i‖ ^ 6 + ‖g i‖ ^ 6) := by
    rcases le_total ‖f i‖ ‖g i‖ with hl | hr
    · have ht := pow_le_pow_left₀ (norm_nonneg _) ((h i).trans (by linarith only [hl] : _ ≤ 2 * ‖g
      i‖)) 6
      nlinarith only [ht, pow_nonneg (norm_nonneg (f i)) 6]
    · have ht := pow_le_pow_left₀ (norm_nonneg _) ((h i).trans (by linarith only [hr] : _ ≤ 2 * ‖f
      i‖)) 6
      nlinarith only [ht, pow_nonneg (norm_nonneg (g i)) 6]
  calc
    _ ≤ ∑ i ∈ s, 64 * (‖f i‖ ^ 6 + ‖g i‖ ^ 6) := sum_le_sum fun i _ => hadd i
    _ = 64 * ((∑ i ∈ s, ‖f i‖ ^ 6) + (∑ i ∈ s, ‖g i‖ ^ 6)) := by rw [← mul_sum, sum_add_distrib]
    _ ≤ 64 * (A ^ 6 + B ^ 6) := by
      gcongr
      · exact hf.2 s
      · exact hg.2 s
    _ ≤ (3 * (A + B)) ^ 6 := by
      have h₁ := pow_le_pow_left₀ hf.1 (le_add_of_nonneg_right hg.1) 6
      have h₂ := pow_le_pow_left₀ hg.1 (le_add_of_nonneg_left hf.1) 6
      have h₀ : 0 ≤ (A + B) ^ 6 := by positivity
      nlinarith only [h₀, h₁, h₂]

/-- The aligned segment centers are controlled by the middle layer and
    the already estimated difference from that layer. -/
theorem centered_error_bounds (z : ℂ) (P : ℕ → Profile CubicSite) (n : ℕ) {J U K : ℝ}
    (hU : SpatialBound 2 (P (n + 1)) U) (hK : SpatialBound 6 (P (n + 1)) K)
    (hmid : SpatialBound 2 (fun i => centeredAlignedMean z P n i - P (n + 1) i) J) :
    SpatialBound 2 (centeredAlignedMean z P n) (U + J) ∧
      SpatialBound 6 (centeredAlignedMean z P n) (3 * (K + J)) := by
  have h (i : CubicSite) : ‖centeredAlignedMean z P n i‖ ≤
      ‖P (n + 1) i‖ + ‖centeredAlignedMean z P n i - P (n + 1) i‖ := by
    have h := norm_add_le (P (n + 1) i) (centeredAlignedMean z P n i - P (n + 1) i)
    rw [show P (n + 1) i + (centeredAlignedMean z P n i - P (n + 1) i) = centeredAlignedMean z P n
      i by ring] at h
    exact h
  exact ⟨SpatialBound.sq_of_norm_add hU hmid h, hK.six_of_norm_add hmid.sixth_of_sq h⟩

end
end C19SchrodingerPoisson
