/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanMadelungDerivation. -/
module
public import LeanPool.MadelungChoquardConvergence.BoostedConsistency

/-! # Centered time readouts of the moving samples -/

@[expose] public section

namespace C19Madelung

open Complex LeanDirac C19SchrodingerPoisson C19Core.CoarseGraining Stage1Native.SharedAction
noncomputable section

/-- The work theorem's actual alignment removes precisely the native
carrier on both endpoints and leaves the two moving envelope samples. -/
theorem moving_sample_carrier_alignment (A V : MacroPoint → ℝ) (freq k h mesh : ℝ)
    {z : ℂ} (hu : ‖z‖ = 1) (n : ℕ) (i : CubicSite) :
    let p := movingMatterSamples A freq k h mesh
    let ref := movingChoquardSamples A V freq k h mesh z
    centeredAlignedMean z (fun j => (ref j).1) n i =
      z ^ (n + 1) * (mesh ^ 2 : ℝ) * ((p (n + 2) i + p n i) / 2) ∧
    centeredAlignedIncrement z (fun j => (ref j).1) n i =
      z ^ (n + 1) * (mesh ^ 2 : ℝ) * ((p (n + 2) i - p n i) / 2) := by
  intro p ref
  have hz : star z * z = 1 := by
    rw [mul_comm, Complex.star_def, mul_conj, normSq_eq_norm_sq, hu, one_pow, ofReal_one]
  have hnew : star z * (ref (n + 2)).1 i = z ^ (n + 1) * (mesh ^ 2 : ℝ) * p (n + 2) i := by
    change star z * (z ^ (n + 2) * ((mesh ^ 2 : ℝ) * p (n + 2) i)) = _
    rw [show z ^ (n + 2) = z ^ (n + 1) * z from pow_succ z (n + 1)]
    linear_combination (z ^ (n + 1) * (mesh ^ 2 : ℝ) * p (n + 2) i) * hz
  have hold : z * (ref n).1 i = z ^ (n + 1) * (mesh ^ 2 : ℝ) * p n i := by
    change z * (z ^ n * ((mesh ^ 2 : ℝ) * p n i)) = _
    rw [pow_succ z n]
    ring
  constructor
  · rw [centeredAlignedMean, hnew, hold]
    ring
  · rw [centeredAlignedIncrement, hnew, hold]
    ring

/-- The carrier-aligned Ψ midpoint has a second-order time error in
the slow tick, with no first-derivative term. -/
theorem moving_sample_matter_centering {A V : MacroPoint → ℝ} {freq C : ℝ}
    (profile : StandingWeightedProfile A V freq C) (k : ℝ) {h mesh : ℝ}
    (hh : 0 < h) (hm : 0 < mesh) (stable : 0 ≤ centeredPhaseRateSq h 361)
    (n : ℕ) (i : CubicSite) {M : ℝ}
    (hc : ∀ r ∈ Set.Icc (slowSampleTime h mesh (n + 1) - h * mesh ^ 2)
        (slowSampleTime h mesh (n + 1) + h * mesh ^ 2),
      ‖iteratedDeriv 2 (fun t => boostedMatter A freq k t (samplePoint mesh i)) r‖ ≤ M) :
    let z := carrierStep h
    let ref := movingChoquardSamples A V freq k h mesh z
    ‖centeredAlignedMean z (fun j => (ref j).1) n i - (ref (n + 1)).1 i‖ ≤ M * h ^ 2 * mesh ^ 6 :=
      by
  intro z ref
  let p := movingMatterSamples A freq k h mesh
  let τ := slowSampleTime h mesh (n + 1)
  let s := h * mesh ^ 2
  have hs : 0 < s := by dsimp only [s]; positivity
  have hp : slowSampleTime h mesh n = τ - s := by
    dsimp only [τ, s]
    rw [slowSampleTime_next]
    ring
  have hn : slowSampleTime h mesh (n + 2) = τ + s := slowSampleTime_next h mesh (n + 1)
  let f := fun t => boostedMatter A freq k t (samplePoint mesh i)
  have hf := boostedMatter_time_smooth A (profile.matterSmooth.of_le (by norm_num)) freq k
    (samplePoint mesh i)
  have h₁ := time_taylor_one f hf τ s M hs.le hc (τ - s) (Set.left_mem_Icc.mpr (by linarith))
  have h₂ := time_taylor_one f hf τ s M hs.le hc (τ + s) (Set.right_mem_Icc.mpr (by linarith))
  have hsum : ‖(f (τ + s) + f (τ - s)) / 2 - f τ‖ ≤ M * s ^ 2 := by
    rw [show (f (τ + s) + f (τ - s)) / 2 - f τ =
      ((f (τ + s) - f τ - ((τ + s) - τ) • deriv f τ) +
       (f (τ - s) - f τ - ((τ - s) - τ) • deriv f τ)) / 2 by
        rw [show τ + s - τ = s by ring, show τ - s - τ = -s by ring, neg_smul]
        ring]
    rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    exact (norm_add_le _ _).trans ((add_le_add h₂ h₁).trans_eq (by ring))
  have hu : ‖z‖ = 1 := (carrier_exact h stable).unit
  obtain ⟨hmean, _⟩ := moving_sample_carrier_alignment A V freq k h mesh hu n i
  change centeredAlignedMean z (fun j => (ref j).1) n i = _ at hmean
  rw [hmean]
  change ‖z ^ (n + 1) * (mesh ^ 2 : ℝ) * ((p (n + 2) i + p n i) / 2) -
    z ^ (n + 1) * ((mesh ^ 2 : ℝ) * p (n + 1) i)‖ ≤ _
  rw [show p (n + 2) i = f (τ + s) by unfold p f movingMatterSamples; rw [hn],
      show p n i = f (τ - s) by unfold p f movingMatterSamples; rw [hp]]
  change ‖z ^ (n + 1) * (mesh ^ 2 : ℝ) * ((f (τ + s) + f (τ - s)) / 2) - z ^ (n + 1) * ((mesh ^ 2
    : ℝ) * f τ)‖ ≤ _
  rw [show z ^ (n + 1) * (mesh ^ 2 : ℝ) * ((f (τ + s) + f (τ - s)) / 2) - z ^ (n + 1) * ((mesh ^ 2
    : ℝ) * f τ) =
    z ^ (n + 1) * (mesh ^ 2 : ℝ) * ((f (τ + s) + f (τ - s)) / 2 - f τ) by ring,
    norm_mul, norm_mul, norm_pow, hu, one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg mesh)]
  exact (mul_le_mul_of_nonneg_left hsum (sq_nonneg mesh)).trans_eq (by dsimp only [s]; ring)

end
end C19Madelung
