/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19Goldstone.LongWave

/-! # No accidental radial static zero modes on the occupied orbit -/

@[expose] public section
namespace C19Goldstone

open C19Jeans C19Bogoliubov C19Core.CoarseGraining
noncomputable section

/-- The zero-pitch, zero-relative-frequency matter and regulator radial
equations are the radial block of the *same* four-row live tangent. -/
theorem static_radial_rows (b : ℝ) (u : Components ℝ)
    (hu : RippleRows b 0 (fun _ => u) 0) :
    2 * occupation b * u.matterRadial + realMix b 0 * u.chiRadial = 0 ∧
    chiRadial b * u.chiRadial + realMix b 0 * u.matterRadial = 0 := by
  rcases hu with ⟨ha, _, hc, _⟩
  constructor
  · simp [SecondDifference, FirstDifference, matterSpatial, timeStep] at ha
    nlinarith [ha]
  · simp [SecondDifference, chiSpatial, timeStep] at hc
    nlinarith [hc]

/-- At the occupied seed the only static zero-frequency directions are
angular. The positive radial determinant rules out an unrelated flat
amplitude direction. -/
theorem static_kernel_is_phase (u : Components ℝ)
    (hu : RippleRows seed 0 (fun _ => u) 0) :
    u.matterRadial = 0 ∧ u.chiRadial = 0 := by
  obtain ⟨ha, hc⟩ := static_radial_rows seed u hu
  have hm : realMix seed 0 ^ 2 = 4 * occupation seed * seed := by
    rw [realMix_sq seed_background]
    ring
  have hd : 2 * occupation seed * chiRadial seed - realMix seed 0 ^ 2 = radialRest seed := by
    rw [hm]
    unfold radialRest
    ring
  have hz : radialRest seed ≠ 0 := seed_rest_positive.ne'
  have hp : radialRest seed * u.matterRadial = 0 := by
    rw [← hd]
    linear_combination chiRadial seed * ha - realMix seed 0 * hc
  have hu₀ : u.matterRadial = 0 := (mul_eq_zero.mp hp).resolve_left hz
  refine ⟨hu₀, ?_⟩
  have hq : 0 < chiRadial seed := by
    unfold chiRadial
    exact mul_pos (mul_pos (by norm_num) seed_background.positive)
      (lt_trans (by norm_num) seed_well_slope)
  rw [hu₀, mul_zero, add_zero] at hc
  exact (mul_eq_zero.mp hc).resolve_left hq.ne'

end
end C19Goldstone
