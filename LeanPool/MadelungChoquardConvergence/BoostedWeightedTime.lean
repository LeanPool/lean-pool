/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanMadelungDerivation. -/
module
public import LeanPool.MadelungChoquardConvergence.BoostedWeightedRays
public import LeanPool.MadelungChoquardConvergence.BoostedTime

/-! # Weighted slow-time derivatives of both moving fields -/

@[expose] public section

namespace C19Madelung

open Complex Set LeanDirac C19SchrodingerPoisson C19Core.CoarseGraining
noncomputable section

private theorem boost_face_axis : offsetVector (0 : C19Neighbor) = boostAxis := by
  funext j
  fin_cases j <;> norm_num [offsetVector, c19Coord, boostAxis, Pi.single_apply]

private theorem moving_line (f : MacroPoint → ℝ) (k : ℝ) (x : MacroPoint) (t : ℝ) :
    f (x - t • boostVelocity k) = spatialLine f x 0 (-(2 * kinetic * k) * t) := by
  unfold spatialLine boostVelocity
  change f (x - t • ((2 * kinetic * k) • boostAxis)) =
    f (x + (-(2 * kinetic * k) * t) • offsetVector (0 : C19Neighbor))
  rw [boost_face_axis, smul_smul, sub_eq_add_neg, ← neg_smul]
  congr 2
  ring_nf

/-- The actual moving Ψ phase and translated χ profile have second
time derivatives with the same inverse-square spatial weight. -/
theorem boosted_time_second_weights {A V : MacroPoint → ℝ} {freq C : ℝ}
    (profile : StandingWeightedProfile A V freq C) (k τ : ℝ) (x : MacroPoint) :
    let s := 2 * kinetic * k
    let R := 1 + macroTaxicab (x - τ • boostVelocity k)
    ‖iteratedDeriv 2 (fun t => boostedMatter A freq k t x) τ‖ ≤
      phaseDerivativeCap (-boostFrequency freq k) 2 * ((max 1 |s|) ^ 2 * (20 * C / R ^ 2)) ∧
    ‖iteratedDeriv 2 (fun t => (boostedPotential V k t x : ℂ)) τ‖ ≤ s ^ 2 * (12 * C / R ^ 2) := by
  intro s R
  let fa := spatialLine A x 0
  let fv := spatialLine V x 0
  have hA : ContDiff ℝ 4 fa := profile.matterSmooth.comp (by fun_prop)
  have hV : ContDiff ℝ 4 fv := profile.regulatorSmooth.comp (by fun_prop)
  have harg : x + ((-s) * τ) • offsetVector 0 = x - τ • boostVelocity k := by
    rw [boost_face_axis]
    unfold boostVelocity
    change x + ((-s) * τ) • boostAxis = x - τ • (s • boostAxis)
    rw [smul_smul, sub_eq_add_neg, ← neg_smul]
    congr 2
    ring
  have aeq : (fun t => boostedMatter A freq k t x) =
    fun t => unitPhase (k * x 0 + (-boostFrequency freq k) * t) * (fa ((-s) * t) : ℂ) := by
    funext t
    unfold boostedMatter boostAngle
    rw [moving_line A k x t]
    congr 1
    congr 1
    ring
  have veq : (fun t => (boostedPotential V k t x : ℂ)) = fun t => (fv ((-s) * t) : ℂ) := by
    funext t
    exact_mod_cast moving_line V k x t
  constructor
  · rw [aeq]
    have hsc : ContDiff ℝ 4 (fun t => fa ((-s) * t)) := hA.comp (by fun_prop)
    refine modulated_ray_deriv_bound _ hsc _ _ _ _ (by decide) (fun j hj => ?_)
    have hsM : |s|^j ≤ (max 1 |s|) ^ 2 := by
      have hM : 0 ≤ max 1 |s| := by positivity
      calc
        _ ≤ (max 1 |s|) ^ j := pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _
        _ ≤ _ := pow_le_pow_right₀ (le_max_left _ _) hj
    rw [iteratedDeriv_comp_const_mul (hA.of_le (by exact_mod_cast hj.trans (by decide : 2 ≤ 4))),
      abs_mul, abs_pow, abs_neg]
    change |s|^j * |iteratedDeriv j (spatialLine A x 0) ((-s) * τ)| ≤ _
    rw [shift_ray_deriv, harg]
    have hb := standing_matter_ray_all_weights profile (x - τ • boostVelocity k) 0 j
      (hj.trans (by decide : 2 ≤ 4))
    exact mul_le_mul hsM hb (abs_nonneg _) (by positivity)
  · rw [veq]
    have hsc : ContDiff ℝ 2 (fun t => fv ((-s) * t)) := (hV.of_le (by norm_num)).comp (by fun_prop)
    rw [show iteratedDeriv 2 (fun t => (fv ((-s) * t) : ℂ)) τ =
      ((iteratedDeriv 2 (fun t => fv ((-s) * t)) τ : ℝ) : ℂ) from
      iteratedDeriv_linear ofRealCLM _ 2 hsc τ, Complex.norm_real, Real.norm_eq_abs,
      iteratedDeriv_comp_const_mul (hV.of_le (by norm_num)), abs_mul, abs_pow, abs_neg, sq_abs]
    change s ^ 2*|iteratedDeriv 2 (spatialLine V x 0) ((-s) * τ)| ≤ _
    rw [shift_ray_deriv, harg]
    obtain ⟨_, ⟨hb, _⟩⟩ := standing_ray_middle_weights profile (x - τ • boostVelocity k) 0
    exact mul_le_mul_of_nonneg_left (hb.trans_eq (by dsimp only [R]; ring)) (sq_nonneg s)

/-- First-order phase rate on the same translated profile, with the
loss from its drift and common boost frequency made explicit. -/
theorem boosted_time_rate_weight {A V : MacroPoint → ℝ} {freq C : ℝ}
    (profile : StandingWeightedProfile A V freq C) (k τ : ℝ) (x : MacroPoint) :
    ‖boostedTimeRate A freq k τ x‖ ≤
      phaseDerivativeCap (-boostFrequency freq k) 1 *
        ((max 1 |2 * kinetic * k|) * (20 * C / (1 + macroTaxicab (x - τ • boostVelocity k)) ^ 2))
          := by
  let s := 2 * kinetic * k
  let f := spatialLine A x 0
  have hf : ContDiff ℝ 4 f := profile.matterSmooth.comp (by fun_prop)
  have hsc : ContDiff ℝ 4 (fun t => f ((-s) * t)) := hf.comp (by fun_prop)
  have harg : x + ((-s) * τ) • offsetVector 0 = x - τ • boostVelocity k := by
    rw [boost_face_axis]
    unfold boostVelocity
    change x + ((-s) * τ) • boostAxis = x - τ • (s • boostAxis)
    rw [smul_smul, sub_eq_add_neg, ← neg_smul]
    congr 2
    ring
  have heq : (fun t => boostedMatter A freq k t x) =
    fun t => unitPhase (k * x 0 + (-boostFrequency freq k) * t) * (f ((-s) * t) : ℂ) := by
    funext t
    unfold boostedMatter boostAngle
    rw [moving_line A k x t]
    congr 1
    congr 1
    ring
  have hD := (boostedMatter_time_derivative A
    (profile.matterSmooth.differentiable (by norm_num)) freq k τ x).deriv
  rw [← hD, ← iteratedDeriv_one, heq]
  refine modulated_ray_deriv_bound _ hsc _ _ _ _ (by decide) (fun j hj => ?_)
  have hM : |s|^j ≤ max 1 |s| := by
    interval_cases j
    · simpa only [pow_zero] using le_max_left (1 : ℝ) |s|
    · simpa only [pow_one] using le_max_right (1 : ℝ) |s|
  rw [iteratedDeriv_comp_const_mul (hf.of_le (by exact_mod_cast hj.trans (by decide : 1 ≤ 4))),
      abs_mul, abs_pow, abs_neg]
  change |s|^j * |iteratedDeriv j (spatialLine A x 0) ((-s) * τ)| ≤ _
  rw [shift_ray_deriv, harg]
  exact mul_le_mul hM (standing_matter_ray_all_weights profile _ _ _ (hj.trans (by decide)))
    (abs_nonneg _) (by positivity)


end
end C19Madelung
