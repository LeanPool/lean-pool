/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanMadelungDerivation. -/
module
public import LeanPool.MadelungChoquardConvergence.BoostedJetWeights
public import LeanPool.MadelungChoquardConvergence.BoostedRays

/-! # Transfer of weighted C19 ray derivatives through the moving phase -/

@[expose] public section

namespace C19Madelung

open Complex Set LeanDirac C19SchrodingerPoisson C19Core.CoarseGraining
open scoped ContDiff
noncomputable section

theorem shift_ray_deriv (f : MacroPoint → ℝ) (x : MacroPoint)
    (d : C19Neighbor) (j : ℕ) (s : ℝ) :
    iteratedDeriv j (spatialLine f x d) s =
      iteratedDeriv j (spatialLine f (x + s • offsetVector d) d) 0 := by
  have h : spatialLine f (x + s • offsetVector d) d =
      fun r => spatialLine f x d (r + s) := by
    funext r
    unfold spatialLine
    change f ((x + s • offsetVector d) + r • offsetVector d) =
      f (x + (r + s) • offsetVector d)
    rw [add_smul]
    congr 1
    abel
  simp only [h, iteratedDeriv_comp_add_const, zero_add]

theorem standing_matter_ray_all_weights {A V : MacroPoint → ℝ} {freq C : ℝ}
    (profile : StandingWeightedProfile A V freq C) (x : MacroPoint) (d : C19Neighbor)
    (j : ℕ) (hj : j ≤ 4) :
    |iteratedDeriv j (spatialLine A x d) 0| ≤ 20 * C / (1 + macroTaxicab x) ^ 2 := by
  have hnonneg : 0 ≤ C := by
    have h := profile.matterDecay 0
    simpa [macroTaxicab] using (abs_nonneg _).trans h
  let b := 1 + macroTaxicab x
  have hb : 1 ≤ b := by
    change 1 ≤ 1+ ∑ a : Fin 3, |x a|
    have h : 0 ≤ ∑ a : Fin 3, |x a| := Finset.sum_nonneg fun a _ => abs_nonneg _
    linarith
  have hb₀ : 0 < b := by linarith
  have hweak : C / b ^ 3 ≤ C / b ^ 2 := by
    apply div_le_div_of_nonneg_left hnonneg (pow_pos hb₀ _)
    rw [pow_succ b 2]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hb (sq_nonneg b)
  have htwenty : C / b ^ 2 ≤ 20 * C / b ^ 2 := by
    gcongr
    linarith
  obtain ⟨⟨h2, h3⟩, _⟩ := standing_ray_middle_weights profile x d
  interval_cases j
  · simpa [spatialLine] using (profile.matterDecay x).trans (hweak.trans htwenty)
  · simpa only [iteratedDeriv_one] using (profile.firstMatter x d 0 (by simp)).trans htwenty
  · exact h2.trans_eq (by ring) |>.trans (div_le_div_of_nonneg_right
      (by linarith only [hnonneg] : 12 * C ≤ 20 * C) (sq_nonneg b))
  · exact h3.trans_eq (by ring)
  · exact (profile.fourthMatter x d 0 (by simp)).trans (hweak.trans htwenty)

/-- Binomial coefficient bound for derivatives of a phase-modulated scalar profile. -/
def phaseDerivativeCap (q : ℝ) (j : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (j + 1), (j.choose m : ℝ)*|q|^m

theorem phaseDerivativeCap_nonneg (q : ℝ) (j : ℕ) : 0 ≤ phaseDerivativeCap q j := by
  unfold phaseDerivativeCap
  positivity

/-- The norm of every term of the differentiated phase is analytic and
depends only on the declared wavenumber. -/
theorem modulated_ray_deriv_bound (f : ℝ → ℝ) (hf : ContDiff ℝ 4 f)
    (θ q s : ℝ) (j : ℕ) (hj : j ≤ 4) {M : ℝ}
    (hM : ∀ m ≤ j, |iteratedDeriv m f s| ≤ M) :
    ‖iteratedDeriv j (fun r => unitPhase (θ + q * r) * (f r : ℂ)) s‖ ≤ phaseDerivativeCap q j * M
      := by
  let p := fun r => unitPhase (θ + q * r)
  have hp : ContDiff ℝ 4 p := by
    have hl : ContDiff ℝ 4 (fun r : ℝ => θ + q * r) := by fun_prop
    exact ((ofRealCLM.contDiff.comp hl).mul contDiff_const).cexp
  have hc : ContDiff ℝ 4 (fun r => (f r : ℂ)) := ofRealCLM.contDiff.comp hf
  have hd : (j : ℕ∞ω) ≤ 4 := by exact_mod_cast hj
  change ‖iteratedDeriv j (fun r => p r * (f r : ℂ)) s‖ ≤ _
  rw [iteratedDeriv_fun_mul (hp.contDiffAt.of_le hd) (hc.contDiffAt.of_le hd)]
  refine (norm_sum_le _ _).trans ?_
  unfold phaseDerivativeCap
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum (fun m hm => ?_)
  have hmc : m ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hcast : iteratedDeriv (j - m) (fun r => (f r : ℂ)) s =
      ((iteratedDeriv (j - m) f s : ℝ) : ℂ) :=
    iteratedDeriv_linear ofRealCLM f _ (hf.of_le (by exact_mod_cast (Nat.sub_le j m).trans hj)) s
  have hphase : ‖iteratedDeriv m p s‖ = |q|^m := by
    rw [show iteratedDeriv m p s = _ from phase_line_iteratedDeriv θ q m s]
    simp [norm_pow, Complex.norm_real, Real.norm_eq_abs]
  rw [hcast, norm_mul, norm_mul, hphase, Complex.norm_real, Real.norm_eq_abs]
  simp only [Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (hM _ (Nat.sub_le _ _)) (by positivity)

/-- The modulated ray derivatives decay at least quadratically in the
translated radius. This uses the actual Choquard ray derivatives. -/
theorem boosted_matter_ray_weight {A V : MacroPoint → ℝ} {freq C : ℝ}
    (profile : StandingWeightedProfile A V freq C) (k τ : ℝ) (x : MacroPoint)
    (d : C19Neighbor) (s : ℝ) (j : ℕ) (hj : j ≤ 4) :
    ‖iteratedDeriv j (macroRay (boostedMatter A freq k τ) x d) s‖ ≤
      phaseDerivativeCap (k * (c19Coord 0 d : ℝ)) j *
        (20 * C / (1 + macroTaxicab (x - τ • boostVelocity k + s • offsetVector d)) ^ 2) := by
  rw [funext (boostedRay_eq A freq k τ x d)]
  apply modulated_ray_deriv_bound _ (profile.matterSmooth.comp (by fun_prop)) _ _ _ _ hj
  intro m hm
  change |iteratedDeriv m (spatialLine A (x - τ • boostVelocity k) d) s| ≤ _
  rw [shift_ray_deriv]
  exact standing_matter_ray_all_weights profile _ _ _ (hm.trans hj)

end
end C19Madelung
