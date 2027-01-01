/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanMadelungDerivation. -/
module
public import LeanPool.MadelungChoquardConvergence.BoostedWeightedRays

/-! # The potential-weighted matter ray in the native mixed force -/

@[expose] public section

namespace C19Madelung

open Complex Finset LeanDirac C19SchrodingerPoisson C19Core.CoarseGraining
open scoped ContDiff
noncomputable section

private theorem standing_bound_nonneg {A V : MacroPoint → ℝ} {freq C : ℝ}
    (profile : StandingWeightedProfile A V freq C) : 0 ≤ C := by
  have h := profile.matterDecay 0
  simpa [macroTaxicab] using (abs_nonneg _).trans h

private theorem radial_bracket_ge_one (x : MacroPoint) : 1 ≤ 1 + macroTaxicab x := by
  unfold macroTaxicab
  have h := sum_nonneg (s := (univ : Finset (Fin 3))) (fun j _ => abs_nonneg (x j))
  linarith

private theorem uniform_regulator_ray_jets {A V : MacroPoint → ℝ} {freq C : ℝ}
    (profile : StandingWeightedProfile A V freq C) (x : MacroPoint) (d : C19Neighbor)
    (j : ℕ) (hj : j ≤ 2) :
    |iteratedDeriv j (spatialLine V x d) 0| ≤ 12 * C := by
  have hc := standing_bound_nonneg profile
  obtain ⟨_, ⟨h2, _⟩⟩ := standing_ray_middle_weights profile x d
  have hr := radial_bracket_ge_one x
  have h12 : C ≤ 12 * C := by linarith
  interval_cases j
  · simpa [spatialLine] using (profile.regulatorDecay x).trans
      ((div_le_self hc hr).trans h12)
  · rw [iteratedDeriv_one]
    exact (profile.firstRegulator x d 0 (by simp)).trans
      ((div_le_self hc (one_le_pow₀ hr)).trans h12)
  · exact h2.trans (mul_le_mul_of_nonneg_left (div_le_self hc (one_le_pow₀ hr)) (by norm_num))

theorem standing_product_ray_second_jets {A V : MacroPoint → ℝ} {freq C : ℝ}
    (profile : StandingWeightedProfile A V freq C) (x : MacroPoint) (d : C19Neighbor)
    (j : ℕ) (hj : j ≤ 2) :
    |iteratedDeriv j (spatialLine (fun y => V y * A y) x d) 0| ≤
      960 * C ^ 2 / (1 + macroTaxicab x) ^ 2 := by
  let a := spatialLine A x d
  let v := spatialLine V x d
  let R := 1 + macroTaxicab x
  have hC := standing_bound_nonneg profile
  have ha : ContDiff ℝ 4 a := profile.matterSmooth.comp (by fun_prop)
  have hv : ContDiff ℝ 4 v := profile.regulatorSmooth.comp (by fun_prop)
  have hd : (j : ℕ∞ω) ≤ 4 := by exact_mod_cast hj.trans (by decide : 2 ≤ 4)
  change |iteratedDeriv j (fun s => v s * a s) 0| ≤ _
  rw [iteratedDeriv_fun_mul (hv.contDiffAt.of_le hd) (ha.contDiffAt.of_le hd)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hbase : 0 ≤ 12 * C * (20 * C / R ^ 2) := by positivity
  calc
    _ ≤ ∑ m ∈ range (j + 1), (j.choose m : ℝ) * (12 * C * (20 * C / R ^ 2)) := by
      apply sum_le_sum
      intro m hm
      have hmc : m ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hm)
      simp only [abs_mul, Nat.abs_cast]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (uniform_regulator_ray_jets profile x d m (hmc.trans hj))
          (standing_matter_ray_all_weights profile x d (j - m) ((Nat.sub_le _ _).trans (hj.trans (by
            decide))))
          (abs_nonneg _) (by positivity)) (by positivity)
    _ ≤ 4 * (12 * C * (20 * C / R ^ 2)) := by
      interval_cases j <;> norm_num [sum_range_succ] <;> linarith only [hbase]
    _ = _ := by ring

theorem boosted_product_ray_weight {A V : MacroPoint → ℝ} {freq C : ℝ}
    (profile : StandingWeightedProfile A V freq C) (k τ : ℝ) (x : MacroPoint)
    (d : C19Neighbor) (s : ℝ) (j : ℕ) (hj : j ≤ 2) :
    ‖iteratedDeriv j (macroRay (fun y => (boostedPotential V k τ y : ℂ) * boostedMatter A freq k τ
      y)
      x d) s‖ ≤
      phaseDerivativeCap (k * (c19Coord 0 d : ℝ)) j *
        (960 * C ^ 2 / (1 + macroTaxicab (x - τ • boostVelocity k + s • offsetVector d)) ^ 2) := by
  let F := fun y => V y * A y
  have hF : ContDiff ℝ 4 F := profile.regulatorSmooth.mul profile.matterSmooth
  have heq : (fun y => (boostedPotential V k τ y : ℂ) * boostedMatter A freq k τ y) =
      boostedMatter F freq k τ := by
    funext y
    unfold boostedPotential translatedProfile boostedMatter F
    push_cast
    ring
  rw [heq, funext (boostedRay_eq F freq k τ x d)]
  apply modulated_ray_deriv_bound _ (hF.comp (by fun_prop)) _ _ _ _ (hj.trans (by decide))
  intro m hm
  change |iteratedDeriv m (spatialLine F (x - τ • boostVelocity k) d) s| ≤ _
  rw [shift_ray_deriv]
  exact standing_product_ray_second_jets profile _ _ _ (hm.trans hj)

end
end C19Madelung
