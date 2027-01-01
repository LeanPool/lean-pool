/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanMadelungDerivation. -/
module
public import LeanPool.MadelungChoquardConvergence.BoostedPhase

/-! # Recovering intermediate ray derivatives from the standing certificate -/

@[expose] public section

namespace C19Madelung

open Set LeanDirac C19SchrodingerPoisson C19Core.CoarseGraining
noncomputable section

/-- The first and fourth derivative caps on a unit interval control the
intermediate derivatives at its center. Two one-sided Taylor polynomials
recover the linear and quadratic coefficients of the first derivative. -/
theorem intermediate_ray_derivatives (f : ℝ → ℝ) (hf : ContDiff ℝ 4 f)
    {M : ℝ} (hfirst : ∀ s ∈ Icc 0 1, |deriv f s| ≤ M)
    (hfourth : ∀ s ∈ Icc 0 1, |iteratedDeriv 4 f s| ≤ M) :
    |iteratedDeriv 2 f 0| ≤ 12 * M ∧ |iteratedDeriv 3 f 0| ≤ 20 * M := by
  let g := deriv f
  have hg : ContDiff ℝ 3 g := hf.deriv'
  have hu : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  have h₀ : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hder (j : ℕ) (hj : j ≤ 3) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
      iteratedDerivWithin j g (Icc 0 1) s = iteratedDeriv j g s :=
    iteratedDerivWithin_eq_iteratedDeriv hu (hg.contDiffAt.of_le (by exact_mod_cast hj)) hs
  have hstep (j : ℕ) : iteratedDeriv j g = iteratedDeriv (j + 1) f := by
    rw [iteratedDeriv_succ']
  let B := iteratedDeriv 2 f 0
  let D := iteratedDeriv 3 f 0
  let E (s : ℝ) := g s - (g 0 + s * B + s ^ 2 / 2 * D)
  have hErr (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : |E s| ≤ M * s ^ 3 / 2 := by
    have hT := taylor_mean_remainder_bound (n := 2) hg.contDiffOn hs (fun y hy => by
      rw [hder 3 (by decide) hy, hstep, Real.norm_eq_abs]
      exact hfourth y hy)
    have he : taylorWithinEval g 2 (Icc 0 1) 0 s = g 0 + s * B + s ^ 2 / 2 * D := by
      rw [taylor_within_apply]
      norm_num [Finset.sum_range_succ, hder 0 (by decide) h₀, hder 1 (by decide) h₀,
        hder 2 (by decide) h₀, iteratedDeriv_zero, hstep, B, D, smul_eq_mul]
      ring
    rw [he, Real.norm_eq_abs] at hT
    norm_num at hT
    exact hT
  have h₁ : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have h₂ : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hE₁ := hErr 1 h₁
  have hE₂ := hErr (1 / 2) h₂
  have hE₁' : |E 1| ≤ M / 2 := by simpa using hE₁
  have hE₂' : |E (1 / 2)| ≤ M / 16 := by norm_num at hE₂ ⊢; linarith only [hE₂]
  have hG₀ := hfirst 0 h₀
  have hG₁ := hfirst 1 h₁
  have hG₂ := hfirst (1 / 2) h₂
  change |g 0| ≤ M at hG₀
  change |g 1| ≤ M at hG₁
  change |g (1 / 2)| ≤ M at hG₂
  have hg₀ := abs_le.mp hG₀
  have hg₁ := abs_le.mp hG₁
  have hg₂ := abs_le.mp hG₂
  have he₁ := abs_le.mp hE₁'
  have he₂ := abs_le.mp hE₂'
  change |B| ≤ _ ∧ |D| ≤ _
  have hM : 0 ≤ M := (abs_nonneg _).trans hG₀
  have hB : B = 4 * (g (1 / 2) - g 0 - E (1 / 2)) - (g 1 - g 0 - E 1) := by dsimp only [E]; ring
  have hD : D = 4 * (g 1 - g 0 - E 1) - 8 * (g (1 / 2) - g 0 - E (1 / 2)) := by dsimp only [E]; ring
  constructor
  · rw [abs_le, hB]
    exact ⟨by linarith only [hg₀.2, hg₁.2, hg₂.1, he₁.1, he₂.2, hM],
      by linarith only [hg₀.1, hg₁.1, hg₂.2, he₁.2, he₂.1, hM]⟩
  · rw [abs_le, hD]
    exact ⟨by linarith only [hg₀.1, hg₁.1, hg₂.2, he₁.2, he₂.1, hM],
      by linarith only [hg₀.2, hg₁.2, hg₂.1, he₁.1, he₂.2, hM]⟩

theorem standing_ray_middle_weights {A V : MacroPoint → ℝ} {freq C : ℝ}
    (profile : StandingWeightedProfile A V freq C) (x : MacroPoint) (d : C19Neighbor) :
    let M := C / (1 + macroTaxicab x) ^ 2
    (|iteratedDeriv 2 (spatialLine A x d) 0| ≤ 12 * M ∧
      |iteratedDeriv 3 (spatialLine A x d) 0| ≤ 20 * M) ∧
    (|iteratedDeriv 2 (spatialLine V x d) 0| ≤ 12 * M ∧
      |iteratedDeriv 3 (spatialLine V x d) 0| ≤ 20 * M) := by
  intro M
  have hC : 0 ≤ C := by
    have h := profile.matterDecay 0
    simpa [macroTaxicab] using (abs_nonneg _).trans h
  have hden : 1 ≤ 1 + macroTaxicab x := by
    unfold macroTaxicab
    have hs : 0 ≤ ∑ j : Fin 3, |x j| := Finset.sum_nonneg fun j _ => abs_nonneg _
    linarith
  have hweight : C / (1 + macroTaxicab x) ^ 3 ≤ M := by
    have hq : 0 < 1 + macroTaxicab x := by linarith
    apply div_le_div_of_nonneg_left hC (pow_pos hq _)
    rw [pow_succ (1 + macroTaxicab x) 2]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hden (sq_nonneg (1 + macroTaxicab x))
  have hseg {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : |s| ≤ 1 :=
    (abs_of_nonneg hs.1).symm ▸ hs.2
  exact ⟨intermediate_ray_derivatives _ (profile.matterSmooth.comp (by fun_prop))
      (fun s hs => profile.firstMatter x d s (hseg hs))
      (fun s hs => (profile.fourthMatter x d s (hseg hs)).trans hweight),
    intermediate_ray_derivatives _ (profile.regulatorSmooth.comp (by fun_prop))
      (fun s hs => profile.firstRegulator x d s (hseg hs))
      (fun s hs => (profile.fourthRegulator x d s (hseg hs)).trans hweight)⟩

end
end C19Madelung
