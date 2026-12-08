/-
Copyright (c) 2026 Sebastião de Abreu Cavalcante. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastião de Abreu Cavalcante
-/
module

public import LeanPool.DeBruijnNewman.Defs
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.Tactic.Lemma

/-!
# Zeros of `ξ` (milestone A4)

Every zero of `ξ` is a nontrivial zero of `ζ`, in the form required by Mathlib's
`RiemannHypothesis`. See `DBN.riemannXi_eq_zero_of_riemannZeta_eq_zero` in `Zeros.lean`
for the converse.
-/

@[expose] public section

open Complex

noncomputable section

namespace DBN

/-- Away from `s = 0, 1`, `ξ(s) = s(s−1)/2 · Λ(s)`. -/
lemma riemannXi_eq_mul_completedRiemannZeta {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    riemannXi s = s * (s - 1) / 2 * completedRiemannZeta s := by
  have h1' : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have h1'' : s - 1 ≠ 0 := sub_ne_zero.mpr h1
  rw [riemannXi, completedRiemannZeta_eq]
  field_simp
  ring

@[simp] lemma riemannXi_zero : riemannXi 0 = 1 / 2 := by
  simp [riemannXi]

@[simp] lemma riemannXi_one : riemannXi 1 = 1 / 2 := by
  simp [riemannXi]

/-- **A4.** Every zero of `ξ` is a nontrivial zero of `ζ`. -/
theorem riemannZeta_eq_zero_of_riemannXi_eq_zero {s : ℂ} (h : riemannXi s = 0) :
    riemannZeta s = 0 ∧ (¬∃ n : ℕ, s = -2 * (n + 1)) ∧ s ≠ 1 := by
  have h0 : s ≠ 0 := by
    rintro rfl
    norm_num at h
  have h1 : s ≠ 1 := by
    rintro rfl
    norm_num at h
  have hΛ : completedRiemannZeta s = 0 := by
    rw [riemannXi_eq_mul_completedRiemannZeta h0 h1] at h
    have hc : s * (s - 1) / 2 ≠ 0 :=
      div_ne_zero (mul_ne_zero h0 (sub_ne_zero.mpr h1)) two_ne_zero
    exact (mul_eq_zero.mp h).resolve_left hc
  refine ⟨?_, ?_, h1⟩
  · rw [riemannZeta_def_of_ne_zero h0, hΛ, zero_div]
  · rintro ⟨n, rfl⟩
    -- By the functional equation, `Λ(−2(n+1)) = Λ(2n+3) = Γℝ(2n+3) ζ(2n+3) ≠ 0`.
    rw [← completedRiemannZeta_one_sub] at hΛ
    set w : ℂ := 1 - (-2 * ((n : ℂ) + 1)) with hw_def
    have hw : 1 < w.re := by
      simp only [hw_def, sub_re, one_re, mul_re, neg_re, add_re, natCast_re, neg_im, add_im,
        natCast_im, one_im]
      norm_num
      positivity
    have hw0 : w ≠ 0 := by
      intro hw0
      rw [hw0, zero_re] at hw
      norm_num at hw
    have hζ := riemannZeta_def_of_ne_zero hw0
    rw [hΛ, zero_div] at hζ
    exact riemannZeta_ne_zero_of_one_lt_re hw hζ

end DBN
