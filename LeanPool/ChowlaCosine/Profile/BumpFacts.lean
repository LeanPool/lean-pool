/-
Copyright (c) 2026 Shengtong Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shengtong Zhang
-/
/- Modified by Lean Pool contributors for integration. -/
module

public import LeanPool.ChowlaCosine.Profile.Defs

/-!
# Normalized bumps and their rescalings

The cutoff has range in the unit interval. A positively rescaled bump has
compact support and preserves the integral of the original bump.
-/

@[expose] public section

open scoped ContDiff
open Real MeasureTheory

namespace ChowlaOpus

variable {ρ : ℝ → ℝ}

lemma rho0_pos (hρ : IsBump ρ) : 0 < ρ 0 := by
  by_contra h
  push Not at h
  have h0 : ∀ x, ρ x = 0 := fun x => le_antisymm ((hρ.le_at_zero x).trans h) (hρ.nonneg x)
  have h1 := hρ.integral_eq
  simp [h0] at h1

lemma psi_nonneg (hρ : IsBump ρ) (u : ℝ) : 0 ≤ psiF ρ u :=
  div_nonneg (hρ.nonneg u) (rho0_pos hρ).le

lemma psi_le_one (hρ : IsBump ρ) (u : ℝ) : psiF ρ u ≤ 1 :=
  div_le_one_of_le₀ (hρ.le_at_zero u) (rho0_pos hρ).le

lemma psi_zero (hρ : IsBump ρ) : psiF ρ 0 = 1 := div_self (rho0_pos hρ).ne'

lemma psi_supp (hρ : IsBump ρ) (u : ℝ) (hu : 1 ≤ |u|) : psiF ρ u = 0 := by
  simp [psiF, hρ.supp u hu]

lemma psi_even (hρ : IsBump ρ) (u : ℝ) : psiF ρ (-u) = psiF ρ u := by
  simp [psiF, hρ.even u]

lemma psi_contDiff (hρ : IsBump ρ) : ContDiff ℝ ∞ (psiF ρ) :=
  hρ.smooth.div_const _

lemma rhoH_nonneg (hρ : IsBump ρ) {h : ℝ} (hh : 0 < h) (y : ℝ) : 0 ≤ rhoH ρ h y :=
  div_nonneg (hρ.nonneg _) hh.le

lemma rhoH_even (hρ : IsBump ρ) (h y : ℝ) : rhoH ρ h (-y) = rhoH ρ h y := by
  simp [rhoH, neg_div, hρ.even]

lemma rhoH_supp (hρ : IsBump ρ) {h : ℝ} (hh : 0 < h) (y : ℝ) (hy : h ≤ |y|) :
    rhoH ρ h y = 0 := by
  have : 1 ≤ |y / h| := by
    rw [abs_div, abs_of_pos hh, le_div_iff₀ hh]; linarith
  simp [rhoH, hρ.supp _ this]

lemma rhoH_le (hρ : IsBump ρ) {h : ℝ} (hh : 0 < h) (y : ℝ) : rhoH ρ h y ≤ ρ 0 / h :=
  div_le_div_of_nonneg_right (hρ.le_at_zero _) hh.le

lemma rhoH_contDiff (hρ : IsBump ρ) (h : ℝ) : ContDiff ℝ ∞ (rhoH ρ h) :=
  (hρ.smooth.comp (contDiff_id.div_const h)).div_const h

lemma rhoH_continuous (hρ : IsBump ρ) (h : ℝ) : Continuous (rhoH ρ h) :=
  (rhoH_contDiff hρ h).continuous

lemma rhoH_hasCompactSupport (hρ : IsBump ρ) {h : ℝ} (hh : 0 < h) :
    HasCompactSupport (rhoH ρ h) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -h) (b := h)) (fun y hy => ?_)
  apply rhoH_supp hρ hh
  simp only [Set.mem_Icc, not_and_or, not_le] at hy
  rcases hy with hy | hy
  · rw [abs_of_neg (by linarith)]; linarith
  · rw [abs_of_pos (by linarith)]; linarith

lemma rhoH_integral (hρ : IsBump ρ) {h : ℝ} (hh : 0 < h) : ∫ y, rhoH ρ h y = 1 := by
  unfold rhoH
  rw [integral_div, Measure.integral_comp_div (fun y => ρ y) h, hρ.integral_eq, abs_of_pos hh,
    smul_eq_mul, mul_one, div_self hh.ne']

lemma rhoH_integrable (hρ : IsBump ρ) {h : ℝ} (hh : 0 < h) : Integrable (rhoH ρ h) :=
  (rhoH_continuous hρ h).integrable_of_hasCompactSupport (rhoH_hasCompactSupport hρ hh)

lemma hT_pos {T : ℝ} (hTpos : 0 < T) : 0 < hT T := by unfold hT; positivity

lemma aT_nonneg (hρ : IsBump ρ) (T : ℝ) : 0 ≤ aT ρ T := by
  unfold aT; have := (rho0_pos hρ).le; positivity

end ChowlaOpus
