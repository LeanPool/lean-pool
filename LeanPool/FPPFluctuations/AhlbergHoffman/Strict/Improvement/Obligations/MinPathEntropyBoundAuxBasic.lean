/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Tactic

/-!
# Real inequalities and path minima for `minPath_entropy_bound`

The bound `e^u - u - 1 ≤ (u²/2) e^{u₊}`, the clipping of a weight to `[0, M]`, the minimum
`pathMin` of the path sums of a finite family of edge sets, and its monotonicity,
size, and one-coordinate replacement properties.
-/

@[expose] public section

namespace AhlbergHoffman.Strict.Improvement.MinPathEntropy

open Function

theorem exp_sub_one_sub_le_of_nonneg {u : ℝ} (hu : 0 ≤ u) :
    Real.exp u - u - 1 ≤ u ^ 2 / 2 * Real.exp u := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t ^ 2 / 2 - 1 + Real.exp (-t) * (1 + t))
      (t * (1 - Real.exp (-t))) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) t t := by
      simpa using (hasDerivAt_pow 2 t).div_const 2
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-t)) t := by
      simpa using HasDerivAt.exp (hasDerivAt_neg t)
    have h3 := h2.fun_mul ((hasDerivAt_id t).const_add 1)
    have h4 := (h1.sub_const 1).fun_add h3
    refine h4.congr_deriv ?_
    simp only [id]
    ring
  have hmono : Monotone (fun t : ℝ => t ^ 2 / 2 - 1 + Real.exp (-t) * (1 + t)) := by
    apply monotone_of_deriv_nonneg
    · intro t
      exact (hd t).differentiableAt
    · intro t
      rw [(hd t).deriv]
      rcases le_total 0 t with ht | ht
      · have : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        exact mul_nonneg ht (by linarith)
      · have : 1 ≤ Real.exp (-t) := Real.one_le_exp (by linarith)
        exact mul_nonneg_of_nonpos_of_nonpos ht (by linarith)
  have h0 := hmono hu
  simp only [Real.exp_zero, neg_zero, add_zero, mul_one, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div, zero_sub] at h0
  have e1 : Real.exp u * Real.exp (-u) = 1 := by
    rw [← Real.exp_add]
    simp
  have key := mul_nonneg (Real.exp_pos u).le (sub_nonneg.mpr h0)
  have e2 : Real.exp u * (u ^ 2 / 2 - 1 + Real.exp (-u) * (1 + u) - (-1 + 1)) =
      u ^ 2 / 2 * Real.exp u - Real.exp u + (Real.exp u * Real.exp (-u)) * (1 + u) := by ring
  rw [e2, e1] at key
  linarith

theorem exp_sub_one_sub_le_of_nonpos {u : ℝ} (hu : u ≤ 0) :
    Real.exp u - u - 1 ≤ u ^ 2 / 2 := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Real.exp t - t - 1 - t ^ 2 / 2)
      (Real.exp t - 1 - t) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) t t := by
      simpa using (hasDerivAt_pow 2 t).div_const 2
    have h4 := (((Real.hasDerivAt_exp t).fun_sub (hasDerivAt_id t)).sub_const 1).fun_sub h1
    exact h4.congr_deriv (by simp)
  have hmono : Monotone (fun t : ℝ => Real.exp t - t - 1 - t ^ 2 / 2) := by
    apply monotone_of_deriv_nonneg
    · intro t
      exact (hd t).differentiableAt
    · intro t
      rw [(hd t).deriv]
      linarith [Real.add_one_le_exp t]
  have h0 := hmono hu
  simp only [Real.exp_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    sub_zero] at h0
  linarith

/-- `e^u - u - 1 ≤ (u²/2) e^{u₊}`. -/
theorem exp_sub_one_sub_le (u : ℝ) :
    Real.exp u - u - 1 ≤ u ^ 2 / 2 * Real.exp (max u 0) := by
  rcases le_total 0 u with hu | hu
  · rw [max_eq_left hu]
    exact exp_sub_one_sub_le_of_nonneg hu
  · rw [max_eq_right hu, Real.exp_zero, mul_one]
    exact exp_sub_one_sub_le_of_nonpos hu

/-- The weight `y` clipped to `[0, M]`. -/
noncomputable def clip (M y : ℝ) : ℝ := max 0 (min y M)

theorem clip_of_mem {M y : ℝ} (hy : y ∈ Set.Icc 0 M) : clip M y = y := by
  simp only [clip, min_eq_left hy.2, max_eq_right hy.1]

theorem clip_nonneg (M y : ℝ) : 0 ≤ clip M y := le_max_left _ _

theorem clip_le {M : ℝ} (hM : 0 ≤ M) (y : ℝ) : clip M y ≤ M :=
  max_le hM (min_le_right _ _)

theorem clip_self {M : ℝ} (hM : 0 ≤ M) : clip M M = M := clip_of_mem ⟨hM, le_rfl⟩

theorem clip_mono (M : ℝ) : Monotone (clip M) :=
  fun _ _ h => max_le_max le_rfl (min_le_min h le_rfl)

theorem measurable_clip (M : ℝ) : Measurable (clip M) :=
  Measurable.max measurable_const (Measurable.min measurable_id measurable_const)

section PathMin

variable {E : Type} (fam : Finset (Finset E)) (hfam : fam.Nonempty)

/-- The minimum over `fam` of the path sums of the weights `u`. -/
noncomputable def pathMin (u : E → ℝ) : ℝ :=
  fam.inf' hfam (fun γ => ∑ e ∈ γ, u e)

include hfam

theorem pathMin_mono {u u' : E → ℝ} (h : u ≤ u') : pathMin fam hfam u ≤ pathMin fam hfam u' := by
  unfold pathMin
  exact Finset.inf'_mono_fun (fun γ _ => Finset.sum_le_sum fun e _ => h e)

theorem pathMin_nonneg {u : E → ℝ} (h : ∀ e, 0 ≤ u e) : 0 ≤ pathMin fam hfam u := by
  unfold pathMin
  exact (Finset.le_inf' _ _ fun γ _ => Finset.sum_nonneg fun e _ => h e)

theorem pathMin_le {u : E → ℝ} {M : ℝ} (hM : 0 ≤ M) (h : ∀ e, u e ≤ M) {L : ℕ}
    (hL : ∀ γ ∈ fam, γ.card ≤ L) : pathMin fam hfam u ≤ L * M := by
  unfold pathMin
  obtain ⟨γ, hγ⟩ := hfam
  refine (Finset.inf'_le _ hγ).trans ?_
  calc ∑ e ∈ γ, u e ≤ ∑ _e ∈ γ, M := Finset.sum_le_sum fun e _ => h e
    _ = γ.card * M := by simp
    _ ≤ L * M := mul_le_mul_of_nonneg_right (by exact_mod_cast hL γ hγ) hM

/-- Replacing the weight of one edge by `M` raises the minimum by at most `M`, and only if the
edge lies on a minimizing path. -/
theorem exists_minimizer_update_le [DecidableEq E] {u : E → ℝ} (hu : ∀ e, 0 ≤ u e) (M : ℝ) :
    ∃ γ ∈ fam, ∀ e, pathMin fam hfam (Function.update u e M) ≤
      pathMin fam hfam u + if e ∈ γ then M else 0 := by
  unfold pathMin
  obtain ⟨γ, hγ, hγeq⟩ := Finset.exists_mem_eq_inf' hfam (fun γ => ∑ e ∈ γ, u e)
  refine ⟨γ, hγ, fun e => ?_⟩
  refine (Finset.inf'_le _ hγ).trans ?_
  rw [hγeq]
  have h1 : ∀ e' ∈ γ, Function.update u e M e' ≤ u e' + if e' = e then M else 0 := by
    intro e' _
    by_cases h : e' = e
    · subst h
      simp [hu e']
    · simp [h]
  calc ∑ e' ∈ γ, Function.update u e M e'
      ≤ ∑ e' ∈ γ, (u e' + if e' = e then M else 0) := Finset.sum_le_sum h1
    _ = (∑ e' ∈ γ, u e') + if e ∈ γ then M else 0 := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq']

end PathMin

end AhlbergHoffman.Strict.Improvement.MinPathEntropy
