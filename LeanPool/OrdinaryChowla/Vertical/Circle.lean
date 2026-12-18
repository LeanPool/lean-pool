/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Vertical.Mean
public import LeanPool.OrdinaryChowla.Vertical.Summand
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The nonconstant part of a central circle average -/

@[expose] public section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier
open scoped NNReal BigOperators
namespace Chowla.Vertical

open MeasureTheory

variable {X Ω : Type*} [PseudoMetricSpace X] {m : ℕ}

/-- Cutoff for approximating the observable by circle Fourier modes. -/
def cap (O δ : ℝ) := (O + 1) ^ 3 / δ ^ 3 + 2

theorem cap_pos {O δ : ℝ} (ho : 0 ≤ O) (hδ : 0 < δ) :
    0 < cap O δ := by unfold cap; positivity

theorem zero_mem (hm : 0 < m) : (0 : ℤ) ∈ fejerFrequencies m :=
  mem_image.mpr ⟨(⟨0, hm⟩, ⟨0, hm⟩), mem_univ _, sub_self _⟩

theorem zero_coefficient (hm : 0 < m) : fejerCoefficient m 0 = 1 := by
  have hd : univ.filter (fun t : Fin m × Fin m => fejerPairFrequency t = 0) =
      (univ : Finset (Fin m)).diag := by
    ext ⟨i, j⟩
    simp [fejerPairFrequency, sub_eq_zero, Fin.ext_iff]
  rw [fejerCoefficient, hd, diag_card, card_univ, Fintype.card_fin,
    div_self (Nat.cast_ne_zero.mpr hm.ne')]

variable (A : IsometricCircleAction X)

theorem zero_component (hm : 0 < m) (f : X → ℂ) (x : X) :
    A.component m 0 f x = avg A f x := by
  let := A.toAddAction
  change (fejerCoefficient m 0 : ℂ) *
    (∫ t : Angle, character ((-(-0 : ℤ)) • t) * f (A.act t x) ∂circleHaar) = _
  simp only [zero_coefficient hm, Complex.ofReal_one, neg_zero, zero_smul,
    character_zero, one_mul, avg]

theorem sum_nonzero (hm : 0 < m) (f : X → ℂ) (x : X) :
    ∑ j : (fejerFrequencies m).erase 0, A.component m j.val f x =
      A.smooth m f x - avg A f x := by
  rw [sum_coe_sort _ (fun j => A.component m j f x), eq_sub_iff_add_eq,
    ← zero_component A hm, sum_erase_add _ _ (zero_mem hm), A.smooth_eq_sum]

/-- The nonconstant Fejér terms have a large component whenever
subtracting the central mean changes a finite average significantly. -/
theorem circle_frequency {D L : ℝ≥0} (hd : ∀ t x, dist (A.act t x) x ≤ D * ‖t‖)
    {S : Finset Ω} (hs : S.Nonempty) (x : Ω → X) {f : X → ℂ}
    (hf : LipschitzWith L f) (hb : ∀ y, ‖f y‖ ≤ 1) {δ : ℝ} (hδ : 0 < δ)
    (hc : δ ≤ ‖𝔼 i ∈ S, (f (x i) - avg A f (x i))‖) :
    ∃ (k : ℤ) (v : X → ℂ), k ≠ 0 ∧ |(k : ℝ)| ≤ cap (L * (D : ℝ)) (δ / 2) ∧
      LipschitzWith L v ∧ (∀ y, ‖v y‖ ≤ 1) ∧
      (∀ (t : Angle) y, v (A.act t y) = character (k • t) * v y) ∧
      δ / (2 * (cap (L * (D : ℝ)) (δ / 2)) ^ 2) ≤ ‖𝔼 i ∈ S, v (x i)‖ := by
  let O := (L : ℝ) * D
  have hO : 0 ≤ O := by unfold O; positivity
  have hδ' : 0 < δ / 2 := by positivity
  obtain ⟨m, hm, hcut, hmax⟩ := exists_fejer_cutoff hO hδ'
  let J := (fejerFrequencies m).erase 0
  have hcard : (Fintype.card ↥J : ℝ) ≤ (cap O (δ / 2)) ^ 2 := by
    rw [Fintype.card_coe]
    have h₁ : J.card ≤ m ^ 2 := (card_erase_le ..).trans (card_fejerFrequencies_le m)
    refine (Nat.cast_le.mpr h₁).trans ?_
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hmax 2
  have he (y : X) : ‖A.smooth m f y - f y‖ ≤ δ / 2 := by
    refine (A.smooth_error hm hf.continuous hO
      (show 0 < (δ / 2) / (2 * (O + 1)) by positivity) ?_ y).trans
        (fejer_error_le_of_cutoff hO hδ' hm hcut)
    intro t z
    rw [← dist_eq_norm, show O * ‖t‖ = (L : ℝ) * (D * ‖t‖) from mul_assoc ..]
    exact (hf.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (hd t z) L.coe_nonneg)
  have herr (i : Ω) (_hi : i ∈ S) :
      ‖(∑ j : J, A.component m j.val f (x i)) - (f (x i) - avg A f (x i))‖ ≤ δ / 2 := by
    rw [sum_nonzero A hm, sub_sub_sub_cancel_right]
    exact he _
  obtain ⟨j, hj⟩ := biased_summand hs _ (fun j : J => fun i => A.component m j.val f (x i))
    hδ (pow_pos (cap_pos hO hδ') 2) hcard herr hc
  have hmem := mem_erase.mp j.property
  have hfreq : |(j.val : ℝ)| < m := by exact_mod_cast abs_lt_of_mem_fejerFrequencies hmem.2
  refine ⟨-j.val, A.component m j.val f, neg_ne_zero.mpr hmem.1, ?_,
    A.component_lipschitz hm _ hf, ?_, A.component_character _ _ _, hj⟩
  · rw [Int.cast_neg, abs_neg]
    exact hfreq.le.trans hmax
  · simpa using A.component_norm_le hm j.val (f:=f) (B:=1) (by simpa using hb)

end Chowla.Vertical
