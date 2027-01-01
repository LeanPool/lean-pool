/-
Copyright (c) 2026 Florent Tariolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florent Tariolle
-/
/- Modified for Lean Pool. Imports, proofs and formatting adapted to the pinned toolchain. -/

module

public import LeanPool.SevenCosines.Witness

/-! # Algebraic identities characterizing the golden ratio -/

@[expose] public section

namespace Sept
noncomputable section

/-- The intercept criterion for an affine line with seven rational-angle cosine points. -/
def Special (a b : ℝ) :=
  ({2 *|a|, 2 *|a / b|} : Set ℝ) = {1, phi} ∨
  ({2 *|a|, 2 *|a / b|} : Set ℝ) = {1, phi⁻¹}

/-- Seven distinct cosine points on the intercept line, with exactly one on the square boundary. -/
def Frame (p q : ℝ) :=
  ∃ x y : Fin 7 → ℝ, Function.Injective x ∧ Function.Injective y ∧
    (∀ i, x i ∈ C ∧ y i ∈ C ∧ q * x i + p * y i = p * q / 2) ∧
    ((|x 0| = 1 ∧ |y 0| ≠ 1) ∨ (|y 0| = 1 ∧ |x 0| ≠ 1)) ∧
    ∀ i, i ≠ 0 → |x i| ≠ 1 ∧ |y i| ≠ 1

theorem c_inj (v : Fin 7 → ℤ) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 30)
    (hi : ∀ i j, v i = v j → i = j) : Function.Injective (c ∘ v) := by
  intro i j h
  change c (v i) = c (v j) at h
  rcases lt_trichotomy (v i) (v j) with H|H|H
  · exact False.elim ((c_strict (hv i).1 (hv j).2 H).ne h.symm)
  · exact hi i j H
  · exact False.elim ((c_strict (hv j).1 (hv i).2 H).ne h)

theorem c_inner {i : ℤ} (hi : 0 < i ∧ i < 30) : |c i| ≠ 1 := by
  apply ne_of_lt
  apply abs_lt.mpr
  rw [← c30, ← c0]
  exact ⟨c_strict hi.1.le le_rfl hi.2, c_strict le_rfl hi.2.le hi.1⟩

theorem model (e : Bool) : Frame 1 (-slope e) := by
  refine ⟨c ∘ ix e, c ∘ iy e, c_inj _ (by cases e <;> decide) (by cases e <;> decide),
    c_inj _ (by cases e <;> decide) (by cases e <;> decide),
    fun i ↦ ⟨c_mem _, c_mem _, ?_⟩, Or.inl ⟨?_, c_inner (by cases e <;> decide)⟩, ?_⟩
  · simp only [Function.comp_apply, model_eq]
    ring
  · cases e <;> simp [ix, c0]
  · have H : ∀ i : Fin 7, i ≠ 0 → (0 < ix e i ∧ ix e i < 30) ∧
        (0 < iy e i ∧ iy e i < 30) := by cases e <;> decide
    exact fun i hi ↦ ⟨c_inner (H i hi).1, c_inner (H i hi).2⟩

theorem neg_mem {x : ℝ} (h : x ∈ C) : -x ∈ C := by
  obtain ⟨q, rfl⟩ := h
  refine ⟨q + 1 / 2, ?_⟩
  push_cast
  rw [show 2 * Real.pi * (q + 1 / 2 : ℝ) = 2 * Real.pi * q + Real.pi by ring, Real.cos_add_pi]

variable {p q p' q' : ℝ}
theorem Frame.swap (h : Frame p q) : Frame q p := by
  obtain ⟨x, y, hx, hy, hxy, h0, h1⟩ := h
  refine ⟨y, x, hy, hx, fun i ↦ ⟨(hxy i).2.1, (hxy i).1, ?_⟩, h0.symm,
    fun i hi ↦ (h1 i hi).symm⟩
  rw [add_comm, (hxy i).2.2, mul_comm p q]

theorem Frame.neg (h : Frame p q) : Frame (-p) q := by
  obtain ⟨x, y, hx, hy, hxy, h0, h1⟩ := h
  refine ⟨fun i ↦ -x i, y, fun i j he ↦ hx (neg_injective he), hy,
    fun i ↦ ⟨neg_mem (hxy i).1, (hxy i).2.1, ?_⟩, by simpa using h0,
    fun i hi ↦ by simpa using h1 i hi⟩
  linear_combination -(hxy i).2.2

theorem Frame.congr (h : Frame p q) (hp : |p'| = |p|) (hq : |q'| = |q|) :
    Frame p' q' := by
  rcases abs_eq_abs.mp hp with rfl | rfl <;> rcases abs_eq_abs.mp hq with rfl | rfl
  · exact h
  · exact h.swap.neg.swap
  · exact h.neg
  · exact h.neg.swap.neg.swap

theorem special_frame {a b : ℝ} (h : Special a b) : Frame (-2 * (a / b)) (2 * a) := by
  have P (e : Bool) (hh : ({2 *|a|, 2 *|a / b|} : Set ℝ) = {1, |(-slope e)|}) :
      Frame (-2 * (a / b)) (2 * a) := by
    have H := Set.ext_iff.mp hh
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at H
    have h1 := (H 1).mpr (Or.inl rfl)
    have h2 := (H |(-slope e)|).mpr (Or.inr rfl)
    have h3 := (H (2 *|a|)).mp (Or.inl rfl)
    have h4 := (H (2 *|a / b|)).mp (Or.inr rfl)
    have h5 : (2 *|a / b| = 1 ∧ 2 *|a| = |(-slope e)|) ∨
        (2 *|a| = 1 ∧ 2 *|a / b| = |(-slope e)|) := by grind
    rcases h5 with h5|h5
    · apply (model e).congr <;> simp only [abs_mul, abs_neg, abs_one,
      abs_of_pos (show (0 : ℝ) < 2 by norm_num)] at * <;> first | exact h5.1 | exact h5.2
    · apply (model e).swap.congr <;> simp only [abs_mul, abs_neg, abs_one,
      abs_of_pos (show (0 : ℝ) < 2 by norm_num)] at * <;> first | exact h5.1 | exact h5.2
  have hp := lt_trans (show (0 : ℝ) < 1 by norm_num) phi_gt
  rcases h with h | h
  · apply P false
    simpa [slope, abs_of_pos hp] using h
  · apply P true
    simpa [slope, abs_of_pos hp] using h

theorem witnesses {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (h : Special a b) :
    ∃ x : Fin 7 → ℝ, Function.Injective x ∧ (∀ i, x i ∈ solutions a b) ∧
      ((|x 0| = 1 ∧ |a + b * x 0| ≠ 1) ∨ (|a + b * x 0| = 1 ∧ |x 0| ≠ 1)) ∧
      ∀ i, i ≠ 0 → |x i| ≠ 1 ∧ |a + b * x i| ≠ 1 := by
  obtain ⟨x, y, hx, -, hxy, h0, h1⟩ := special_frame h
  have H (i) : a + b * x i = y i := by
    have he := (hxy i).2.2
    field_simp at he
    linear_combination he
  exact ⟨x, hx, fun i ↦ ⟨(hxy i).1, H i ▸ (hxy i).2.1⟩, by simpa only [H] using h0,
    fun i hi ↦ by simpa only [H] using h1 i hi⟩

theorem special_lower {a b : ℝ} (hab : a * b ≠ 0) (h : Special a b) :
    7 ≤ (solutions a b).encard := by
  obtain ⟨x, hx, hxy, -⟩ := witnesses (left_ne_zero_of_mul hab) (right_ne_zero_of_mul hab) h
  have HH := Set.encard_le_encard_of_injOn (s := Set.univ) (t := solutions a b)
    (f := x) (fun i _ ↦ hxy i) hx.injOn
  simpa [Set.encard_univ, ENat.card_eq_coe_fintype_card] using HH

end
end Sept
