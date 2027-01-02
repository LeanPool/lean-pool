/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.QuarticKernel

/-!
# Plane sections for a quadratic form with a repeated eigenvalue
-/

@[expose] public section

noncomputable section
namespace Conic
open Finset MvPolynomial
open Niven (Q)

/-- The `i`-th coordinate vector of real three-space. -/
def basis (i : Fin 3) : Vec := fun j => if i = j then 1 else 0
theorem basis_ne (i : Fin 3) : basis i ≠ 0 := by
  intro h; have := congrFun h i; simp [basis] at this

theorem basis_value (z : Vec) (i : Fin 3) :
    eval z (lin (basis i)) = z i := by
  fin_cases i <;> simp [lin, basis]

theorem latitude {p : Form} (i : Fin 3) (a : ℝ)
    (h : ∀ z, unit z → (eval z p = 0 ↔ z i ^ 2 = a)) : Sections (surface p) := by
  have hs : (signs a).Finite := by
    rcases lt_trichotomy a 0 with ha|rfl|ha
    · have he : signs a = ∅ := by
        ext t; simp only [signs, Set.mem_ofPred_eq, Set.notMem_empty, iff_false]; nlinarith
      rw [he]; exact Set.finite_empty
    · exact Set.finite_of_ncard_ne_zero (by rw [signs_zero]; decide)
    · exact Set.finite_of_ncard_ne_zero (by rw [signs_pos ha]; decide)
  apply levels (basis_ne i) hs
  intro z hz
  rw [basis_value]
  exact h z hz

theorem repeated {p : Form} (i : Fin 3) (a b : ℝ) (ab : a ≠ b)
    (h : ∀ z, unit z → eval z p = a * z i ^ 2 + b * (1 - z i ^ 2)) : Sections (surface p) := by
  apply latitude i (-b / (a - b))
  intro z hz
  rw [h z hz, eq_div_iff (sub_ne_zero.mpr ab)]
  constructor <;> intro he <;> linarith

theorem two_axes {p : Form} (i j k : Fin 3) (ij : i ≠ j) (d : ℝ)
    (h : ∀ z, eval z p = 0 ↔ z i ^ 2 = d * z j ^ 2)
    (hs : ∀ z, unit z → z i ^ 2 + z j ^ 2 + z k ^ 2 = 1) : Sections (surface p) := by
  rcases lt_or_ge d 0 with hd|hd
  · apply latitude k 1
    intro z hz
    rw [h]
    constructor
    · intro he
      have hy : z j = 0 := by
        by_contra hn
        nlinarith only [he, sq_nonneg (z i), mul_neg_of_neg_of_pos hd (sq_pos_of_ne_zero hn)]
      have hx := hs z hz
      rw [hy] at hx he
      nlinarith
    · intro he
      have hx : z i ^ 2 = 0 := by nlinarith [hs z hz, sq_nonneg (z j)]
      have hy : z j ^ 2 = 0 := by linarith [hs z hz]
      rw [hx, hy, mul_zero]
  let w := fun a : ℝ => fun l => basis i l - a * basis j l
  have nw (a) : w a ≠ 0 := by
    intro eq; have := congrFun eq i; simp [w, basis, ij.symm] at this
  have val (a) (z : Vec) : eval z (lin (w a)) = z i - a * z j := by
    rw [←basis_value z i, ←basis_value z j, lin_eval, lin_eval, lin_eval]
    unfold w; ring
  refine ⟨{(w (√d), 0), (w (-√d), 0)}, by simp, ?_, ?_⟩
  · intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl|rfl <;> exact nw _
  · intro z
    have eq : z i ^ 2 = d * z j ^ 2 ↔ z i=√d * z j ∨ z i= -(√d * z j) := by
      rw [←sq_eq_sq_iff_eq_or_eq_neg, mul_pow, Real.sq_sqrt hd]
    simp only [surface, h, Set.mem_ofPred_eq, eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      exists_eq_or_imp, val, sub_eq_zero, ↓existsAndEq, neg_mul, sub_neg_eq_add, true_and,
      and_congr_right_iff]
    intro _
    exact or_congr Iff.rfl (by constructor <;> intro hx <;> linarith)

theorem diagonal_sections {a b c : ℝ} (hn : Q a b c ≠ 0)
    (bad : ¬Simple a b c) : Sections (surface (Q a b c)) := by
  have h (z : Vec) : eval z (Q a b c) = a * z 0 ^ 2 + b * z 1 ^ 2 + c * z 2 ^ 2 := by simp [Q]
  by_cases ab : a = b
  · subst b
    by_cases ac : a = c
    · subst c
      have ha : a ≠ 0 := by intro he; simp [Q, he] at hn
      refine ⟨∅, Set.finite_empty, by simp, ?_⟩
      intro z
      simp only [surface, Set.mem_ofPred_eq, h, Set.notMem_empty, false_and, exists_false,
        and_false, iff_false]
      rintro ⟨hz, he⟩
      apply ha
      unfold unit at hz
      linear_combination he - a * hz
    apply repeated 2 c a (Ne.symm ac)
    intro z hz; rw [h]; unfold unit at hz; linear_combination a * hz
  by_cases ac : a = c
  · subst c
    apply repeated 1 b a (Ne.symm ab)
    intro z hz; rw [h]; unfold unit at hz; linear_combination a * hz
  by_cases bc : b = c
  · subst c
    apply repeated 0 a b ab
    intro z hz; rw [h]; unfold unit at hz; linear_combination b * hz
  by_cases ha : a = 0
  · subst a
    apply two_axes 1 2 0 (by decide) (-c / b)
    · intro z; rw [h, div_mul_eq_mul_div, eq_div_iff (Ne.symm ab)]
      constructor <;> intro hh <;> linarith
    · intro z hz; unfold unit at hz; linarith
  by_cases hb : b = 0
  · subst b
    apply two_axes 0 2 1 (by decide) (-c / a)
    · intro z; rw [h, div_mul_eq_mul_div, eq_div_iff ha]
      constructor <;> intro hh <;> linarith
    · intro z hz; unfold unit at hz; linarith
  have hc : c = 0 := by by_contra h; exact bad ⟨ha, hb, h, ab, ac, bc⟩
  subst c
  apply two_axes 0 1 2 (by decide) (-b / a)
  · intro z; rw [h, div_mul_eq_mul_div, eq_div_iff ha]
    constructor <;> intro hh <;> linarith
  · exact fun z hz => hz
end Conic
end
