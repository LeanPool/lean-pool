/-
Copyright (c) 2026 Eric Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Li
-/
/- Modified for Lean Pool. Imports, proofs and formatting adapted to the pinned toolchain. -/

module

public import LeanPool.RationalSlopeExponents.SharpExamples

/-!
# A total-degree upper estimate

Splitting off the constant term in one variable gives the Pascal
recursion for the cost. This counts the number of terms in a simplex
instead of its enclosing box. It proves the absolute sharp order of
the infimal deficit at complexity one, with the number of slopes
unbounded.
-/

@[expose] public section

open Finset
noncomputable section
namespace Slopes.Pascal
open Slopes.Total Slopes.Dilation Slopes.Strips

variable {R : List ℚ} {s r : ℚ} {k d D h : ℕ}

open Classical in
/-- An evaluation cost bound based on the binomial coefficient counting monomials. -/
def budget (k d h : ℕ) := (k + d).choose d * (7 * (h + 1) + 6) - 4

open Classical in
lemma budget_rec (k d h : ℕ) :
    budget (k + 1) (d + 1) h = budget k (d + 1) h + (1 + budget (k + 1) d h) + 3 := by
  unfold budget
  have hu : 4 ≤ (k + 1 + d).choose d * (7 * (h + 1) + 6) := by
    have hh := Nat.choose_pos (show d ≤ k + 1 + d by omega)
    nlinarith
  have hv : 4 ≤ (k + (d + 1)).choose (d + 1) * (7 * (h + 1) + 6) := by
    have hh := Nat.choose_pos (show d + 1 ≤ k + (d + 1) by omega)
    nlinarith
  rw [show k + 1 + (d + 1) = (k + 1 + d).succ by omega, Nat.choose_succ_succ, add_mul]
  rw [show k + (d + 1) = k + 1 + d by omega] at hv ⊢
  have eqn (x y : ℕ) (hx : 4 ≤ x) (hy : 4 ≤ y) :
      x + y - 4 = y - 4 + (1 + (x - 4)) + 3 := by omega
  exact eqn _ _ hu hv

open Classical in
lemma degree_zero (hx : Eval R 0 h s) : Eval [] 0 h s := by
  induction R generalizing s with
  | nil => exact hx
  | cons r R ih =>
    rw [Eval] at hx
    obtain ⟨t, a, ht, ha, rfl⟩ := hx
    have hh : t = 0 ∨ t = 1 := by omega
    rcases hh with rfl | rfl
    · simpa using eval_integer [] 0 h (a := 0) (by simp)
    · simpa using ih (ha 0 (by decide))

open Classical in
lemma split_eval (hx : Eval (r :: R) (d + 1) h s) :
    ∃ x y, Eval R (d + 1) h x ∧ Eval (r :: R) d h y ∧ s = x + r * y := by
  rw [Eval] at hx
  obtain ⟨t, a, ht, ha, rfl⟩ := hx
  cases t with
  | zero =>
    refine ⟨0, 0, ?_, ?_, by simp⟩
    · simpa using eval_integer R (d + 1) h (a := 0) (by simp)
    · simpa using eval_integer (r :: R) d h (a := 0) (by simp)
  | succ t =>
    refine ⟨a 0, ∑ i ∈ range t, r ^ i * a (i + 1), by simpa using ha 0 (by omega), ?_, ?_⟩
    · rw [Eval]
      refine ⟨t, fun i ↦ a (i + 1), by omega, ?_, rfl⟩
      intro i hi
      simpa using ha (i + 1) (by omega)
    · rw [sum_range_succ', mul_sum, add_comm]
      simp only [pow_succ', mul_assoc, pow_zero, one_mul]

open Classical in
theorem eval (hx : Eval R d h s) : Bound R s (budget R.length d h) := by
  induction R generalizing d s with
  | nil =>
    rw [Eval] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    intro A hA K hk h1 _
    simpa [budget] using integer hA hk h1 ha
  | cons r R ih =>
    induction d generalizing s with
    | zero =>
      have he := degree_zero hx
      rw [Eval] at he
      obtain ⟨a, ha, rfl⟩ := he
      intro A hA K hk h1 _
      simpa [budget] using integer hA hk h1 ha
    | succ d hs =>
      obtain ⟨x, y, hxx, hy, rfl⟩ := split_eval hx
      intro A hA K hk h1 hg
      have hu := ih hxx A hA K hk h1 (fun t ht ↦ hg t (List.mem_cons_of_mem r ht))
      have hv := hs hy A hA K hk h1 hg
      rw [List.length_cons, budget_rec]
      apply Dilation.add hA hk h1 hu
      exact mult hA hk (by simpa using hg r (by simp)) hv

open Classical in
theorem ratio (hc : Ratio R s D) : Bound R s (2 * budget R.length D D) := by
  obtain ⟨x, y, hx, hy, hn, rfl⟩ := hc
  intro A hA K hk h1 hs
  rw [two_mul]
  exact quotient hA hk hn (eval hx A hA K hk h1 hs) (eval hy A hA K hk h1 hs)

open Classical in
theorem gap (hc : Ratio R s D) :
    1 / (28 * (budget R.length D D : ℝ) + 8) ≤ 2 - SD R s := by
  have h := scalar_upper (ratio hc)
  push_cast at h
  rw [le_sub_comm]
  convert h using 1
  congr 3
  ring

open Classical in
theorem deficit_lower (k : ℕ) (hD : 0 < D) :
    1 / (28 * (budget k D D : ℝ) + 8) ≤ sInf (deficits k D) := by
  have hne : (deficits k D).Nonempty := by
    by_cases hk : k = 0
    · subst k
      exact ⟨_, [], _, dyadic hD, rfl⟩
    obtain ⟨z, hz⟩ := power_nonempty (show 0 < k by omega) hD
    exact ⟨z, power_subset k D hz⟩
  apply le_csInf hne
  rintro z ⟨R, s, hr, rfl⟩
  rw [← hr.length]
  exact gap hr.complexity.2.1

open Classical in
/-- The infimum ranges over *all* configurations of the indicated
complexity and cardinality. -/
theorem affine_extremal (k : ℕ) :
    1 / (560 * ((k : ℝ) + 1)) ≤ sInf (deficits k 1) ∧
      sInf (deficits k 1) ≤ 2 / ((k : ℝ) + 1) := by
  constructor
  · apply le_trans _ (deficit_lower k (show 0 < 1 by decide))
    apply one_div_le_one_div_of_le (by positivity)
    have he : budget k 1 1 = 20 * k + 16 := by
      unfold budget
      rw [Nat.choose_one_right]
      omega
    rw [he]
    push_cast
    linarith
  · by_cases hk : k = 0
    · subst k
      have h := sharp_zero (D := 1) (by decide)
      norm_num at h ⊢
      linarith
    simpa using sharp_pos (show 0 < k by omega) (D := 1) (by decide)

end Slopes.Pascal
