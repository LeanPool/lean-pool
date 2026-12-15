/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.WalkEscape

/-! Producing an almost harmonic cocycle in a permutation window. -/

@[expose] public noncomputable section
namespace BGT.Walks
open Finset Matrix Spectral
open scoped Pointwise

variable {G ι : Type} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
variable {P : Law G} {r : ℕ} {A δ : ℝ}

theorem energy_decay (E D : ℕ → ℝ) (en : ∀ i, 0 ≤ E i)
    (start : E 0 ≤ 4) (drop : ∀ i < r, E (i + 1) + D i ^ 2 ≤ E i)
    (dp : 0 ≤ δ) {c : ℝ} (cp : 0 ≤ c) (lower : 1 ≤ c * E r)
    (beats : c * 4 < Real.exp ((r : ℝ) * δ ^ 2)) :
    ∃ i < r, E i > 0 ∧ D i ≤ Real.sqrt (E i) * δ := by
  by_contra! h
  have ep : 0 < E r := pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one lower) cp
  have pos (i : ℕ) (hi : i ≤ r) : 0 < E i := by
    induction hi using Nat.decreasingInduction with
    | self => exact ep
    | of_succ k hk ih => linarith only [ih, drop k hk, sq_nonneg (D k)]
  have it (i : ℕ) (hi : i ≤ r) : E i ≤ 4 * Real.exp (-(i : ℝ) * δ ^ 2) := by
    induction i with
    | zero => simpa
    | succ i ih =>
      have lt : i < r := hi
      have g := h i lt (pos i lt.le)
      have a := pow_le_pow_left₀ (by positivity) g.le 2
      rw [mul_pow, Real.sq_sqrt (en i)] at a
      rw [Nat.cast_succ, show - ((i : ℝ) + 1) * δ ^ 2 = -(i : ℝ) * δ ^ 2 + -(δ ^ 2) by ring,
          Real.exp_add,
        ← mul_assoc]
      calc
        _ ≤ E i * (-(δ ^ 2) + 1) := by linarith only [a, drop i lt]
        _ ≤ E i * Real.exp (-(δ ^ 2)) :=
          mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (en _)
        _ ≤ _ := mul_le_mul_of_nonneg_right (ih lt.le) (Real.exp_pos _).le
  have bad := lower.trans (mul_le_mul_of_nonneg_left (it r le_rfl) cp)
  rw [← mul_assoc, neg_mul, Real.exp_neg, ← div_eq_mul_inv, one_le_div (Real.exp_pos _)] at bad
  exact beats.not_ge bad

namespace Window
variable (W : Window P ι r)

theorem normalized_exists (ctrl : P.Controls A) (ap : 0 ≤ A) (sym : P.Symm)
    (inf : Infinite (Subgroup.closure (P.dom : Set G))) (dp : 0 ≤ δ)
    (beats : (Fintype.card ι : ℝ) * ((2 * r + 1 : ℕ) : ℝ) ^ 2 * A * 4 <
      Real.exp ((r : ℝ) * δ ^ 2)) :
    ∃ f, W.Supported r f ∧ W.en f = 1 ∧ len (W.drift f) ≤ δ := by
  obtain ⟨s, m⟩ := W.iter_spec r le_rfl
  obtain ⟨i, hi, ep, d⟩ := energy_decay (fun i => W.en (W.iterate i))
    (fun i => len (W.drift (W.iterate i))) (fun _ => W.en_nonneg _) W.en_seed
    (fun i hi => W.iter_drop sym _ hi.le) dp (by positivity)
    (W.en_lower ctrl ap inf s m) beats
  obtain ⟨b, c⟩ := W.normalized ep
  refine ⟨_,?_, b,?_⟩
  · intro j hj
    exact W.larger (W.iter_spec i hi.le).1 hi.le j
      (fun he => hj (by simp [he]))
  rw [c, inv_mul_le_iff₀ (Real.sqrt_pos.mpr ep)]
  exact d

include W in
theorem orbit_of_window (ctrl : P.Controls A) (ap : 1 ≤ A) (sym : P.Symm)
    (inf : Infinite (Subgroup.closure (P.dom : Set G))) (dp : 0 ≤ δ)
    (beats : (Fintype.card ι : ℝ) * ((2 * r + 1 : ℕ) : ℝ) ^ 2 * A * 4 <
      Real.exp ((r : ℝ) * δ ^ 2)) {N : ℕ} (np : 0 < N) (nr : N ≤ r) :
    Nonempty (Orbit P ι N A δ) := by
  obtain ⟨f, supp, en, dr⟩ := W.normalized_exists ctrl (by linarith) sym inf dp beats
  refine ⟨⟨W.act, W.jump f, np, W.unit, W.inv,?_,?_,?_, en, dr⟩⟩
  · rw [Moves.jump, W.on_center supp, sub_self]
  · intro x hx y hy
    exact W.jump_mul supp (pow_subset_pow_right W.unit (by omega) hx)
      (pow_subset_pow_right W.unit (by omega) hy)
  · intro x hx
    apply le_of_sq_le_sq _ (by linarith)
    have h := ctrl (fun x => len (W.jump f x) ^ 2) (fun _ _ => sq_nonneg _) x hx
    change len (W.jump f x) ^ 2 ≤ A * W.en f at h
    rw [en, mul_one] at h
    exact h.trans (by nlinarith)

end Window
end BGT.Walks
