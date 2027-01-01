/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.ShortBinaryCodes.Restrict
import all LeanPool.ShortBinaryCodes.PairFamily
import all LeanPool.ShortBinaryCodes.Universal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The strict lower endpoint for the projective spectrum

The first and second moments determine the sum of F² + tF under projectivity.
A word of the smallest allowed weight makes a strictly positive contribution.
-/

@[expose] public section

namespace LeanPool.ShortBinaryCodes.General.Pairs
open Finset
noncomputable section
variable {n : ℕ}

open scoped Classical in
private lemma means (C : Space n) (d : distinct C) [Fintype C] :
    (∑ x : C, F C x) = 0 ∧
      (∑ x : C, (F C x) ^ 2) = (Fintype.card C : ℤ) * n := by
  let : Fintype (Label C) := Fintype.ofInjective (fun l : Label C => (l : C → ZMod 2))
    DFunLike.coe_injective
  have free (i : Fin n) : col C i ≠ 0 := by
    obtain ⟨x, hx⟩ := d.1 i
    exact fun e => hx (DFunLike.congr_fun e x)
  have empty : count C 0 = 0 := by
    unfold count
    apply sum_eq_zero
    intro i _
    apply sum_eq_zero
    intro j _
    split
    next h =>
      have eq : i = j := d.2 i j (fun x =>
        (by decide : ∀ a b : ZMod 2, a + b = 0 → a = b) _ _ (DFunLike.congr_fun h.2 x))
      exact (h.1.ne eq).elim
    rfl
  constructor
  · change (∑ x : C, ∑ i, sign (col C i x)) = 0
    rw [sum_comm]
    exact sum_eq_zero fun i _ => by rw [char, ite_eq_right (free i)]
  · have av := transform C 0
    simp only [AddMonoidHom.zero_apply, sign, ite_true, mul_one, empty, mul_zero] at av
    simp_rw [square C]
    rw [sum_add_distrib, ← mul_sum, av, sum_const, card_univ, nsmul_eq_mul]
    ring

open scoped Classical in
theorem first_rank (u t n : ℕ) (hu : 3 ≤ u) (ht : t = 2 ^ u) (hn : n = t * (t - 1))
    (C : Space n) (h : profile t n C) (d : distinct C) (all : allThree t n C) :
    2 * u < Module.finrank (ZMod 2) C := by
  obtain ⟨lo, size, ev, en⟩ := data u t n hu ht hn
  have p : t < n := by
    rw [hn]
    simpa using Nat.mul_lt_mul_of_pos_left (by omega : 1 < t - 1) (by omega : 0 < t)
  have av : (n : ℤ) ^ 2 + t * n <
      ∑ x : C, ((F C x) ^ 2 + (t : ℤ) * F C x) := by
    let base (x : C) := if x = 0 then (n : ℤ) ^ 2 + t * n else 0
    rw [show (n : ℤ) ^ 2 + t * n = ∑ x : C, base x by simp [base]]
    apply sum_lt_sum
    · intro x _
      by_cases z : x = 0
      · subst x
        simp [base, F, sign]
      simp only [base, ite_eq_right z, F_eq]
      have e := (three size ev en).mp (h x z)
      rw [sq_eq_sq_iff_eq_or_eq_neg] at e
      rcases e with a | a | a <;> rw [a] <;> nlinarith [sq_nonneg (t : ℤ)]
    · obtain ⟨x, hx⟩ := all.1
      have ne : x ≠ 0 := by
        rintro rfl
        simp [wt] at hx
        omega
      have e : F C x = t := by rw [F_eq, hx]; omega
      refine ⟨x, mem_univ _, ?_⟩
      simp only [base, ite_eq_right ne, e]
      have tt := mul_pos (by omega : (0 : ℤ) < t) (by omega : (0 : ℤ) < t)
      linarith
  obtain ⟨s1, s2⟩ := means C d
  rw [sum_add_distrib, ← mul_sum, s1, s2, mul_zero, add_zero,
    Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card] at av
  have ne : n + t < 2 ^ Module.finrank (ZMod 2) C := by
    rw [sq, ← add_mul] at av
    exact_mod_cast (lt_of_mul_lt_mul_right av (by omega : (0 : ℤ) ≤ n))
  have identity : n + t = 2 ^ (2 * u) := by
    rw [hn, Nat.mul_sub, Nat.mul_one, Nat.sub_add_cancel (by
      simpa using Nat.mul_le_mul_left t (show 1 ≤ t by omega)), ht, ← sq, ← pow_mul, Nat.mul_comm u]
  rw [identity] at ne
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp ne

end
end LeanPool.ShortBinaryCodes.General.Pairs
