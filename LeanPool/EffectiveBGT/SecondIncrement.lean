/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.SecondScales

/-! A small relative increment of orbit sizes gives a common reference
vector for both alphabets. No restriction on point stabilizers is needed. -/

@[expose] public noncomputable section
namespace BGT.Root
open Matrix Walks Finset Equiv Spectral Local Gap
open scoped Pointwise


variable {B d U : ℕ}

theorem incremental (f : ℕ → ℕ) (fp : 0 < f 0) (mono : Monotone f)
    (bp : 0 < B) (dp : 0 < d) (cap : f (B * (4 * d)) ≤ 2 ^ B * f 0) :
    ∃ i < B * (4 * d), 2 * d * (f (i + 1) - f i) ≤ f i := by
  let D := 4 * d
  have pos : 0 < D := by unfold D; omega
  obtain ⟨j, hj, b⟩ := ratio_from (c := 2) (fun j => f (j * D)) bp (by
    simp only [zero_mul]; exact cap)
  let a := j * D
  have p := fp.trans_le (mono (Nat.zero_le a))
  have top : f (a + D) ≤ 2 * f a := by
    unfold a
    rwa [Nat.succ_mul] at b
  obtain ⟨i, hi, e⟩ := small_increment (n := D) (c := 2 * f a) (fun i => D * f (a + i))
    (by simpa using Nat.mul_pos pos p) (Nat.mul_le_mul_left _ top)
  refine ⟨a + i, (Nat.add_lt_add_left hi a).trans_le ?_,?_⟩
  · have q := Nat.mul_le_mul_right D hj
    rwa [Nat.succ_mul] at q
  have w := mono (Nat.le_add_right a i)
  rw [← Nat.add_assoc] at e
  have t : D * (f (a + i + 1) - f (a + i)) ≤ 2 * f (a + i) := by
    rw [Nat.mul_sub]
    omega
  rw [show D = 2 * (2 * d) by unfold D; omega, mul_assoc] at t
  exact Nat.le_of_mul_le_mul_left t (by decide)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {E Z : Finset ι} {p : Perm ι}

/-- The real indicator of the finite set of exceptional coordinates. -/
def flag (E : Finset ι) (x : ι) : ℝ := if x ∈ E then 1 else 0

theorem flag_sum (E : Finset ι) : ∑ x, flag E x = E.card := by
  simp only [flag, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_one]

theorem flag_size (E : Finset ι) : len (flag E) ^ 2 = E.card := by
  have e (x) : (flag E x) ^ 2 = flag E x := by unfold flag; split <;> norm_num
  rw [len_sq, normSq]
  simp_rw [e, flag_sum]

theorem flag_pos (ne : E.Nonempty) : 0 < len (flag E) := by
  have p : 0 < len (flag E) ^ 2 := (flag_size E).symm ▸ (Nat.cast_pos.mpr (card_pos.mpr ne))
  exact lt_of_le_of_ne (len_nn _) (fun e => by rw [← e] at p; norm_num at p)

theorem flag_move (u : Size U) (ne : E.Nonempty)
    (size : 2 * U ^ 3420 * (Z \ E).card ≤ E.card)
    (go : ∀ x ∈ E, p x ∈ Z) (back : ∀ x ∈ E, p⁻¹ x ∈ Z) :
    len (jump (direction (flag E)) p) ≤ ρ U ^ 1710 := by
  apply jump_direction (flag_pos ne) (pow_nonneg u.rp.le _)
  rw [flag_size, jump_square]
  have bd (x : ι) :
      (flag E (p x) - flag E x) ^ 2 ≤ flag (Z \ E) (p x) + flag (Z \ E) x := by
    by_cases a : x ∈ E
    · by_cases b : p x ∈ E <;> simp [flag, a, b, go x a]
    by_cases b : p x ∈ E
    · have h := back _ b
      change p.symm (p x) ∈ Z at h
      rw [Equiv.symm_apply_apply] at h
      simp [flag, a, b, h]
    unfold flag
    rw [ite_eq_right a, ite_eq_right b]
    split_ifs <;> norm_num
  apply (sum_le_sum (s := univ) (fun x _ => bd x)).trans
  rw [sum_add_distrib, Equiv.sum_comp p (flag (Z \ E)), flag_sum, ρ, ← pow_mul,
    show 1710 * 2 = 3420 by decide, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos u.up _)]
  rw [← two_mul, mul_right_comm]
  exact_mod_cast size

end BGT.Root
