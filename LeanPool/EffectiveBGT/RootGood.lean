/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.RootSampling

/-! Half the tuples have few exceptional coordinates, even when the
universe is exponentially larger than the sampling population. -/

@[expose] public noncomputable section
namespace BGT.Root
open Walks Finset Real

variable {J ι : Type} [Fintype J] [Nonempty J] [Fintype ι] {n B y : ℕ}

theorem markov_half (f : J → ℝ) (nn : ∀ j, 0 ≤ f j) {c : ℝ} (cp : 0 < c)
    (b : (uniform J).avg f ≤ c / 2) :
    Fintype.card J ≤ 2 * (univ.filter (fun j => f j ≤ c)).card := by
  let S := univ.filter fun j => ¬f j ≤ c
  have p := sum_le_sum (s := S) (f := fun _ => c) (g := f)
    (fun _ hx => (lt_of_not_ge (mem_filter.mp hx).2).le)
  rw [sum_const, nsmul_eq_mul] at p
  have q := p.trans (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun j _ _ => nn j))
  rw [uniform_avg, inv_mul_le_iff₀ (by positivity)] at b
  have a : (2 : ℝ) * S.card ≤ Fintype.card J := by
    apply le_of_mul_le_mul_right _ cp
    linarith only [q, b]
  have z : 2 * S.card ≤ Fintype.card J := by exact_mod_cast a
  have d := card_filter_add_card_filter_not (s := univ) (fun j => f j ≤ c)
  rw [card_univ] at d
  change _ + S.card = _ at d
  omega

/-- The sample count used in the concentration bound. -/
def samples (B y : ℕ) := 16 * B * y ^ 2

theorem samples_pos (bp : 2 ≤ B) (yp : 0 < y) : 0 < samples B y := by
  have : 0 < B := by omega
  unfold samples
  positivity

theorem tail_room (bp : 2 ≤ B) (yp : 0 < y) (yb : y ≤ 2 ^ B)
    {d k : ℕ} (size : d ≤ 2 ^ B * k) :
    (d : ℝ) * (2 * exp (-(samples B y : ℝ) * ρ y ^ 2 / 4)) ≤ (k : ℝ) * ρ y ^ 2 / 2 := by
  have yp' : 0 < (y : ℝ) := Nat.cast_pos.mpr yp
  have e : -(samples B y : ℝ) * ρ y ^ 2 / 4 = -((4 * B : ℕ) : ℝ) := by
    simp only [samples, ρ, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    field_simp
    ring
  have a : (2 : ℝ) ^ (4 * B) ≤ exp ((4 * B : ℕ) : ℝ) := by
    simpa only [← exp_natCast_mul, mul_one] using
      pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2)
        (show (2 : ℝ) ≤ exp 1 by linarith only [add_one_le_exp (1 : ℝ)]) (4 * B)
  have b : d * (4 * y ^ 2) ≤ k * 2 ^ (4 * B) := by
    calc
      _ ≤ (2 ^ B * k) * (2 ^ B * (2 ^ B) ^ 2) := Nat.mul_le_mul size
        (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) bp) (Nat.pow_le_pow_left yb 2))
      _ = _ := by rw [show 4 * B = B * 4 by omega, pow_mul]; ring
  have z : (d : ℝ) * (4 * (y : ℝ) ^ 2) ≤ (k : ℝ) * exp ((4 * B : ℕ) : ℝ) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left a (Nat.cast_nonneg k))
    exact_mod_cast b
  rw [e, exp_neg, ρ, inv_pow]
  field_simp
  linarith only [z]

/-- The coordinates where the centered sample sum exceeds the tolerance. -/
def bad (f : J → ι → ℝ) (y : ℕ) (w : Fin n → J) : Finset ι :=
  univ.filter fun z => (n : ℝ) * ρ y < |centered (fun j => f j z) w|

/-- The sample words whose exceptional coordinate set satisfies the cardinality bound. -/
def good (f : J → ι → ℝ) (B y : ℕ) : Finset (Fin (samples B y) → J) :=
  univ.filter fun w => ((bad f y w).card : ℝ) ≤ (Fintype.card J : ℝ) * ρ y ^ 2

theorem half_good (f : J → ι → ℝ) (bd : ∀ j z, 0 ≤ f j z ∧ f j z ≤ 1)
    (bp : 2 ≤ B) (yp : 0 < y) (yb : y ≤ 2 ^ B) (size : Fintype.card ι ≤ 2 ^ B * Fintype.card J) :
    Fintype.card J ^ samples B y ≤ 2 * (good f B y).card := by
  have ep : 0 < ρ y := inv_pos.mpr (Nat.cast_pos.mpr yp)
  have e1 : ρ y ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast yp : (1 : ℝ) ≤ y)
  let n := samples B y
  let W := Fin n → J
  have b : (uniform W).avg (fun w => ((bad f y w).card : ℝ)) ≤
      (Fintype.card J : ℝ) * ρ y ^ 2 / 2 := by
    simp only [bad, ← sum_boole, Law.sum]
    refine le_trans (sum_le_sum (s := univ) fun z _ =>
      sample_two_sided (fun j => f j z) n (fun j => bd j z) ep e1) ?_
    rw [sum_const, card_univ, nsmul_eq_mul]
    exact tail_room bp yp yb size
  have q := markov_half _ (fun w => Nat.cast_nonneg _) (by positivity) b
  rw [show Fintype.card W = Fintype.card J ^ samples B y by
    unfold W; rw [Fintype.card_fun, Fintype.card_fin]] at q
  exact q

theorem bad_bound {f : J → ι → ℝ} {w : Fin n → J} {z : ι} (hz : z ∉ bad f y w) :
    |(∑ i, f (w i) z) - n * (uniform J).meanVec f z| ≤ (n : ℝ) * ρ y := by
  have p : |centered (fun j => f j z) w| ≤ (n : ℝ) * ρ y :=
    le_of_not_gt (fun e => hz (mem_filter.mpr ⟨mem_univ _, e⟩))
  simpa only [centered, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Law.meanVec] using p

end BGT.Root
