/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Combine.Exposure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Centered prime marks tested against earlier prime residues -/

@[expose] public section
open Finset
open scoped BigOperators
noncomputable section
namespace Chowla.Combine
open Law Erase

variable {P H p : ℕ} {K t : ℝ} {σ : Type*}

theorem mark_of_modEq {x y p : ℕ} (h : x ≡ y [MOD p]) : mark p x = mark p y := by
  have he : p ∣ x ↔ p ∣ y := by
    rw [← Nat.modEq_zero_iff_dvd, ← Nat.modEq_zero_iff_dvd]
    exact ⟨h.symm.trans, h.trans⟩
  simp only [mark, he]

theorem mark_add_dvd {p r : ℕ} (h : p ∣ r) (x : ℕ) : mark p (x + r) = mark p x := by
  apply mark_of_modEq
  simpa using (Nat.modEq_zero_iff_dvd.mpr h).add_left x

private theorem mark_block_sum_le (hp : p ∈ primes P) (n H : ℕ) :
    ∑ v ∈ range (P * H), mark p (n + v) ≤ 2 * ((P * H : ℕ) : ℝ) := by
  obtain ⟨⟨hlo, hhi⟩, hp'⟩ := mem_primes.mp hp
  induction H with
  | zero => simp
  | succ H ih =>
    rw [Nat.mul_succ, sum_range_add, Nat.cast_add]
    have h : (∑ i ∈ range P, mark p (n + (P * H + i))) ≤ (p : ℝ) := by
      simp only [← Nat.add_assoc]
      rw [← sum_mark_comm hp'.pos (n + P * H)]
      exact sum_le_sum_of_subset_of_nonneg (range_mono hlo) fun i _ _ => mark_nonneg _ _
    linarith only [ih, h, show (p : ℝ) ≤ 2 * P by exact_mod_cast hhi.le]

theorem mark_block_le (hP : 0 < P) (hH : 0 < H) (hp : p ∈ primes P) (n : ℕ) :
    (𝔼 v : Fin (P * H), mark p (n + v.val)) ≤ 2 := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin,
    div_le_iff₀ (Nat.cast_pos.mpr (Nat.mul_pos hP hH) : (0 : ℝ) < (P * H : ℕ))]
  rw [Fin.sum_univ_eq_sum_range (fun v => mark p (n + v)) (P * H)]
  exact mark_block_sum_le hp n H

/-- One record specifies a test at each point in a row. The test for p may
read the prime marks for q strictly below p. -/
abbrev Test (P H : ℕ) := ℕ → Fin (P * H) → ℕ → ℝ

/-- Bounded tests invariant under shifts divisible by every earlier prime. -/
structure Earlier (P H : ℕ) (K : ℝ) (T : Test P H) : Prop where
  abs_le : ∀ p ∈ primes P, ∀ v z, |T p v z| ≤ K
  shift : ∀ p ∈ primes P, ∀ r, (∀ q ∈ primes P, q < p → q ∣ r) →
    ∀ v z, T p v (z + r) = T p v z

/-- Block average against the centered mark of a single prime. -/
def score (P H : ℕ) (T : Test P H) (p n : ℕ) : ℝ :=
  𝔼 v : Fin (P * H), (mark p (n + v.val) - 1) * T p v (n + v.val)

variable {T : Test P H}

theorem Earlier.score_bound (h : Earlier P H K T) (hP : 0 < P) (hH : 0 < H)
    (hK : 0 < K) (hp : p ∈ primes P) (n : ℕ) : |score P H T p n| ≤ 3 * K := by
  let : NeZero (P * H) := ⟨(Nat.mul_pos hP hH).ne'⟩
  refine (abs_expect_le _ _).trans ?_
  calc
    _ ≤ 𝔼 v : Fin (P * H), (mark p (n + v.val) + 1) * K := by
      refine expect_le_expect fun v _ => ?_
      rw [abs_mul]
      apply mul_le_mul _ (h.abs_le p hp v _) (abs_nonneg _) (add_nonneg (mark_nonneg _ _)
        zero_le_one)
      simpa only [abs_one, abs_of_nonneg (mark_nonneg _ _)] using abs_sub (mark p (n + v.val)) 1
    _ ≤ _ := by
      rw [← expect_mul, expect_add_distrib, expect_const univ_nonempty]
      exact mul_le_mul_of_nonneg_right (by linarith only [mark_block_le hP hH hp n]) hK.le

theorem Earlier.steps (h : Earlier P H K T) (hP : 0 < P) (hH : 0 < H) (hK : 0 < K) :
    Steps (primes P) (fun p n => score P H T p n / K) := by
  constructor
  · intro p hp n
    rw [abs_div, abs_of_pos hK, div_le_iff₀ hK]
    exact h.score_bound hP hH hK hp n
  · intro p hp r hr n
    unfold score
    congr 1
    refine expect_congr rfl fun v _ => ?_
    rw [Nat.add_right_comm n r, mark_add_dvd (hr p hp le_rfl),
      h.shift p hp r (fun q hq hlt => hr q hq hlt.le)]
  · intro p hp r hr hr' n
    have e (j : ℕ) : score P H T p (n + j * r) =
        𝔼 v : Fin (P * H), (mark p (n + v.val + j) - 1) * T p v (n + v.val) := by
      refine expect_congr rfl fun v _ => ?_
      rw [Nat.add_right_comm n (j * r), h.shift p hp (j * r)
        (fun q hq hlt => dvd_mul_of_dvd_right (hr q hq hlt) j)]
      have hj : j * r ≡ j [MOD p] := by simpa only [mul_one] using hr'.mul_left j
      rw [mark_of_modEq (hj.add_left (n + v.val))]
    simp only [e, ← sum_div, Fintype.expect_eq_sum_div_card]
    rw [sum_comm]
    simp only [← sum_mul, sum_sub_distrib, sum_mark_comm (mem_primes.mp hp).2.pos,
      sum_const, card_range, nsmul_eq_mul, mul_one, sub_self, zero_mul, mul_zero, zero_div]

theorem bdd_scores {T : σ → Test P H} (h : ∀ d, Earlier P H K (T d))
    (hP : 0 < P) (hH : 0 < H) (hK : 0 < K) (Z : ℕ → ℕ → σ) :
    Bdd (fun X n => 𝔼 p ∈ primes P, score P H (T (Z X n)) p n) :=
  bdd_expect _ (fun p X n => score P H (T (Z X n)) p n)
    (fun _ hp => ⟨3 * K, fun X n => (h (Z X n)).score_bound hP hH hK hp n⟩)

theorem I_scores [Fintype σ] (u : Cut) (b : ℕ) {T : σ → Test P H}
    (h : ∀ d, Earlier P H K (T d)) (hP : 0 < P) (hH : 0 < H)
    (hs : (primes P).Nonempty) (hK : 0 < K) (Z : ℕ → ℕ → σ)
    (ht : 0 < t) (ht' : t ≤ 1 / 3) :
    I u b (fun X n => 𝔼 p ∈ primes P, score P H (T (Z X n)) p n) ≤
      b * (K * Combine.price (primes P).card (Fintype.card σ) t) := by
  have he := I_adapted u b hs (fun p hp => (mem_primes.mp hp).2) Z
    (fun d p n => score P H (T d) p n / K) (fun d => (h d).steps hP hH hK) ht ht'
  simp only [div_eq_mul_inv, ← expect_mul] at he
  rw [I_mul_const _ _ (bdd_scores h hP hH hK Z), ← div_eq_mul_inv, div_le_iff₀ hK] at he
  exact he.trans_eq (by ring)

end Chowla.Combine
