/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Sample.Queries
public import LeanPool.OrdinaryChowla.Sample.Variance
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A sparse description for a fixed exterior prediction

Only complete sets of sampled sites contribute to a word. Thus the decoder
needs the sampled sites and their signs, and does not need the full list of
eligible sites. The error guarantee holds for every pair of input integers.
-/

@[expose] public section
open Finset Chowla.Law Chowla.Divisors
noncomputable section
namespace Chowla.Sample

/-- Size, divisibility and density conditions for the sampling construction. -/
structure Setup (A : Finset ℕ) (D : ℕ) (J : Finset ℚ) (Q H : ℕ) : Prop where
  hQ : 0 < Q
  hH : 2 * Q ≤ H
  hD : 0 < D
  hJ : 0 ∉ J
  hk : J.Nonempty
  hA : ∀ d ∈ A, Q ≤ d ∧ d < 2 * Q
  hd : ∀ d ∈ A, D ∣ d
  hm : 0 < mass A
  hc : Clears J D
  hs : ∀ d ∈ A, ∀ s ∈ J, |(d : ℚ) * s| ≤ H

variable {A : Finset ℕ} {J : Finset ℚ} {D Q H : ℕ} {U V θ : ℝ}
  {g : Obs} {X n i : ℕ}

theorem Setup.pos (h : Setup A D J Q H) : 0 < H := by have := h.hQ; have := h.hH; omega

theorem Setup.divpos (h : Setup A D J Q H) {d : ℕ} (hd : d ∈ A) : 0 < d :=
  h.hQ.trans_le (h.hA d hd).1

theorem Setup.clear (h : Setup A D J Q H) {d : ℕ} (hd : d ∈ A) : Clears J d :=
  h.hc.of_dvd (h.hd d hd)

/-- Prediction from the quotient position multiplied by the sign of the divisor. -/
def value (g : Obs) (X m d : ℕ) : ℝ := L d * g X (m / d)

theorem abs_value (hg : UnitBound g) (X m d : ℕ) : |value g X m d| ≤ 1 := by
  rw [value, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_L _)).trans (hg X _)

/-- Sum of the retained predictions divided by the original divisor count. -/
def clean (A : Finset ℕ) (D : ℕ) (J : Finset ℚ) (U : ℝ) (g : Obs) : Obs :=
  fun X m => (∑ d ∈ kept A D J U m, value g X m d) / w A m

theorem unit_clean (A : Finset ℕ) (D : ℕ) (J : Finset ℚ) (U : ℝ)
    (hg : UnitBound g) : UnitBound (clean A D J U g) :=
  fun X m => abs_average_le (kept_card_le ..) fun d _ => abs_value hg X m d

/-- Clipped prediction from the divisor queries visible to a mask. -/
def word (A : Finset ℕ) (J : Finset ℚ) (θ : ℝ) (g : Obs) (X n : ℕ)
    (M : Finset ℤ) (i : ℕ) : ℝ :=
  clip ((∑ d ∈ divisors A (n + i), value g X (n + i) d * probe θ J.card (queries J i d) M)
      / w A (n + i : ℕ))

theorem abs_word (A : Finset ℕ) (J : Finset ℚ) (θ : ℝ) (g : Obs)
    (X n : ℕ) (M : Finset ℤ) (i : ℕ) : |word A J θ g X n M i| ≤ 1 := abs_clip _

theorem word_eq {M : Finset ℤ} (hM : M ⊆ eligible A D H U n)
    (J : Finset ℚ) (θ : ℝ) (g : Obs) (X i : ℕ) :
    word A J θ g X n M i =
      clip ((∑ d ∈ kept A D J U (n + i), value g X (n + i) d * probe θ J.card (queries J i d) M)
        / w A (n + i : ℕ)) := by
  unfold word
  congr 2
  symm
  apply sum_subset (filter_subset _ _)
  intro d hd hk
  have hn : ¬ queries J i d ⊆ M := fun he => hk (kept_of_eligible hd hM he)
  simp only [probe, hit, ite_eq_right hn, zero_div, mul_zero]

theorem avg_word_le (h : Setup A D J Q H) (hg : UnitBound g)
    (hU : 0 < U) (hθ : 0 < θ) (hθ' : θ < 1)
    (hi : i < H) (hw : U ≤ w A (n + i : ℕ)) (X : ℕ) :
    avg θ (eligible A D H U n) (fun M =>
      (clean A D J U g X (n + i) - word A J θ g X n M i) ^ 2) ≤
      (J.card : ℝ) ^ 2 / (U * θ ^ J.card) := by
  let R := kept A D J U (n + i)
  have sub : R ⊆ A := kept_subset ..
  have hq : ∀ d ∈ R, queries J i d ⊆ eligible A D H U n :=
    fun _ hd => kept_eligible hd (h.clear (sub hd)) (h.hs _ (sub hd)) hi
  have hk : ∀ d ∈ R, (queries J i d).card = J.card :=
    fun _ hd => queries_card (h.clear (sub hd)) (h.divpos (sub hd)) i
  have hd : ∀ d ∈ R,
      (R.filter (fun e => ¬ Disjoint (queries J i d) (queries J i e))).card ≤ J.card ^ 2 :=
    fun _ hd => overlap_bound h.hJ (h.clear (sub hd)) (fun _ he => h.clear (sub he)) i
  refine le_trans (le_of_eq ?_) (avg_clipped_le hθ hθ'.le hq hk hd
    (fun d _ => abs_value hg X (n + i) d) (kept_card_le ..) hU hw)
  apply sum_congr rfl
  intro M hM
  dsimp only [clean, R]
  rw [word_eq (mem_powerset.mp hM)]

/-- Weighted square error between the retained and sampled predictions across the block. -/
def cost (A : Finset ℕ) (D : ℕ) (J : Finset ℚ) (U V θ : ℝ)
    (g : Obs) (H X n : ℕ) (M : Finset ℤ) : ℝ :=
  ∑ i ∈ range H, W A U V (n + i : ℕ) *
      (clean A D J U g X (n + i) - word A J θ g X n M i) ^ 2

theorem avg_cost (h : Setup A D J Q H) (hg : UnitBound g)
    (hU : 0 < U) (hθ : 0 < θ) (hθ' : θ < 1) (V : ℝ) (X n : ℕ) :
    avg θ (eligible A D H U n) (cost A D J U V θ g H X n) ≤
      2 * H * ((J.card : ℝ) ^ 2 / (U * θ ^ J.card)) := by
  unfold cost
  rw [avg_sum _ _ _ (fun i M => W A U V (n + i : ℕ) *
      (clean A D J U g X (n + i) - word A J θ g X n M i) ^ 2)]
  have hw : (∑ i ∈ range H, W A U V (n + i : ℕ)) ≤ 2 * H := by
    simp only [Int.natCast_add]
    refine (sum_W_le A U V n H h.hQ h.hA h.hm).trans ?_
    have hc : 2 * (Q : ℝ) ≤ H := by exact_mod_cast h.hH
    linarith only [hc]
  apply le_trans _ (mul_le_mul_of_nonneg_right hw (by positivity))
  rw [sum_mul]
  apply sum_le_sum
  intro i hi
  rw [avg_mul]
  by_cases hi' : U ≤ w A (n + i : ℕ)
  · exact mul_le_mul_of_nonneg_left (avg_word_le h hg hU hθ hθ' (mem_range.mp hi) hi' X)
      (W_nonneg ..)
  · rw [W, ite_eq_right (fun he => hi' he.1), zero_mul, zero_mul]

/-- Number of positions budgeted for the sampled mask. -/
def slots (A : Finset ℕ) (D H : ℕ) (U θ : ℝ) : ℕ :=
  ⌊2 * ((3 * D + 1 : ℝ) * H * mass A / U * θ)⌋₊

theorem sparse_choice (h : Setup A D J Q H) (hg : UnitBound g)
    (hU : 0 < U) (hθ : 0 < θ) (hθ' : θ < 1) (V : ℝ) (X n : ℕ) :
    ∃ M ⊆ sites H, M.card ≤ slots A D H U θ ∧
      cost A D J U V θ g H X n M ≤ 4 * H * ((J.card : ℝ) ^ 2 / (U * θ ^ J.card)) := by
  have hK := card_pos.mpr h.hk
  have hM := h.hm
  have hH := h.pos
  obtain ⟨M, hm, hc, hs⟩ := exists_mask hθ hθ' _ (fun M _ =>
    sum_nonneg fun i _ => mul_nonneg (W_nonneg ..) (sq_nonneg _)) (by positivity)
    (by positivity) (avg_cost h hg hU hθ hθ' V X n)
    (mul_le_mul_of_nonneg_right (eligible_card_le h.hQ h.hA h.hD h.hd hU h.hH n) hθ.le)
  exact ⟨M, hm.trans (filter_subset _ _), Nat.le_floor hs, hc.trans_eq (by ring)⟩

end Chowla.Sample
