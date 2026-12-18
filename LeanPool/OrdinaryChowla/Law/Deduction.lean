/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Law.Criterion
public import LeanPool.OrdinaryChowla.Erase.Budget
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From prime scales to ordinary cutoffs -/

@[expose] public section
open Filter Finset
open scoped Topology
noncomputable section
namespace Chowla.Law

/-- Eventual lower bound for the number of primes in a dyadic interval. -/
def PrimeCount : Prop :=
  ∀ᶠ P : ℕ in atTop, (P : ℝ) ≤ 8 * Real.log P * (primes P).card

theorem correlation_eq_zero (u : Cut) (s : Finset ℕ) (hcount : PrimeCount)
    (hr : Recovery u) (hd : Detection u s) : correlation u s = 0 := by
  by_contra h
  let ε := |correlation u s| / 4
  have he : 0 < ε := div_pos (abs_pos.mpr h) (by norm_num)
  obtain ⟨K, hK, det⟩ := hd ε he
  let B := 5 * (s.card : ℝ) + 18 * K + 2
  have hB : 0 < B := by unfold B; positivity
  let η := ε / B
  have hη : 0 < η := div_pos he hB
  obtain ⟨a, t, ha, ht, ht', prices⟩ := eventually_prices s hη
  unfold PrimeCount at hcount
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((eventually_gt_atTop 0).and (hcount.and (prices.and (det η hη))))
  obtain ⟨P, hP, C, D, g, hC, hD, hcard, hg, hcost⟩ := hr _ (lt_min ha hη) N
  obtain ⟨hP', hcnt, hprices, hdet⟩ := hN P hP
  have hne : (primes P).Nonempty := by
    by_contra hem
    have hp : P = 0 := by simpa [not_nonempty_iff_eq_empty.mp hem] using hcnt
    exact hP'.ne' hp
  have hd' : 0 < D.card := card_pos.mpr ⟨_, hD 0 0⟩
  obtain ⟨hp, hp'⟩ := hprices hcnt D.card hd' (hcard.trans
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)))
  obtain ⟨d, W, hW, hw, hdet'⟩ := hdet C D hC hD
  have hh := bound_at_scale hP' hne hC hD hη
    (hg.weaken (pow_le_pow_left₀ (lt_min ha hη).le (min_le_right _ _) 2))
    (hcost.trans (min_le_right _ _)) ht ht' hp hp' W hW hw hK hdet'
  change |correlation u s| ≤ 2 * ε + B * η at hh
  have hη' : B * η = ε := mul_div_cancel₀ _ hB.ne'
  have hε' : 4 * ε = |correlation u s| := by dsimp [ε]; ring
  linarith only [hh, hη', hε', he]

theorem correlation_shift (u : Cut) (s : Finset ℕ) (a : ℕ) :
    correlation u (s.image (fun i => a + i)) = correlation u s := by
  unfold correlation
  have hi : Set.InjOn (fun i : ℕ => a + i) (s : Set ℕ) :=
    fun _ _ _ _ e => Nat.add_left_cancel e
  rw [← I_shift u 1 (unit_L.prod_shifts s).bdd a]
  simp only [prod_image hi, Nat.add_assoc]

/-- The two ordinary law estimates imply vanishing at every cutoff. -/
theorem shifted_of_recovery_detection (hcount : PrimeCount)
    (hr : ∀ u : Cut, Recovery u)
    (hd : ∀ (u : Cut) (s : Finset ℕ), 0 ∈ s → Detection u s) :
    ShiftChowla := by
  intro s hs
  let a := s.min' hs
  let S := s.image (fun i => i - a)
  have hz : 0 ∈ S := mem_image.mpr ⟨a, min'_mem _ _, Nat.sub_self _⟩
  have he : S.image (fun i => a + i) = s := by
    ext i
    constructor
    · intro hi
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hj
      rwa [Nat.add_sub_of_le (show a ≤ k from min'_le s k hk)]
    exact fun hi => mem_image.mpr ⟨i - a, mem_image.mpr ⟨i, hi, rfl⟩,
      Nat.add_sub_of_le (show a ≤ i from min'_le s i hi)⟩
  rw [tendsto_iff_ultrafilter]
  intro U hU
  let u : Cut := ⟨U, hU⟩
  have h : correlation u s = 0 := by
    rw [← he, correlation_shift]
    exact correlation_eq_zero u S hcount (hr u) (hd u S hz)
  have hi := tendsto_I u 1 (unit_L.prod_shifts s).bdd
  unfold correlation at h
  rw [h] at hi
  unfold raw at hi
  simpa only [mean, one_mul] using hi

end Chowla.Law
