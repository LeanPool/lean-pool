/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.FactorialInput

/-!
# A bounded record of divisibility tests

Compress divisibility tests at one threshold and all higher levels.
-/

public section

namespace FactorBound.PowerTests

/-- The greatest successful level through s, with zero as the default. -/
noncomputable def lastLevel (s : ℕ) (P : ℕ → Prop) : Fin (s + 1) := by
  classical
  exact ⟨Nat.findGreatest P s, Nat.lt_succ_of_le (Nat.findGreatest_le _)⟩

theorem lastLevel_iff {s l : ℕ} {P : ℕ → Prop}
    (down : ∀ i j : ℕ, i ≤ j → P j → P i) (lo : 0 < l) (hi : l ≤ s) :
    l ≤ (lastLevel s P).val ↔ P l := by
  classical
  change l ≤ Nat.findGreatest P s ↔ P l
  refine ⟨fun h => down _ _ h ?_, Nat.le_findGreatest hi⟩
  exact (Nat.findGreatest_eq_iff.mp rfl).2.1 (by omega)

/-- Two triples of test results and the last level at which any test succeeds. -/
abbrev Track (s : ℕ) := (Fin 3 → Bool) × (Fin 3 → Bool) × Fin (s+1)

private def point (a n : ℕ) (i : Fin 3) : ℕ :=
  if i.val = 0 then a else if i.val = 1 then a+n else a+n+1

private def hits (k a n j : ℕ) : Prop := ∃ i : Fin 3, k^j ∣ point a n i

/-- Keep the three tests at r and r+1, and the last level with any hit. -/
noncomputable def history (k s r a n : ℕ) : Track s :=
  (fun i => decide (k^r ∣ point a n i),
   fun i => decide (k^(r+1) ∣ point a n i),
   lastLevel s (hits k a n))

private lemma hits_down (k a n i j : ℕ) (le : i ≤ j) :
    hits k a n j → hits k a n i := by
  rintro ⟨u, hu⟩
  exact ⟨u, dvd_trans (pow_dvd_pow k le) hu⟩

private lemma point_bounds (a n : ℕ) (i : Fin 3) :
    a ≤ point a n i ∧ point a n i ≤ a + n + 1 := by
  unfold point
  split_ifs <;> omega

/-- At most one value is a multiple in this interval. Two labels may
denote that same value when the length is zero. -/
private lemma same_point {k r a n : ℕ} (hk : 2 ≤ k) (hr : 1 ≤ r) (hn : n ≤ k ^ r)
    {i j : Fin 3} (hi : k ^ (r + 1) ∣ point a n i) (hj : k ^ (r + 1) ∣ point a n j) :
    point a n i = point a n j := by
  have low : k^1 ≤ k^r := Nat.pow_le_pow_right (by omega) hr
  rw [pow_one] at low
  have twice : k^r * 2 ≤ k^(r+1) := by
    rw [pow_succ]
    exact Nat.mul_le_mul_left _ hk
  have u := point_bounds a n i
  have v := point_bounds a n j
  apply le_antisymm
  · by_contra! h
    have := Nat.le_of_dvd (show 0 < point a n i - point a n j by omega) (Nat.dvd_sub hi hj)
    omega
  · by_contra! h
    have := Nat.le_of_dvd (show 0 < point a n j - point a n i by omega) (Nat.dvd_sub hj hi)
    omega

private lemma read_high {k s r a n l : ℕ} (hk : 2 ≤ k) (hr : 1 ≤ r) (hl : r < l)
    (hs : l ≤ s) (hn : n ≤ k ^ r) (i : Fin 3) :
    k ^ l ∣ point a n i ↔
      (history k s r a n).2.1 i = true ∧ l ≤ (history k s r a n).2.2.val := by
  change k^l ∣ point a n i ↔
    decide (k^(r+1) ∣ point a n i) = true ∧ l ≤ (lastLevel s (hits k a n)).val
  rw [decide_eq_true_eq, lastLevel_iff (hits_down k a n) (by omega) hs]
  have lower : k^(r+1) ∣ k^l := pow_dvd_pow k hl
  constructor
  · intro h
    exact ⟨dvd_trans lower h, i, h⟩
  · rintro ⟨h, j, hj⟩
    rw [same_point hk hr hn h (dvd_trans lower hj)]
    exact hj

theorem recover_history {k s r a n b m l : ℕ}
    (hk : 2 ≤ k) (hr : 1 ≤ r) (hl : r ≤ l) (hs : l ≤ s)
    (hn : n ≤ k ^ r) (hm : m ≤ k ^ r) (e : history k s r a n = history k s r b m) :
    (k ^ l ∣ a ↔ k ^ l ∣ b) ∧ (k ^ l ∣ a + n ↔ k ^ l ∣ b + m) ∧
    (k ^ l ∣ a + n + 1 ↔ k ^ l ∣ b + m + 1) := by
  have all (i : Fin 3) : k^l ∣ point a n i ↔ k^l ∣ point b m i := by
    rcases hl.eq_or_lt with eq | lt
    · subst l
      exact decide_eq_decide.mp (congrFun (congrArg Prod.fst e) i)
    · rw [read_high hk hr lt hs hn, read_high hk hr lt hs hm, e]
  exact ⟨all 0, all 1, all 2⟩

end FactorBound.PowerTests
