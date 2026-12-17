/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200InnerScan

/-! # Integer-only kept fibers and the actual packed rival table -/

@[expose] public section

namespace C200.Coding.InnerScan
open C200.Coding U3 Finset
variable {L k : ℕ}

/-- Descending stable sort of the integer numerators, followed by the exact list
cap. The input order and ties are identical to the manuscript's rational sort. -/
def integerList (n : G L → ℕ) (cap : ℕ) : List (G L) :=
  (((residues L).dedup.mergeSort fun a b => decide (n b ≤ n a)).take cap)

/-- Ranking the integer DP numerators preserves every tie, not just the optimum
retained mass, because the database denominator is common across the table. -/
theorem integerList_exact (n : G L → ℕ) (D : ℕ) (pos : 0 < D) (cap : ℕ) :
    (integerList n cap).toFinset = topList cap (fun z => (n z : ℚ) / D) :=
  by
  have cmp :
    (fun a b => decide ((n b : ℚ) / D ≤ (n a : ℚ) / D)) = (fun a b => decide (n b ≤ n a)) :=
    by
    funext a b
    simp only [div_le_div_iff_of_pos_right (Nat.cast_pos.mpr pos : 0 < (D : ℚ)), Nat.cast_le]
  simp [topList, ranked, integerList, cmp]

/-- Native membership table in side and scalar coordinates, after integer-only ranking. -/
def boolKeep (n : Bundle L k → ℕ) (cap : ℕ) (s : Side L k) (x : G L) : Bool :=
  (integerList (fun a => n (packReports s a)) cap).contains x

/-- Equality of every retained-membership answer with the original rational table. -/
theorem boolKeep_spec (n : Bundle L k → ℕ) (D : ℕ) (pos : 0 < D) (cap : ℕ) (s : Side L k)
    (x : G L) :
    boolKeep n cap s x = true ↔ x ∈ topList cap (fun a => (n (packReports s a) : ℚ) / D) := by
  rw [← integerList_exact _ _ pos]; simp [boolKeep]

/-- One materialized integer sum row; each ordered allowed-shift pair is tried
for each candidate noise vector, and that vector is counted at most once. -/
def rivalNumerator (n : Bundle L k → ℕ) (keep : Side L k → G L → Bool)
    (allow : List (Bundle L k)) (t : G L) : ℕ :=
  ∑ v : Bundle L k, if (one keep (pairs allow) v t).1 then n v else 0

/-- A single common denominator D suffices for all risk evaluations, including
ties, repeated shift-pairs, and zero mass cells. -/
theorem rivalNumerator_exact (n : Bundle L k → ℕ) (D : ℕ) (A : Side L k → Finset (G L))
    (keep : Side L k → G L → Bool) (hk : ∀ s x, keep s x = true ↔ x ∈ A s)
    (allow : List (Bundle L k)) (t : G L) :
    (rivalNumerator n keep allow t : ℚ) / D =
      rivalTable (fun v => (n v : ℚ) / D) A allow.toFinset t :=
  by
  have h (v : Bundle L k) :
    (one keep (pairs allow) v t).1 = true ↔ t ∈ hits A (carryDiff allow.toFinset) v := by
    rw [← (pairs_spec allow).1]; exact (one_spec A keep hk _ _ _).1
  unfold rivalNumerator rivalTable
  rw [Nat.cast_sum, Finset.sum_div]
  apply sum_congr rfl; intro v _
  by_cases hv : (one keep (pairs allow) v t).1 = true
  · simp [hv, (h v).mp hv]
  · simp [hv, mt (h v).mpr hv]

/-- Risk-cell storage never needs more bits than the normalized numerator
denominator; this also bounds partial sums over any prefix of the traversal. -/
theorem rivalNumerator_le (n : Bundle L k → ℕ) (D : ℕ) (mass : ∑ v, n v = D)
    (keep : Side L k → G L → Bool) (allow : List (Bundle L k)) (t : G L) :
    rivalNumerator n keep allow t ≤ D := by
  rw [← mass]; apply sum_le_sum; intro v _
  split <;> simp

/-- The dense exhaustion uses at most N^(K+1) times the square of the
number of allowed vectors for all candidate displacements, counting queries to
a cached retained-membership bitmap and allowing early stopping later. -/
theorem all_rival_queries (keep : Side L k → G L → Bool) (allow : List (Bundle L k)) :
    (∑ t : G L, ∑ v : Bundle L k, (one keep (pairs allow) v t).2) =
      (2 ^ L) * ((2 ^ L) ^ (k + 1)) * allow.length ^ 2 :=
  by
  simp only [one, (anyScan_spec _ _).2, (pairs_spec allow).2, sum_const, card_univ,
    nsmul_eq_mul]
  simp [Bundle, G, ZMod.card, Nat.mul_assoc]

end C200.Coding.InnerScan
