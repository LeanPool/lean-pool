/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.LateCount

/-!
# The sum of two disjoint boundary counts

Disjoint boundary layers and the full count for large alphabets.
-/

@[expose] public section

namespace MarkerWindows

open FactorBound FactorBound.PowerTests
variable {p k R r : ℕ}

/-- Sum of the zero-length and late residual counts. -/
def baseline (p k R : ℕ) := total p k (vz p) 1 R ^ 2 + lateNumber p k R

/-- The boundary union after r intermediate layers have been included. -/
def levels (p k r : ℕ) := Set.range (atZero p k) ∪
  Set.range (fun u : ℕ × ℕ × {n : ℕ // p ≤ k^(r+1)*n+1} =>
    residual k p (query u.1 u.2.1 u.2.2.val))

theorem base (p k : ℕ) :
    levels p k 0 = Set.range (atZero p k) ∪ Set.range (later p k) := by
  unfold levels
  rw [zero_add, pow_one]
  rfl

theorem incl (p k r : ℕ) : levels p k r ⊆ Set.range (residual k p) := by
  rintro _ (⟨x, rfl⟩|⟨x, rfl⟩)
  · exact ⟨query x.1 x.2 0, rfl⟩
  exact ⟨query x.1 x.2.1 x.2.2.val, rfl⟩

theorem levels_le (hk : 2 ≤ k) (p r : ℕ) : levels p k r ⊆ levels p k (r + 1) := by
  rintro w (z|⟨⟨a, b, n, u⟩, rfl⟩)
  · exact Or.inl z
  have lo : k^(r+1)*n ≤ k^(r+1+1)*n :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
  exact Or.inr ⟨(a, b, ⟨n, by omega⟩), rfl⟩

theorem levels_finite (hp : 3 ≤ p) (hk : 2 ≤ k) (r : ℕ) :
    (levels p k r).Finite := (residual_finite hk (by omega)).subset (incl _ _ _)

theorem base_card (hp : 3 ≤ p) (hk : 2 ≤ k) (big : p ≤ k ^ R) :
    (levels p k 0).ncard = baseline p k R := by
  have dj : Disjoint (Set.range (atZero p k)) (Set.range (later p k)) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨⟨a, b⟩, rfl⟩ ⟨⟨c, d, n, h⟩, e⟩
    have u : 0 < n := by
      by_contra bad
      rw [show n = 0 by omega, Nat.mul_zero] at h
      omega
    exact separate hp hk big u a b c d e.symm
  have f := levels_finite hp hk 0
  rw [base] at f ⊢
  rw [Set.ncard_union_eq dj (f.subset Set.subset_union_left)
    (f.subset Set.subset_union_right), ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
    zero_size hp hk big, late_size hp hk big, baseline]

theorem exhaustive (hp : p ≤ k + 1) : levels p k 0 = Set.range (residual k p) := by
  refine Set.Subset.antisymm (incl _ _ _) ?_
  rw [base]
  rintro _ ⟨⟨u, n⟩, rfl⟩
  have e : query (u false) (u true) n = ⟨u, n⟩ := by
    have h : (fun b : Bool => if b then u true else u false) = u := by
      funext b
      cases b <;> rfl
    simp only [query, h]
  rw [← e]
  cases n with
  | zero => exact Or.inl ⟨(u false, u true), rfl⟩
  | succ n =>
    have : k ≤ k*(n+1) := Nat.le_mul_of_pos_right k (Nat.succ_pos n)
    exact Or.inr ⟨(u false, u true, ⟨n+1, by omega⟩), rfl⟩

end MarkerWindows
